//! Deployment state shards (UC-4.6, #979): the writer of the shard
//! `opentide_workspace::state::shard` models and reads.
//!
//! A writer reads the shard, changes one tenant entry and writes the rest
//! back, root keys this version does not know included. A write goes to a
//! temporary file of a unique name beside the shard
//! (`opentide_workspace::fs::write_atomically`), is flushed to disk, then
//! replaces the shard: a run that fails part-way leaves the shard as it was,
//! and two runs never share a temporary file.

use std::path::{Path, PathBuf};

use opentide_workspace::OsFs;
pub use opentide_workspace::state::SCHEMA_ID;
pub use opentide_workspace::state::shard::{
    ExternalId, Shard, StateError, canonical, canonical_uuid, normalise_external_id, recorded,
    recorded_uuids, state_dir, tenant_key,
};

/// The ignore line `opentide setup` writes, which a workspace that ignores
/// deployment state should use instead.
pub const SHARING_IGNORE: &str = ".opentide/states/sharing.jsonl";

/// Persists a rename or an unlink; not every platform can open a folder.
fn sync_dir(dir: &Path) {
    #[cfg(unix)]
    if let Ok(handle) = std::fs::File::open(dir) {
        let _ = handle.sync_all();
    }
    #[cfg(not(unix))]
    let _ = dir;
}

/// Replaces *path* with *text* atomically and flushes it to disk before
/// returning (`write_durable`): the text goes to a temporary file of a unique
/// name beside it (`opentide_workspace::fs::write_atomically`, which keeps
/// the file's permissions and a symbolic link a link), then replaces it, and
/// the folder is flushed. On failure the temporary file is removed and *path*
/// is left as it was.
pub fn write_durable(path: &Path, text: &str) -> std::io::Result<()> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    std::fs::create_dir_all(parent)?;
    opentide_workspace::fs::write_atomically(path, text.as_bytes())?;
    sync_dir(parent);
    Ok(())
}

/// Why a state write failed: the file and the system's error, or a shard
/// that cannot be used.
fn write_error_text(error: &WriteError) -> String {
    match error {
        WriteError::State(error) => error.to_string(),
        WriteError::Io { error, path } => format!("{}: {error}", path.display()),
    }
}

enum WriteError {
    State(StateError),
    Io {
        error: std::io::Error,
        path: PathBuf,
    },
}

/// [`save_shard`], its failure naming the file.
fn save(shard: &mut Shard) -> Result<(), WriteError> {
    save_shard(shard).map_err(|error| WriteError::Io {
        error,
        path: shard.path.clone(),
    })
}

/// Writes the shard durably, or removes the file when no platform is left
/// (`save`).
pub fn save_shard(shard: &mut Shard) -> std::io::Result<()> {
    if shard.platforms.is_empty() {
        if shard.path.exists() {
            std::fs::remove_file(&shard.path)?;
            if let Some(parent) = shard.path.parent() {
                sync_dir(parent);
            }
        }
        shard.exists = false;
        return Ok(());
    }
    write_durable(&shard.path, &shard.render()?)?;
    shard.exists = true;
    Ok(())
}

/// Held while a shard is read, changed and written back: a rule's one shard
/// holds every tenant's id, and a deploy sends to several tenants at once
/// (#1940), so two tenants' writes must not interleave and lose one. The
/// file's bytes do not depend on which write came first: `render` sorts
/// the platforms and tenants.
static WRITING: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// [`WRITING`], held.
fn writing() -> std::sync::MutexGuard<'static, ()> {
    WRITING
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// Reads the shard, binds one tenant and writes the rest back
/// (`record_created`); the id as stored, or `deployment_state_write_failed`
/// naming the id the platform created (the remote rule is not removed).
pub fn record_created(
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
    external_id: &ExternalId,
) -> Result<String, StateError> {
    let written = (|| {
        let _writing = writing();
        let mut shard = Shard::load(&OsFs, workspace, object_uuid).map_err(WriteError::State)?;
        let stored = shard
            .set(platform, tenant, external_id)
            .map_err(WriteError::State)?;
        save(&mut shard)?;
        Ok(stored)
    })();
    written.map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} created rule {} for {object_uuid} on tenant {:?}, but the deployment \
                 state could not be written ({}). The remote rule was not removed; add the id to \
                 .opentide/states/deployment/ by hand before the next deploy.",
                external_id.shown(),
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// Drops the tenant's entry after the platform confirmed the delete
/// (`record_deleted`); the platform and the file go when they are empty.
pub fn record_deleted(
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> Result<(), StateError> {
    let written = (|| {
        let _writing = writing();
        let mut shard = Shard::load(&OsFs, workspace, object_uuid).map_err(WriteError::State)?;
        if shard.remove(platform, tenant).is_some() {
            save(&mut shard)?;
        }
        Ok(())
    })();
    written.map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} deleted the rule for {object_uuid} on tenant {:?}, but the \
                 deployment state could not be updated ({})",
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// The ignore rule that hides `.opentide/states/deployment/` from git
/// (`IgnoreRule`), as a refusal names it.
pub use opentide_compile::git::IgnoreRule;

/// The refusal while git ignores the shards, naming the replacement line
/// (`ignored_message`).
pub fn ignored_message(rule: &IgnoreRule) -> String {
    format!(
        "git ignores .opentide/states/deployment/ ({}). Deployment state shards must be \
         committed, or the next deploy creates a second remote rule. Replace that ignore line \
         with {SHARING_IGNORE} so only the sharing cache is ignored.",
        rule.describe()
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn shard_text(platforms: &str) -> String {
        format!(
            r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {platforms}}}"#
        )
    }

    #[test]
    fn a_write_of_an_id_not_in_its_platforms_shape_is_refused_and_leaves_no_shard() {
        let dir = tempfile::tempdir().unwrap();
        let shape = "a canonical lower-case UUID (8-4-4-4-12 hex digits)";
        let refused = record_created(
            dir.path(),
            UUID,
            "exabeam",
            "eu",
            &ExternalId::Text("RULE".into()),
        )
        .unwrap_err();
        assert_eq!(refused.code, "deployment_state_write_failed");
        assert!(
            refused
                .message
                .contains(&format!("exabeam external id \"RULE\" is not {shape}")),
            "{}",
            refused.message
        );
        assert!(!state_dir(dir.path()).join(format!("{UUID}.json")).exists());
        // A number for a patterned platform is refused the same way.
        let refused =
            record_created(dir.path(), UUID, "graylog", "lab", &ExternalId::Int(12)).unwrap_err();
        assert!(
            refused.message.contains("is a number, not"),
            "{}",
            refused.message
        );
        assert!(!state_dir(dir.path()).join(format!("{UUID}.json")).exists());
    }

    #[test]
    fn a_missing_shard_is_an_empty_state_and_a_write_creates_it() {
        let dir = tempfile::tempdir().unwrap();
        let shard = Shard::load(&OsFs, dir.path(), &UUID.to_uppercase()).unwrap();
        assert!(!shard.exists);
        assert!(shard.platforms.is_empty());
        let stored = record_created(
            dir.path(),
            UUID,
            "sentinel_one",
            " prod ",
            &ExternalId::Int(42),
        )
        .unwrap();
        assert_eq!(stored, "42");
        let path = state_dir(dir.path()).join(format!("{UUID}.json"));
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            format!(
                "{{\n  \"object_uuid\": \"{UUID}\",\n  \"platforms\": {{\n    \"sentinel_one\": \
                 {{\n      \"prod\": \"42\"\n    }}\n  }},\n  \"schema\": \
                 \"deployment.state::1.0\"\n}}\n"
            )
        );
        // No temporary file is left behind.
        let names: Vec<String> = std::fs::read_dir(state_dir(dir.path()))
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(names, [format!("{UUID}.json")]);
        record_deleted(dir.path(), UUID, "sentinel_one", "prod").unwrap();
        assert!(!path.exists());
    }

    #[test]
    fn a_writer_keeps_the_other_tenants_and_unknown_keys() {
        let dir = tempfile::tempdir().unwrap();
        let folder = state_dir(dir.path());
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join(format!("{UUID}.json"));
        std::fs::write(
            &path,
            format!(
                r#"{{"zeta": [1, {{"b": 2, "a": "é"}}], "schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"crowdstrike": {{"b": "x", "a": "y"}}}}}}"#
            ),
        )
        .unwrap();
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        let tenants: Vec<&String> = shard.platforms["crowdstrike"].keys().collect();
        assert_eq!(tenants, ["b", "a"]);
        record_created(
            dir.path(),
            UUID,
            "sentinel_one",
            "lab",
            &ExternalId::Text("7".into()),
        )
        .unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(
            text.contains("\"crowdstrike\": {\n      \"a\": \"y\",\n      \"b\": \"x\"\n    }")
        );
        assert!(text.contains("\"zeta\": [\n    1,\n    {\n      \"a\": \"é\",\n      \"b\": 2\n"));
        record_deleted(dir.path(), UUID, "sentinel_one", "lab").unwrap();
        record_deleted(dir.path(), UUID, "crowdstrike", "a").unwrap();
        record_deleted(dir.path(), UUID, "crowdstrike", "b").unwrap();
        assert!(!path.exists());
    }

    /// A folder nothing can be created in, until dropped.
    #[cfg(unix)]
    struct ReadOnly(PathBuf);

    #[cfg(unix)]
    impl ReadOnly {
        /// `None` when the folder stays writable (the tests run as root).
        fn new(folder: &Path) -> Option<Self> {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(folder, std::fs::Permissions::from_mode(0o555)).unwrap();
            let guard = Self(folder.to_path_buf());
            std::fs::File::create(folder.join("probe"))
                .is_err()
                .then_some(guard)
        }
    }

    #[cfg(unix)]
    impl Drop for ReadOnly {
        fn drop(&mut self) {
            use std::os::unix::fs::PermissionsExt as _;
            let _ = std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(0o755));
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_failed_write_leaves_the_shard_as_it_was() {
        let dir = tempfile::tempdir().unwrap();
        let folder = state_dir(dir.path());
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join(format!("{UUID}.json"));
        let before = shard_text(r#"{"sysdig": {"lab": "42"}}"#);
        std::fs::write(&path, &before).unwrap();
        // A folder the user cannot write refuses the temporary file: the
        // write fails before the replace.
        let Some(read_only) = ReadOnly::new(&folder) else {
            return; // root writes anywhere: nothing to refuse the write
        };
        let error =
            record_created(dir.path(), UUID, "sysdig", "other", &ExternalId::Int(43)).unwrap_err();
        assert_eq!(error.code, "deployment_state_write_failed");
        assert!(error.message.starts_with(&format!(
            "sysdig created rule 43 for {UUID} on tenant \"other\", but the deployment state \
             could not be written ("
        )));
        drop(read_only);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
        // No temporary file is left beside it.
        assert_eq!(std::fs::read_dir(&folder).unwrap().count(), 1);
    }

    #[test]
    fn the_names_earlier_writers_used_for_a_temporary_file_do_not_block_a_write() {
        let dir = tempfile::tempdir().unwrap();
        let folder = state_dir(dir.path());
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join(format!("{UUID}.json"));
        std::fs::write(&path, shard_text(r#"{"sysdig": {"lab": "42"}}"#)).unwrap();
        // Taken, by folders: the fixed `.<name>.tmp` a write used to need.
        for taken in [format!(".{UUID}.json.tmp"), format!("{UUID}.json.tmp")] {
            std::fs::create_dir_all(folder.join(taken)).unwrap();
        }
        record_created(dir.path(), UUID, "sysdig", "other", &ExternalId::Int(43)).unwrap();
        assert!(
            std::fs::read_to_string(&path)
                .unwrap()
                .contains("\"other\": \"43\"")
        );
    }

    #[test]
    fn a_write_error_names_the_file_and_the_systems_error() {
        let error = WriteError::Io {
            error: std::io::Error::from_raw_os_error(13),
            path: PathBuf::from("/x/y.json"),
        };
        let text = write_error_text(&error);
        assert!(text.starts_with("/x/y.json: "), "{text}");
        assert!(text.ends_with(" (os error 13)"), "{text}");
        assert!(!text.contains("Errno"), "{text}");
    }

    #[test]
    fn a_refusal_names_the_ignore_line() {
        let rule = IgnoreRule {
            pattern: ".opentide/states/".into(),
            source: Some(".gitignore".into()),
            line: Some(3),
        };
        assert!(ignored_message(&rule).starts_with(
            "git ignores .opentide/states/deployment/ (.gitignore:3: .opentide/states/). "
        ));
    }
}
