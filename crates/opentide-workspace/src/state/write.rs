//! Writing a deployment state shard (UC-4.6, #979).
//!
//! A writer reads the shard, changes one tenant entry and writes the rest
//! back, root keys this version does not know included ([`Shard::render`]).
//! A write goes to a temporary file of a unique name beside the shard
//! ([`crate::fs::write_atomically`]), is flushed to disk, then replaces the
//! shard: a run that fails part-way leaves the shard as it was, and two runs
//! never share a temporary file.

use std::path::{Path, PathBuf};

use super::shard::{ExternalId, Shard, StateError};
use super::sysdig::SysdigBinding;
use super::sysdig_definition::DefinitionBinding;
use crate::fs::WriteFs;

impl Shard {
    /// Writes the shard durably through *fs*, or removes the file when no
    /// platform is left (`save`).
    ///
    /// # Errors
    ///
    /// The file cannot be written or removed.
    pub fn save(&mut self, fs: &dyn WriteFs) -> std::io::Result<()> {
        if self.platforms.is_empty() {
            fs.remove_durable(&self.path)?;
            self.exists = false;
            return Ok(());
        }
        fs.write_durable(&self.path, self.render()?.as_bytes())?;
        self.exists = true;
        Ok(())
    }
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

fn save(fs: &dyn WriteFs, shard: &mut Shard) -> Result<(), WriteError> {
    shard.save(fs).map_err(|error| WriteError::Io {
        error,
        path: shard.path.clone(),
    })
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
///
/// # Errors
///
/// The shard cannot be used, the id is not in the platform's shape, or the
/// file cannot be written through *fs*.
pub fn record_created(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
    external_id: &ExternalId,
) -> Result<String, StateError> {
    let written = (|| {
        let _writing = writing();
        let mut shard = Shard::load(fs, workspace, object_uuid).map_err(WriteError::State)?;
        let stored = shard
            .set(platform, tenant, external_id)
            .map_err(WriteError::State)?;
        save(fs, &mut shard)?;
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

/// Reads the shard, binds the tenant's Sysdig rule as *binding* says (the
/// object form, sysdig-1.1 "Deployment state") and writes the rest back
/// (`record_sysdig`); the id as stored. A shard that already holds the
/// binding is not written.
///
/// # Errors
///
/// `deployment_state_write_failed`, naming the rule id: the shard cannot be
/// used, the binding is not in shape, or the file cannot be written through
/// *fs*. The remote rule is not removed.
pub fn record_sysdig(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    tenant: &str,
    binding: &SysdigBinding,
) -> Result<String, StateError> {
    let written = (|| {
        let _writing = writing();
        let mut shard = Shard::load(fs, workspace, object_uuid).map_err(WriteError::State)?;
        if shard.sysdig_binding(tenant).as_ref() == Some(binding) && shard.exists {
            return Ok(binding.id.clone());
        }
        let stored = shard
            .set_sysdig(tenant, binding)
            .map_err(WriteError::State)?;
        save(fs, &mut shard)?;
        Ok(stored)
    })();
    written.map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{} holds rule {} for {object_uuid} on tenant {:?} (policies {:?}), but the \
                 deployment state could not be written ({}). The remote rule was not removed; \
                 record the binding in .opentide/states/deployment/ by hand before the next \
                 deploy.",
                super::sysdig::PLATFORM,
                binding.id,
                tenant.trim(),
                binding.recorded.policies,
                write_error_text(&error)
            ),
        )
    })
}

/// Reads the shard, binds the tenant's Sysdig macro or list entry as
/// *binding* says (falco-1.0, "Deployment state") and writes the rest back
/// (`record_sysdig_definition`); the id as stored. A shard that already holds
/// the binding is not written.
///
/// # Errors
///
/// `deployment_state_write_failed`, naming the entry id: the shard cannot be
/// used, the binding is not in shape, or the file cannot be written through
/// *fs*. The remote entry is not removed.
pub fn record_sysdig_definition(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    tenant: &str,
    binding: &DefinitionBinding,
) -> Result<String, StateError> {
    let written = (|| {
        let _writing = writing();
        let mut shard = Shard::load(fs, workspace, object_uuid).map_err(WriteError::State)?;
        if shard.sysdig_definition(tenant).as_ref() == Some(binding) && shard.exists {
            return Ok(binding.id.clone());
        }
        let stored = shard
            .set_sysdig_definition(tenant, binding)
            .map_err(WriteError::State)?;
        save(fs, &mut shard)?;
        Ok(stored)
    })();
    written.map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{} holds {} {} for {object_uuid} on tenant {:?}, but the deployment state \
                 could not be written ({}). The remote entry was not removed; record the \
                 binding in .opentide/states/deployment/ by hand before the next deploy.",
                super::sysdig::PLATFORM,
                binding.kind.as_str(),
                binding.id,
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// Drops the tenant's entry after the platform confirmed the delete
/// (`record_deleted`); the platform and the file go when they are empty.
///
/// # Errors
///
/// The shard cannot be used or the file cannot be updated.
pub fn record_deleted(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> Result<(), StateError> {
    let written = (|| {
        let _writing = writing();
        let mut shard = Shard::load(fs, workspace, object_uuid).map_err(WriteError::State)?;
        if shard.unbind(platform, tenant).is_some() {
            save(fs, &mut shard)?;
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

#[cfg(test)]
mod tests {
    use crate::fs::OsFs;

    use super::super::shard::state_dir;
    use super::super::test_platform::PATTERNED;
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
            &OsFs,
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
        let refused = record_created(
            &OsFs,
            dir.path(),
            UUID,
            PATTERNED,
            "lab",
            &ExternalId::Int(12),
        )
        .unwrap_err();
        assert!(
            refused.message.contains("is a number, not"),
            "{}",
            refused.message
        );
        assert!(!state_dir(dir.path()).join(format!("{UUID}.json")).exists());
    }

    fn binding(id: &str, policies: &[i64]) -> SysdigBinding {
        SysdigBinding {
            id: id.to_owned(),
            recorded: super::super::sysdig::Recorded {
                name: "Shell".to_owned(),
                policies: policies.to_vec(),
                replaces: None,
                tuning: false,
            },
        }
    }

    #[test]
    fn a_sysdig_binding_is_written_whole_and_the_rest_is_kept() {
        let dir = tempfile::tempdir().unwrap();
        let path = state_dir(dir.path()).join(format!("{UUID}.json"));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(
            &path,
            shard_text(
                r#"{"sysdig": {"eu": {"id": "5", "name": "Shell", "policies": [9]}, "us": {"id": "6", "name": "Other", "policies": [3]}}, "sentinel_one": {"s1": "9"}}"#,
            ),
        )
        .unwrap();
        let stored =
            record_sysdig(&OsFs, dir.path(), UUID, " eu ", &binding("5", &[102, 101])).unwrap();
        assert_eq!(stored, "5");
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(shard.sysdig_binding("eu"), Some(binding("5", &[101, 102])));
        // The other tenant's binding, and the other platform, as they were.
        assert_eq!(shard.get("sysdig", "us"), Some("6"));
        assert_eq!(
            shard
                .sysdig_recorded("us")
                .map(|recorded| recorded.policies),
            Some(vec![3])
        );
        assert_eq!(shard.get("sentinel_one", "s1"), Some("9"));
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(text.contains(r#""name": "Other""#), "{text}");
    }

    #[test]
    fn a_sysdig_binding_already_held_is_not_written_again() {
        let dir = tempfile::tempdir().unwrap();
        record_sysdig(&OsFs, dir.path(), UUID, "eu", &binding("5", &[7])).unwrap();
        let path = state_dir(dir.path()).join(format!("{UUID}.json"));
        // Hand-formatted: a write would render it again.
        let compact = std::fs::read_to_string(&path)
            .unwrap()
            .replace(['\n', ' '], "");
        std::fs::write(&path, &compact).unwrap();
        record_sysdig(&OsFs, dir.path(), UUID, "eu", &binding("5", &[7])).unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), compact);
        record_sysdig(&OsFs, dir.path(), UUID, "eu", &binding("5", &[8])).unwrap();
        assert_ne!(std::fs::read_to_string(&path).unwrap(), compact);
    }

    #[test]
    fn a_sysdig_binding_refused_names_the_rule_id_and_writes_nothing() {
        let dir = tempfile::tempdir().unwrap();
        let mut blank = binding("5", &[7]);
        blank.recorded.name = " ".to_owned();
        let refused = record_sysdig(&OsFs, dir.path(), UUID, "eu", &blank).unwrap_err();
        assert_eq!(refused.code, "deployment_state_write_failed");
        assert!(
            refused.message.contains("holds rule 5 for"),
            "{}",
            refused.message
        );
        assert!(
            refused.message.contains("policies [7]"),
            "{}",
            refused.message
        );
        assert!(
            refused.message.contains("has a blank name"),
            "{}",
            refused.message
        );
        assert!(!state_dir(dir.path()).join(format!("{UUID}.json")).exists());
    }

    #[test]
    fn another_platforms_delete_keeps_a_same_named_sysdig_binding() {
        let dir = tempfile::tempdir().unwrap();
        record_sysdig(&OsFs, dir.path(), UUID, "eu", &binding("5", &[7])).unwrap();
        record_created(
            &OsFs,
            dir.path(),
            UUID,
            "sentinel_one",
            "eu",
            &ExternalId::Int(9),
        )
        .unwrap();
        record_deleted(&OsFs, dir.path(), UUID, "sentinel_one", "eu").unwrap();
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(shard.sysdig_binding("eu"), Some(binding("5", &[7])));
    }

    #[test]
    fn a_sysdig_delete_drops_the_binding_object_too() {
        let dir = tempfile::tempdir().unwrap();
        record_sysdig(&OsFs, dir.path(), UUID, "eu", &binding("5", &[7])).unwrap();
        record_created(
            &OsFs,
            dir.path(),
            UUID,
            "sentinel_one",
            "s1",
            &ExternalId::Int(9),
        )
        .unwrap();
        record_deleted(&OsFs, dir.path(), UUID, "sysdig", " eu").unwrap();
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert!(shard.sysdig.is_empty(), "{:?}", shard.sysdig);
        assert_eq!(shard.get("sysdig", "eu"), None);
    }

    #[test]
    fn a_missing_shard_is_an_empty_state_and_a_write_creates_it() {
        let dir = tempfile::tempdir().unwrap();
        let shard = Shard::load(&OsFs, dir.path(), &UUID.to_uppercase()).unwrap();
        assert!(!shard.exists);
        assert!(shard.platforms.is_empty());
        let stored = record_created(
            &OsFs,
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
        record_deleted(&OsFs, dir.path(), UUID, "sentinel_one", "prod").unwrap();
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
            &OsFs,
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
        record_deleted(&OsFs, dir.path(), UUID, "sentinel_one", "lab").unwrap();
        record_deleted(&OsFs, dir.path(), UUID, "crowdstrike", "a").unwrap();
        record_deleted(&OsFs, dir.path(), UUID, "crowdstrike", "b").unwrap();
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
        let before = shard_text(r#"{"sentinel_one": {"lab": "42"}}"#);
        std::fs::write(&path, &before).unwrap();
        // A folder the user cannot write refuses the temporary file: the
        // write fails before the replace.
        let Some(read_only) = ReadOnly::new(&folder) else {
            return; // root writes anywhere: nothing to refuse the write
        };
        let error = record_created(
            &OsFs,
            dir.path(),
            UUID,
            "sentinel_one",
            "other",
            &ExternalId::Int(43),
        )
        .unwrap_err();
        assert_eq!(error.code, "deployment_state_write_failed");
        assert!(error.message.starts_with(&format!(
            "sentinel_one created rule 43 for {UUID} on tenant \"other\", but the deployment state \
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
        std::fs::write(&path, shard_text(r#"{"sentinel_one": {"lab": "42"}}"#)).unwrap();
        // Taken, by folders: the fixed `.<name>.tmp` a write used to need.
        for taken in [format!(".{UUID}.json.tmp"), format!("{UUID}.json.tmp")] {
            std::fs::create_dir_all(folder.join(taken)).unwrap();
        }
        record_created(
            &OsFs,
            dir.path(),
            UUID,
            "sentinel_one",
            "other",
            &ExternalId::Int(43),
        )
        .unwrap();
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
    fn two_tenants_written_at_once_both_land() {
        let dir = tempfile::tempdir().unwrap();
        std::thread::scope(|scope| {
            for tenant in ["a", "b", "c", "d"] {
                let root = dir.path();
                scope.spawn(move || {
                    record_created(
                        &OsFs,
                        root,
                        UUID,
                        "sentinel_one",
                        tenant,
                        &ExternalId::Int(1),
                    )
                    .unwrap();
                });
            }
        });
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(shard.platforms["sentinel_one"].len(), 4);
    }

    /// A shard is written, and removed when no platform is left, through the
    /// filesystem it is given (#1954): a host that is not the disk keeps its
    /// state where it keeps its files.
    #[test]
    fn a_shard_is_saved_and_removed_through_the_filesystem_it_is_given() {
        let fs = crate::MemoryFs::new();
        let root = Path::new("/ws");
        let mut shard = Shard::load(&fs, root, UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Int(7))
            .unwrap();
        shard.save(&fs).unwrap();
        let again = Shard::load(&fs, root, UUID).unwrap();
        assert_eq!(again.get("sentinel_one", "lab"), Some("7"));
        let mut again = again;
        again.remove("sentinel_one", "lab");
        again.save(&fs).unwrap();
        assert!(Shard::load(&fs, root, UUID).unwrap().platforms.is_empty());
        assert!(crate::FileSystem::read(&fs, &again.path).is_err());
    }
}
