//! Verus: out of scope (rule 4): reading and writing the record and shard files and logging; the decisions are `fold::fold`'s and `ChangeStates`', held by tests.
//!
//! The fold of the inflight id records into the deployment shards, before a
//! `RELEASE` run on a push deploys (deployment-state 1.23, "On merge
//! (fold)"): every record of the workspace, not only the rules the push
//! changed. The name-keyed records fold in the same pass
//! ([`super::fold_named`]). [`opentide_workspace::state::fold::fold`] decides; this file
//! finds the records, answers what the forge and the configuration say, and
//! writes both files back.

use std::collections::BTreeMap;
use std::path::Path;

use opentide_compile::generate::inflight::object_version;
use opentide_compile::git::{self, Ci};
use opentide_compile::strategy::StatusStrategy;
use opentide_workspace::Workspace;
use opentide_workspace::fs::{EntryKind, WriteFs};
use opentide_workspace::state::fold::{
    ChangeStates, Folded, Merged, Outcome, ProductionCopy, fold, with_displaced,
};
use opentide_workspace::state::inflight::{Change, DeploymentRecord, record_dir};
use opentide_workspace::state::shard::{Shard, StateError};

use super::retire::accepts_release;
use crate::commands::result::{CommandResult, ExitCode, Status};
use crate::env::Env;
use crate::json::{Json, Object};

/// Whether this run folds: a `RELEASE` run on a push in CI. A pull or merge
/// request run, a push without `RELEASE` and a local run do not.
pub(super) fn folds(env: &Env, runs: &[StatusStrategy]) -> bool {
    let text = |name: &str| env.get(name).map(str::to_owned);
    let ci = git::ci(&text);
    ci != Ci::Local && !git::is_change_request(ci, &text) && runs.contains(&StatusStrategy::Release)
}

/// Folds every inflight id record of *workspace* into its shard. *ask* says
/// what the forge reports of a change ([`Merged::Unknown`] when the run has
/// no `--change-states`: the version fallback decides). A record that cannot
/// be folded is left as it is, logged as `inflight_fold_failed`, and
/// returned by its rule's UUID: the run fails that rule on every platform
/// that keeps state ([`Folds::refusal`]), as it fails a rule whose shard
/// does not read, since planning it from the shard alone could create a
/// second copy of what the record binds. The other rules deploy.
pub(crate) fn fold_records(
    fs: &dyn WriteFs,
    workspace: &Workspace,
    config: &opentide_compile::config::Config,
    ask: &dyn Fn(&Change) -> Merged,
    production_deploys: ProductionDeploys<'_>,
    events: Events,
) -> Folds {
    let root = workspace.root();
    let mut failed = BTreeMap::new();
    let release_tenant = |platform: &str, tenant: &str| {
        accepts_release(
            opentide_compile::plan::tenants(
                config,
                &opentide_schema::platforms::PlatformKey::new(platform),
            ),
            tenant,
        )
    };
    for uuid in record_uuids(fs, root) {
        let tip_version = workspace
            .index()
            .get("rule", &uuid)
            .and_then(|object| object.root())
            .map(object_version)
            .and_then(|version| u64::try_from(version).ok())
            .filter(|version| *version >= 1);
        match fold_one(
            fs,
            root,
            &uuid,
            (ask, &release_tenant, production_deploys),
            tip_version,
        ) {
            Ok(folded) => log(&uuid, &folded, events),
            Err(error) => {
                tracing::error!(
                    detail = error.message.as_str(),
                    code = FOLD_FAILED,
                    cause = error.code,
                    object_uuid = uuid.as_str(),
                    "{FOLD_FAILED}"
                );
                failed.insert(uuid, error);
            }
        }
    }
    let named = super::fold_named::fold_named_records(fs, root, ask, &release_tenant, events);
    Folds { failed, named }
}

/// The names the fold's log events take: the deploy's say what it did, its
/// dry run's what the deploy would do, since the dry run folds in memory
/// and writes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Events {
    /// A binding or entry moved, confirmed, dropped, displaced or abandoned.
    pub(crate) folded: &'static str,
    /// A binding or entry that displaced an id the shard held.
    pub(crate) displaced: &'static str,
    /// A binding kept as a duplicate of the shard's own id.
    pub(crate) duplicate: &'static str,
}

impl Events {
    /// The deploy's: what the fold wrote.
    pub(crate) const DONE: Self = Self {
        folded: "inflight_folded",
        displaced: "inflight_displaced",
        duplicate: "inflight_duplicate",
    };
    /// The dry run's: what the deploy's fold would write.
    pub(crate) const WOULD: Self = Self {
        folded: "inflight_would_fold",
        displaced: "inflight_would_displace",
        duplicate: "inflight_would_duplicate",
    };
}

/// The code of a record the fold could not fold, and of the rule it fails.
pub(crate) const FOLD_FAILED: &str = "inflight_fold_failed";

/// The records the fold could not fold: the inflight id records by their
/// rule's UUID, and the name-keyed records by their path, with why.
#[derive(Debug, Default)]
pub(crate) struct Folds {
    failed: BTreeMap<String, StateError>,
    /// The name-keyed records (`.opentide/inflight/sysdig-falco/`,
    /// `.opentide/inflight/splunk-macros/`) left as they were. They fail the
    /// run but no rule here; on a tenant that accepts `RELEASE`, the
    /// definitions' and macros' plan reads the record for ownership and
    /// refuses the whole run before anything is sent.
    named: Vec<(String, StateError)>,
}

impl Folds {
    /// The fold of a run that could not fold *uuid*'s record, for *error*.
    #[cfg(test)]
    pub(crate) fn failing(uuid: &str, error: StateError) -> Self {
        Self {
            failed: BTreeMap::from([(uuid.to_owned(), error)]),
            named: Vec::new(),
        }
    }

    /// The rules whose records were not folded, each with why it is not
    /// deployed ([`Folds::refusal`]).
    pub(crate) fn refusals(&self) -> BTreeMap<String, StateError> {
        self.failed
            .keys()
            .filter_map(|uuid| Some((uuid.clone(), self.refusal(uuid)?)))
            .collect()
    }

    /// Why the rule of *uuid* is not deployed: its record was not folded.
    pub(super) fn refusal(&self, uuid: &str) -> Option<StateError> {
        let error = self.failed.get(uuid)?;
        Some(StateError::new(
            FOLD_FAILED,
            format!(
                "the inflight id record of rule {uuid} could not be folded into its deployment \
                 shard ({}: {}), so the rule is not deployed: fix or remove \
                 .opentide/inflight/deployment/{uuid}.json",
                error.code, error.message
            ),
        ))
    }

    /// *result* failed when a record was not folded, however the run
    /// ended: a push that deploys nothing, or fails before it sends, exits 1
    /// too. The records are in the result's `inflight_fold_failed`, each with
    /// the code and the message, and its rule's UUID (an inflight id record)
    /// or its path (`record`, a name-keyed record); a result that already
    /// failed keeps its own message and exit code.
    pub(super) fn fail_run(&self, mut result: CommandResult) -> CommandResult {
        let Some((records, message)) = self.report() else {
            return result;
        };
        result
            .data
            .insert(FOLD_FAILED.to_owned(), Json::Array(records));
        if result.exit == ExitCode::Success {
            result.status = Status::Failed;
            result.exit = ExitCode::Failure;
            result.failure.code = Some(FOLD_FAILED.to_owned());
            result.message = Some(message);
        }
        result
    }

    /// The records not folded, as `--json`'s `inflight_fold_failed` lists
    /// them, and the message a run that failed for them carries; `None` when
    /// every record folded.
    pub(crate) fn report(&self) -> Option<(Vec<Json>, String)> {
        if self.failed.is_empty() && self.named.is_empty() {
            return None;
        }
        let entry = |key: &str, value: &str, error: &StateError| {
            let mut entry = Object::new();
            entry.insert(key.to_owned(), Json::from(value));
            entry.insert("code".to_owned(), Json::from(error.code));
            entry.insert("message".to_owned(), Json::from(error.message.as_str()));
            Json::Object(entry)
        };
        let records = self
            .failed
            .iter()
            .map(|(uuid, error)| entry("object_uuid", uuid, error))
            .chain(
                self.named
                    .iter()
                    .map(|(path, error)| entry("record", path, error)),
            )
            .collect();
        let count = self.failed.len() + self.named.len();
        let message = format!(
            "{count} inflight record{} could not be folded into the deployment state; fix or \
             remove {}",
            if count == 1 { "" } else { "s" },
            self.failed
                .keys()
                .map(|uuid| format!(".opentide/inflight/deployment/{uuid}.json"))
                .chain(self.named.iter().map(|(path, _)| path.clone()))
                .collect::<Vec<_>>()
                .join(", ")
        );
        Some((records, message))
    }
}

/// What `--change-states` says, read from *path* (against *cwd*). No flag
/// is no answer: every change is [`Merged::Unknown`].
///
/// # Errors
///
/// A file that cannot be read or is not of the documented shape fails the
/// run: guessing would let a change displace, or not, on no evidence.
pub(crate) fn change_states(path: Option<&str>, cwd: &Path) -> Result<ChangeStates, String> {
    let Some(path) = path else {
        return Ok(ChangeStates::default());
    };
    let text = std::fs::read_to_string(cwd.join(path))
        .map_err(|error| format!("--change-states {path} could not be read ({error})"))?;
    ChangeStates::parse(&text).map_err(|error| format!("--change-states {path}: {error}"))
}

/// The rule UUIDs whose record files `.opentide/inflight/deployment/`
/// holds in *fs*, in name order.
fn record_uuids(fs: &dyn WriteFs, root: &Path) -> Vec<String> {
    let Ok(entries) = fs.read_dir(&record_dir(root)) else {
        return Vec::new();
    };
    let mut uuids: Vec<String> = entries
        .into_iter()
        // A link or a name that is not UTF-8 is not a record (as the run
        // has always listed them).
        .filter(|entry| entry.kind == EntryKind::File && !entry.symlink)
        .filter_map(|entry| {
            entry
                .file_name
                .to_str()?
                .strip_suffix(".json")
                .map(str::to_owned)
        })
        .collect();
    uuids.sort_unstable();
    uuids
}

/// What [`fold_one`] asks: whether a change merged, whether a tenant
/// accepts `RELEASE`, and what production deploys there.
type Deciders<'d> = (
    &'d dyn Fn(&Change) -> Merged,
    &'d dyn Fn(&str, &str) -> bool,
    ProductionDeploys<'d>,
);

/// Whether production deploys a copy of the rule *uuid*, `(uuid, platform,
/// tenant, copy)`.
pub(crate) type ProductionDeploys<'d> =
    &'d dyn Fn(&str, &str, &str, ProductionCopy<'_>) -> Option<bool>;

/// Folds the record of *uuid* and writes back what changed: on a
/// displacement the record with the displaced id listed first
/// ([`with_displaced`]), then the shard, then the record (deleted once it
/// holds nothing).
fn fold_one(
    fs: &dyn WriteFs,
    root: &Path,
    uuid: &str,
    (ask, release_tenant, production_deploys): Deciders<'_>,
    tip_version: Option<u64>,
) -> Result<Folded, StateError> {
    let mut record = DeploymentRecord::load(fs, root, uuid)?;
    let mut shard = Shard::load(fs, root, uuid)?;
    let original = record.clone();
    let record_before = record.render().ok();
    let shard_before = shard.render().ok();
    let folded = fold(
        &mut record,
        &mut shard,
        ask,
        release_tenant,
        tip_version,
        &|platform, tenant, copy| production_deploys(uuid, platform, tenant, copy),
    )?;
    let io = |path: &Path, error: std::io::Error| {
        StateError::new(
            "deployment_state_write_failed",
            format!("{} could not be written ({error})", path.display()),
        )
    };
    // A displaced id is listed in the record before the shard stops binding
    // it: whichever write fails next, the id is bound or listed.
    if let Some(mut staged) = with_displaced(&original, &folded)? {
        let path = staged.path.clone();
        staged.save(fs).map_err(|error| io(&path, error))?;
    }
    if shard.render().ok() != shard_before {
        let path = shard.path.clone();
        shard.save(fs).map_err(|error| io(&path, error))?;
    }
    if record.is_empty() || record.render().ok() != record_before {
        let path = record.path.clone();
        record.save(fs).map_err(|error| io(&path, error))?;
    }
    Ok(folded)
}

/// Each binding's fate, logged: `inflight_folded` for what reached the
/// shard or left the record, at warning for an id displaced or kept as a
/// duplicate (`staging_cleanup` deletes them); named as *events* says.
fn log(uuid: &str, folded: &Folded, events: Events) {
    for binding in &folded.bindings {
        let (platform, tenant) = (binding.platform.as_str(), binding.tenant.as_str());
        if let Some(old) = &binding.unfinished {
            tracing::warn!(
                object_uuid = uuid,
                platform,
                tenant,
                duplicate = %old,
                "{}",
                events.duplicate
            );
        }
        let outcome = match &binding.outcome {
            Outcome::Kept => continue,
            Outcome::Moved => "moved",
            Outcome::Confirmed => "confirmed",
            Outcome::Dropped => "dropped",
            Outcome::Abandoned => "abandoned",
            Outcome::Displaced(former) => {
                tracing::warn!(
                    object_uuid = uuid,
                    platform,
                    tenant,
                    displaced = %former,
                    "{}",
                    events.displaced
                );
                "displaced"
            }
            Outcome::Duplicate(own) => {
                tracing::warn!(
                    object_uuid = uuid,
                    platform,
                    tenant,
                    duplicate = %own,
                    "{}",
                    events.duplicate
                );
                "duplicate"
            }
        };
        tracing::info!(
            object_uuid = uuid,
            platform,
            tenant,
            outcome,
            "{}",
            events.folded
        );
    }
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::sync::Mutex;

    use opentide_workspace::OsFs;
    use opentide_workspace::fs::{DirEntry, EntryKind, FileSystem, WriteError, WriteFs};
    use opentide_workspace::state::fold::{Merged, Outcome};

    use super::fold_one;

    const UUID: &str = "00000000-0000-4000-8099-000000000501";

    /// A filesystem on disk whose writes to *failing* fail from the
    /// *from*-th on (counting from 1).
    struct FailsLater {
        failing: PathBuf,
        from: usize,
        seen: Mutex<usize>,
    }

    impl FailsLater {
        fn refuses(&self, path: &Path) -> bool {
            if path != self.failing {
                return false;
            }
            let mut seen = self.seen.lock().unwrap();
            *seen += 1;
            *seen >= self.from
        }
    }

    impl FileSystem for FailsLater {
        fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
            OsFs.read(path)
        }
        fn kind(&self, path: &Path) -> std::io::Result<EntryKind> {
            OsFs.kind(path)
        }
        fn read_dir(&self, path: &Path) -> std::io::Result<Vec<DirEntry>> {
            OsFs.read_dir(path)
        }
        fn resolve(&self, path: &Path) -> PathBuf {
            OsFs.resolve(path)
        }
    }

    impl WriteFs for FailsLater {
        fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
            if self.refuses(path) {
                return Err(WriteError::Io(std::io::Error::other("refused")));
            }
            OsFs.replace(path, before, after)
        }
        fn write_durable(&self, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
            if self.refuses(path) {
                return Err(std::io::Error::other("refused"));
            }
            OsFs.write_durable(path, bytes)
        }
        fn remove_durable(&self, path: &Path) -> std::io::Result<()> {
            if self.refuses(path) {
                return Err(std::io::Error::other("refused"));
            }
            OsFs.remove_durable(path)
        }
        fn rename_file(&self, from: &Path, to: &Path) -> std::io::Result<()> {
            OsFs.rename_file(from, to)
        }
        fn same_file(&self, a: &Path, b: &Path) -> bool {
            OsFs.same_file(a, b)
        }
    }

    /// The shard binding `lab` to `100` and the record binding it to `200`
    /// for pull request 41; their paths.
    fn displacing(root: &Path) -> (PathBuf, PathBuf) {
        let shard = root.join(format!(".opentide/states/deployment/{UUID}.json"));
        let record = root.join(format!(".opentide/inflight/deployment/{UUID}.json"));
        for path in [&shard, &record] {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        }
        std::fs::write(
            &shard,
            format!(
                "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \
                 \"100\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
            ),
        )
        .unwrap();
        std::fs::write(
            &record,
            format!(
                "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \
                 \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
                 \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
                 \"{UUID}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \"200\"}}}}, \
                 \"schema\": \"inflight.deployment::1.0\"}}\n"
            ),
        )
        .unwrap();
        (shard, record)
    }

    fn displaced(record: &Path) -> serde_json::Value {
        let text = std::fs::read_to_string(record).unwrap();
        serde_json::from_str::<serde_json::Value>(&text).unwrap()["displaced"]["sentinel_one"]
            ["lab"]
            .clone()
    }

    /// On a displacement, whichever write fails, the shard's former id is
    /// bound by the shard or listed under the record's `displaced`: the
    /// record listing it is saved before the shard stops binding it.
    #[test]
    fn a_displaced_id_is_never_lost_to_a_failed_write() {
        let merged = |_: &opentide_workspace::state::inflight::Change| Merged::MergedIntoDefault;
        let release = |_: &str, _: &str| true;
        // The record's final save fails: the shard binds 200, 100 is listed.
        let dir = tempfile::tempdir().unwrap();
        let (shard, record) = displacing(dir.path());
        let fs = FailsLater {
            failing: record.clone(),
            from: 2,
            seen: Mutex::new(0),
        };
        let failed = fold_one(
            &fs,
            dir.path(),
            UUID,
            (&merged, &release, &|_, _, _, _| Some(true)),
            Some(1),
        )
        .unwrap_err();
        assert_eq!(failed.code, "deployment_state_write_failed");
        assert!(std::fs::read_to_string(&shard).unwrap().contains("\"200\""));
        assert_eq!(displaced(&record), serde_json::json!(["100"]));
        // The shard's save fails: it still binds 100, which is also listed.
        let dir = tempfile::tempdir().unwrap();
        let (shard, record) = displacing(dir.path());
        let fs = FailsLater {
            failing: shard.clone(),
            from: 1,
            seen: Mutex::new(0),
        };
        fold_one(
            &fs,
            dir.path(),
            UUID,
            (&merged, &release, &|_, _, _, _| Some(true)),
            Some(1),
        )
        .unwrap_err();
        assert!(std::fs::read_to_string(&shard).unwrap().contains("\"100\""));
        assert_eq!(displaced(&record), serde_json::json!(["100"]));
        // Every write goes through: the record lists 100 and binds nothing.
        let dir = tempfile::tempdir().unwrap();
        let (shard, record) = displacing(dir.path());
        let folded = fold_one(
            &OsFs,
            dir.path(),
            UUID,
            (&merged, &release, &|_, _, _, _| Some(true)),
            Some(1),
        )
        .unwrap();
        assert!(matches!(folded.bindings[0].outcome, Outcome::Displaced(_)));
        assert!(std::fs::read_to_string(&shard).unwrap().contains("\"200\""));
        assert_eq!(displaced(&record), serde_json::json!(["100"]));
    }

    /// The records are the files the folder holds, by their names: a link,
    /// or a name that is not UTF-8, is no record, in the deploy's fold and
    /// its dry run's alike.
    #[cfg(unix)]
    #[test]
    fn a_link_or_a_name_that_is_not_utf8_is_no_record() {
        use std::os::unix::ffi::OsStrExt;

        use super::record_uuids;
        let dir = tempfile::tempdir().unwrap();
        let records = opentide_workspace::state::inflight::record_dir(dir.path());
        std::fs::create_dir_all(&records).unwrap();
        std::fs::write(records.join(format!("{UUID}.json")), "{}").unwrap();
        std::fs::write(dir.path().join("elsewhere.json"), "{}").unwrap();
        std::os::unix::fs::symlink(
            dir.path().join("elsewhere.json"),
            records.join("00000000-0000-4000-8099-000000000502.json"),
        )
        .unwrap();
        let odd = std::ffi::OsStr::from_bytes(b"00000000-0000-4000-8099-00000000050\xff.json");
        // macOS (APFS) refuses to create such a name; anywhere else it is there.
        let created = std::fs::write(records.join(odd), "{}");
        assert!(created.is_ok() || cfg!(target_os = "macos"), "{created:?}");
        assert_eq!(record_uuids(&OsFs, dir.path()), [UUID]);
    }
}
