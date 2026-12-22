//! The fold of the inflight id records into the deployment shards, before a
//! `RELEASE` run on a push deploys (deployment-state 1.23, "On merge
//! (fold)"): every record of the workspace, not only the rules the push
//! changed. [`opentide_workspace::state::fold::fold`] decides; this file
//! finds the records, answers what the forge and the configuration say, and
//! writes both files back.

use std::path::Path;

use opentide_compile::generate::inflight::object_version;
use opentide_compile::git::{self, Ci};
use opentide_compile::strategy::StatusStrategy;
use opentide_workspace::OsFs;
use opentide_workspace::Workspace;
use opentide_workspace::state::fold::{Folded, Merged, Outcome, fold};
use opentide_workspace::state::inflight::{Change, DeploymentRecord, record_dir};
use opentide_workspace::state::shard::{Shard, StateError};

use super::retire::accepts_release;
use crate::env::Env;

/// Whether this run folds: a `RELEASE` run on a push in CI. A pull or merge
/// request run, a push without `RELEASE` and a local run do not.
pub(super) fn folds(env: &Env, runs: &[StatusStrategy]) -> bool {
    let text = |name: &str| env.get(name).map(str::to_owned);
    let ci = git::ci(&text);
    ci != Ci::Local && !git::is_change_request(ci, &text) && runs.contains(&StatusStrategy::Release)
}

/// Folds every inflight id record of *workspace* into its shard. *ask* says
/// what the forge reports of a change ([`Merged::Unknown`] when it was not
/// asked: the version fallback decides). A record that cannot be folded is
/// left as it is and named in the returned warnings; the run goes on, as it
/// deploys from the shards.
pub(super) fn fold_records(
    workspace: &Workspace,
    config: &opentide_compile::config::Config,
    ask: &dyn Fn(&Change) -> Merged,
) -> Vec<String> {
    let root = workspace.root();
    let mut warnings = Vec::new();
    for uuid in record_uuids(root) {
        let tip_version = workspace
            .index()
            .get("rule", &uuid)
            .and_then(|object| object.root())
            .map(object_version)
            .and_then(|version| u64::try_from(version).ok())
            .filter(|version| *version >= 1);
        let release_tenant = |platform: &str, tenant: &str| {
            accepts_release(
                opentide_compile::plan::tenants(
                    config,
                    &opentide_schema::platforms::PlatformKey::new(platform),
                ),
                tenant,
            )
        };
        match fold_one(root, &uuid, ask, &release_tenant, tip_version) {
            Ok(folded) => log(&uuid, &folded),
            Err(error) => {
                tracing::warn!(
                    detail = error.message.as_str(),
                    code = error.code,
                    object_uuid = uuid.as_str(),
                    "inflight_fold_failed"
                );
                warnings.push(format!(
                    "the inflight id record of rule {uuid} was not folded ({}: {}); it is left \
                     as it was",
                    error.code, error.message
                ));
            }
        }
    }
    warnings
}

/// The rule UUIDs whose record files `.opentide/inflight/deployment/`
/// holds, in name order.
fn record_uuids(root: &Path) -> Vec<String> {
    let Ok(entries) = std::fs::read_dir(record_dir(root)) else {
        return Vec::new();
    };
    let mut uuids: Vec<String> = entries
        .filter_map(Result::ok)
        .filter(|entry| entry.file_type().is_ok_and(|kind| kind.is_file()))
        .filter_map(|entry| {
            let name = entry.file_name().into_string().ok()?;
            name.strip_suffix(".json").map(str::to_owned)
        })
        .collect();
    uuids.sort_unstable();
    uuids
}

/// Folds the record of *uuid* and writes back what changed: the shard, then
/// the record (deleted once it holds nothing).
fn fold_one(
    root: &Path,
    uuid: &str,
    ask: &dyn Fn(&Change) -> Merged,
    release_tenant: &dyn Fn(&str, &str) -> bool,
    tip_version: Option<u64>,
) -> Result<Folded, StateError> {
    let mut record = DeploymentRecord::load(&OsFs, root, uuid)?;
    let mut shard = Shard::load(&OsFs, root, uuid)?;
    let record_before = record.render().ok();
    let shard_before = shard.render().ok();
    let folded = fold(&mut record, &mut shard, ask, release_tenant, tip_version)?;
    let io = |path: &Path, error: std::io::Error| {
        StateError::new(
            "deployment_state_write_failed",
            format!("{} could not be written ({error})", path.display()),
        )
    };
    if shard.render().ok() != shard_before {
        let path = shard.path.clone();
        shard.save(&OsFs).map_err(|error| io(&path, error))?;
    }
    if record.is_empty() || record.render().ok() != record_before {
        let path = record.path.clone();
        record.save(&OsFs).map_err(|error| io(&path, error))?;
    }
    Ok(folded)
}

/// Each binding's fate, logged: `inflight_folded` for what reached the
/// shard or left the record, at warning for an id displaced or kept as a
/// duplicate (`staging_cleanup` deletes them).
fn log(uuid: &str, folded: &Folded) {
    for binding in &folded.bindings {
        let (platform, tenant) = (binding.platform.as_str(), binding.tenant.as_str());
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
                    "inflight_displaced"
                );
                "displaced"
            }
            Outcome::Duplicate(own) => {
                tracing::warn!(
                    object_uuid = uuid,
                    platform,
                    tenant,
                    duplicate = %own,
                    "inflight_duplicate"
                );
                "duplicate"
            }
        };
        tracing::info!(
            object_uuid = uuid,
            platform,
            tenant,
            outcome,
            "inflight_folded"
        );
    }
}
