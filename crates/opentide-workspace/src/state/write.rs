//! Writing a deployment state shard (UC-4.6, #979).
//!
//! A writer reads the shard, changes one tenant entry and writes the rest
//! back, root keys this version does not know included ([`Shard::render`]).
//! A write goes to a temporary file of a unique name beside the shard
//! ([`crate::fs::write_atomically`]), is flushed to disk, then replaces the
//! shard: a run that fails part-way leaves the shard as it was, and two runs
//! never share a temporary file.

use std::path::{Path, PathBuf};

use super::fold::id_of;
use super::inflight::{Change, DeploymentRecord, FalcoRecord, MacrosRecord};
use super::shard::{ExternalId, Shard, StateError};
use super::slot::{Slot, entries_of};
use super::sysdig::{OffTenant, Recorded, Replaced, SysdigBinding};
use crate::fs::WriteFs;
use serde_json::Value;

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
        // A rule taken back from the record's `duplicates` or `displaced`: the
        // shard binds it again, with the policies its entry lists. A record
        // that cannot be read refused the rule before.
        let mut taken_back = binding.clone();
        let former = shard
            .get(super::sysdig::PLATFORM, tenant)
            .map(str::to_owned);
        let record = (former.as_deref() != Some(binding.id.as_str()))
            .then(|| DeploymentRecord::load(fs, workspace, object_uuid).ok())
            .flatten()
            .filter(|record| {
                lists(sysdig_duplicates(record, tenant), &binding.id)
                    || lists(sysdig_displaced(record, tenant), &binding.id)
            });
        if let Some(record) = &record {
            keep_listed_policies(&mut taken_back, sysdig_duplicates(record, tenant));
            keep_listed_policies(&mut taken_back, sysdig_displaced(record, tenant));
        }
        let stored = shard
            .set_sysdig(tenant, &taken_back)
            .map_err(WriteError::State)?;
        save(fs, &mut shard)?;
        if let Some(mut record) = record {
            release_taken_back(&mut record, tenant, binding, former.as_deref())
                .map_err(WriteError::State)?;
            let path = record.path.clone();
            record
                .save(fs)
                .map_err(|error| WriteError::Io { error, path })?;
        }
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

/// [`record_created`] for a pull or merge request run (deployment-state
/// 1.23, "Where a binding is recorded"): the inflight id record
/// (`.opentide/inflight/deployment/<uuid>.json`) binds the tenant to
/// *external_id* and lists *change*, never the shard; the id as stored.
///
/// # Errors
///
/// `deployment_state_write_failed`, naming the id: the record cannot be
/// used, the id or *change* is not in shape, or the file cannot be written.
/// The remote rule is not removed.
pub fn inflight_created(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
    external_id: &ExternalId,
    change: &Change,
) -> Result<String, StateError> {
    inflight_write(fs, workspace, object_uuid, |record| {
        // A HarfangLab YARA file takes the place of the change's Sigma rule,
        // which is still on the tenant (#4851).
        let address = |id: &ExternalId| matches!(id, ExternalId::Text(id) if id == object_uuid);
        let former = record
            .sigma_address(platform, tenant)
            .filter(|_| !address(external_id))
            .map(str::to_owned);
        if former.is_some() {
            record.unbind(platform, tenant);
        }
        let stored = record.bind(platform, tenant, external_id, change.clone())?;
        set_aside(record, platform, tenant, former, Some(&stored))?;
        Ok(stored)
    })
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} holds rule {} for {object_uuid} on tenant {:?}, but the inflight id \
                 record could not be written ({}). The remote rule was not removed; the next run \
                 of this change finds it by its marker.",
                external_id.shown(),
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// Lists the *former* binding of *tenant* under `duplicates` (sorted, one per
/// address), for the staging cleanup to find that copy, and takes the one now
/// *bound* off that list: a rule taken back is no copy to delete.
fn set_aside(
    record: &mut DeploymentRecord,
    platform: &str,
    tenant: &str,
    former: Option<String>,
    bound: Option<&str>,
) -> Result<(), StateError> {
    let mut list: Vec<Value> = record
        .duplicates
        .get(platform)
        .and_then(|tenants| tenants.get(tenant.trim()))
        .cloned()
        .unwrap_or_default();
    list.retain(|item| bound.is_none_or(|bound| item.as_str() != Some(bound)));
    if let Some(former) = former {
        let at = list.partition_point(|item| item.as_str().unwrap_or_default() < former.as_str());
        if list.get(at).and_then(Value::as_str) != Some(former.as_str()) {
            list.insert(at, Value::String(former));
        }
    }
    record.set_duplicates(platform, tenant, list)
}

/// [`inflight_created`] for a derived address (the six platforms that keep
/// no id): the record binds the tenant to *address* and lists *change*. A
/// different address the record held for the tenant (a Splunk rename, a
/// `correlation_search` flip) moves to its `duplicates`, sorted, one per
/// address, so the staging cleanup still finds that copy; *address* itself
/// is never left there. The new address then carries only *change*: the
/// changes that held the old one do not follow it (another open change
/// binds its own address again on its next run). One write: the record is never saved with the old
/// address in neither place. The address as stored.
///
/// # Errors
///
/// As [`inflight_created`].
pub fn inflight_derived(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
    address: &str,
    change: &Change,
) -> Result<String, StateError> {
    let external_id = ExternalId::Text(address.to_owned());
    inflight_write(fs, workspace, object_uuid, |record| {
        let former = record
            .get(platform, tenant)
            .filter(|held| *held != address)
            .map(str::to_owned);
        if former.is_some() {
            // The new address carries only this run's change (deployment-state
            // 1.25): the changes that held the old one do not follow it.
            record.unbind(platform, tenant);
        }
        set_aside(record, platform, tenant, former, Some(address))?;
        record.bind(platform, tenant, &external_id, change.clone())
    })
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} holds rule {} for {object_uuid} on tenant {:?}, but the inflight id \
                 record could not be written ({}). The remote rule was not removed.",
                external_id.shown(),
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// A pull or merge request run that deploys a rule, on a tenant that accepts
/// `RELEASE`, at an address production deploys there, while the inflight id
/// record binds it to another address production does not: that former
/// address moves to `duplicates` (sorted, distinct), as [`inflight_derived`]
/// moves it, and the binding goes with its changes, since the address the
/// rule has now is production's and is never recorded (deployment-state
/// 1.25, splunk-1.0 1.10: a Splunk rule renamed back). `staging_cleanup`
/// deletes the former address. The address moved; `None` when the record
/// binds none.
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be used or written.
pub fn inflight_superseded(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> Result<Option<String>, StateError> {
    let mut former = None;
    inflight_write(fs, workspace, object_uuid, |record| {
        let Some(held) = record.unbind(platform, tenant) else {
            return Ok(None);
        };
        set_aside(record, platform, tenant, Some(held.clone()), None)?;
        former = Some(held);
        Ok(Some(()))
    })
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} rule {object_uuid} is now at an address production deploys on tenant \
                 {:?}, but the inflight id record could not move its former address to \
                 duplicates ({})",
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })?;
    Ok(former)
}

/// [`record_sysdig`] for a pull or merge request run: the inflight id
/// record binds the tenant's Sysdig rule as *binding* says and lists
/// *change*. A rule the record named before and *binding* does not goes to
/// its `duplicates`, for the staging cleanup, unless the run *ended* it or
/// the shard names it (deployment-state 1.39). A *binding* that names the
/// shard's rule neither as its own nor as the one it replaces is made to
/// replace it once that rule is gone from the tenant (`over_shard`). One
/// write: no id is ever in neither place.
///
/// # Errors
///
/// As [`inflight_created`].
pub fn inflight_sysdig(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    tenant: &str,
    binding: &SysdigBinding,
    ended: &OffTenant,
    change: &Change,
) -> Result<String, StateError> {
    // A shard that cannot be read binds nothing here: the run's own read of
    // it refused the rule first.
    let shard = Shard::load(fs, workspace, object_uuid).ok();
    let shards = shard
        .as_ref()
        .and_then(|shard| shard.sysdig_binding(tenant));
    inflight_write(fs, workspace, object_uuid, |record| {
        let former = record.sysdig_binding(tenant);
        let (binding, pending) = over_shard(binding, former.as_ref(), shards.as_ref(), ended);
        let mut taken_back = binding.clone();
        keep_listed_policies(&mut taken_back, sysdig_duplicates(record, tenant));
        // A displaced rule the run takes back is its own again (#4785).
        keep_listed_policies(&mut taken_back, sysdig_displaced(record, tenant));
        let left = former.iter().flat_map(each_named).chain(pending);
        let list = left_listed(record, tenant, Some(&binding), shards.as_ref(), left, ended);
        // An entry of a rule the shard binds, on whatever tenant, or the
        // binding still replaces, may go, with what it knew of the rule's
        // policies and the shard does not.
        let bindings =
            (shard.as_ref()).map_or_else(serde_json::Map::new, |shard| shard.sysdig.clone());
        for (id, recorded) in record.sysdig_known(tenant) {
            let stays = names(&binding, &id)
                || (bindings.values()).any(|bound| super::sysdig::names(bound, &id));
            if stays && id != binding.id && !ended.holds(&id) {
                record.keep_joined(tenant, (&id, &recorded), &bindings)?;
            }
        }
        // While no shard binds the rule, the binding says every policy the run
        // knows it to be in.
        if !(bindings.values()).any(|bound| super::sysdig::names(bound, &binding.id)) {
            let mut joined = sysdig_joined(record, tenant).to_vec();
            joined.retain(|entry| id_of(entry) != binding.id);
            record.set_joined(tenant, joined)?;
        }
        record.set_duplicates(super::sysdig::PLATFORM, tenant, list)?;
        take_displaced(record, tenant, &binding)?;
        // The other changes that listed the shard's own rule go by the shard:
        // the new rule is not theirs, and their merge must not move it there.
        let shards_rule = |id: &str| shards.as_ref().is_some_and(|shards| shards.id == id);
        if former.is_some_and(|former| former.id != taken_back.id && shards_rule(&former.id)) {
            record.unbind(super::sysdig::PLATFORM, tenant);
        }
        record.bind_sysdig(tenant, &taken_back, change.clone())
    })
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{} holds rule {} for {object_uuid} on tenant {:?}, but the inflight id record \
                 could not be written ({}). The remote rule was not removed; the next run of \
                 this change finds it by its marker.",
                super::sysdig::PLATFORM,
                binding.id,
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// The Sysdig rules *record* lists under `duplicates` on *tenant*.
fn sysdig_duplicates<'r>(record: &'r DeploymentRecord, tenant: &str) -> &'r [Value] {
    record
        .duplicates
        .get(super::sysdig::PLATFORM)
        .and_then(|tenants| tenants.get(tenant.trim()))
        .map_or(&[], Vec::as_slice)
}

/// The Sysdig rules *record* lists under `displaced` on *tenant*.
fn sysdig_displaced<'r>(record: &'r DeploymentRecord, tenant: &str) -> &'r [Value] {
    record
        .displaced
        .get(super::sysdig::PLATFORM)
        .and_then(|tenants| tenants.get(tenant.trim()))
        .map_or(&[], Vec::as_slice)
}

/// Whether *list* holds the rule *id*.
fn lists(list: &[Value], id: &str) -> bool {
    list.iter().any(|entry| id_of(entry) == id)
}

/// Takes *binding*'s rule, which the shard binds now, out of the *record*'s
/// `duplicates` and `displaced`. A record binding of *former*, the rule the
/// shard bound before and replaces, goes too: another change's run used the
/// shard's rule, which is retired, so that change's merge would bring it
/// back. While the record binds any other rule, a `duplicates` entry stays: it
/// tells the fold that binding is older than the shard's, and displaces
/// nothing. A rule the `displaced` entry was still replacing, which only that
/// entry names, takes its place under `displaced`: a shard bound it too, so
/// the cleanup deletes it with or without its marker (#4702).
fn release_taken_back(
    record: &mut DeploymentRecord,
    tenant: &str,
    binding: &SysdigBinding,
    former: Option<&str>,
) -> Result<(), StateError> {
    let platform = super::sysdig::PLATFORM;
    let id = binding.id.as_str();
    let slot = Slot {
        shard: former,
        shard_replaces: None,
        bound: record.get(platform, tenant),
        bound_replaces: None,
        displaced: entries_of(sysdig_displaced(record, tenant)),
        duplicates: entries_of(sysdig_duplicates(record, tenant)),
    };
    let step = slot.taken_back(id);
    if step.unbinds {
        record.unbind(platform, tenant);
    }
    if step.unlists {
        let mut list = sysdig_duplicates(record, tenant).to_vec();
        list.retain(|entry| id_of(entry) != id);
        record.set_duplicates(platform, tenant.trim(), list)?;
    }
    take_displaced(record, tenant, binding)
}

/// Takes *binding*'s rule out of the *record*'s `displaced`: a run took it
/// back. A rule its entry was still replacing, which only that entry names,
/// takes its place there ([`Slot::relists`]).
fn take_displaced(
    record: &mut DeploymentRecord,
    tenant: &str,
    binding: &SysdigBinding,
) -> Result<(), StateError> {
    let platform = super::sysdig::PLATFORM;
    let id = binding.id.as_str();
    let (taken, mut displaced): (Vec<Value>, Vec<Value>) = sysdig_displaced(record, tenant)
        .iter()
        .cloned()
        .partition(|entry| id_of(entry) == id);
    let Some(entry) = taken.first() else {
        return Ok(());
    };
    let slot = Slot {
        shard: None,
        shard_replaces: None,
        bound: None,
        bound_replaces: None,
        displaced: entries_of(sysdig_displaced(record, tenant)),
        duplicates: entries_of(sysdig_duplicates(record, tenant)),
    };
    let replaces = binding.recorded.replaces.as_ref();
    let replaces = replaces.map(|old| old.id.as_str());
    let relisted =
        super::retire::replaced(entry).filter(|(old, _)| slot.relists(id, replaces, old));
    drop(slot);
    if let Some((_, entry)) = relisted {
        displaced.push(entry);
        displaced.sort_by(|a, b| id_of(a).cmp(id_of(b)));
    }
    record.set_displaced(platform, tenant.trim(), displaced)
}

/// Adds to *binding* the policies its entry in *listed* names, if it has one:
/// a rule taken back is still in them, which the run did not know, so the
/// next run takes it out of those the block does not name.
fn keep_listed_policies(binding: &mut SysdigBinding, listed: &[Value]) {
    for (_, entry) in listed
        .iter()
        .filter_map(|entry| super::sysdig::read(entry).ok())
        .filter(|(id, _)| *id == binding.id)
    {
        let policies = &mut binding.recorded.policies;
        policies.extend(entry.policies);
        policies.sort_unstable();
        policies.dedup();
    }
}

/// Whether *binding* names rule *id*: as its own, or as the one it replaces.
fn names(binding: &SysdigBinding, id: &str) -> bool {
    each_named(binding).iter().any(|named| named.id == id)
}

/// The rules *binding* names, each as a binding that replaces nothing: its
/// own, then the one it replaces, whose policies it does not know.
fn each_named(binding: &SysdigBinding) -> Vec<SysdigBinding> {
    let own = binding.recorded.clone().replacing(None);
    let replaced = binding.recorded.replaces.as_ref().map(|old| {
        let recorded = Recorded::new(old.name.clone(), Vec::new()).with_tuning(old.tuning);
        SysdigBinding::new(old.id.clone(), recorded)
    });
    std::iter::once(SysdigBinding::new(binding.id.clone(), own))
        .chain(replaced)
        .collect()
}

/// *binding* as the inflight id record keeps it over *shards*, the binding
/// the run could not write, and the rule it was still to retire when the
/// shard's takes that place. The record wins over the shard only while it
/// says its rule replaces the shard's, so it goes on saying so once the
/// shard's rule is gone from the tenant: when this run retired it, when the
/// *former* binding already replaced it, or when this run found it gone and
/// made a tuning: a tuning has no marker, so only the record finds the new one
/// (#4784).
fn over_shard(
    binding: &SysdigBinding,
    former: Option<&SysdigBinding>,
    shards: Option<&SysdigBinding>,
    ended: &OffTenant,
) -> (SysdigBinding, Option<SysdigBinding>) {
    let mut kept = binding.clone();
    let Some(shards) = shards.filter(|shards| shards.id != binding.id) else {
        return (kept, None);
    };
    let held = former
        .and_then(|former| former.recorded.replaces.clone())
        .filter(|old| old.id == shards.id);
    // A shard whose rule was still replacing another goes on naming that one,
    // for the fold to displace.
    let tuning_gone = binding.recorded.tuning
        && shards.recorded.replaces.is_none()
        && ended.gone.contains(&shards.id);
    let retired = || {
        (tuning_gone || ended.retired.contains(&shards.id)).then(|| {
            Replaced::new(shards.id.clone(), shards.recorded.name.clone())
                .with_tuning(shards.recorded.tuning)
        })
    };
    let Some(old) = held.or_else(retired) else {
        return (kept, None);
    };
    let pending = each_named(binding).into_iter().nth(1);
    kept.recorded.replaces = Some(old);
    (kept, pending)
}

/// Whether the shard's binding of *tenant* of *platform* is the one a pull or
/// merge request run used, which then leaves the inflight id record alone:
/// the shard binds the tenant, and the record's binding does not replace
/// that one ([`DeploymentRecord::replaces_shards`], the rule of a Sysdig
/// rename). A shard that cannot be read binds nothing here, and a record
/// that cannot replaces nothing; the run's own read refused the rule first.
fn shard_wins(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> bool {
    Shard::load(fs, workspace, object_uuid).is_ok_and(|shard| {
        shard.get(platform, tenant).is_some()
            && !DeploymentRecord::load(fs, workspace, object_uuid)
                .is_ok_and(|record| record.replaces_shards(&shard, platform, tenant))
    })
}

/// [`inflight_used`] for Sysdig: *binding*, as the run left it, is recorded
/// whole with *change*, unless the shard's binding is the one it used: the
/// change then leaves an older record binding of its own (`leave_older`), and
/// the policies the run put the shard's rule in, which the shard does not
/// name, are recorded under `joined` (`inflight_joined`).
///
/// # Errors
///
/// As [`inflight_sysdig`].
pub fn inflight_sysdig_used(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    tenant: &str,
    binding: &SysdigBinding,
    ended: &OffTenant,
    change: &Change,
) -> Result<(), StateError> {
    let platform = super::sysdig::PLATFORM;
    if shard_wins(fs, workspace, object_uuid, platform, tenant) {
        // This change leaves the older binding first: a record that does not
        // read may still list it, which is the worse of the two.
        leave_older(fs, workspace, object_uuid, tenant, ended, change)?;
        return inflight_joined(fs, workspace, object_uuid, tenant, binding);
    }
    inflight_sysdig(fs, workspace, object_uuid, tenant, binding, ended, change).map(|_| ())
}

/// Settles what the record says of the policies of *binding*'s rule and of the
/// rules the run *ended* on *tenants*, after a run that persists state deployed
/// the rule whole: it counted those policies as recorded, so *binding* names
/// each one the rule is still in, and a rule it ended is in none
/// ([`DeploymentRecord::settle_sysdig`]). A run that failed part-way settles
/// nothing: it may not have come to them. A record that cannot be read refused
/// the rule before.
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be written.
pub fn settle_joined(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    tenants: &[&str],
    binding: &SysdigBinding,
    ended: &OffTenant,
) -> Result<(), StateError> {
    inflight_write(fs, workspace, object_uuid, |record| {
        let mut changed = false;
        for tenant in tenants {
            changed |= record.settle_sysdig(tenant, &binding.id, &binding.recorded.policies)?;
            for id in ended.retired.iter().chain(&ended.gone) {
                changed |= record.settle_sysdig(tenant, id, &[])?;
            }
        }
        Ok(changed.then_some(()))
    })
    .map(|_| ())
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "the inflight id record of {object_uuid} still lists policies that this run \
                 settled, and could not be updated ({}). The next production run of the rule \
                 settles them again.",
                write_error_text(&error)
            ),
        )
    })
}

/// The Sysdig rules *record* lists under `joined` on *tenant*.
fn sysdig_joined<'r>(record: &'r DeploymentRecord, tenant: &str) -> &'r [Value] {
    record
        .joined
        .get(super::sysdig::PLATFORM)
        .and_then(|tenants| tenants.get(tenant.trim()))
        .map_or(&[], Vec::as_slice)
}

/// Records under the record's `joined` the policies that *binding*, as a run
/// that cannot write the shard left the rule the shard binds (or, while no
/// shard does, one the record's binding names), names and the shard
/// does not (#4780): the rule is in them, and a later run that no longer
/// wants them takes it out. None are left there that the run took it out of.
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be used or written; or
/// the shard cannot be read.
pub fn inflight_joined(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    tenant: &str,
    binding: &SysdigBinding,
) -> Result<(), StateError> {
    // The shard may bind the rule for another tenant of the same backend.
    let shard = Shard::load(fs, workspace, object_uuid)?;
    let bound: Vec<_> = (shard.sysdig.values())
        .filter_map(|bound| super::sysdig::read(bound).ok())
        .filter(|(id, _)| *id == binding.id)
        .collect();
    let mut beside = binding.recorded.clone().replacing(None);
    let named = |policy: &i64| (bound.iter()).any(|(_, bound)| bound.policies.contains(policy));
    beside.policies.retain(|policy| !named(policy));
    inflight_write(fs, workspace, object_uuid, |record| {
        // Production's job may have stopped before it wrote the shard: the
        // rule is then the record binding's own, or the one it still replaces.
        let replaced =
            || (record.sysdig_binding(tenant)).is_some_and(|own| names(&own, &binding.id));
        if bound.is_empty() && !replaced() {
            return Ok(None);
        }
        let held = sysdig_joined(record, tenant);
        let mut entries: Vec<Value> = (held.iter())
            .filter(|entry| id_of(entry) != binding.id)
            .cloned()
            .collect();
        if !beside.policies.is_empty() {
            let at = entries.partition_point(|entry| id_of(entry) < binding.id.as_str());
            entries.insert(at, super::sysdig::object(&binding.id, &beside));
        }
        if held == entries {
            return Ok(None);
        }
        record.set_joined(tenant, entries)?;
        Ok(Some(()))
    })
    .map(|_| ())
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{} holds rule {} for {object_uuid} on tenant {:?} in policies {:?}, which the \
                 shard does not name, and the inflight id record could not be written ({}). The \
                 next run of this change writes it again.",
                super::sysdig::PLATFORM,
                binding.id,
                tenant.trim(),
                beside.policies,
                write_error_text(&error)
            ),
        )
    })
}

/// Takes *change*, whose run went by the shard's rule, off the list of a
/// record binding of another one, which an earlier run of it made before
/// production moved on: merged, that change would bring the older rule back.
/// With no change left, the rules the binding names go to `duplicates`, but
/// for those the shard names, the run *ended*, or `displaced` lists.
fn leave_older(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    tenant: &str,
    ended: &OffTenant,
    change: &Change,
) -> Result<(), StateError> {
    let platform = super::sysdig::PLATFORM;
    let failed = |error: &str, then: &str| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "the inflight id record of {object_uuid} may still list this change against an \
                 older {platform} rule on tenant {:?}, and could not be updated ({error}). {then}",
                tenant.trim()
            ),
        )
    };
    let unread = |error: StateError| {
        failed(
            &error.message,
            "Repair the file, then deploy this change again.",
        )
    };
    let shards = Shard::load(fs, workspace, object_uuid)
        .map_err(unread)?
        .sysdig_binding(tenant);
    let named = |id: &str| shards.as_ref().is_some_and(|shards| names(shards, id));
    let older = DeploymentRecord::load(fs, workspace, object_uuid)
        .map_err(unread)?
        .sysdig_binding(tenant)
        .filter(|older| !named(&older.id));
    let Some(older) = older else {
        return Ok(());
    };
    inflight_write(fs, workspace, object_uuid, |record| {
        let released = record.release(platform, tenant, change);
        if released.is_none() || record.get(platform, tenant).is_some() {
            return Ok(released);
        }
        list_left(record, tenant, &older, shards.as_ref(), ended)?;
        Ok(released)
    })
    .map(|_| ())
    .map_err(|error| {
        failed(
            &write_error_text(&error),
            "The next run of this change writes it again.",
        )
    })
}

/// Lists under the *record*'s `duplicates` on *tenant* the rules the binding
/// *older* named, which it holds no more, but for those the shard (*shards*)
/// names, the run *ended*, or `displaced` lists.
fn list_left(
    record: &mut DeploymentRecord,
    tenant: &str,
    older: &SysdigBinding,
    shards: Option<&SysdigBinding>,
    ended: &OffTenant,
) -> Result<(), StateError> {
    let list = left_listed(record, tenant, None, shards, each_named(older), ended);
    record.set_duplicates(super::sysdig::PLATFORM, tenant.trim(), list)
}

/// The *record*'s `duplicates` on *tenant* once it binds *binding* beside
/// *shards*, the shard's: without the rules either names, and with each of
/// *left* that [`Slot::lists_left`] lists. `after_record` of `super::slot` is
/// what this does to the ids.
fn left_listed(
    record: &DeploymentRecord,
    tenant: &str,
    binding: Option<&SysdigBinding>,
    shards: Option<&SysdigBinding>,
    left: impl IntoIterator<Item = SysdigBinding>,
    ended: &OffTenant,
) -> Vec<Value> {
    fn ids(binding: Option<&SysdigBinding>) -> (Option<&str>, Option<&str>) {
        let old = binding.and_then(|binding| binding.recorded.replaces.as_ref());
        (
            binding.map(|binding| binding.id.as_str()),
            old.map(|old| old.id.as_str()),
        )
    }
    let held = sysdig_duplicates(record, tenant);
    let ((shard, shard_replaces), (bound, bound_replaces)) = (ids(shards), ids(binding));
    let slot = Slot {
        shard,
        shard_replaces,
        bound,
        bound_replaces,
        displaced: entries_of(sysdig_displaced(record, tenant)),
        duplicates: entries_of(held),
    };
    let mut list = held.to_vec();
    list.retain(|listed| !slot.in_use(id_of(listed)));
    for left in left {
        if slot.lists_left(&left.id, ended.holds(&left.id))
            && let Err(at) = list.binary_search_by(|listed| id_of(listed).cmp(&left.id))
        {
            list.insert(at, super::sysdig::object(&left.id, &left.recorded));
        }
    }
    list
}

/// The id the rule's inflight id record binds on *tenant* of *platform*, for
/// a message: `?` when there is none or the record does not read.
fn record_id(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> String {
    DeploymentRecord::load(fs, workspace, object_uuid)
        .ok()
        .and_then(|record| record.get(platform, tenant).map(str::to_owned))
        .unwrap_or_else(|| "?".to_owned())
}

/// [`record_deleted`] for a pull or merge request run: the inflight id
/// record's binding of the tenant goes, with its changes (the file when
/// nothing is left). The shard is never touched: a delete such a run made
/// removes a record binding only (row 3c).
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be used or written.
pub fn inflight_deleted(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> Result<(), StateError> {
    // The run deleted through the shard's binding, which wins: the record's
    // (another id) is not this delete's.
    if shard_wins(fs, workspace, object_uuid, platform, tenant) {
        return Ok(());
    }
    inflight_unbound(fs, workspace, object_uuid, platform, tenant)
}

/// [`inflight_deleted`] for a rule deleted by the id its platform gave. A
/// HarfangLab YARA file found by its marker and deleted leaves the Sigma rule
/// the record binds on the tenant: that address goes to `duplicates`, for the
/// staging cleanup (#4851).
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be used or written.
pub fn inflight_forgotten(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> Result<(), StateError> {
    let sigma = DeploymentRecord::load(fs, workspace, object_uuid)
        .is_ok_and(|record| record.sigma_address(platform, tenant).is_some());
    if sigma {
        return inflight_superseded(fs, workspace, object_uuid, platform, tenant).map(|_| ());
    }
    inflight_deleted(fs, workspace, object_uuid, platform, tenant)
}

/// The inflight id record's binding of *tenant* goes, with its changes (the
/// file when nothing is left), whatever the shard binds: a delete made
/// through the record's id, such as a `--prune` retirement of a rule only
/// the record binds, or whose record binding replaces the shard's. The
/// shard is never touched.
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be used or written.
pub fn inflight_unbound(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
) -> Result<(), StateError> {
    // The id the delete unbinds, as the record held it: named when the
    // record read but could not be saved; one that did not read names none.
    let mut unbound = None;
    inflight_write(fs, workspace, object_uuid, |record| {
        unbound.clone_from(&record.unbind(platform, tenant));
        Ok(unbound.as_ref().map(|_| ()))
    })
    .map(|_| ())
    .map_err(|error| {
        let rule = unbound.map_or_else(|| "the rule".to_owned(), |id| format!("rule {id}"));
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} deleted {rule} for {object_uuid} on tenant {:?}, but the inflight \
                 id record could not be updated ({})",
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// A pull or merge request run that took the shard's rule back from the rule
/// of its own the inflight id record binds (sysdig-1.1 1.28) takes *change*
/// off that binding's list ([`DeploymentRecord::release`]); the id it held,
/// `None` when the record lists no such change there.
///
/// *pending* is the rule production's binding still `replaces`, on this
/// tenant or another of its backend. Without one the run retired its rule,
/// unless another open change lists it: the binding goes once no change is
/// left, or only merged ones (#4942). With one, the run left its rule on the
/// tenant (sysdig-1.1 1.31): the binding goes with its last change, and the
/// record lists the rule for the staging cleanup, unless it is *pending*
/// itself, which the production run retires.
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be used or written.
pub fn inflight_released(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    (platform, tenant): (&str, &str),
    pending: Option<&str>,
    change: &Change,
) -> Result<Option<String>, StateError> {
    inflight_write(fs, workspace, object_uuid, |record| {
        let own = record.sysdig_binding(tenant);
        let released = record.release(platform, tenant, change);
        if released.is_none() {
            return Ok(None);
        }
        let Some(pending) = pending else {
            let mut held = record.changes_of(platform, tenant).iter();
            if held.all(|held| held.merged) {
                record.unbind(platform, tenant);
            }
            return Ok(released);
        };
        if let Some(mut own) = own.filter(|own| own.id != pending)
            && record.get(platform, tenant).is_none()
        {
            // The rule it replaced is production's, which the run took back.
            own.recorded.replaces = None;
            list_left(record, tenant, &own, None, &OffTenant::default())?;
        }
        Ok(released)
    })
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} took back the rule the shard binds for {object_uuid} on tenant {:?}, \
                 but the inflight id record could not be updated ({})",
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// A pull or merge request run that used the binding the inflight id record
/// holds for the tenant (an update, a disable) adds *change* to its list, or
/// refreshes its `version` and `recorded_at`; the id, or `None` when the
/// record holds no binding there (the run used the shard's, which it never
/// writes).
///
/// # Errors
///
/// `deployment_state_write_failed`: the record cannot be used or written.
pub fn inflight_used(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    platform: &str,
    tenant: &str,
    change: &Change,
) -> Result<Option<String>, StateError> {
    // The shard's binding wins: a run that used it leaves the record alone.
    if shard_wins(fs, workspace, object_uuid, platform, tenant) {
        return Ok(None);
    }
    let id = record_id(fs, workspace, object_uuid, platform, tenant);
    inflight_write(fs, workspace, object_uuid, |record| {
        let Some(held) = record.get(platform, tenant).map(str::to_owned) else {
            return Ok(None);
        };
        if platform == super::sysdig::PLATFORM {
            let Some(binding) = record.sysdig_binding(tenant) else {
                return Ok(None);
            };
            return record
                .bind_sysdig(tenant, &binding, change.clone())
                .map(Some);
        }
        record
            .bind(platform, tenant, &ExternalId::Text(held), change.clone())
            .map(Some)
    })
    .map_err(|error| {
        StateError::new(
            "deployment_state_write_failed",
            format!(
                "{platform} deployed rule {id} for {object_uuid} on tenant {:?}, but the \
                 inflight id record could not be updated ({})",
                tenant.trim(),
                write_error_text(&error)
            ),
        )
    })
}

/// The rule's inflight id record, read, changed by *change* and written
/// back under [`WRITING`]; not written when *change* answers `Ok(None)`.
fn inflight_write<T>(
    fs: &dyn WriteFs,
    workspace: &Path,
    object_uuid: &str,
    change: impl FnOnce(&mut DeploymentRecord) -> Result<T, StateError>,
) -> Result<T, WriteError>
where
    T: Written,
{
    let _writing = writing();
    let mut record =
        DeploymentRecord::load(fs, workspace, object_uuid).map_err(WriteError::State)?;
    let changed = change(&mut record).map_err(WriteError::State)?;
    if changed.wrote() {
        record.save(fs).map_err(|error| WriteError::Io {
            error,
            path: record.path.clone(),
        })?;
    }
    Ok(changed)
}

/// Reads *tenant*'s Sysdig Falco inflight record, applies *change* and
/// writes it back, under the writers' lock (deployment-state "Name-keyed
/// state in pull requests"): a deploy sends to several tenants at once, and a
/// record is one file per tenant, but the lock keeps every inflight write in
/// one order, as [`inflight_created`]'s do. The record is written only when
/// *change* succeeds.
///
/// # Errors
///
/// The record does not read or *change* refuses (`deployment_state_shape`),
/// or the file cannot be written (`deployment_state_write_failed`, naming
/// the file and the system's error).
pub fn falco_record_write<T>(
    fs: &dyn WriteFs,
    workspace: &Path,
    tenant: &str,
    change: impl FnOnce(&mut FalcoRecord) -> Result<T, StateError>,
) -> Result<T, StateError> {
    let _writing = writing();
    let mut record = FalcoRecord::load(fs, workspace, tenant)?;
    let changed = change(&mut record)?;
    record
        .save(fs)
        .map_err(|error| io_failed(&record.path, &error))?;
    Ok(changed)
}

/// [`falco_record_write`] for *tenant*'s Splunk macros inflight record.
///
/// # Errors
///
/// As [`falco_record_write`].
pub fn macros_record_write<T>(
    fs: &dyn WriteFs,
    workspace: &Path,
    tenant: &str,
    change: impl FnOnce(&mut MacrosRecord) -> Result<T, StateError>,
) -> Result<T, StateError> {
    let _writing = writing();
    let mut record = MacrosRecord::load(fs, workspace, tenant)?;
    let changed = change(&mut record)?;
    record
        .save(fs)
        .map_err(|error| io_failed(&record.path, &error))?;
    Ok(changed)
}

/// A record write the system refused, as `deployment_state_write_failed`.
fn io_failed(path: &Path, error: &std::io::Error) -> StateError {
    StateError::new(
        "deployment_state_write_failed",
        format!("{}: {error}", path.display()),
    )
}

/// Whether an [`inflight_write`] change changed the record.
trait Written {
    fn wrote(&self) -> bool;
}

impl Written for String {
    fn wrote(&self) -> bool {
        true
    }
}

impl<T> Written for Option<T> {
    fn wrote(&self) -> bool {
        self.is_some()
    }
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

    /// A rule production takes back from the record's `duplicates` leaves the
    /// list as the shard binds it, with the policies its entry names. The
    /// record's binding of the rule the shard bound before goes with it;
    /// another stays, and with it the entry, for the fold to tell which is
    /// older. So do the other entries, and a rule not listed changes nothing
    /// of the record.
    #[test]
    fn a_sysdig_rule_taken_back_leaves_the_record_with_the_shards_former() {
        let entry = |id: &str| serde_json::json!({"id": id, "name": "Rule", "policies": [9]});
        let change = Change {
            forge: crate::state::inflight::Forge::GitHub,
            number: 52,
            url: "https://example.test/52".to_owned(),
            version: Some(1),
            recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
            merged: false,
        };
        for (former, bound, listed, left, policies) in [
            (Some("42"), "42", true, None, vec![7, 9]),
            (Some("42"), "44", true, Some("44"), vec![7, 9]),
            (None, "42", true, Some("42"), vec![7, 9]),
            (Some("42"), "42", false, Some("42"), vec![7]),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            if let Some(former) = former {
                record_sysdig(&OsFs, ws, UUID, "eu", &binding(former, &[7])).unwrap();
            }
            let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            record
                .bind_sysdig("eu", &binding(bound, &[]), change.clone())
                .unwrap();
            let mut list = Vec::from_iter(listed.then(|| entry("43")));
            list.push(entry("45"));
            record.set_duplicates("sysdig", "eu", list).unwrap();
            record.save(&OsFs).unwrap();
            record_sysdig(&OsFs, ws, UUID, " eu ", &binding("43", &[7])).unwrap();
            let shard = Shard::load(&OsFs, ws, UUID).unwrap();
            assert_eq!(shard.sysdig_binding("eu"), Some(binding("43", &policies)));
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            assert_eq!(record.get("sysdig", "eu"), left, "{former:?} {bound}");
            let mut kept = Vec::from_iter((listed && left.is_some()).then(|| entry("43")));
            kept.push(entry("45"));
            assert_eq!(
                record.duplicates["sysdig"]["eu"], kept,
                "{former:?} {bound}"
            );
        }
    }

    /// #4702: a rule production takes back from `displaced` leaves the list,
    /// whatever the record binds, with the policies its entry names. The rule
    /// the entry was still replacing takes its place there, unless the shard's
    /// binding or another entry names it.
    #[test]
    fn a_displaced_sysdig_rule_taken_back_leaves_the_record() {
        let entry = |id: &str| serde_json::json!({"id": id, "name": "Rule", "policies": [9]});
        let old = serde_json::json!({"id": "40", "name": "Older", "policies": []});
        for (replaces, replacing, also, listed) in [
            (false, "42", None, vec![]),
            (true, "42", None, vec![old.clone()]),
            (true, "40", None, vec![]),
            (true, "42", Some("displaced"), vec![]),
            (true, "42", Some("duplicates"), vec![]),
        ] {
            let case = format!("{replaces} {replacing} {also:?}");
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            record_sysdig(&OsFs, ws, UUID, "eu", &binding("42", &[7])).unwrap();
            let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            let mut taken = entry("43");
            if replaces {
                taken["replaces"] = "40".into();
                taken["replaces_name"] = "Older".into();
            }
            let mut displaced = Vec::from_iter((also == Some("displaced")).then(|| entry("40")));
            displaced.extend([taken, entry("45")]);
            record.set_displaced("sysdig", "eu", displaced).unwrap();
            if also == Some("duplicates") {
                let list = vec![entry("40")];
                record.set_duplicates("sysdig", "eu", list).unwrap();
            }
            record.save(&OsFs).unwrap();
            let mut now = binding("43", &[7]);
            now.recorded.replaces = Some(Replaced::new(replacing, "New"));
            record_sysdig(&OsFs, ws, UUID, " eu ", &now).unwrap();
            let shard = Shard::load(&OsFs, ws, UUID).unwrap();
            let bound = shard.sysdig_binding("eu").unwrap();
            assert_eq!(bound.recorded.policies, [7, 9], "{case}");
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            let mut left = Vec::from_iter((also == Some("displaced")).then(|| entry("40")));
            left.extend(listed);
            left.push(entry("45"));
            assert_eq!(record.displaced["sysdig"]["eu"], left, "{case}");
            let duplicates = Vec::from_iter((also == Some("duplicates")).then(|| entry("40")));
            assert_eq!(
                super::sysdig_duplicates(&record, "eu"),
                duplicates,
                "{case}"
            );
        }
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

#[cfg(test)]
mod inflight_tests {
    use crate::fs::OsFs;

    use super::super::inflight::{Change, DeploymentRecord, Forge, record_dir};
    use super::super::shard::{ExternalId, Shard};
    use super::super::sysdig::{OffTenant, Recorded, Replaced, SysdigBinding};
    use super::{
        inflight_created, inflight_deleted, inflight_derived, inflight_forgotten,
        inflight_superseded, inflight_sysdig, inflight_unbound,
    };
    use serde_json::{Value, json};

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn change(number: u64) -> Change {
        Change {
            forge: Forge::GitHub,
            number,
            url: format!("https://github.com/o/r/pull/{number}"),
            version: Some(2),
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        }
    }

    /// A pull request's create binds the record, lists its change, and never
    /// writes the shard; a delete removes the record's binding and the file
    /// with it.
    #[test]
    fn a_create_binds_the_record_not_the_shard_and_a_delete_removes_it() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let id = ExternalId::Text("4241".to_owned());
        let stored = inflight_created(&OsFs, ws, UUID, "sentinel_one", " lab ", &id, &change(41));
        assert_eq!(stored.unwrap(), "4241");
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("sentinel_one", "lab"), Some("4241"));
        assert_eq!(record.changes_of("sentinel_one", "lab"), [change(41)]);
        assert!(!Shard::load(&OsFs, ws, UUID).unwrap().exists);
        // A second change on the same binding joins its list.
        inflight_created(&OsFs, ws, UUID, "sentinel_one", "lab", &id, &change(7)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(
            record.changes_of("sentinel_one", "lab"),
            [change(7), change(41)]
        );
        inflight_deleted(&OsFs, ws, UUID, "sentinel_one", "lab").unwrap();
        assert!(!record_dir(ws).join(format!("{UUID}.json")).exists());
        // Deleting what the record does not hold is no write and no error.
        inflight_deleted(&OsFs, ws, UUID, "sentinel_one", "lab").unwrap();
        assert!(
            !record_dir(ws).exists() || std::fs::read_dir(record_dir(ws)).unwrap().count() == 0
        );
    }

    /// A retirement through the record's binding (#4350) unbinds the record
    /// even where the shard binds the tenant too, which a delete through the
    /// shard's binding (`inflight_deleted`) leaves alone; the shard is not
    /// touched.
    #[test]
    fn an_unbind_removes_the_records_binding_whatever_the_shard_binds() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let id = ExternalId::Text("4241".to_owned());
        inflight_created(&OsFs, ws, UUID, "sentinel_one", "lab", &id, &change(41)).unwrap();
        inflight_created(&OsFs, ws, UUID, "sentinel_one", "other", &id, &change(41)).unwrap();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Text("99".to_owned()))
            .unwrap();
        shard.save(&OsFs).unwrap();
        let shard_before = Shard::load(&OsFs, ws, UUID).unwrap();
        inflight_deleted(&OsFs, ws, UUID, "sentinel_one", "lab").unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("sentinel_one", "lab"), Some("4241"));
        inflight_unbound(&OsFs, ws, UUID, "sentinel_one", "lab").unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("sentinel_one", "lab"), None);
        assert_eq!(record.get("sentinel_one", "other"), Some("4241"));
        assert_eq!(Shard::load(&OsFs, ws, UUID).unwrap(), shard_before);
    }

    /// A derived address that differs from the one the record held for the
    /// tenant moves the old one to `duplicates` (sorted, once) in the same
    /// write; binding an address listed there takes it out; the same address
    /// again only lists the change.
    #[test]
    fn a_changed_derived_address_moves_the_old_one_to_duplicates() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let at = |record: &DeploymentRecord| {
            record
                .duplicates
                .get("splunk")
                .and_then(|tenants| tenants.get("lab"))
                .cloned()
                .unwrap_or_default()
        };
        inflight_derived(&OsFs, ws, UUID, "splunk", "lab", "Rule - B", &change(41)).unwrap();
        inflight_derived(&OsFs, ws, UUID, "splunk", "lab", "Rule - B", &change(7)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("splunk", "lab"), Some("Rule - B"));
        assert_eq!(at(&record), Vec::<Value>::new());
        assert_eq!(record.changes_of("splunk", "lab"), [change(7), change(41)]);
        // A rename: B is kept for the cleanup, C bound with this run's
        // change only.
        inflight_derived(&OsFs, ws, UUID, "splunk", "lab", "Rule - C", &change(41)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("splunk", "lab"), Some("Rule - C"));
        assert_eq!(at(&record), [json!("Rule - B")]);
        assert_eq!(record.changes_of("splunk", "lab"), [change(41)]);
        // A second rename lists A before B.
        inflight_derived(&OsFs, ws, UUID, "splunk", "lab", "Rule - A", &change(41)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("splunk", "lab"), Some("Rule - A"));
        assert_eq!(at(&record), [json!("Rule - B"), json!("Rule - C")]);
        // Back to B: it leaves `duplicates`, and A goes there.
        inflight_derived(&OsFs, ws, UUID, "splunk", "lab", "Rule - B", &change(41)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("splunk", "lab"), Some("Rule - B"));
        assert_eq!(at(&record), [json!("Rule - A"), json!("Rule - C")]);
        // Another tenant's list is its own.
        inflight_derived(&OsFs, ws, UUID, "splunk", "prod", "Rule - Z", &change(41)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(at(&record), [json!("Rule - A"), json!("Rule - C")]);
    }

    /// A rule now at an address production deploys loses its binding, whose
    /// address joins `duplicates` beside the ones there (sorted, once); a
    /// record that binds nothing there is not written.
    #[test]
    fn a_superseded_binding_moves_to_duplicates_and_unbinds() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        assert_eq!(
            inflight_superseded(&OsFs, ws, UUID, "splunk", "lab").unwrap(),
            None
        );
        assert!(!record_dir(ws).exists());
        inflight_derived(&OsFs, ws, UUID, "splunk", "lab", "Rule - C", &change(41)).unwrap();
        inflight_derived(&OsFs, ws, UUID, "splunk", "lab", "Rule - B", &change(41)).unwrap();
        assert_eq!(
            inflight_superseded(&OsFs, ws, UUID, "splunk", "lab").unwrap(),
            Some("Rule - B".to_owned())
        );
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("splunk", "lab"), None);
        assert!(record.changes_of("splunk", "lab").is_empty());
        assert_eq!(
            record.duplicates["splunk"]["lab"],
            [json!("Rule - B"), json!("Rule - C")]
        );
    }

    /// A HarfangLab rule that turns from Sigma to YARA leaves its Sigma rule
    /// on the tenant: the address, its uuid, goes to `duplicates` with the
    /// changes that held it gone, and the file it takes back leaves the list
    /// (#4851, #4852). A deleted file leaves the Sigma rule listed too.
    #[test]
    fn a_yara_file_bound_over_a_sigma_rule_sets_its_address_aside() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let listed = |ws| {
            DeploymentRecord::load(&OsFs, ws, UUID)
                .unwrap()
                .duplicates
                .get("harfanglab")
                .and_then(|tenants| tenants.get("lab"))
                .cloned()
                .unwrap_or_default()
        };
        let file = |id: &str| ExternalId::Text(id.to_owned());
        inflight_derived(&OsFs, ws, UUID, "harfanglab", "lab", UUID, &change(7)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.sigma_address("harfanglab", "lab"), Some(UUID));
        assert_eq!(record.stored_id("harfanglab", "lab"), None);
        let bind = |id: &ExternalId| {
            inflight_created(&OsFs, ws, UUID, "harfanglab", "lab", id, &change(41)).unwrap()
        };
        assert_eq!(bind(&file("src-A")), "src-A");
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.stored_id("harfanglab", "lab"), Some("src-A"));
        assert_eq!(record.sigma_address("harfanglab", "lab"), None);
        assert_eq!(record.changes_of("harfanglab", "lab"), [change(41)]);
        assert_eq!(listed(ws), [json!(UUID)]);
        // Sigma again: the file is set aside, and taken back after.
        inflight_derived(&OsFs, ws, UUID, "harfanglab", "lab", UUID, &change(41)).unwrap();
        assert_eq!(listed(ws), [json!("src-A")]);
        bind(&file("src-A"));
        assert_eq!(listed(ws), [json!(UUID)]);
        // A file's own id gone for another is no copy left on the tenant.
        bind(&file("src-B"));
        assert_eq!(listed(ws), [json!(UUID)]);
        inflight_forgotten(&OsFs, ws, UUID, "harfanglab", "lab").unwrap();
        assert_eq!(listed(ws), [json!(UUID)]);
        // A file found by its marker and deleted while the record binds the Sigma rule.
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        inflight_derived(&OsFs, ws, UUID, "harfanglab", "lab", UUID, &change(7)).unwrap();
        inflight_forgotten(&OsFs, ws, UUID, "harfanglab", "lab").unwrap();
        assert_eq!(listed(ws), [json!(UUID)]);
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("harfanglab", "lab"), None);
    }

    /// A HarfangLab record may list the YARA id it binds under `duplicates`
    /// too: when the rule turns to Sigma (its address is its uuid), the id
    /// stays listed, once.
    #[test]
    fn a_former_address_already_among_the_duplicates_is_listed_once() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let (yara, other) = (
            "3a0d6f7e-90ab-4c1d-8e2f-5a6b7c8d9e0f",
            "9a0d6f7e-90ab-4c1d-8e2f-5a6b7c8d9e0f",
        );
        let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        let id = ExternalId::Text(yara.to_owned());
        record.bind("harfanglab", "lab", &id, change(41)).unwrap();
        record
            .set_duplicates("harfanglab", "lab", vec![json!(yara), json!(other)])
            .unwrap();
        record.save(&OsFs).unwrap();
        inflight_derived(&OsFs, ws, UUID, "harfanglab", "lab", UUID, &change(41)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.get("harfanglab", "lab"), Some(UUID));
        assert_eq!(
            record.duplicates["harfanglab"]["lab"],
            [json!(yara), json!(other)]
        );
    }

    /// An id or change the record refuses is `deployment_state_write_failed`
    /// naming the id, and nothing is written.
    #[test]
    fn a_refused_record_write_names_the_id_and_writes_nothing() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let mut bad = change(41);
        bad.version = None;
        let error = inflight_created(
            &OsFs,
            ws,
            UUID,
            "sentinel_one",
            "lab",
            &ExternalId::Text("4241".to_owned()),
            &bad,
        )
        .unwrap_err();
        assert_eq!(error.code, "deployment_state_write_failed");
        assert!(error.message.contains("rule \"4241\""), "{}", error.message);
        assert!(
            error.message.contains("inflight id record"),
            "{}",
            error.message
        );
        assert!(!record_dir(ws).join(format!("{UUID}.json")).exists());
    }

    /// A run that used the record's binding lists its change on it, or
    /// refreshes its version; one that used the shard's (the shard binds
    /// the tenant) or found no record binding writes nothing.
    #[test]
    fn a_run_that_used_the_records_binding_lists_its_change_there_only() {
        use super::inflight_used;
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let path = record_dir(ws).join(format!("{UUID}.json"));
        assert_eq!(
            inflight_used(&OsFs, ws, UUID, "sentinel_one", "lab", &change(41)).unwrap(),
            None
        );
        assert!(!path.exists());
        let id = ExternalId::Text("4241".to_owned());
        inflight_created(&OsFs, ws, UUID, "sentinel_one", "lab", &id, &change(7)).unwrap();
        let mut newer = change(41);
        newer.version = Some(5);
        assert_eq!(
            inflight_used(&OsFs, ws, UUID, "sentinel_one", "lab", &newer)
                .unwrap()
                .as_deref(),
            Some("4241")
        );
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(
            record.changes_of("sentinel_one", "lab"),
            [change(7), newer.clone()]
        );
        // The same change again refreshes its entry, it does not repeat it.
        let mut again = newer.clone();
        again.version = Some(6);
        inflight_used(&OsFs, ws, UUID, "sentinel_one", "lab", &again).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.changes_of("sentinel_one", "lab"), [change(7), again]);
        // Another tenant's record binding is not touched.
        assert_eq!(
            inflight_used(&OsFs, ws, UUID, "sentinel_one", "other", &change(41)).unwrap(),
            None
        );
        // With the shard binding the tenant, the record is left as it is.
        let before = std::fs::read_to_string(&path).unwrap();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Text("99".to_owned()))
            .unwrap();
        shard.save(&OsFs).unwrap();
        assert_eq!(
            inflight_used(&OsFs, ws, UUID, "sentinel_one", "lab", &change(52)).unwrap(),
            None
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
    }

    /// A Sysdig binding of rule *id*, joined to *policies*.
    fn sysdig(id: &str, policies: Vec<i64>) -> super::SysdigBinding {
        super::SysdigBinding::new(
            id,
            super::super::sysdig::Recorded {
                name: "Rule".to_owned(),
                policies,
                replaces: None,
                tuning: false,
            },
        )
    }

    /// A pull request's Sysdig binding goes to the record whole, never the
    /// shard; a run that used it lists its change there (the Sysdig branch
    /// of `inflight_used`), and a delete through the shard's binding leaves
    /// the record's alone.
    #[test]
    fn a_sysdig_binding_is_recorded_whole_and_used_in_the_record() {
        use super::inflight_used;
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let bound = sysdig("42", vec![101]);
        assert_eq!(
            inflight_sysdig(
                &OsFs,
                ws,
                UUID,
                " lab ",
                &bound,
                &OffTenant::default(),
                &change(7)
            )
            .unwrap(),
            "42"
        );
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.sysdig_binding("lab"), Some(bound.clone()));
        assert_eq!(record.changes_of("sysdig", "lab"), [change(7)]);
        assert!(!Shard::load(&OsFs, ws, UUID).unwrap().exists);
        assert_eq!(
            inflight_used(&OsFs, ws, UUID, "sysdig", "lab", &change(41))
                .unwrap()
                .as_deref(),
            Some("42")
        );
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        // The binding is kept whole, its policies with it.
        assert_eq!(record.sysdig_binding("lab"), Some(bound));
        assert_eq!(record.changes_of("sysdig", "lab"), [change(7), change(41)]);
        // With the shard binding the tenant, a delete is the shard's.
        let path = record_dir(ws).join(format!("{UUID}.json"));
        let before = std::fs::read_to_string(&path).unwrap();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard.set_sysdig("lab", &sysdig("50", vec![])).unwrap();
        shard.save(&OsFs).unwrap();
        inflight_deleted(&OsFs, ws, UUID, "sysdig", "lab").unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
    }

    /// sysdig-1.1 1.28 (#4534): a pull request that took the shard's rule
    /// back leaves the record's binding: with another change listed, only
    /// its own change goes and the binding stays whole; the last change
    /// takes the binding, and the file, with it. A change the binding does
    /// not list, even with the shard binding the tenant, changes nothing.
    #[test]
    fn a_released_sysdig_binding_keeps_the_other_changes() {
        use super::{inflight_released, inflight_sysdig};
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let bound = sysdig("43", vec![101]);
        inflight_sysdig(
            &OsFs,
            ws,
            UUID,
            "lab",
            &bound,
            &OffTenant::default(),
            &change(41),
        )
        .unwrap();
        inflight_sysdig(
            &OsFs,
            ws,
            UUID,
            "lab",
            &bound,
            &OffTenant::default(),
            &change(52),
        )
        .unwrap();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard.set_sysdig("lab", &sysdig("42", vec![101])).unwrap();
        shard.save(&OsFs).unwrap();
        let path = record_dir(ws).join(format!("{UUID}.json"));
        let before = std::fs::read_to_string(&path).unwrap();
        assert_eq!(
            inflight_released(&OsFs, ws, UUID, ("sysdig", "lab"), None, &change(7)).unwrap(),
            None
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
        assert_eq!(
            inflight_released(&OsFs, ws, UUID, ("sysdig", " lab "), None, &change(41))
                .unwrap()
                .as_deref(),
            Some("43")
        );
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.sysdig_binding("lab"), Some(bound));
        assert_eq!(record.changes_of("sysdig", "lab"), [change(52)]);
        assert_eq!(
            inflight_released(&OsFs, ws, UUID, ("sysdig", "lab"), None, &change(52))
                .unwrap()
                .as_deref(),
            Some("43")
        );
        assert!(!path.exists());
    }

    /// #4942: merged changes hold no released binding, whose rule the run
    /// retired. It stays for an open one, and while the shard's binding still
    /// replaces a rule, since the run then left its own on the tenant.
    #[test]
    fn a_released_sysdig_binding_goes_with_its_merged_changes() {
        use super::super::sysdig::Replaced;
        use super::{inflight_released, inflight_sysdig};
        for (open, pending, kept) in [
            (None, None, &[][..]),
            (Some(52), None, &[41, 52]),
            (None, Some("41"), &[41]),
        ] {
            let case = format!("{open:?} {pending:?}");
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
            let mut production = sysdig("42", vec![101]);
            production.recorded.replaces = pending.map(|id| Replaced::new(id, "Older"));
            shard.set_sysdig("lab", &production).unwrap();
            shard.save(&OsFs).unwrap();
            let mut bound = sysdig("43", vec![102]);
            bound.recorded.replaces = Some(Replaced::new("42", "Old"));
            let mut merged = change(41);
            merged.merged = true;
            let changes = [Some(merged), open.map(change), Some(change(60))];
            for change in changes.into_iter().flatten() {
                let ended = OffTenant::default();
                inflight_sysdig(&OsFs, ws, UUID, "lab", &bound, &ended, &change).unwrap();
            }
            let released =
                inflight_released(&OsFs, ws, UUID, ("sysdig", "lab"), pending, &change(60));
            assert_eq!(released.unwrap().as_deref(), Some("43"), "{case}");
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            let held = record.changes_of("sysdig", "lab").iter();
            assert_eq!(held.map(|it| it.number).collect::<Vec<_>>(), kept, "{case}");
            assert_eq!(
                record.sysdig_binding("lab").is_some(),
                !kept.is_empty(),
                "{case}"
            );
            assert!(
                super::sysdig_duplicates(&record, "lab").is_empty(),
                "{case}"
            );
        }
    }

    /// sysdig-1.1 1.31 (#4603): while the shard's binding still replaces a
    /// rule, the one a released binding named was left on the tenant: it is
    /// listed once no change holds it, unless the shard names it. The
    /// shard may bind production's rule on another entry for the tenant (#4942).
    #[test]
    fn a_released_sysdig_rule_production_may_still_run_is_listed() {
        use super::super::sysdig::Replaced;
        use super::{inflight_released, inflight_sysdig};
        for (entry, own, pending, listed) in [
            ("lab", "44", Some("42"), true),
            ("production", "44", Some("42"), true),
            ("lab", "42", Some("42"), false),
            ("production", "42", Some("42"), false),
            ("lab", "44", None, false),
        ] {
            let case = format!("{entry} {own} {pending:?}");
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
            let mut production = sysdig("43", vec![101]);
            production.recorded.replaces = pending.map(|id| Replaced::new(id, "Old"));
            shard.set_sysdig(entry, &production).unwrap();
            shard.save(&OsFs).unwrap();
            let mut bound = sysdig(own, vec![102]);
            bound.recorded.replaces = Some(Replaced::new("43", "New"));
            for number in [41, 52] {
                let ended = OffTenant::default();
                inflight_sysdig(&OsFs, ws, UUID, "lab", &bound, &ended, &change(number)).unwrap();
            }
            let release = |number| {
                let change = change(number);
                inflight_released(&OsFs, ws, UUID, ("sysdig", "lab"), pending, &change).unwrap()
            };
            let lists = || {
                let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
                super::sysdig_duplicates(&record, "lab").to_vec()
            };
            assert_eq!(release(41).as_deref(), Some(own), "{case}");
            assert!(lists().is_empty(), "{case}: 52 still holds it");
            assert_eq!(release(52).as_deref(), Some(own), "{case}");
            let expected = if listed {
                let mut alone = bound.recorded.clone();
                alone.replaces = None;
                vec![super::super::sysdig::object(own, &alone)]
            } else {
                Vec::new()
            };
            assert_eq!(lists(), expected, "{case}");
        }
    }

    /// A pull request's rename of the rule the shard binds is the binding a
    /// run uses (deployment-state row 3c): the run is listed on it, what it
    /// left is recorded, `replaces` stays while the shard binds the old rule,
    /// and a delete forgets it. The shard is never touched.
    #[test]
    fn a_rename_of_the_shards_sysdig_rule_is_used_and_deleted_in_the_record() {
        use super::super::sysdig::Replaced;
        use super::{inflight_sysdig, inflight_sysdig_used, inflight_used};
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard.set_sysdig("lab", &sysdig("50", vec![101])).unwrap();
        shard.save(&OsFs).unwrap();
        let shard_before = Shard::load(&OsFs, ws, UUID).unwrap();
        let renamed = |policies: Vec<i64>| {
            let mut binding = sysdig("60", policies);
            binding.recorded.replaces = Some(Replaced::new("50", "former"));
            binding
        };
        let held = || {
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            (
                record.sysdig_binding("lab"),
                record.changes_of("sysdig", "lab").to_vec(),
            )
        };
        inflight_sysdig(
            &OsFs,
            ws,
            UUID,
            "lab",
            &renamed(vec![101]),
            &OffTenant::default(),
            &change(7),
        )
        .unwrap();
        // Another pull request's run used it.
        let used = inflight_used(&OsFs, ws, UUID, "sysdig", "lab", &change(41)).unwrap();
        assert_eq!(used.as_deref(), Some("60"));
        assert_eq!(
            held(),
            (Some(renamed(vec![101])), vec![change(7), change(41)])
        );
        // One that moved it to another policy records that too.
        inflight_sysdig_used(
            &OsFs,
            ws,
            UUID,
            "lab",
            &renamed(vec![102]),
            &OffTenant::default(),
            &change(42),
        )
        .unwrap();
        let listed = vec![change(7), change(41), change(42)];
        assert_eq!(held(), (Some(renamed(vec![102])), listed.clone()));
        // One that deleted rule 50 still says it is replaced: the shard binds it.
        let finished = sysdig("60", vec![103]);
        inflight_sysdig_used(
            &OsFs,
            ws,
            UUID,
            "lab",
            &finished,
            &OffTenant::default(),
            &change(42),
        )
        .unwrap();
        assert_eq!(held(), (Some(renamed(vec![103])), listed));
        inflight_deleted(&OsFs, ws, UUID, "sysdig", "lab").unwrap();
        assert_eq!(held(), (None, vec![]));
        assert_eq!(Shard::load(&OsFs, ws, UUID).unwrap(), shard_before);
    }

    /// A Sysdig binding of rule *id* named *name*, replacing *replaces*.
    fn renamed(id: &str, name: &str, replaces: Option<(&str, &str)>) -> SysdigBinding {
        let old = replaces.map(|(id, name)| Replaced::new(id, name));
        SysdigBinding::new(id, Recorded::new(name, vec![101]).replacing(old))
    }

    /// The writes of deployment-state 1.39, one row each: the shard's
    /// binding, the record's, what the run bound and ended, then the record's
    /// binding and its `duplicates` (the ids, in order).
    #[expect(clippy::too_many_lines, reason = "one table, a case a row")]
    #[test]
    fn a_sysdig_rule_the_record_stops_naming_is_listed_unless_it_is_gone_or_in_use() {
        type Bound<'b> = (&'b str, &'b str, Option<(&'b str, &'b str)>);
        struct Row<'b> {
            case: &'b str,
            shard: Option<Bound<'b>>,
            record: Option<Bound<'b>>,
            bound: Bound<'b>,
            retired: &'b [&'b str],
            gone: &'b [&'b str],
            replaces: Option<(&'b str, &'b str)>,
            duplicates: &'b [&'b str],
        }
        let old = Some(("42", "Old"));
        let row = |case, bound| Row {
            case,
            shard: Some(("42", "Old", None)),
            record: Some(("43", "New", old)),
            bound,
            retired: &[],
            gone: &[],
            replaces: old,
            duplicates: &[],
        };
        let rows = [
            Row {
                duplicates: &["43"],
                ..row("renamed again", ("44", "Third", old))
            },
            Row {
                gone: &["43"],
                ..row("renamed again, its rule gone", ("44", "Third", old))
            },
            Row {
                retired: &["43"],
                ..row("renamed again, its rule retired", ("44", "Third", None))
            },
            Row {
                duplicates: &["43"],
                ..row(
                    "renamed again, its rule not retired yet",
                    ("44", "Third", Some(("43", "New"))),
                )
            },
            Row {
                replaces: None,
                duplicates: &["43"],
                ..row("back to the shard's rule", ("42", "Old", None))
            },
            row("the same rule", ("43", "New", old)),
            Row {
                record: None,
                retired: &["42"],
                ..row("the shard's rule retired", ("43", "New", None))
            },
            Row {
                record: None,
                gone: &["42"],
                replaces: None,
                ..row("the shard's rule gone", ("43", "New", None))
            },
            Row {
                record: Some(("60", "Stray", Some(("61", "Older")))),
                duplicates: &["60", "61"],
                ..row("a record that replaces another rule", ("44", "Third", old))
            },
            Row {
                shard: Some(("42", "Old", Some(("41", "Oldest")))),
                record: Some(("41", "Oldest", None)),
                ..row("a rule the shard's replaces", ("44", "Third", old))
            },
            Row {
                shard: None,
                replaces: Some(("43", "New")),
                duplicates: &["42"],
                ..row(
                    "no shard, two pending",
                    ("44", "Third", Some(("43", "New"))),
                )
            },
            Row {
                shard: None,
                retired: &["43", "42"],
                replaces: None,
                ..row("no shard, both retired", ("44", "Third", None))
            },
        ];
        for row in rows {
            let case = row.case;
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let binding = |(id, name, replaces): Bound<'_>| renamed(id, name, replaces);
            if let Some(held) = row.shard {
                let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
                shard.set_sysdig("lab", &binding(held)).unwrap();
                shard.save(&OsFs).unwrap();
            }
            if let Some(held) = row.record {
                let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
                record
                    .bind_sysdig("lab", &binding(held), change(7))
                    .unwrap();
                record.save(&OsFs).unwrap();
            }
            let ids = |ids: &[&str]| ids.iter().map(|id| (*id).to_owned()).collect();
            let ended = OffTenant {
                retired: ids(row.retired),
                gone: ids(row.gone),
            };
            let bound = binding(row.bound);
            let stored =
                inflight_sysdig(&OsFs, ws, UUID, " lab ", &bound, &ended, &change(41)).unwrap();
            assert_eq!(stored, row.bound.0, "{case}");
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            assert_eq!(
                record.sysdig_binding("lab"),
                Some(renamed(row.bound.0, row.bound.1, row.replaces)),
                "{case}"
            );
            let listed: Vec<&str> = record
                .duplicates
                .get("sysdig")
                .and_then(|tenants| tenants.get("lab"))
                .into_iter()
                .flatten()
                .map(super::id_of)
                .collect();
            assert_eq!(listed, row.duplicates, "{case}");
        }
    }

    /// Whose binding a new rule is: another change that listed the shard's own
    /// rule goes by the shard, so the new rule is the run's change alone; one
    /// that listed the change's rule, or the same one, follows it.
    #[test]
    fn a_new_rule_beside_the_shards_is_the_runs_change_alone() {
        for (held, bound, alone) in [("42", "43", true), ("42", "42", false), ("43", "44", false)] {
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
            shard.set_sysdig("lab", &sysdig("42", vec![])).unwrap();
            shard.save(&OsFs).unwrap();
            let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            record
                .bind_sysdig("lab", &sysdig(held, vec![]), change(7))
                .unwrap();
            record.save(&OsFs).unwrap();
            let (bound, none) = (sysdig(bound, vec![]), OffTenant::default());
            inflight_sysdig(&OsFs, ws, UUID, "lab", &bound, &none, &change(41)).unwrap();
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            let expected = if alone {
                vec![change(41)]
            } else {
                vec![change(7), change(41)]
            };
            assert_eq!(record.changes_of("sysdig", "lab"), expected, "{held}");
        }
    }

    /// Change 41 went by the shard's rule 50, which replaces 49, while the
    /// record binds an older one, 40, replacing 49 too: 41 leaves 40's list,
    /// and the last change to leave it puts 40 under `duplicates`, unless it
    /// is off the tenant or `displaced` lists it. An id the shard names is
    /// never listed, and leaves the list.
    #[test]
    fn a_change_that_used_the_shards_rule_leaves_an_older_one() {
        let entry = |id: &str| serde_json::json!({"id": id, "name": id, "policies": []});
        for (by, listed, displaced, ended, left, expected) in [
            (vec![41], vec![], None, false, vec![], vec!["40"]),
            (vec![7, 41], vec!["45"], None, false, vec![7], vec!["45"]),
            (vec![7], vec!["45"], None, false, vec![7], vec!["45"]),
            (
                vec![41],
                vec!["45", "50"],
                None,
                false,
                vec![],
                vec!["40", "45"],
            ),
            (vec![41], vec!["45"], None, true, vec![], vec!["45"]),
            (vec![41], vec!["45"], Some("40"), false, vec![], vec!["45"]),
        ] {
            let case = format!("{by:?} {listed:?} {displaced:?} {ended}");
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
            let bound = renamed("50", "50", Some(("49", "49")));
            shard.set_sysdig("lab", &bound).unwrap();
            shard.save(&OsFs).unwrap();
            let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            for number in by {
                let older = renamed("40", "40", Some(("49", "49")));
                record.bind_sysdig("lab", &older, change(number)).unwrap();
            }
            let listed = listed.into_iter().map(entry).collect();
            record.set_duplicates("sysdig", "lab", listed).unwrap();
            if let Some(id) = displaced {
                record
                    .set_displaced("sysdig", "lab", vec![entry(id)])
                    .unwrap();
            }
            record.save(&OsFs).unwrap();
            let off = OffTenant {
                retired: vec![],
                gone: ended.then(|| "40".to_owned()).into_iter().collect(),
            };
            super::inflight_sysdig_used(&OsFs, ws, UUID, " lab ", &bound, &off, &change(41))
                .unwrap();
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            let left: Vec<_> = left.into_iter().map(change).collect();
            assert_eq!(record.changes_of("sysdig", "lab"), left, "{case}");
            assert_eq!(
                record.get("sysdig", "lab").is_some(),
                !left.is_empty(),
                "{case}"
            );
            let listed: Vec<&str> = super::sysdig_duplicates(&record, "lab")
                .iter()
                .map(super::id_of)
                .collect();
            assert_eq!(listed, expected, "{case}");
        }
    }

    /// A tuning has no marker: once the shard's is found gone, only the
    /// record's `replaces` leads the next run to the new one, whatever the
    /// shard's rule was (#4784). A rule that is no tuning is found by its marker.
    #[test]
    fn a_tuning_found_gone_is_still_replaced_in_the_record() {
        for (shards, binds, pending) in [
            (true, true, false),
            (true, false, false),
            (false, true, false),
            (true, true, true),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let of = |id: &str, tuning: bool| {
                SysdigBinding::new(id, Recorded::new("Base", vec![]).with_tuning(tuning))
            };
            let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
            // A shard whose own replacement is pending goes on naming it.
            let mut held = of("42", shards);
            held.recorded.replaces =
                pending.then(|| Replaced::new("41", "Older").with_tuning(true));
            shard.set_sysdig("lab", &held).unwrap();
            shard.save(&OsFs).unwrap();
            let ended = OffTenant {
                retired: vec![],
                gone: vec!["42".to_owned()],
            };
            let bound = of("43", binds);
            inflight_sysdig(&OsFs, ws, UUID, "lab", &bound, &ended, &change(7)).unwrap();
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            let mut expected = bound;
            expected.recorded.replaces =
                (binds && !pending).then(|| Replaced::new("42", "Base").with_tuning(shards));
            assert_eq!(record.sysdig_binding("lab"), Some(expected));
        }
    }

    /// The rule a pull request's run took back (43, listed; 44 joins the
    /// list), replayed with a cleanup of the same moment, whichever published
    /// first: 43 is bound and not listed, 44 not forgotten, and the next
    /// cleanup deletes 44 only. The same for a tuning.
    #[test]
    fn a_rule_taken_back_survives_a_cleanups_replay() {
        use super::super::replay::replay_deployment;
        use super::super::retire::{Action, Facts, Outcome, plan, settle};
        for tuning in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let of = |id: &str, name: &str| {
                let old = Replaced::new("42", "Old").with_tuning(tuning);
                let recorded = Recorded::new(name, vec![]).with_tuning(tuning);
                SysdigBinding::new(id, recorded.replacing(Some(old)))
            };
            let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
            let old = Recorded::new("Old", vec![]).with_tuning(tuning);
            shard
                .set_sysdig("lab", &SysdigBinding::new("42", old))
                .unwrap();
            shard.save(&OsFs).unwrap();
            let write = |id: &str, name: &str| {
                let none = OffTenant::default();
                inflight_sysdig(&OsFs, ws, UUID, "lab", &of(id, name), &none, &change(7)).unwrap();
                DeploymentRecord::load(&OsFs, ws, UUID).unwrap()
            };
            write("43", "New");
            let base = write("44", "Third");
            let facts = Facts {
                closed: &|_| false,
                release_tenant: &|_, _| Ok(true),
                release_in_org: &|_, _| Ok(true),
                tip_deploys: &|_, _, _| Ok(false),
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, _| Ok(false),
                owned_elsewhere: &|_, _, _| Ok(false),
            };
            let retired = |record: &DeploymentRecord| -> Vec<String> {
                let planned = plan(record, &shard, &facts).unwrap().retirements;
                assert!(planned.iter().all(|r| r.action == Action::Delete));
                planned.into_iter().map(|r| r.id).collect()
            };
            assert_eq!(retired(&base), ["43"]);
            let cleanup = settle(&plan(&base, &shard, &facts).unwrap(), &[Outcome::Deleted]);
            let cleanup = cleanup.unwrap();
            let run = write("43", "New");
            for (ours, theirs) in [(&run, &cleanup), (&cleanup, &run)] {
                let mut tip = theirs.clone();
                replay_deployment(&base, ours, &mut tip, "r.json").unwrap();
                assert_eq!(tip.sysdig_binding("lab"), Some(of("43", "New")));
                assert_eq!(retired(&tip), ["44"], "{tuning}");
            }
        }
    }

    /// What the other readers make of a record a rule renamed twice left (44
    /// bound for the shard's 42, 43 listed), a tuning's the same. Closed: 44
    /// and 43 are deleted, 42 never. Merged: the shard takes 44 with its
    /// `replaces`, and 43 stays for the cleanup. Replayed over another
    /// change's rename to 45: 45 is listed too.
    #[test]
    fn a_rule_renamed_twice_is_retired_folded_and_replayed_whole() {
        use super::super::fold::{Merged, Outcome, fold};
        use super::super::replay::replay_deployment;
        use super::super::retire::{Action, Facts, TipCopy, plan};
        let listed = |record: &DeploymentRecord| -> Vec<String> {
            let lists = record.duplicates["sysdig"]["lab"].iter();
            lists.map(|entry| super::id_of(entry).to_owned()).collect()
        };
        for tuning in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let of = |id: &str, name: &str, old: bool| {
                let old = old.then(|| Replaced::new("42", "Old").with_tuning(tuning));
                let recorded = Recorded::new(name, vec![]).with_tuning(tuning);
                SysdigBinding::new(id, recorded.replacing(old))
            };
            let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
            shard.set_sysdig("lab", &of("42", "Old", false)).unwrap();
            shard.save(&OsFs).unwrap();
            let write = |id: &str, name: &str, by: u64| {
                let (binding, none) = (of(id, name, true), OffTenant::default());
                inflight_sysdig(&OsFs, ws, UUID, "lab", &binding, &none, &change(by)).unwrap();
                DeploymentRecord::load(&OsFs, ws, UUID).unwrap()
            };
            let mut base = write("43", "New", 7);
            let mut tip = write("45", "Theirs", 41);
            base.save(&OsFs).unwrap();
            let ours = write("44", "Third", 7);
            assert_eq!(listed(&ours), ["43"]);

            let facts = Facts {
                closed: &|_| true,
                release_tenant: &|_, _| Ok(true),
                release_in_org: &|_, _| Ok(true),
                // The rule, under the shard's name: not as 43's.
                tip_deploys: &|_, _, copy| Ok(copy == TipCopy::Any),
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, _| Ok(false),
                owned_elsewhere: &|_, _, _| Ok(false),
            };
            let retired = plan(&ours, &shard, &facts).unwrap().retirements;
            let ids: Vec<_> = retired.iter().map(|r| (r.id.as_str(), r.action)).collect();
            assert_eq!(ids, [("44", Action::Delete), ("43", Action::Delete)]);

            let (mut record, mut moved) = (ours.clone(), shard.clone());
            let merged = |_: &Change| Merged::MergedIntoDefault;
            let done = fold(
                &mut record,
                &mut moved,
                &merged,
                &|_, _| true,
                None,
                &|_, _, _| Some(true),
            );
            assert_eq!(done.unwrap().bindings[0].outcome, Outcome::Moved);
            assert_eq!(moved.sysdig_binding("lab"), Some(of("44", "Third", true)));
            assert_eq!(listed(&record), ["43"]);

            replay_deployment(&base, &ours, &mut tip, "r.json").unwrap();
            assert_eq!(tip.sysdig_binding("lab"), Some(of("44", "Third", true)));
            assert_eq!(listed(&tip), ["43", "45"]);
        }
    }

    /// What `duplicates` and `displaced` hold already: each id once, sorted;
    /// one bound again leaves the list, one displaced stays where it is; and
    /// a tuning is listed as one, without the rule it replaced.
    #[test]
    fn a_listed_sysdig_rule_is_whole_and_leaves_the_list_once_bound() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        let mut tuning = renamed("43", "New", None);
        tuning.recorded = Recorded::new("New", vec![]).with_tuning(true);
        tuning.recorded.replaces = Some(Replaced::new("40", "Older").with_tuning(true));
        record.bind_sysdig("lab", &tuning, change(7)).unwrap();
        let entry = |id: &str| serde_json::json!({"id": id, "name": "Kept", "policies": []});
        let in_seven = serde_json::json!({"id": "44", "name": "Kept", "policies": [7]});
        record
            .set_duplicates("sysdig", "lab", vec![entry("41"), in_seven])
            .unwrap();
        record.save(&OsFs).unwrap();
        let write = |id: &str| {
            let none = OffTenant::default();
            inflight_sysdig(
                &OsFs,
                ws,
                UUID,
                "lab",
                &renamed(id, "Next", None),
                &none,
                &change(7),
            )
            .unwrap();
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            record
                .duplicates
                .get("sysdig")
                .map(|tenants| tenants["lab"].clone())
        };
        let older =
            serde_json::json!({"id": "40", "name": "Older", "policies": [], "tuning": true});
        let new = serde_json::json!({"id": "43", "name": "New", "policies": [], "tuning": true});
        // 44 is still in policy 7, which its entry listed, beside the run's.
        let next = serde_json::json!({"id": "44", "name": "Next", "policies": [7, 101]});
        assert_eq!(
            write("44"),
            Some(vec![older.clone(), entry("41"), new.clone()])
        );
        assert_eq!(
            write("41"),
            Some(vec![older.clone(), new.clone(), next.clone()])
        );
        let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        record
            .set_displaced("sysdig", "lab", vec![entry("41")])
            .unwrap();
        record.save(&OsFs).unwrap();
        assert_eq!(write("45"), Some(vec![older, new, next]));
    }

    /// #4780: a run that goes by the shard's rule and cannot write the shard
    /// records the policies the shard does not name, beside it; its next run
    /// what is left of them; and a run that writes the shard clears them.
    #[test]
    fn the_policies_the_shards_rule_joined_are_recorded_until_the_shard_is() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let of =
            |id: &str, policies: Vec<i64>| SysdigBinding::new(id, Recorded::new("Rule", policies));
        super::record_sysdig(&OsFs, ws, UUID, "lab", &of("50", vec![7])).unwrap();
        let used = |binding: &SysdigBinding| {
            let ended = OffTenant::default();
            super::inflight_sysdig_used(&OsFs, ws, UUID, "lab", binding, &ended, &change(41))
                .unwrap();
            let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
            assert!(record.platforms.is_empty());
            (record.sysdig_known("lab").into_iter())
                .map(|(id, recorded)| (id, recorded.policies))
                .collect::<Vec<_>>()
        };
        let beside = |policies: Vec<i64>| vec![("50".to_owned(), policies)];
        assert_eq!(used(&of("50", vec![7])), []);
        assert_eq!(used(&of("50", vec![7, 8, 9])), beside(vec![8, 9]));
        assert_eq!(used(&of("50", vec![9])), beside(vec![9]));
        // The policies of another rule than the shard's are not its.
        super::inflight_joined(&OsFs, ws, UUID, "lab", &of("51", vec![5])).unwrap();
        assert_eq!(used(&of("50", vec![9])), beside(vec![9]));
        // A production run's write of the shard alone settles nothing, since
        // the run may have failed: what a whole deploy says it settled does.
        super::record_sysdig(&OsFs, ws, UUID, "lab", &of("50", vec![7])).unwrap();
        let settle = |tenants: &[&str], rule: &str| {
            let none = OffTenant::default();
            super::settle_joined(&OsFs, ws, UUID, tenants, &of(rule, vec![7]), &none).unwrap();
            DeploymentRecord::load(&OsFs, ws, UUID).unwrap().exists
        };
        assert!(settle(&["lab"], "51"));
        assert!(settle(&["other"], "50"));
        assert!(!settle(&["other", "lab"], "50"));
    }

    /// #4855: a run that takes production's rule 42 back while no shard binds
    /// it leaves one binding, with every policy it is in: the rule it had made
    /// is gone, and `joined` says nothing beside. Where a shard names 42, on
    /// whatever tenant, `joined` stays for production to settle.
    #[test]
    fn a_rule_bound_with_no_shard_leaves_nothing_joined_beside() {
        for shard in [None, Some("lab"), Some("other")] {
            let dir = tempfile::tempdir().unwrap();
            let ws = dir.path();
            let of = |id: &str, name: &str, policies: Vec<i64>| {
                SysdigBinding::new(id, Recorded::new(name, policies))
            };
            if let Some(tenant) = shard {
                super::record_sysdig(&OsFs, ws, UUID, tenant, &of("42", "Old", vec![7])).unwrap();
            }
            let bind = |binding: &SysdigBinding, ended: &OffTenant| {
                super::inflight_sysdig(&OsFs, ws, UUID, "lab", binding, ended, &change(41))
                    .unwrap();
                DeploymentRecord::load(&OsFs, ws, UUID).unwrap()
            };
            let mut own = of("43", "New", vec![7]);
            own.recorded = own.recorded.replacing(Some(Replaced::new("42", "Old")));
            bind(&own, &OffTenant::default());
            super::inflight_joined(&OsFs, ws, UUID, "lab", &of("42", "Old", vec![7, 8])).unwrap();
            let ended = OffTenant {
                retired: vec!["43".to_owned()],
                ..OffTenant::default()
            };
            let record = bind(&of("42", "Old", vec![7, 8]), &ended);
            assert_eq!(
                record.sysdig_binding("lab"),
                Some(of("42", "Old", vec![7, 8]))
            );
            assert!(record.duplicates.is_empty(), "{shard:?}");
            assert_eq!(record.joined.is_empty(), shard.is_none(), "{shard:?}");
        }
    }

    /// #4780: where two tenants of the workspace are one backend, the shard
    /// binds the rule a pull request's run went by for the other tenant.
    #[test]
    fn the_policies_a_rule_joined_are_recorded_whichever_tenant_the_shard_binds_it_for() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let of =
            |id: &str, policies: Vec<i64>| SysdigBinding::new(id, Recorded::new("Rule", policies));
        super::record_sysdig(&OsFs, ws, UUID, "prod", &of("50", vec![7])).unwrap();
        let none = OffTenant::default();
        super::inflight_joined(&OsFs, ws, UUID, "lab", &of("50", vec![7, 8])).unwrap();
        let joined = || {
            (DeploymentRecord::load(&OsFs, ws, UUID).unwrap().joined["sysdig"]["lab"].iter())
                .map(|entry| (entry["id"].clone(), entry["policies"].clone()))
                .collect::<Vec<_>>()
        };
        assert_eq!(joined(), [(json!("50"), json!([8]))]);
        // A change that binds it, then another rule, keeps what it knew of it.
        let write = |binding: &SysdigBinding| {
            inflight_sysdig(&OsFs, ws, UUID, "lab", binding, &none, &change(41)).unwrap();
        };
        write(&of("50", vec![7, 9]));
        write(&of("51", vec![5]));
        assert_eq!(joined(), [(json!("50"), json!([8, 9]))]);
    }

    /// #4785: a pull request's run that takes a displaced rule back takes it
    /// out of `displaced`, with the policies its entry names.
    #[test]
    fn a_displaced_rule_a_pull_request_takes_back_leaves_the_list() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        let entry = |id: &str| json!({"id": id, "name": "Rule", "policies": [9]});
        record
            .set_displaced("sysdig", "lab", vec![entry("43"), entry("45")])
            .unwrap();
        record.save(&OsFs).unwrap();
        let binding = SysdigBinding::new("43", Recorded::new("Rule", vec![7]));
        let ended = OffTenant::default();
        inflight_sysdig(&OsFs, ws, UUID, "lab", &binding, &ended, &change(41)).unwrap();
        let record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        assert_eq!(record.displaced["sysdig"]["lab"], [entry("45")]);
        let bound = record.sysdig_binding("lab").unwrap();
        assert_eq!(
            (bound.id.as_str(), &bound.recorded.policies[..]),
            ("43", &[7, 9][..])
        );
    }

    /// The shard's rule was used and the record does not read: it may still
    /// list this change, so the write fails as every other does, and the file
    /// stays as it is.
    #[test]
    fn the_shards_rule_used_beside_a_record_that_does_not_read_is_a_failed_write() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard.set_sysdig("lab", &sysdig("50", vec![])).unwrap();
        shard.save(&OsFs).unwrap();
        let path = ws.join(format!(".opentide/inflight/deployment/{UUID}.json"));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, "{").unwrap();
        let error = super::inflight_sysdig_used(
            &OsFs,
            ws,
            UUID,
            "lab",
            &sysdig("50", vec![]),
            &OffTenant::default(),
            &change(41),
        )
        .unwrap_err();
        assert_eq!(error.code, "deployment_state_write_failed");
        assert!(
            error.message.contains("may still list this change"),
            "{error}"
        );
        assert!(error.message.contains("Repair the file"), "{error}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "{");
    }

    /// A record that replaces another rule than the shard's does not win: the
    /// run used the shard's binding, and the record is left alone.
    #[test]
    fn a_rename_of_another_rule_than_the_shards_is_left_alone() {
        use super::super::sysdig::Replaced;
        use super::{inflight_sysdig, inflight_sysdig_used, inflight_used};
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard.set_sysdig("lab", &sysdig("50", vec![])).unwrap();
        shard.save(&OsFs).unwrap();
        let mut renamed = sysdig("60", vec![101]);
        renamed.recorded.replaces = Some(Replaced::new("51", "former"));
        inflight_sysdig(
            &OsFs,
            ws,
            UUID,
            "lab",
            &renamed,
            &OffTenant::default(),
            &change(7),
        )
        .unwrap();
        let before = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        let used = inflight_used(&OsFs, ws, UUID, "sysdig", "lab", &change(41)).unwrap();
        assert_eq!(used, None);
        inflight_sysdig_used(
            &OsFs,
            ws,
            UUID,
            "lab",
            &sysdig("50", vec![]),
            &OffTenant::default(),
            &change(41),
        )
        .unwrap();
        inflight_deleted(&OsFs, ws, UUID, "sysdig", "lab").unwrap();
        assert_eq!(DeploymentRecord::load(&OsFs, ws, UUID).unwrap(), before);
    }

    use std::path::Path;

    /// A filesystem that reads from disk and refuses every write.
    struct Unwritable;

    impl crate::fs::FileSystem for Unwritable {
        fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
            OsFs.read(path)
        }
        fn kind(&self, path: &Path) -> std::io::Result<crate::fs::EntryKind> {
            OsFs.kind(path)
        }
        fn read_dir(&self, path: &Path) -> std::io::Result<Vec<crate::fs::DirEntry>> {
            OsFs.read_dir(path)
        }
        fn resolve(&self, path: &Path) -> std::path::PathBuf {
            OsFs.resolve(path)
        }
    }

    impl crate::fs::WriteFs for Unwritable {
        fn replace(&self, _: &Path, _: &[u8], _: &[u8]) -> Result<(), crate::fs::WriteError> {
            Err(crate::fs::WriteError::Io(std::io::Error::other(
                "read-only",
            )))
        }
        fn write_durable(&self, _: &Path, _: &[u8]) -> std::io::Result<()> {
            Err(std::io::Error::other("read-only"))
        }
        fn remove_durable(&self, _: &Path) -> std::io::Result<()> {
            Err(std::io::Error::other("read-only"))
        }
        fn rename_file(&self, _: &Path, _: &Path) -> std::io::Result<()> {
            Err(std::io::Error::other("read-only"))
        }
        fn same_file(&self, a: &Path, b: &Path) -> bool {
            OsFs.same_file(a, b)
        }
    }

    fn record_change(number: u64) -> Change {
        Change {
            version: None,
            ..change(number)
        }
    }

    /// A pull request's name-keyed writes land in the tenant's inflight
    /// record and nowhere else; a change the record refuses leaves the file
    /// as it was; a file that cannot be written is
    /// `deployment_state_write_failed` naming it.
    #[test]
    fn the_name_keyed_records_are_written_whole_or_not_at_all() {
        use super::{falco_record_write, macros_record_write};
        use crate::sysdig_falco::{Key, Kind};
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let key = Key {
            kind: Kind::Macro,
            name: "noisy_shell".to_owned(),
            append: false,
        };
        let bound = falco_record_write(&OsFs, ws, "eu3", |record| {
            record.bind(&key, "7", Some(1), record_change(41))?;
            Ok(record.entries.len())
        })
        .unwrap();
        assert_eq!(bound, 1);
        let path = ws.join(".opentide/inflight/sysdig-falco/eu3.json");
        let before = std::fs::read_to_string(&path).unwrap();
        assert!(before.contains("\"noisy_shell\""), "{before}");
        // A change with a version is not a change of this record.
        let refused = falco_record_write(&OsFs, ws, "eu3", |record| {
            record.bind(&key, "8", Some(1), change(42))
        })
        .unwrap_err();
        assert_eq!(refused.code, "deployment_state_shape");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
        let failed = falco_record_write(&Unwritable, ws, "eu3", |record| {
            record.bind(&key, "7", Some(2), record_change(42))
        })
        .unwrap_err();
        assert_eq!(failed.code, "deployment_state_write_failed");
        assert!(failed.message.contains("eu3.json"), "{}", failed.message);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);

        let key = super::super::inflight::MacroKey {
            app: "search".to_owned(),
            name: "noisy".to_owned(),
            arity: 0,
        };
        macros_record_write(&OsFs, ws, "prod", |record| {
            record.bind(
                &key,
                opentide_core::splunk_macros::Sharing::App,
                Some("2026-12-01T00:00:00+00:00"),
                record_change(41),
            )
        })
        .unwrap();
        let macros = ws.join(".opentide/inflight/splunk-macros/prod.json");
        let text = std::fs::read_to_string(&macros).unwrap();
        assert!(text.contains("\"noisy\""), "{text}");
        let failed = macros_record_write(&Unwritable, ws, "prod", |record| {
            record.bind(
                &key,
                opentide_core::splunk_macros::Sharing::App,
                None,
                record_change(42),
            )
        })
        .unwrap_err();
        assert_eq!(failed.code, "deployment_state_write_failed");
        assert!(failed.message.contains("prod.json"), "{}", failed.message);
        assert_eq!(std::fs::read_to_string(&macros).unwrap(), text);
    }

    /// A delete the record cannot save names the id it unbound, read once;
    /// one whose record does not read names no id, never `?`.
    #[test]
    fn a_delete_the_record_cannot_save_names_the_id_it_unbound() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let id = ExternalId::Text("4242".to_owned());
        inflight_created(&OsFs, ws, UUID, "sentinel_one", "lab", &id, &change(7)).unwrap();
        let failed = inflight_deleted(&Unwritable, ws, UUID, "sentinel_one", "lab").unwrap_err();
        assert_eq!(failed.code, "deployment_state_write_failed");
        assert!(
            failed.message.contains("deleted rule 4242 for"),
            "{}",
            failed.message
        );
        let path = ws.join(format!(".opentide/inflight/deployment/{UUID}.json"));
        std::fs::write(&path, "{").unwrap();
        let unread = inflight_deleted(&OsFs, ws, UUID, "sentinel_one", "lab").unwrap_err();
        assert!(
            unread.message.contains("deleted the rule for"),
            "{}",
            unread.message
        );
        assert!(!unread.message.contains('?'), "{}", unread.message);
    }

    /// A use the record refuses to write names the id it was about.
    #[test]
    fn a_refused_use_names_the_records_id() {
        use super::inflight_used;
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let id = ExternalId::Text("4241".to_owned());
        inflight_created(&OsFs, ws, UUID, "sentinel_one", "lab", &id, &change(7)).unwrap();
        let mut bad = change(41);
        bad.version = None;
        let used = inflight_used(&OsFs, ws, UUID, "sentinel_one", "lab", &bad).unwrap_err();
        assert_eq!(used.code, "deployment_state_write_failed");
        assert!(used.message.contains("rule 4241 for"), "{}", used.message);
    }

    /// A delete the shard cannot take says which tenant's state is now stale.
    #[test]
    fn a_delete_the_shard_cannot_take_names_the_tenant() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Text("99".to_owned()))
            .unwrap();
        shard.save(&OsFs).unwrap();
        let failed =
            super::record_deleted(&Unwritable, ws, UUID, "sentinel_one", " lab ").unwrap_err();
        assert_eq!(failed.code, "deployment_state_write_failed");
        assert!(
            failed.message.starts_with(&format!(
                "sentinel_one deleted the rule for {UUID} on tenant \"lab\", but the deployment \
                 state could not be updated ("
            )),
            "{failed}"
        );
        assert!(
            failed
                .message
                .ends_with(&format!("{UUID}.json: read-only)")),
            "{failed}"
        );
    }

    /// The writes a pull request's run makes to the record beside its sends:
    /// each one the file system refuses is `deployment_state_write_failed`,
    /// says what is left to do, and leaves the record as it was.
    #[test]
    fn a_refused_record_write_says_what_was_not_moved() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let record = record_dir(ws).join(format!("{UUID}.json"));
        inflight_derived(&OsFs, ws, UUID, "splunk", " lab ", "Rule", &change(41)).unwrap();
        let before = std::fs::read_to_string(&record).unwrap();
        let failed = inflight_superseded(&Unwritable, ws, UUID, "splunk", " lab ").unwrap_err();
        assert_eq!(failed.code, "deployment_state_write_failed");
        for said in [
            &format!("splunk rule {UUID} is now at an address production deploys on tenant \"lab\"")
                as &str,
            "could not move its former address to duplicates",
            "read-only",
        ] {
            assert!(failed.message.contains(said), "{said}: {failed}");
        }
        assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    }

    /// A workspace whose record binds the tenant's Sysdig rule 50, in
    /// policies 1 and 2, for one change.
    fn bound_in_the_record() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let binding = sysdig("50", vec![1, 2]);
        let ended = OffTenant::default();
        inflight_sysdig(
            &OsFs,
            dir.path(),
            UUID,
            "lab",
            &binding,
            &ended,
            &change(41),
        )
        .unwrap();
        dir
    }

    /// The shard now binds *id* for the tenant.
    fn shard_binds(ws: &Path, id: &str) {
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard.set_sysdig("lab", &sysdig(id, vec![])).unwrap();
        shard.save(&OsFs).unwrap();
    }

    /// *failed* is a refused write that says each of *parts* and the system's
    /// error.
    fn said(failed: super::super::shard::StateError, parts: &[&str]) {
        assert_eq!(failed.code, "deployment_state_write_failed");
        for part in parts.iter().chain([&"read-only"]) {
            assert!(failed.message.contains(part), "{part}: {failed}");
        }
    }

    fn record_text(ws: &Path) -> String {
        std::fs::read_to_string(record_dir(ws).join(format!("{UUID}.json"))).unwrap()
    }

    /// The run settled a policy away, and the record still lists it.
    #[test]
    fn settled_policies_the_record_cannot_drop_are_said() {
        let dir = bound_in_the_record();
        let ws = dir.path();
        let before = record_text(ws);
        let failed = super::settle_joined(
            &Unwritable,
            ws,
            UUID,
            &["lab"],
            &sysdig("50", vec![1]),
            &OffTenant::default(),
        )
        .unwrap_err();
        said(failed, &["still lists policies that this run settled"]);
        assert_eq!(record_text(ws), before);
    }

    /// The run took the shard's rule back, and could not take its change off.
    #[test]
    fn a_change_the_record_cannot_release_is_said() {
        let dir = bound_in_the_record();
        let ws = dir.path();
        let before = record_text(ws);
        let failed = super::inflight_released(
            &Unwritable,
            ws,
            UUID,
            ("sysdig", " lab "),
            None,
            &change(41),
        )
        .unwrap_err();
        said(
            failed,
            &[
                "sysdig took back the rule the shard binds",
                "on tenant \"lab\", but the inflight id record could not be updated",
            ],
        );
        assert_eq!(record_text(ws), before);
    }

    /// The shard moved on to another rule, and the older binding still lists
    /// this change.
    #[test]
    fn an_older_binding_the_record_cannot_drop_is_said() {
        let dir = bound_in_the_record();
        let ws = dir.path();
        shard_binds(ws, "51");
        let before = record_text(ws);
        let failed = super::inflight_sysdig_used(
            &Unwritable,
            ws,
            UUID,
            "lab",
            &sysdig("51", vec![]),
            &OffTenant::default(),
            &change(41),
        )
        .unwrap_err();
        said(
            failed,
            &[
                "may still list this change against an older sysdig rule on tenant \"lab\"",
                "The next run of this change writes it again.",
            ],
        );
        assert_eq!(record_text(ws), before);
    }

    /// The run put the shard's rule in a policy the shard does not name.
    #[test]
    fn a_joined_policy_the_record_cannot_take_is_said() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        shard_binds(ws, "51");
        let failed = super::inflight_joined(&Unwritable, ws, UUID, " lab ", &sysdig("51", vec![7]))
            .unwrap_err();
        said(
            failed,
            &[
                &format!("sysdig holds rule 51 for {UUID} on tenant \"lab\" in policies [7]"),
                "The next run of this change writes it again.",
            ],
        );
        assert!(!record_dir(ws).join(format!("{UUID}.json")).exists());
    }
}
