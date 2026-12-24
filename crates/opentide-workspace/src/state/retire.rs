//! Verus: out of scope (rule 3): a finite table of decisions over one rule's record, held row by row by tests.
//!
//! What `opentide deploy retire-staging` does with one rule's inflight id
//! record (deployment-state "Closed without merging"). [`plan`] does no
//! I/O: the caller says which changes closed, which tenants accept
//! `RELEASE`, what the fetched default-branch tip deploys and who else binds
//! an id; it sends the deletes the plan asks for, and [`settle`] writes the
//! record each outcome leaves.
//!
//! 1. The closed changes leave every list. A change the record marks
//!    merged is never retired as closed, whatever the caller says of it
//!    ([`Plan::merged`]).
//! 2. A binding whose list is left empty is retired: after the ownership
//!    check and, on a tenant that accepts `RELEASE`, the `RELEASE`-tenant
//!    guard, its remote rule is deleted and the binding removed. A Sysdig
//!    binding whose `replaces` names a rule no shard and no other record
//!    binds retires that rule first (sysdig-1.1, "The inflight id record").
//! 3. Every `displaced` and `duplicates` id is retired the same way, a
//!    `displaced` one without the marker requirement.
//! 4. A delete that fails keeps the binding, its list the closed changes,
//!    and keeps a `displaced` or duplicate id where it was, for the next run;
//!    a check that fails leaves the rule and removes the binding.
//!
//! What the plan holds to, whatever the record:
//!
//! - Only a `displaced` id is deleted without the marker check: every other
//!   delete needs the rule's marker, or on a platform that keeps no id its
//!   own check ([`Retirement::marker_required`]).
//! - It never deletes the id the rule's shard binds on that platform and
//!   tenant, nor the rule a shard's Sysdig binding `replaces`. A Sysdig
//!   binding that replaces the shard's rule is deleted, since its id is the
//!   record's new rule (unless the tip deploys its name, `guarded`); its `replaces` keys are taken out of the binding the
//!   plan hands on, so a delete never reaches the shard's rule through them.
//! - A `displaced` or `duplicates` entry that names the id the record still
//!   binds on the same platform and tenant is left (and forgotten): the
//!   record's kept binding is never deleted through it. One that names a
//!   binding retired in the same run is retired with it, once.
//! - On a tenant that accepts `RELEASE`, every derived address, a binding or
//!   a duplicate alike, is checked against the fetched tip at cleanup time
//!   (deployment-state 1.26): an address production took since the record
//!   was written is left.
//! - There, a HarfangLab YARA file listed under `duplicates` is left too
//!   while the tip deploys the rule and no shard binds it on that tenant
//!   (harfanglab-1.0 1.25): production adopts it by its marker.
//! - The tip deploys a HarfangLab copy only when its block has the copy's
//!   kind (harfanglab-1.0 1.25): a kind mismatch is retired after the
//!   ownership check.
//! - A tip, ownership index or record that cannot be read is an error for
//!   the record (`staging_retire_failed`): nothing is planned, and the record
//!   stays as it was for the next run. It is never read as "nobody owns it".
//!
//! **Limitation.** The tip shows what production deploys from now on, not
//! what it left behind: a copy production deployed at an address the tip no
//! longer derives (a rule set `INERT`, a file deleted without `--prune`) is
//! not protected by the guard, as on any tenant that accepts both strategies.

use opentide_schema::platforms::PlatformId;
use serde_json::Value;

use super::inflight::{Change, DeploymentRecord};
use super::shard::{Shard, StateError};
use super::stores_ids;
use super::sysdig::{self, Recorded};

/// Where in the record an id to retire is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held {
    /// A binding (`platforms`) whose list the closed changes emptied.
    Binding,
    /// The rule a Sysdig binding's `replaces` names, which no shard and no
    /// other record binds: retired before the binding, which it does not
    /// outlive (a failure keeps the binding for the next run).
    Replaced,
    /// Under `displaced`: the shard it came from proved ownership, so the
    /// marker is not required.
    Displaced,
    /// Under `duplicates`.
    Duplicate,
}

/// Why an id is left on the tenant rather than deleted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Left {
    /// A shard (its binding, or the rule its Sysdig binding replaces), or
    /// another record's binding, `displaced` or `duplicates`, binds the id on
    /// that platform and tenant: not this record's to delete.
    OwnedElsewhere,
    /// The `RELEASE`-tenant guard: the default-branch tip deploys it there,
    /// so production owns it.
    Production,
    /// The tenant accepts `RELEASE` and the shard's Sysdig binding there still
    /// replaces a rule: production has not finished its own replacement, so
    /// any earlier rule of this one may be the one that runs (deployment-state
    /// 1.43). The entry is kept as it is, for a retire after production's.
    Unfinished,
}

/// What the plan does with one id.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// Delete it on the tenant, after the platform's own checks (the marker,
    /// unless [`Retirement::marker_required`] is false).
    Delete,
    /// Leave the rule; the record forgets the id, but for
    /// [`Left::Unfinished`].
    Leave(Left),
}

/// One id the record retires.
#[derive(Clone, Debug, PartialEq)]
pub struct Retirement {
    /// The platform (`sentinel_one`).
    pub platform: String,
    /// The tenant, as the record keys it.
    pub tenant: String,
    /// The platform's id (a derived platform's address).
    pub id: String,
    /// The binding as the record holds it: the id, or a Sysdig object
    /// without its `replaces`, `replaces_name` and `replaces_tuning` (the
    /// rule they name is a [`Held::Replaced`] retirement of its own, or the
    /// shard's, which retire never deletes).
    pub binding: Value,
    /// Where the record holds it.
    pub held: Held,
    /// Whether the remote rule must carry this rule's marker before it is
    /// deleted: every id but a `displaced` one.
    pub marker_required: bool,
    /// The closed changes that emptied a binding's list; empty otherwise.
    pub closed: Vec<Change>,
    /// What to do with it.
    pub action: Action,
    /// The rules the record's Sysdig entries of this id replace: one at most
    /// for each place that holds the id (its binding, `displaced`,
    /// `duplicates`). Each is retired before it, as a [`Held::Replaced`]
    /// retirement, or as the record's own `displaced` or `duplicates` entry
    /// when it lists that id, unless a shard or another record holds it.
    /// While one of those retires is kept for the next run, so is this
    /// entry ([`settle`]).
    pub replaces: Vec<String>,
}

/// What became of a retirement the caller acted on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Deleted on the tenant, or not found there.
    Deleted,
    /// Left on the tenant: planned so, or a check the caller made failed
    /// (the marker not this rule's, a vendor-managed rule).
    Left,
    /// The vendor refused the delete, or its answer did not read: kept for
    /// the next run (`staging_retire_failed`).
    Failed,
    /// The platform's connector cannot yet make the ownership check (no read
    /// by id, no marker check): the rule is left and the entry kept as it
    /// is, for a later retire once it can (deployment-state 1.27). Not a
    /// failed check, which forgets the binding, and not a failure: logged
    /// `staging_retired` as left, reason `ownership check not available`.
    Unavailable,
}

/// What [`plan`] makes of one record.
#[derive(Clone, Debug, PartialEq)]
pub struct Plan {
    /// The record with the closed changes taken out of every list that keeps
    /// another change; a binding to retire keeps its closed changes until
    /// [`settle`] knows whether its delete succeeded.
    pub record: DeploymentRecord,
    /// The ids to retire, an id once: the bindings (in the record's order),
    /// then `displaced`, then `duplicates`, but each after the retirement of
    /// the rule its Sysdig `replaces` names, deepest first in a chain.
    /// The caller acts on them in this order and gives [`settle`] one
    /// outcome each, in the same order: a retirement with no outcome (the run
    /// stopped before it) counts as [`Outcome::Failed`].
    pub retirements: Vec<Retirement>,
    /// The changes the caller reported closed that the record marks merged,
    /// by platform and tenant: kept, and for the caller to log.
    pub merged: Vec<(String, String, Change)>,
    /// The shard's Sysdig bindings by tenant: [`settle`] keeps the policies an
    /// entry it forgets names for a rule one of them binds.
    shard: serde_json::Map<String, Value>,
}

/// Which copy of a rule the tip would have to deploy to a tenant for the
/// `RELEASE`-tenant guard to protect it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TipCopy<'n> {
    /// The rule's block, whatever it holds: every platform but HarfangLab.
    Any,
    /// A HarfangLab `yara` block: the copy is a YARA file, so a tip whose
    /// block is a Sigma rule does not deploy it (harfanglab-1.0 1.25). A
    /// HarfangLab Sigma rule's address is asked through
    /// [`Facts::tip_derives`], which only a `sigma` block answers.
    YaraFile,
    /// A Sysdig rule of this name, or a tuning of the rule so named: the tip
    /// deploys it only when its block, not one to delete, is of that name and
    /// kind, since a rename makes another rule (deployment-state 1.39).
    SysdigRule {
        /// The name the copy has on the tenant.
        name: &'n str,
        /// Whether it is a tuning.
        tuning: bool,
    },
}

/// An answer [`plan`] asks for, or why it cannot be given.
pub type Answer = Result<bool, String>;

/// What [`plan`] is told. The tip is asked only about a tenant that accepts
/// `RELEASE`. Every answer is read at the fetched default-branch tip: its
/// shards and inflight records (the `shard` [`plan`] is given among them),
/// its rules, never the pull request's merge ref.
pub struct Facts<'f> {
    /// Whether a change closed without merging (given with `--change`, or so
    /// reported by the forge); a change merged into another base counts.
    pub closed: &'f dyn Fn(&Change) -> bool,
    /// Whether `(platform, tenant)` accepts `RELEASE`: a tenant whose
    /// configuration cannot be read is an error, never "no", which would
    /// turn the guard off.
    pub release_tenant: &'f dyn Fn(&str, &str) -> Answer,
    /// Whether the `RELEASE` guard reaches a copy on `(platform, tenant)`:
    /// the tenant accepts `RELEASE`, or a tenant of its backend does
    /// (deployment-state 1.45, "Tenants of one backend"). Only the guards
    /// ask it; a `PREVIEW`-only tenant's own prune asks
    /// [`Facts::release_tenant`].
    pub release_in_org: &'f dyn Fn(&str, &str) -> Answer,
    /// Whether the tip deploys this record's rule on `(platform, tenant)`: it
    /// holds the rule with a block whose status a `RELEASE` run deploys
    /// there, and the block is of the copy's kind. Asked of a copy while no
    /// shard binds the rule, a status that only disables it does not count:
    /// that run creates nothing (#4773). A caller answers `false`
    /// where the shard binds the rule to another id than the copy's, but for
    /// Sysdig, whose rules are told by name (deployment-state 1.48, #4678).
    pub tip_deploys: &'f dyn Fn(&str, &str, TipCopy<'_>) -> Answer,
    /// Whether the tip holds this record's rule with a block whose status a
    /// `PREVIEW` run routes to `(platform, tenant)`: asked only of a
    /// `PREVIEW`-only tenant, whose binding no open change lists (its own
    /// prune).
    pub tip_targets: &'f dyn Fn(&str, &str) -> Answer,
    /// Whether the tip holds this record's rule with a block that selects
    /// `(platform, tenant)`, whatever its status, or the tenant is no longer
    /// configured, so nothing can be deleted there: asked of a tenant that
    /// accepts `RELEASE`, whose binding only merged changes list and no
    /// shard binds.
    pub tip_has: &'f dyn Fn(&str, &str) -> Answer,
    /// Whether the tip deploys the address `(platform, tenant, address)` on a
    /// platform that keeps no id, whichever rule derives it.
    pub tip_derives: &'f dyn Fn(&str, &str, &str) -> Answer,
    /// Whether a shard, or another record's binding, `displaced` or
    /// `duplicates`, binds `(platform, tenant, id)`, at the tip.
    pub owned_elsewhere: &'f dyn Fn(&str, &str, &str) -> Answer,
}

/// The id of a binding as the record holds it: a bare id, or a Sysdig
/// object's `id`.
fn id_of(binding: &Value) -> &str {
    binding
        .as_str()
        .or_else(|| binding.get("id").and_then(Value::as_str))
        .unwrap_or_default()
}

/// A record's `displaced` or `duplicates`: platform to tenant to entries.
type Section = indexmap::IndexMap<String, indexmap::IndexMap<String, Vec<Value>>>;

/// The keys of a Sysdig binding that name the rule it replaces.
pub(super) const REPLACES: [&str; 3] = ["replaces", "replaces_name", "replaces_tuning"];

/// *binding* without the keys that name the rule it replaces.
pub(super) fn without_replaces(mut binding: Value) -> Value {
    if let Some(object) = binding.as_object_mut() {
        for key in REPLACES {
            object.remove(key);
        }
    }
    binding
}

/// Whether the record's `displaced` or `duplicates` on *tenant* names the
/// rule *id*: an entry of its own, or the rule a Sysdig entry replaces.
pub(super) fn lists_name(
    record: &DeploymentRecord,
    (platform, tenant, id): (&str, &str, &str),
) -> bool {
    [&record.displaced, &record.duplicates]
        .into_iter()
        .filter_map(|section| section.get(platform)?.get(tenant))
        .flatten()
        .any(|entry| {
            id_of(entry) == id || entry.get("replaces").and_then(Value::as_str) == Some(id)
        })
}

/// The rule a Sysdig binding *binding* replaces, as a binding of its own
/// (its `id`, no policies, since the record never knew them, and its `name`
/// and `tuning` when the binding gives them).
pub(super) fn replaced(binding: &Value) -> Option<(String, Value)> {
    let id = binding.get("replaces").and_then(Value::as_str)?.to_owned();
    let mut object = serde_json::Map::new();
    object.insert("id".to_owned(), Value::String(id.clone()));
    object.insert("policies".to_owned(), Value::Array(Vec::new()));
    for (from, to) in [("replaces_name", "name"), ("replaces_tuning", "tuning")] {
        if let Some(value) = binding.get(from) {
            object.insert(to.to_owned(), value.clone());
        }
    }
    Some((id, Value::Object(object)))
}

/// Whether the rule's shard holds *id* on *platform*'s *tenant*: its
/// binding, or the rule its Sysdig binding replaces (a rename production
/// has not retired yet).
pub(super) fn shard_holds(shard: &Shard, (platform, tenant, id): (&str, &str, &str)) -> bool {
    shard.get(platform, tenant) == Some(id)
        || (platform == sysdig::PLATFORM
            && shard
                .sysdig
                .get(tenant)
                .and_then(|binding| binding.get("replaces"))
                .and_then(Value::as_str)
                == Some(id))
}

/// Whether *id* on *platform* is a derived address: the platform keeps no
/// id. HarfangLab keeps one for a YARA file alone (deployment-state 1.24): its
/// binding is derived only when it is the rule's UUID, a Sigma rule's
/// address; an id HarfangLab gives takes the state-backed guard.
fn derived(record: &DeploymentRecord, platform: &str, id: &str) -> bool {
    if platform == PlatformId::Harfanglab.as_str() {
        return id == record.object_uuid;
    }
    !stores_ids(platform)
}

/// Whether the record goes on listing *retirement*, a Sysdig rule under
/// `duplicates` or `displaced`, which is then not retired, nor as the rule
/// another entry replaces (deployment-state 1.39):
///
/// - a production run is about to take it back ([`to_take_back`]): the
///   tenant accepts `RELEASE`, and the tip deploys its name. Deleted now, the
///   run that has just taken it would lose it; forgotten, a tuning, which
///   carries no marker, could never be taken;
/// - under `duplicates`, the shard binds it while the record binds another rule, which
///   *planned*, every retirement, does not hold: the list is how the fold
///   knows that binding is older than the shard's.
///
/// # Errors
///
/// `staging_retire_failed`: a fact cannot be told.
fn stays_listed(
    facts: &Facts<'_>,
    shard: &Shard,
    record: &DeploymentRecord,
    retirement: &Retirement,
    planned: &[Retirement],
) -> Result<bool, StateError> {
    let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
    let id = retirement.id.as_str();
    let lists = |section: &Section| {
        section
            .get(platform)
            .and_then(|tenants| tenants.get(tenant))
            .is_some_and(|list| list.iter().any(|entry| id_of(entry) == id))
    };
    let duplicate = lists(&record.duplicates);
    if platform != sysdig::PLATFORM
        || retirement.held == Held::Binding
        || !(duplicate || lists(&record.displaced))
    {
        return Ok(false);
    }
    if duplicate && shard.get(platform, tenant) == Some(id) {
        let bound = record.get(platform, tenant).filter(|bound| *bound != id);
        return Ok(bound.is_some_and(|bound| {
            !planned
                .iter()
                .any(|other| other.held == Held::Binding && at(other) == (platform, tenant, bound))
        }));
    }
    if !matches!(
        retirement.action,
        Action::Delete | Action::Leave(Left::Unfinished)
    ) {
        return Ok(false);
    }
    let Some((name, tuning)) = to_take_back(shard, record, tenant, id) else {
        return Ok(false);
    };
    let copy = TipCopy::SysdigRule {
        name: &name,
        tuning,
    };
    (facts.release_in_org)(platform, tenant)
        .and_then(|release| Ok(release && (facts.tip_deploys)(platform, tenant, copy)?))
        .map_err(|why| unread(record, (platform, tenant, id), why))
}

/// Where *retirement*'s id is: its platform, tenant and the id.
fn at(retirement: &Retirement) -> (&str, &str, &str) {
    (&retirement.platform, &retirement.tenant, &retirement.id)
}

/// The name of the Sysdig rule *id* the record lists under `duplicates` or
/// `displaced`, and whether it is a tuning, when a production run that deploys that name takes
/// it back: the record's binding does not have the name, the shard's rule not
/// the name and the kind (production would only update that one), and no other
/// entry both, of which the run could not tell it.
fn to_take_back(
    shard: &Shard,
    record: &DeploymentRecord,
    tenant: &str,
    id: &str,
) -> Option<(String, bool)> {
    let entries: Vec<_> = [&record.displaced, &record.duplicates]
        .into_iter()
        .filter_map(|section| section.get(sysdig::PLATFORM)?.get(tenant))
        .flatten()
        .filter_map(|entry| sysdig::read(entry).ok())
        .collect();
    let (_, listed) = entries.iter().find(|(held, _)| held == id)?;
    let (bound, shards) = (record.sysdig_binding(tenant), shard.sysdig_binding(tenant));
    let same = |other: &Recorded| other.name == listed.name && other.tuning == listed.tuning;
    let taken = bound.is_some_and(|bound| bound.recorded.name == listed.name)
        || shards.is_some_and(|shards| same(&shards.recorded))
        || (entries.iter()).any(|(held, other)| held != id && same(other));
    (!taken).then(|| (listed.name.clone(), listed.tuning))
}

/// Whether the `RELEASE`-tenant guard protects *id* on *platform*'s
/// *tenant*: for a derived address, when the tip deploys that address there
/// (for a binding and a duplicate alike); for an id the platform keeps, a
/// record binding or the rule a Sysdig binding replaces ([`Held::Replaced`]
/// for a binding), when the tip deploys the rule there (an empty shard does
/// not prove the rule a staging copy: production's write-back may be lost
/// or racing, and its copy carries the same marker). For a Sysdig rule beside
/// the one the shard binds, the tip must have that rule's name and kind, and
/// the record goes on listing it ([`list_guarded`]); one that replaces the
/// shard's own rule under the same name and kind is not guarded, since
/// production deploys the shard's id. A `displaced` or `duplicates` entry, and the rule it
/// replaces, is not guarded: the entry is the ownership proof, and
/// production deploys the shard's id, not this one (deployment-state 1.28).
///
/// A HarfangLab YARA file is protected only by a `yara` block at the tip
/// ([`TipCopy::YaraFile`], harfanglab-1.0 1.25). A recorded value that is the
/// rule's UUID is the address it names, a Sigma rule's, which only a `sigma`
/// block derives.
///
/// One exception (harfanglab-1.0 1.25): a HarfangLab `duplicates` entry that
/// is a YARA file's id is guarded as a binding is while no shard binds the
/// rule on that tenant. Production adopts a YARA file by its marker, so with
/// no shard binding the duplicate can be the file it binds.
fn guarded(
    facts: &Facts<'_>,
    shard: &Shard,
    record: &DeploymentRecord,
    (platform, tenant, id): (&str, &str, &str),
    held: Held,
) -> Answer {
    if !(facts.release_in_org)(platform, tenant)? {
        return Ok(false);
    }
    if derived(record, platform, id) {
        // A binding or a duplicate: these hold no `displaced`.
        return (facts.tip_derives)(platform, tenant, id);
    }
    // A HarfangLab id that is not derived is a YARA file's.
    let copy = if platform == PlatformId::Harfanglab.as_str() {
        TipCopy::YaraFile
    } else {
        TipCopy::Any
    };
    if held == Held::Duplicate
        && platform == PlatformId::Harfanglab.as_str()
        && shard.get(platform, tenant).is_none()
    {
        return (facts.tip_deploys)(platform, tenant, copy);
    }
    if held != Held::Binding && held != Held::Replaced {
        return Ok(false);
    }
    // The shard's rule created again under its own name and kind: the tip's
    // name says nothing of the copy, and production deploys the shard's id.
    if held == Held::Binding
        && platform == sysdig::PLATFORM
        && let Some(recorded) = record.sysdig_binding(tenant).map(|bound| bound.recorded)
        && let Some(old) = &recorded.replaces
        && shard.get(platform, tenant) == Some(old.id.as_str())
        && old.name == recorded.name
        && old.tuning == recorded.tuning
    {
        return Ok(false);
    }
    // Production deploys the rule the shard binds, so this one is its own only
    // when the tip has its name: a run that has just adopted it and not
    // written the shard back (deployment-state 1.39).
    if platform == sysdig::PLATFORM
        && shard.get(platform, tenant).is_some_and(|bound| bound != id)
        && let Some((name, tuning)) = held_name(record, tenant, id)
    {
        let copy = TipCopy::SysdigRule {
            name: &name,
            tuning,
        };
        return (facts.tip_deploys)(platform, tenant, copy);
    }
    (facts.tip_deploys)(platform, tenant, copy)
}

/// The name the record's Sysdig binding on *tenant* gives the rule *id*, its
/// own or the one it replaces, and whether that is a tuning.
fn held_name(record: &DeploymentRecord, tenant: &str, id: &str) -> Option<(String, bool)> {
    let binding = record.sysdig_binding(tenant)?;
    if binding.id == id {
        return Some((binding.recorded.name, binding.recorded.tuning));
    }
    let replaced = binding.recorded.replaces.filter(|old| old.id == id)?;
    Some((replaced.name, replaced.tuning))
}

/// Whether a binding of *platform*'s *tenant* that only merged changes hold
/// is pruned: the tenant accepts only `PREVIEW`, and the tip holds no block of
/// the rule a `PREVIEW` run routes there. A tenant that accepts `RELEASE`
/// keeps it for the fold, which takes it, unless the tip does not have the
/// rule for the tenant and no shard binds one: its change took the rule back
/// before it merged, and no push will ever move it (deployment-state 1.47).
fn pruned(facts: &Facts<'_>, shard: &Shard, platform: &str, tenant: &str) -> Answer {
    if (facts.release_tenant)(platform, tenant)? {
        return Ok(shard.get(platform, tenant).is_none() && !(facts.tip_has)(platform, tenant)?);
    }
    Ok(!(facts.tip_targets)(platform, tenant)?)
}

/// Adds *retirement* to *retirements*. An id the record holds twice is retired
/// once, for the first place, and waits for the rule each place says it
/// replaces (#4753).
fn add(retirements: &mut Vec<Retirement>, retirement: Retirement) {
    let Some(first) = retirements
        .iter_mut()
        .find(|first| at(first) == at(&retirement))
    else {
        retirements.push(retirement);
        return;
    };
    for replaces in retirement.replaces {
        if !first.replaces.contains(&replaces) {
            first.replaces.push(replaces);
        }
    }
}

/// Plans the retire of *record*, the inflight id record of the rule whose
/// shard is *shard*, as *facts* say. *shard* is the rule's shard at the
/// fetched default-branch tip, as every fact is.
///
/// # Errors
///
/// *record* is one [`DeploymentRecord::validate`] refuses, *shard* is
/// another rule's (`deployment_state_uuid_mismatch`), or a fact *facts*
/// cannot give (`staging_retire_failed`): the record is then kept whole.
pub fn plan(
    record: &DeploymentRecord,
    shard: &Shard,
    facts: &Facts<'_>,
) -> Result<Plan, StateError> {
    record.validate()?;
    if record.object_uuid != shard.object_uuid {
        return Err(StateError::new(
            "deployment_state_uuid_mismatch",
            format!(
                "{} is the record of rule {}, and {} the shard of rule {}",
                record.path.display(),
                record.object_uuid,
                shard.path.display(),
                shard.object_uuid
            ),
        ));
    }
    let mut next = record.clone();
    let mut retirements = Vec::new();
    let mut merged = Vec::new();
    for (platform, tenants) in &record.changes {
        for (tenant, list) in tenants {
            let (closed, kept): (Vec<Change>, Vec<Change>) = list
                .iter()
                .cloned()
                .partition(|change| !change.merged && (facts.closed)(change));
            merged.extend(
                list.iter()
                    .filter(|change| change.merged && (facts.closed)(change))
                    .map(|change| (platform.clone(), tenant.clone(), change.clone())),
            );
            // The tenant's own prune (deployment-state, "Closed without
            // merging", step 5): a binding only merged changes hold, whose
            // rule the tip no longer routes there, or does not have.
            let id = record.get(platform, tenant).unwrap_or_default();
            let pruned = !kept.is_empty()
                && kept.iter().all(|change| change.merged)
                && pruned(facts, shard, platform, tenant)
                    .map_err(|why| unread(record, (platform, tenant, id), why))?;
            if closed.is_empty() && !pruned {
                continue;
            }
            let closed = if pruned { list.clone() } else { closed };
            if !kept.is_empty() && !pruned {
                if let Some(held) = next
                    .changes
                    .get_mut(platform)
                    .and_then(|tenants| tenants.get_mut(tenant))
                {
                    *held = kept;
                }
                continue;
            }
            let Some(id) = record.get(platform, tenant).map(str::to_owned) else {
                continue;
            };
            let binding = record
                .binding_json(platform, tenant, &id)
                .map_err(|error| unread(record, (platform, tenant, &id), error.to_string()))?;
            let place = (platform.as_str(), tenant.as_str());
            replaced_retirement(facts, shard, record, place, &binding, Held::Binding)?
                .into_iter()
                .for_each(|retirement| add(&mut retirements, retirement));
            let action = action(facts, shard, record, (platform, tenant, &id), Held::Binding)?;
            let replaces = replaced(&binding).map(|(replaces, _)| replaces);
            let replaces = replaces.into_iter().collect();
            add(
                &mut retirements,
                Retirement {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    id,
                    binding: without_replaces(binding),
                    held: Held::Binding,
                    marker_required: true,
                    closed,
                    action,
                    replaces,
                },
            );
        }
    }
    let lists = listed(facts, shard, record)?.into_iter();
    lists.for_each(|retirement| add(&mut retirements, retirement));
    let mut retirements = without_staying(facts, shard, record, retirements)?;
    list_guarded(shard, &mut next, &mut retirements)?;
    Ok(Plan {
        record: next,
        retirements: replaced_first(retirements),
        merged,
        shard: shard.sysdig.clone(),
    })
}

/// Takes out of *record* the `joined` entries of rules that neither *shard*
/// (its Sysdig bindings, by tenant) nor the record names any more: each was
/// deleted, which took it out of every policy that held it.
fn keep_live_joined(
    shard: &serde_json::Map<String, Value>,
    record: &mut DeploymentRecord,
) -> Result<(), StateError> {
    let tenants = record.joined.get(sysdig::PLATFORM).cloned();
    for (tenant, entries) in tenants.unwrap_or_default() {
        let kept = (entries.into_iter())
            .filter(|entry| named(shard, record, id_of(entry)))
            .collect();
        record.set_joined(&tenant, kept)?;
    }
    Ok(())
}

/// Whether *shard* (its Sysdig bindings, by tenant) binds the rule *id* or
/// still replaces it, or *record* names it.
fn named(shard: &serde_json::Map<String, Value>, record: &DeploymentRecord, id: &str) -> bool {
    shard.values().any(|bound| sysdig::names(bound, id)) || record.names_sysdig(id)
}

/// *retirements* without the listed ids a production run is about to take
/// back ([`stays_listed`]).
fn without_staying(
    facts: &Facts<'_>,
    shard: &Shard,
    record: &DeploymentRecord,
    mut retirements: Vec<Retirement>,
) -> Result<Vec<Retirement>, StateError> {
    let mut stays = Vec::with_capacity(retirements.len());
    for retirement in &retirements {
        stays.push(stays_listed(
            facts,
            shard,
            record,
            retirement,
            &retirements,
        )?);
    }
    let mut stays = stays.into_iter();
    retirements.retain(|_| !stays.next().unwrap_or_default());
    Ok(retirements)
}

/// Moves from *retirements* to the `duplicates` of *next* each Sysdig rule
/// the guard leaves to production and the shard does not bind (the binding's,
/// or the rule it replaces): forgotten, a rule production has not taken, or
/// deploys under another name, would be named nowhere, and a tuning, which
/// carries no marker, could never be taken. Listed, production takes it back, or a later cleanup deletes it
/// (deployment-state 1.39). The rule a moved binding replaces, retired in
/// this run, is listed until it is.
fn list_guarded(
    shard: &Shard,
    next: &mut DeploymentRecord,
    retirements: &mut Vec<Retirement>,
) -> Result<(), StateError> {
    let guarded = |retirement: &Retirement| {
        let (platform, tenant, id) = at(retirement);
        platform == sysdig::PLATFORM
            && matches!(retirement.held, Held::Binding | Held::Replaced)
            && retirement.action == Action::Leave(Left::Production)
            && shard.get(platform, tenant) != Some(id)
    };
    let (moved, rest): (Vec<_>, Vec<_>) = retirements.drain(..).partition(guarded);
    for retirement in &moved {
        let (platform, tenant, _) = at(retirement);
        let mut list = next
            .duplicates
            .get(platform)
            .and_then(|tenants| tenants.get(tenant))
            .cloned()
            .unwrap_or_default();
        let pending = rest.iter().filter(|other| {
            other.held == Held::Replaced
                && (other.platform.as_str(), other.tenant.as_str()) == (platform, tenant)
                && retirement.replaces.contains(&other.id)
        });
        for entry in std::iter::once(retirement).chain(pending) {
            if let Err(at) = list.binary_search_by(|item| id_of(item).cmp(&entry.id)) {
                list.insert(at, entry.binding.clone());
            }
        }
        if retirement.held == Held::Binding {
            next.unbind(platform, tenant);
        }
        next.set_duplicates(platform, tenant, list)?;
    }
    *retirements = rest;
    Ok(())
}

/// *retirements* in their order, but each after the retirement of the rule
/// it replaces on the same platform and tenant (deepest first in a chain); a
/// cycle, which the record cannot prove, keeps the order it met.
fn replaced_first(retirements: Vec<Retirement>) -> Vec<Retirement> {
    fn visit(at: usize, retirements: &[Retirement], state: &mut [u8], order: &mut Vec<usize>) {
        if state[at] != 0 {
            return;
        }
        state[at] = 1;
        let retirement = &retirements[at];
        for replaces in &retirement.replaces {
            if let Some(first) = retirements.iter().position(|other| {
                other.platform == retirement.platform
                    && other.tenant == retirement.tenant
                    && other.id == *replaces
            }) {
                visit(first, retirements, state, order);
            }
        }
        state[at] = 2;
        order.push(at);
    }
    let mut state = vec![0_u8; retirements.len()];
    let mut order = Vec::with_capacity(retirements.len());
    for at in 0..retirements.len() {
        visit(at, &retirements, &mut state, &mut order);
    }
    let mut slots: Vec<Option<Retirement>> = retirements.into_iter().map(Some).collect();
    order
        .into_iter()
        .filter_map(|at| slots.get_mut(at).and_then(Option::take))
        .collect()
}

/// The retirements of the record's `displaced` and `duplicates` entries, in
/// that order, each after the rule a Sysdig entry replaces (a shard binding
/// the fold displaced mid-rename): its marker check as the entry's.
///
/// # Errors
///
/// `staging_retire_failed`: a fact cannot be told.
fn listed(
    facts: &Facts<'_>,
    shard: &Shard,
    record: &DeploymentRecord,
) -> Result<Vec<Retirement>, StateError> {
    let mut out = Vec::new();
    for (held, section) in [
        (Held::Displaced, &record.displaced),
        (Held::Duplicate, &record.duplicates),
    ] {
        for (platform, tenants) in section {
            for (tenant, list) in tenants {
                for binding in list {
                    let id = id_of(binding).to_owned();
                    let marker_required = held != Held::Displaced;
                    if let Some(retirement) = replaced_retirement(
                        facts,
                        shard,
                        record,
                        (platform, tenant),
                        binding,
                        held,
                    )? {
                        out.push(retirement);
                    }
                    let action = action(facts, shard, record, (platform, tenant, &id), held)?;
                    out.push(Retirement {
                        platform: platform.clone(),
                        tenant: tenant.clone(),
                        id,
                        binding: without_replaces(binding.clone()),
                        held,
                        marker_required,
                        closed: Vec::new(),
                        action,
                        replaces: replaced(binding)
                            .map(|(replaces, _)| replaces)
                            .into_iter()
                            .collect(),
                    });
                }
            }
        }
    }
    Ok(out)
}

/// `staging_retire_failed` for *id* on *platform*'s *tenant* of *record*:
/// *why* a fact could not be told.
fn unread(
    record: &DeploymentRecord,
    (platform, tenant, id): (&str, &str, &str),
    why: String,
) -> StateError {
    StateError::new(
        "staging_retire_failed",
        format!(
            "{} {platform} on {tenant}, {id}: {why}",
            record.path.display()
        ),
    )
}

/// The retirement of the rule the Sysdig *binding* (held as *source*,
/// retired on *tenant*) replaces, when no shard, no other record and not
/// the record's own binding holds it, and the record does not list it under
/// `displaced` or `duplicates` (that entry retires it, with what it
/// replaces in turn): deleted first, with the source's marker check (none
/// for a `displaced` entry), and, for a binding's, unless the
/// `RELEASE`-tenant guard leaves it (sysdig-1.1, "The inflight id record").
///
/// # Errors
///
/// `staging_retire_failed`: who owns it cannot be told.
fn replaced_retirement(
    facts: &Facts<'_>,
    shard: &Shard,
    record: &DeploymentRecord,
    (platform, tenant): (&str, &str),
    binding: &Value,
    source: Held,
) -> Result<Option<Retirement>, StateError> {
    let Some((replaces, former)) = replaced(binding) else {
        return Ok(None);
    };
    let listed = |section: &Section| {
        section
            .get(platform)
            .and_then(|tenants| tenants.get(tenant))
            .is_some_and(|list| list.iter().any(|item| id_of(item) == replaces))
    };
    if listed(&record.displaced) || listed(&record.duplicates) {
        return Ok(None);
    }
    // The guard covers the rule a binding replaces only: a listed entry is
    // its own ownership proof.
    let guard_as = if source == Held::Binding {
        Held::Replaced
    } else {
        source
    };
    let action = action(
        facts,
        shard,
        record,
        (platform, tenant, &replaces),
        guard_as,
    )?;
    if action == Action::Leave(Left::OwnedElsewhere) {
        return Ok(None);
    }
    Ok(Some(Retirement {
        platform: platform.to_owned(),
        tenant: tenant.to_owned(),
        id: replaces,
        binding: former,
        held: Held::Replaced,
        marker_required: source != Held::Displaced,
        closed: Vec::new(),
        action,
        replaces: Vec::new(),
    }))
}

/// The ownership check, then the `RELEASE`-tenant guard. An entry other
/// than the binding that names the record's own binding there is left:
/// retired with its binding when its list emptied (the entry is then skipped
/// as seen), else kept, and never deleted through the entry.
///
/// # Errors
///
/// `staging_retire_failed`: who owns the id, or whether the tip deploys it,
/// cannot be told.
fn action(
    facts: &Facts<'_>,
    shard: &Shard,
    record: &DeploymentRecord,
    (platform, tenant, id): (&str, &str, &str),
    held: Held,
) -> Result<Action, StateError> {
    Ok(
        if (held != Held::Binding && record.get(platform, tenant) == Some(id))
            || shard_holds(shard, (platform, tenant, id))
            || (facts.owned_elsewhere)(platform, tenant, id)
                .map_err(|why| unread(record, (platform, tenant, id), why))?
        {
            Action::Leave(Left::OwnedElsewhere)
        } else if guarded(facts, shard, record, (platform, tenant, id), held)
            .map_err(|why| unread(record, (platform, tenant, id), why))?
        {
            Action::Leave(Left::Production)
        } else if platform == sysdig::PLATFORM
            && shard
                .sysdig
                .get(tenant)
                .is_some_and(|bound| replaced(bound).is_some())
            && (facts.release_in_org)(platform, tenant)
                .map_err(|why| unread(record, (platform, tenant, id), why))?
        {
            Action::Leave(Left::Unfinished)
        } else {
            Action::Delete
        },
    )
}

/// *list* without *id*.
fn without(list: &[Value], id: &str) -> Vec<Value> {
    list.iter()
        .filter(|item| id_of(item) != id)
        .cloned()
        .collect()
}

/// The record *plan* leaves once each of its retirements came out as
/// *outcomes* says (in the plan's order; a retirement with no outcome, one
/// the run did not reach, is kept as a failed one): a deleted or left id is
/// forgotten wherever the record holds it on that platform and tenant (its
/// binding, `displaced`, `duplicates`); a failed one, or one whose platform
/// cannot yet check it, is kept for the next run, and so is the binding or
/// entry whose replaced rule it is. The caller saves the record, which deletes a
/// record left holding nothing.
///
/// # Errors
///
/// A list the record refuses to hold (it cannot happen for a record
/// [`plan`] read).
pub fn settle(plan: &Plan, outcomes: &[Outcome]) -> Result<DeploymentRecord, StateError> {
    let outcome_of = |at: usize, retirement: &Retirement| match retirement.action {
        Action::Leave(Left::Unfinished) => Outcome::Unavailable,
        Action::Leave(_) => Outcome::Left,
        Action::Delete => outcomes.get(at).copied().unwrap_or(Outcome::Failed),
    };
    let kept = |outcome: Outcome| matches!(outcome, Outcome::Failed | Outcome::Unavailable);
    // In plan order, which puts the rule an entry replaces first: an entry
    // is kept when its own retire is, or the retire of the rule it replaces
    // was kept (down a whole chain).
    let mut kept_ids: std::collections::HashSet<(&str, &str, &str)> =
        std::collections::HashSet::new();
    let mut record = plan.record.clone();
    for (at, retirement) in plan.retirements.iter().enumerate() {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let replacement_kept = retirement
            .replaces
            .iter()
            .any(|replaces| kept_ids.contains(&(platform, tenant, replaces.as_str())));
        if kept(outcome_of(at, retirement)) || replacement_kept {
            kept_ids.insert((platform, tenant, retirement.id.as_str()));
            continue;
        }
        if retirement.held == Held::Binding {
            record.unbind(platform, tenant);
        }
        if let Some(list) = record.displaced.get(platform).and_then(|t| t.get(tenant)) {
            let list = without(list, &retirement.id);
            record.set_displaced(platform, tenant, list)?;
        }
        if let Some(list) = record.duplicates.get(platform).and_then(|t| t.get(tenant)) {
            let list = without(list, &retirement.id);
            record.set_duplicates(platform, tenant, list)?;
        }
        // Left on the tenant as the rule another entry names: that one takes
        // over the policies it does not know of (#4780).
        if platform == sysdig::PLATFORM
            && retirement.action == Action::Leave(Left::OwnedElsewhere)
            && named(&plan.shard, &record, &retirement.id)
            && let Ok((id, recorded)) = sysdig::read(&retirement.binding)
        {
            record.keep_joined(tenant, (&id, &recorded), &plan.shard)?;
        }
    }
    keep_live_joined(&plan.shard, &mut record)?;
    Ok(record)
}

#[cfg(test)]
#[path = "retire_tests.rs"]
mod tests;
