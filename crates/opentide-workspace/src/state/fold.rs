//! Verus: out of scope (rule 3): a finite table of decisions over one rule's record, held row by row by tests.
//!
//! The fold of one rule's inflight id record into its deployment shard
//! (deployment-state "On merge (fold)"). [`fold`] does no I/O: the caller
//! loads the record and the shard, answers what the forge and the
//! configuration say, and writes what changed.

use opentide_schema::platforms::PlatformId;
use std::path::Path;

use indexmap::IndexMap;
use serde_json::Value;

use super::inflight::{Change, DeploymentRecord, Forge, compare_instants};
use super::retire::{REPLACES, lists_name, replaced, shard_holds, without_replaces};
use super::shard::{ExternalId, Shard, StateError};
use super::stores_ids;
use super::sysdig::{self, SysdigBinding};

/// What the forge says of a change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Merged {
    /// Merged into the default branch.
    MergedIntoDefault,
    /// Still open.
    Open,
    /// Closed without merging, or merged into another base.
    Closed,
    /// The forge was not asked: the version fallback decides.
    Unknown,
}

/// A copy of the record's rule that [`fold`] asks whether production (the
/// workspace a push deploys) deploys to a tenant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProductionCopy<'n> {
    /// This address, whichever rule derives it, on a platform that keeps no
    /// id.
    Address(&'n str),
    /// The record's rule as a Sysdig rule of this name, or as a tuning of the
    /// rule so named: a rename makes another rule, so production deploys the
    /// copy only under its name and as its kind (deployment-state 1.42).
    SysdigRule {
        /// The name the copy has on the tenant.
        name: &'n str,
        /// Whether it is a tuning.
        tuning: bool,
    },
    /// The record's rule, on a platform that keeps ids: whether production
    /// holds it with a block for the platform that selects the tenant,
    /// whatever its status (deployment-state 1.47).
    Rule,
}

/// What became of one binding of the record.
#[derive(Clone, Debug, PartialEq)]
pub enum Outcome {
    /// Written to the shard, which had no binding there.
    Moved,
    /// The shard already held the same id; the record's copy is removed.
    Confirmed,
    /// Written over the shard's binding, which is now under the record's
    /// `displaced`: that former binding (a bare id, or a Sysdig object).
    Displaced(Value),
    /// Not allowed to replace the shard's binding without the forge, a Sysdig
    /// rule production does not deploy under its name there, or a derived
    /// address production does not derive there: the record's binding, now
    /// under `duplicates`.
    Duplicate(Value),
    /// A derived address on a `RELEASE` tenant that production derives
    /// there too: removed, the copy is production's.
    Dropped,
    /// Stays in the record: no merged change holds it, its tenant is
    /// `PREVIEW`-only, production does not have the rule for the tenant, or it
    /// is a Sysdig rule production does not deploy that other changes still
    /// hold, or one whose rule cannot be read.
    Kept,
    /// Every change that held it is closed: it stays, its changes unmerged,
    /// for `retire-staging` to delete.
    Abandoned,
}

/// What the fold did with one binding.
#[derive(Clone, Debug, PartialEq)]
pub struct FoldedBinding {
    /// The platform.
    pub platform: String,
    /// The tenant.
    pub tenant: String,
    /// What became of the binding.
    pub outcome: Outcome,
    /// The rule the shard's former Sysdig binding was replacing, listed under
    /// `duplicates` because the binding moved there no longer names it.
    pub unfinished: Option<Value>,
    /// The closed changes taken out of its list.
    pub closed: Vec<(Forge, u64)>,
}

/// What [`fold`] did, one entry per binding the record held.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Folded {
    /// Each binding, in the record's order.
    pub bindings: Vec<FoldedBinding>,
}

/// A binding's list after step 1.
pub(super) struct Marked {
    pub(super) list: Vec<Change>,
    pub(super) closed: Vec<(Forge, u64)>,
    /// Whether the forge itself reports one of the list's changes merged.
    pub(super) confirmed: bool,
    /// Whether every change of the list was closed.
    pub(super) abandoned: bool,
}

/// Step 1 for one list: each change marked merged or not, the closed ones
/// taken out unless that would leave none (the record holds no empty list).
pub(super) fn mark(
    list: &[Change],
    ask: &dyn Fn(&Change) -> Merged,
    tip_version: Option<u64>,
) -> Marked {
    let mut held = Vec::with_capacity(list.len());
    let mut closed = Vec::new();
    let mut confirmed = false;
    for change in list {
        let mut change = change.clone();
        match ask(&change) {
            Merged::MergedIntoDefault => {
                change.merged = true;
                confirmed = true;
            }
            Merged::Open => change.merged = false,
            Merged::Unknown => {
                change.merged |= tip_version
                    .zip(change.version)
                    .is_some_and(|(tip, version)| tip >= version);
            }
            Merged::Closed => {
                change.merged = false;
                closed.push(change);
                continue;
            }
        }
        held.push(change);
    }
    let abandoned = held.is_empty();
    let (list, closed) = if abandoned {
        (closed, Vec::new())
    } else {
        (held, closed)
    };
    Marked {
        list,
        closed: closed.iter().map(|c| (c.forge, c.number)).collect(),
        confirmed,
        abandoned,
    }
}

/// Of the merged changes, only the newest (the higher `version`, then the
/// later `recorded_at`) is kept, with every open one.
pub(super) fn keep_newest_merged(list: &mut Vec<Change>) {
    let newest = list
        .iter()
        .filter(|change| change.merged)
        .max_by(|a, b| {
            a.version
                .cmp(&b.version)
                .then_with(|| compare_instants(&a.recorded_at, &b.recorded_at))
        })
        .map(|change| (change.forge, change.number));
    list.retain(|change| !change.merged || Some((change.forge, change.number)) == newest);
}

/// The id of a binding as `displaced` and `duplicates` hold it.
pub(super) fn id_of(binding: &Value) -> &str {
    binding
        .as_str()
        .or_else(|| binding.get("id").and_then(Value::as_str))
        .unwrap_or_default()
}

/// *held*'s list for the tenant with *binding* added, sorted by id, one per
/// id: an entry already there for its id is kept, and takes the rule a
/// Sysdig *binding* replaces when it names none, which nothing else may name
/// (#4753).
fn with_binding(
    held: &IndexMap<String, IndexMap<String, Vec<Value>>>,
    platform: &str,
    tenant: &str,
    binding: Value,
) -> Vec<Value> {
    let mut list = held
        .get(platform)
        .and_then(|tenants| tenants.get(tenant))
        .cloned()
        .unwrap_or_default();
    match list.binary_search_by(|item| id_of(item).cmp(id_of(&binding))) {
        Err(at) => list.insert(at, binding),
        Ok(at) => {
            if let (Some(held), Some(new)) = (list[at].as_object_mut(), binding.as_object())
                && !held.contains_key("replaces")
            {
                for key in REPLACES {
                    if let Some(value) = new.get(key) {
                        held.insert(key.to_owned(), value.clone());
                    }
                }
            }
        }
    }
    list
}

/// *record* (as it was before [`fold`]) with each id *folded* displaced
/// added to its `displaced`, its bindings as they were: what is saved before
/// the shard, so that a shard written with the record's id never leaves the
/// id it replaced listed nowhere when the record's final save then fails.
/// The staging cleanup leaves an id the shard binds alone (`release_bound`
/// takes it out again at the next fold), so the intermediate state is safe
/// whichever later write fails. The rule a former binding was replacing
/// ([`FoldedBinding::unfinished`]) is added to its `duplicates` the same way.
/// `None` when neither happened.
///
/// # Errors
///
/// What `set_displaced` refuses: a tenant name that is blank or padded.
pub fn with_displaced(
    record: &DeploymentRecord,
    folded: &Folded,
) -> Result<Option<DeploymentRecord>, StateError> {
    let mut staged = None;
    for binding in &folded.bindings {
        if let Some(old) = &binding.unfinished {
            let next = staged.get_or_insert_with(|| record.clone());
            let (platform, tenant) = (&binding.platform, &binding.tenant);
            let list = with_binding(&next.duplicates, platform, tenant, old.clone());
            next.set_duplicates(platform, tenant, list)?;
        }
        let Outcome::Displaced(former) = &binding.outcome else {
            continue;
        };
        let next = staged.get_or_insert_with(|| record.clone());
        let list = with_binding(
            &next.displaced,
            &binding.platform,
            &binding.tenant,
            former.clone(),
        );
        next.set_displaced(&binding.platform, &binding.tenant, list)?;
    }
    Ok(staged)
}

/// *held*'s list for the tenant without *id*: what the shard now binds is
/// not retired with the record's `displaced` or `duplicates`.
fn without_id(
    held: &IndexMap<String, IndexMap<String, Vec<Value>>>,
    platform: &str,
    tenant: &str,
    id: &str,
) -> Option<Vec<Value>> {
    let list = held.get(platform)?.get(tenant)?;
    list.iter().any(|item| id_of(item) == id).then(|| {
        list.iter()
            .filter(|item| id_of(item) != id)
            .cloned()
            .collect()
    })
}

/// Keeps the policies that the record's binding, `displaced` and `duplicates`
/// name for the Sysdig rule *id* and the shard, which binds it now, does not (#4780).
fn keep_listed(
    record: &mut DeploymentRecord,
    shard: &Shard,
    platform: &str,
    tenant: &str,
    id: &str,
) -> Result<(), StateError> {
    if platform != sysdig::PLATFORM {
        return Ok(());
    }
    for (listed, recorded) in record.sysdig_known(tenant) {
        if listed == id {
            record.keep_joined(tenant, (id, &recorded), &shard.sysdig)?;
        }
    }
    Ok(())
}

/// Drops *id* from the record's `displaced` and `duplicates` on the tenant:
/// the shard binds it now, and the staging cleanup must not delete it. The
/// rule a Sysdig entry taken out was replacing is listed under `duplicates`
/// unless the shard or another entry names it (#4753).
fn release_bound(
    record: &mut DeploymentRecord,
    shard: &Shard,
    platform: &str,
    tenant: &str,
    id: &str,
) -> Result<(), StateError> {
    let pending: Vec<_> = [&record.displaced, &record.duplicates]
        .into_iter()
        .filter_map(|section| section.get(platform)?.get(tenant))
        .flatten()
        .filter(|entry| id_of(entry) == id)
        .filter_map(replaced)
        .collect();
    if let Some(list) = without_id(&record.displaced, platform, tenant, id) {
        record.set_displaced(platform, tenant, list)?;
    }
    if let Some(list) = without_id(&record.duplicates, platform, tenant, id) {
        record.set_duplicates(platform, tenant, list)?;
    }
    for pending in pending {
        list_unfinished(record, shard, platform, tenant, Some(pending))?;
    }
    Ok(())
}

fn binding_error(path: &Path, platform: &str, tenant: &str, problem: &str) -> StateError {
    StateError::shape(path, &format!("platforms.{platform}.{tenant} {problem}"))
}

/// Writes the record's binding into the shard.
fn write(
    record: &DeploymentRecord,
    shard: &mut Shard,
    platform: &str,
    tenant: &str,
    id: &str,
) -> Result<(), StateError> {
    if platform == sysdig::PLATFORM {
        let object = record.sysdig.get(tenant).unwrap_or(&Value::Null);
        let (held, recorded) = sysdig::read(object)
            .map_err(|problem| binding_error(&record.path, platform, tenant, &problem))?;
        shard.set_sysdig(tenant, &SysdigBinding::new(held, recorded))?;
    } else {
        shard.set(platform, tenant, &ExternalId::Text(id.to_owned()))?;
    }
    Ok(())
}

/// The id the record's Sysdig binding on *tenant* replaces, if any.
fn replaces<'r>(record: &'r DeploymentRecord, platform: &str, tenant: &str) -> Option<&'r str> {
    if platform != sysdig::PLATFORM {
        return None;
    }
    record.sysdig.get(tenant)?.get("replaces")?.as_str()
}

/// Whether the record lists *former*, the Sysdig rule the shard binds, under
/// `duplicates` (deployment-state 1.39): production took it back while a pull
/// request's run, which knew only the shard before, wrote the record's
/// binding, and the two were replayed together. That binding displaces
/// nothing. One under `displaced` says no such thing: a fold whose shard did
/// not save leaves the shard's own rule there, still to be displaced.
fn taken_back(record: &DeploymentRecord, platform: &str, tenant: &str, former: &str) -> bool {
    platform == sysdig::PLATFORM
        && without_id(&record.duplicates, platform, tenant, former).is_some()
}

/// Whether a merged binding of the record may take the place of the shard's
/// (deployment-state 1.42). A Sysdig one may only when production deploys the
/// rule under its name and kind: a change that took its rename back and
/// merged for its other changes left its copy in the record, and production
/// still runs the rule the shard binds. An id of another platform is the
/// rule's under any name. `None` when production's rule cannot be read.
fn is_productions(
    record: &DeploymentRecord,
    platform: &str,
    tenant: &str,
    production_deploys: &dyn Fn(&str, &str, ProductionCopy<'_>) -> Option<bool>,
) -> Option<bool> {
    if platform != sysdig::PLATFORM {
        return Some(true);
    }
    let Some(binding) = record.sysdig_binding(tenant) else {
        return Some(false);
    };
    let copy = ProductionCopy::SysdigRule {
        name: &binding.recorded.name,
        tuning: binding.recorded.tuning,
    };
    production_deploys(platform, tenant, copy)
}

/// Lists under the record's `duplicates` the rule its Sysdig binding on
/// *tenant* replaces, when the fold takes that binding out of the record
/// without writing it to the shard: the retire of that rule has not run, or
/// failed, and nothing else says it is on the tenant, unless the shard names
/// it, or `displaced` or `duplicates` lists it (deployment-state 1.39).
fn list_replaced(
    record: &mut DeploymentRecord,
    shard: &Shard,
    platform: &str,
    tenant: &str,
) -> Result<(), StateError> {
    let Some((old, entry)) = (platform == sysdig::PLATFORM)
        .then(|| record.sysdig.get(tenant).and_then(replaced))
        .flatten()
    else {
        return Ok(());
    };
    if shard_holds(shard, (platform, tenant, &old))
        || without_id(&record.displaced, platform, tenant, &old).is_some()
    {
        return Ok(());
    }
    let list = with_binding(&record.duplicates, platform, tenant, entry);
    record.set_duplicates(platform, tenant, list)
}

/// Takes the merged changes off the record's binding on *tenant* when others
/// still hold it, and says whether they do (deployment-state 1.42).
fn left_to_the_open(record: &mut DeploymentRecord, platform: &str, tenant: &str) -> bool {
    let Some(list) = record
        .changes
        .get_mut(platform)
        .and_then(|tenants| tenants.get_mut(tenant))
    else {
        return false;
    };
    if list.iter().all(|change| change.merged) {
        return false;
    }
    list.retain(|change| !change.merged);
    true
}

/// Writes the record's binding *id* over the shard's, *former*, which goes to
/// the record's `displaced`.
fn displace(
    record: &mut DeploymentRecord,
    shard: &mut Shard,
    (platform, tenant): (&str, &str),
    id: &str,
    former: &str,
) -> Result<Outcome, StateError> {
    let former = shard
        .binding_json(platform, tenant, former)
        .map_err(|error| binding_error(&shard.path, platform, tenant, &error.to_string()))?;
    write(record, shard, platform, tenant, id)?;
    let list = with_binding(&record.displaced, platform, tenant, former.clone());
    record.set_displaced(platform, tenant, list)?;
    Ok(Outcome::Displaced(former))
}

/// Keeps the shard's binding, *former*, and lists the record's, *id*, under
/// `duplicates`.
fn set_aside(
    record: &mut DeploymentRecord,
    shard: &Shard,
    (platform, tenant): (&str, &str),
    id: &str,
    former: &str,
) -> Result<Outcome, StateError> {
    let own = record
        .binding_json(platform, tenant, id)
        .map_err(|error| binding_error(&record.path, platform, tenant, &error.to_string()))?;
    // A duplicate is only deleted: a replacement it was making is not the
    // cleanup's to finish (deployment-state 1.25).
    let own = without_replaces(own);
    let list = with_binding(&record.duplicates, platform, tenant, own.clone());
    record.set_duplicates(platform, tenant, list)?;
    list_replaced(record, shard, platform, tenant)?;
    // The shard keeps it: a rule production took back, or one an unfinished
    // save had displaced.
    release_bound(record, shard, platform, tenant, former)?;
    Ok(Outcome::Duplicate(own))
}

/// Takes back the merged mark this fold gave a change of the binding on
/// *tenant*, *before* being its list as recorded: a change marked merged is
/// not asked of the forge again, and the push that decides must have the
/// forge's word to move the shard (deployment-state 1.44).
fn undecided(record: &mut DeploymentRecord, platform: &str, tenant: &str, before: &[Change]) {
    let list = record.changes.get_mut(platform);
    for change in list
        .and_then(|tenants| tenants.get_mut(tenant))
        .into_iter()
        .flatten()
    {
        change.merged &= before
            .iter()
            .any(|old| old.merged && (old.forge, old.number) == (change.forge, change.number));
    }
}

/// Lists under the record's `duplicates` *pending*, the rule the shard's
/// former Sysdig binding was replacing, once the record's took its place with
/// a `replaces` of its own: production had not retired it, and nothing else
/// names it now (deployment-state 1.43). The entry, `None` when the shard
/// still names the rule, or an entry of the record's lists does.
fn list_unfinished(
    record: &mut DeploymentRecord,
    shard: &Shard,
    platform: &str,
    tenant: &str,
    pending: Option<(String, Value)>,
) -> Result<Option<Value>, StateError> {
    let Some((old, entry)) = pending else {
        return Ok(None);
    };
    if shard_holds(shard, (platform, tenant, &old)) || lists_name(record, (platform, tenant, &old))
    {
        return Ok(None);
    }
    let list = with_binding(&record.duplicates, platform, tenant, entry.clone());
    record.set_duplicates(platform, tenant, list)?;
    Ok(Some(entry))
}

/// Step 2 for one binding a merged change holds, on a `RELEASE` tenant.
/// `None`, with nothing changed, when production's rule cannot be read.
fn into_shard(
    record: &mut DeploymentRecord,
    shard: &mut Shard,
    platform: &str,
    tenant: &str,
    confirmed: bool,
    production_deploys: &dyn Fn(&str, &str, ProductionCopy<'_>) -> Option<bool>,
) -> Result<Option<Outcome>, StateError> {
    let Some(id) = record.get(platform, tenant).map(str::to_owned) else {
        return Ok(Some(Outcome::Kept));
    };
    // A HarfangLab binding that is the rule's own uuid is a Sigma rule's derived address, never
    // an id the tenant gave a YARA file (deployment-state 1.24).
    let stored = stores_ids(platform)
        && !(platform == PlatformId::Harfanglab.as_str() && id == record.object_uuid);
    let outcome = if stored {
        match shard.get(platform, tenant).map(str::to_owned) {
            // The change took the rule back before it merged, or merged after
            // the commit this push deploys, or the rule's file does not read: in the shard, nothing would ever
            // delete the first. The record keeps both (deployment-state 1.47):
            // the push of the second moves it, and the staging cleanup, which
            // reads the tip, prunes the first.
            None if production_deploys(platform, tenant, ProductionCopy::Rule) != Some(true) => {
                return Ok(Some(Outcome::Kept));
            }
            None => {
                write(record, shard, platform, tenant, &id)?;
                Outcome::Moved
            }
            Some(former) if former == id => {
                list_replaced(record, shard, platform, tenant)?;
                Outcome::Confirmed
            }
            Some(former) => {
                let Some(productions) =
                    is_productions(record, platform, tenant, production_deploys)
                else {
                    return Ok(None);
                };
                // Production dropped the rename, and another change still
                // has the copy: it stays that change's.
                if !productions && left_to_the_open(record, platform, tenant) {
                    return Ok(Some(Outcome::Kept));
                }
                let takes_over = confirmed && productions;
                // A Sysdig replacement of the very rule the shard binds is
                // production's to finish (sysdig 1.21): the shard takes the
                // binding with its `replaces`, and the former rule is not
                // displaced, so the staging cleanup never deletes it as well.
                if takes_over && replaces(record, platform, tenant) == Some(&former) {
                    write(record, shard, platform, tenant, &id)?;
                    Outcome::Moved
                } else if takes_over && !taken_back(record, platform, tenant, &former) {
                    displace(record, shard, (platform, tenant), &id, &former)?
                } else {
                    set_aside(record, shard, (platform, tenant), &id, &former)?
                }
            }
        }
    } else if production_deploys(platform, tenant, ProductionCopy::Address(&id)) != Some(false) {
        // Production deploys the same address there: the copy is its own now.
        Outcome::Dropped
    } else {
        // Production does not: the copy is the change's, left for the
        // staging cleanup (deployment-state 1.25).
        let own = Value::String(id.clone());
        let list = with_binding(&record.duplicates, platform, tenant, own.clone());
        record.set_duplicates(platform, tenant, list)?;
        Outcome::Duplicate(own)
    };
    if matches!(
        outcome,
        Outcome::Moved | Outcome::Confirmed | Outcome::Displaced(_)
    ) {
        keep_listed(record, shard, platform, tenant, &id)?;
        release_bound(record, shard, platform, tenant, &id)?;
    }
    record.unbind(platform, tenant);
    Ok(Some(outcome))
}

/// Folds one rule's inflight id *record* into its *shard*.
///
/// *ask* says what the forge reports of a change; it is asked once for each
/// change of each binding, merged ones included, so a caller keeps the
/// answers. *`release_tenant`* says whether a `(platform, tenant)` accepts
/// `RELEASE`. *`tip_version`* is the rule's `metadata.version` on the default
/// branch tip, `None` when the tip does not hold the rule.
/// *`production_deploys`* says whether production (the workspace a push
/// deploys) deploys a copy to `(platform, tenant)`. A derived address of a
/// merged change that it does is dropped, production owns the copy; any other
/// moves to `duplicates` for the staging cleanup. A merged Sysdig binding
/// takes the place of the shard's only when production deploys the rule under
/// its name and kind; otherwise the shard keeps its own, and the record's
/// stays with the changes that did not merge, or moves to `duplicates` when
/// there is none. Where the shard binds nothing and production does not have
/// the rule for the tenant, the binding stays with all its changes: the push
/// that has the rule moves it, or the staging cleanup prunes it once the
/// default branch's tip does not have it. `None` is an answer that
/// cannot be read: an address, or a rule, then counts as production's, and a
/// Sysdig binding stays with all its changes for a later push to decide
/// (deployment-state 1.44), so that production's copy is never handed to the
/// cleanup.
///
/// A change counts as confirmed by the forge only when *ask* answers
/// [`Merged::MergedIntoDefault`] now: the record keeps no provenance for
/// `merged`, so a stored `merged: true` cannot be told apart from one the
/// version fallback set, and one the forge is not asked about never
/// displaces. If that leaves too many ids under `duplicates`, the remedy is
/// recording where `merged` came from (a spec erratum), not loosening this.
///
/// `displaced` and `duplicates` entries already there are left as they are,
/// but for the id the fold binds in the shard, which leaves them: the
/// staging cleanup deletes what they hold.
///
/// A binding whose changes were all closed keeps them (it is abandoned, not
/// emptied). A later fold the forge answers [`Merged::Unknown`] for them
/// marks one merged by the version fallback when the default branch tip
/// holds its `metadata.version` or a later one, and the binding then fills an
/// empty shard slot, though never displaces one.
///
/// Afterwards the caller saves the shard ([`Shard::save`]) and the record
/// ([`DeploymentRecord::save`], which deletes an empty one) where each
/// differs from what it loaded, and commits both together.
///
/// # Errors
///
/// *record* is one [`DeploymentRecord::validate`] refuses, *shard* is
/// another rule's (`deployment_state_uuid_mismatch`), or a binding cannot be
/// written; neither is changed then.
pub fn fold(
    record: &mut DeploymentRecord,
    shard: &mut Shard,
    ask: &dyn Fn(&Change) -> Merged,
    release_tenant: &dyn Fn(&str, &str) -> bool,
    tip_version: Option<u64>,
    production_deploys: &dyn Fn(&str, &str, ProductionCopy<'_>) -> Option<bool>,
) -> Result<Folded, StateError> {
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
    let mut next_shard = shard.clone();
    let mut folded = Folded::default();
    for (platform, tenants) in &record.changes {
        for (tenant, list) in tenants {
            let mut marked = mark(list, ask, tip_version);
            let release = release_tenant(platform, tenant);
            if !release {
                keep_newest_merged(&mut marked.list);
            }
            let merged = marked.list.iter().any(|change| change.merged);
            if let Some(held) = next
                .changes
                .get_mut(platform)
                .and_then(|tenants| tenants.get_mut(tenant))
            {
                *held = marked.list;
            }
            let pending = (platform == sysdig::PLATFORM)
                .then(|| next_shard.sysdig.get(tenant).and_then(replaced))
                .flatten();
            let outcome = if marked.abandoned {
                Outcome::Abandoned
            } else if release && merged {
                into_shard(
                    &mut next,
                    &mut next_shard,
                    platform,
                    tenant,
                    marked.confirmed,
                    production_deploys,
                )?
                .unwrap_or_else(|| {
                    undecided(&mut next, platform, tenant, list);
                    Outcome::Kept
                })
            } else {
                Outcome::Kept
            };
            // A displaced binding goes to `displaced` with its `replaces`,
            // which the cleanup retires first: listed only when the entry
            // already there for its id replaces another rule.
            let unfinished = if matches!(outcome, Outcome::Moved | Outcome::Displaced(_)) {
                list_unfinished(&mut next, &next_shard, platform, tenant, pending)?
            } else {
                None
            };
            folded.bindings.push(FoldedBinding {
                platform: platform.clone(),
                tenant: tenant.clone(),
                outcome,
                unfinished,
                closed: marked.closed,
            });
        }
    }
    *record = next;
    *shard = next_shard;
    Ok(folded)
}

/// What `--change-states` says of each change: the file the generated CI
/// job writes from the forge (`deploy`, `deploy retire-staging`). One
/// object per forge (`github`, `gitlab`, `azure`), each mapping a change's
/// number to `merged` (merged into the default branch), `open` or `closed`:
///
/// ```json
/// {"github": {"41": "merged", "7": "closed"}, "gitlab": {"12": "open"}}
/// ```
///
/// A change the file does not name is [`Merged::Unknown`]: the version
/// fallback decides, and it never displaces.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChangeStates(std::collections::BTreeMap<(Forge, u64), Merged>);

impl ChangeStates {
    /// Reads the file's *text*. Anything but the shape above is refused,
    /// with what is wrong and where: text that is not a JSON object, a forge
    /// opentide does not know, a number that is not a whole number from 1
    /// written in plain digits, or a state other than the three.
    ///
    /// # Errors
    ///
    /// The refusal, worded for the run's error.
    pub fn parse(text: &str) -> Result<Self, String> {
        let value: Unique =
            serde_json::from_str(text).map_err(|error| format!("it is not JSON ({error})"))?;
        let Value::Object(forges) = value.0 else {
            return Err("it is not a JSON object of forges".to_owned());
        };
        let mut states = std::collections::BTreeMap::new();
        for (name, changes) in forges {
            let forge = Forge::parse(&name).ok_or_else(|| {
                format!("`{name}` is not a forge (expected `github`, `gitlab` or `azure`)")
            })?;
            let Value::Object(changes) = changes else {
                return Err(format!("`{name}` is not an object of change numbers"));
            };
            for (number, state) in changes {
                let parsed = number
                    .parse::<u64>()
                    .ok()
                    .filter(|parsed| *parsed >= 1 && parsed.to_string() == number)
                    .ok_or_else(|| {
                        format!("`{name}.{number}` is not a change number (a whole number from 1)")
                    })?;
                let merged = match state.as_str() {
                    Some("merged") => Merged::MergedIntoDefault,
                    Some("open") => Merged::Open,
                    Some("closed") => Merged::Closed,
                    _ => {
                        return Err(format!(
                            "`{name}.{number}` is {state}, not `merged`, `open` or `closed`"
                        ));
                    }
                };
                states.insert((forge, parsed), merged);
            }
        }
        Ok(Self(states))
    }

    /// What the file says of *change*: [`Merged::Unknown`] when it does not
    /// name it.
    #[must_use]
    pub fn ask(&self, change: &Change) -> Merged {
        self.0
            .get(&(change.forge, change.number))
            .copied()
            .unwrap_or(Merged::Unknown)
    }
}

/// A JSON value read with every object's keys unique: a key written twice
/// is refused rather than read as its last value (`{"7": "open", "7":
/// "merged"}` would otherwise say merged).
struct Unique(Value);

impl<'de> serde::Deserialize<'de> for Unique {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(UniqueVisitor).map(Unique)
    }
}

/// [`Unique`]'s visitor: a value as `serde_json` reads it, each map's keys
/// checked as they come.
struct UniqueVisitor;

impl<'de> serde::de::Visitor<'de> for UniqueVisitor {
    type Value = Value;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a JSON value")
    }

    fn visit_bool<E>(self, value: bool) -> Result<Value, E> {
        Ok(Value::Bool(value))
    }

    fn visit_i64<E>(self, value: i64) -> Result<Value, E> {
        Ok(Value::from(value))
    }

    fn visit_u64<E>(self, value: u64) -> Result<Value, E> {
        Ok(Value::from(value))
    }

    fn visit_f64<E>(self, value: f64) -> Result<Value, E> {
        Ok(Value::from(value))
    }

    fn visit_str<E>(self, value: &str) -> Result<Value, E> {
        Ok(Value::String(value.to_owned()))
    }

    fn visit_string<E>(self, value: String) -> Result<Value, E> {
        Ok(Value::String(value))
    }

    fn visit_unit<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut items = Vec::new();
        while let Some(Unique(item)) = seq.next_element()? {
            items.push(item);
        }
        Ok(Value::Array(items))
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
        let mut object = serde_json::Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if object.contains_key(&key) {
                return Err(serde::de::Error::custom(format_args!(
                    "the key `{key}` is written twice"
                )));
            }
            let Unique(value) = map.next_value()?;
            object.insert(key, value);
        }
        Ok(Value::Object(object))
    }
}

#[cfg(test)]
#[path = "fold_tests.rs"]
mod tests;
