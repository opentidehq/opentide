//! Verus: out of scope (rule 3): a finite table of decisions over one rule's record, held row by row by tests.
//!
//! What `opentide deploy retire-staging` does with one rule's inflight id
//! record (deployment-state "Closed without merging"). [`plan`] does no
//! I/O: the caller says which changes closed, which tenants accept
//! `RELEASE`, what the fetched default-branch tip deploys and who else binds
//! an id; it sends the deletes the plan asks for, and [`settle`] writes the
//! record each outcome leaves.
//!
//! 1. The closed changes leave every list.
//! 2. A binding whose list is left empty is retired: after the ownership
//!    check and, on a tenant that accepts `RELEASE`, the `RELEASE`-tenant
//!    guard, its remote rule is deleted and the binding removed.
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
//!   tenant. A Sysdig binding that replaces the shard's rule is deleted,
//!   since its id is the record's new rule, never the shard's.
//! - On a tenant that accepts `RELEASE`, every derived address, a binding or
//!   a duplicate alike, is checked against the fetched tip at cleanup time
//!   (deployment-state 1.26): an address production took since the record
//!   was written is left.
//! - A tip, ownership index or record that cannot be read is an error for
//!   the record (`staging_retire_failed`): nothing is planned, and the record
//!   stays as it was for the next run. It is never read as "nobody owns it".
//!
//! **Limitation.** The tip shows what production deploys from now on, not
//! what it left behind: a copy production deployed at an address the tip no
//! longer derives (a rule set `INERT`, a file deleted without `--prune`) is
//! not protected by the guard, as on any tenant that accepts both strategies.

use serde_json::Value;

use super::inflight::{Change, DeploymentRecord};
use super::shard::{Shard, StateError};
use super::stores_ids;
use super::sysdig;

/// Where in the record an id to retire is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held {
    /// A binding (`platforms`) whose list the closed changes emptied.
    Binding,
    /// Under `displaced`: the shard it came from proved ownership, so the
    /// marker is not required.
    Displaced,
    /// Under `duplicates`.
    Duplicate,
}

/// Why an id is left on the tenant rather than deleted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Left {
    /// A shard, or another record's binding, `displaced` or `duplicates`,
    /// binds the id on that platform and tenant: not this record's to
    /// delete.
    OwnedElsewhere,
    /// The `RELEASE`-tenant guard: the default-branch tip deploys it there,
    /// so production owns it.
    Production,
}

/// What the plan does with one id.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// Delete it on the tenant, after the platform's own checks (the marker,
    /// unless [`Retirement::marker_required`] is false).
    Delete,
    /// Leave the rule; the record forgets the id.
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
    /// The binding as the record holds it: the id, or a Sysdig object. A
    /// Sysdig object's `replaces` is never acted on: the rule it names is the
    /// shard's, which retire never deletes; only this rule is.
    pub binding: Value,
    /// Where the record holds it.
    pub held: Held,
    /// Whether the remote rule must carry this rule's marker before it is
    /// deleted: every id but a `displaced` one.
    pub marker_required: bool,
    /// The closed changes that emptied a binding's list; empty for a
    /// `displaced` or duplicate id.
    pub closed: Vec<Change>,
    /// What to do with it.
    pub action: Action,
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
    /// The ids to retire, the bindings first (in the record's order), then
    /// `displaced`, then `duplicates`.
    pub retirements: Vec<Retirement>,
}

/// An answer [`plan`] asks for, or why it cannot be given.
pub type Answer = Result<bool, String>;

/// What [`plan`] is told. The tip is asked only about a tenant that accepts
/// `RELEASE`.
pub struct Facts<'f> {
    /// Whether a change closed without merging (given with `--change`, or so
    /// reported by the forge); a change merged into another base counts.
    pub closed: &'f dyn Fn(&Change) -> bool,
    /// Whether `(platform, tenant)` accepts `RELEASE`.
    pub release_tenant: &'f dyn Fn(&str, &str) -> bool,
    /// Whether the tip deploys this record's rule on `(platform, tenant)`: it
    /// holds the rule with a block whose status a `RELEASE` run deploys
    /// there.
    pub tip_deploys: &'f dyn Fn(&str, &str) -> Answer,
    /// Whether the tip deploys the address `(platform, tenant, address)` on a
    /// platform that keeps no id, whichever rule derives it.
    pub tip_derives: &'f dyn Fn(&str, &str, &str) -> Answer,
    /// Whether a shard, or another record's binding, `displaced` or
    /// `duplicates`, binds `(platform, tenant, id)`.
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

/// Whether the `RELEASE`-tenant guard protects *id* on *platform*'s
/// *tenant*: on a platform that keeps no id, when the tip deploys that
/// address there (for a binding and a duplicate alike); on one that keeps
/// ids, only a record binding, when the tip deploys the rule there, but for
/// a Sysdig binding that replaces the shard's own rule, since production
/// deploys the shard's id.
fn guarded(
    facts: &Facts<'_>,
    shard: &Shard,
    record: &DeploymentRecord,
    (platform, tenant, id): (&str, &str, &str),
    held: Held,
) -> Answer {
    if !(facts.release_tenant)(platform, tenant) {
        return Ok(false);
    }
    if !stores_ids(platform) {
        // A binding or a duplicate: these platforms hold no `displaced`.
        return (facts.tip_derives)(platform, tenant, id);
    }
    if held != Held::Binding {
        return Ok(false);
    }
    if platform == sysdig::PLATFORM {
        let replaces = record
            .sysdig
            .get(tenant)
            .and_then(|object| object.get("replaces"))
            .and_then(Value::as_str);
        if replaces.is_some() && replaces == shard.get(platform, tenant) {
            return Ok(false);
        }
    }
    (facts.tip_deploys)(platform, tenant)
}

/// Plans the retire of *record*, the inflight id record of the rule whose
/// shard is *shard*, as *facts* say.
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
    let mut seen = std::collections::HashSet::new();
    let mut add = |retirement: Retirement, retirements: &mut Vec<Retirement>| {
        let key = (
            retirement.platform.clone(),
            retirement.tenant.clone(),
            retirement.id.clone(),
        );
        if seen.insert(key) {
            retirements.push(retirement);
        }
    };
    for (platform, tenants) in &record.changes {
        for (tenant, list) in tenants {
            let (closed, kept): (Vec<Change>, Vec<Change>) = list
                .iter()
                .cloned()
                .partition(|change| (facts.closed)(change));
            if closed.is_empty() {
                continue;
            }
            if !kept.is_empty() {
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
                .unwrap_or_else(|_| Value::String(id.clone()));
            let action = action(facts, shard, record, (platform, tenant, &id), Held::Binding)?;
            add(
                Retirement {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    id,
                    binding,
                    held: Held::Binding,
                    marker_required: true,
                    closed,
                    action,
                },
                &mut retirements,
            );
        }
    }
    for (held, section) in [
        (Held::Displaced, &record.displaced),
        (Held::Duplicate, &record.duplicates),
    ] {
        for (platform, tenants) in section {
            for (tenant, list) in tenants {
                for binding in list {
                    let id = id_of(binding).to_owned();
                    let action = action(facts, shard, record, (platform, tenant, &id), held)?;
                    add(
                        Retirement {
                            platform: platform.clone(),
                            tenant: tenant.clone(),
                            id,
                            binding: binding.clone(),
                            held,
                            marker_required: held != Held::Displaced,
                            closed: Vec::new(),
                            action,
                        },
                        &mut retirements,
                    );
                }
            }
        }
    }
    Ok(Plan {
        record: next,
        retirements,
    })
}

/// The ownership check, then the `RELEASE`-tenant guard.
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
    let unread = |why: String| {
        StateError::new(
            "staging_retire_failed",
            format!(
                "{} {platform} on {tenant}, {id}: {why}",
                record.path.display()
            ),
        )
    };
    Ok(
        if shard.get(platform, tenant) == Some(id)
            || (facts.owned_elsewhere)(platform, tenant, id).map_err(unread)?
        {
            Action::Leave(Left::OwnedElsewhere)
        } else if guarded(facts, shard, record, (platform, tenant, id), held).map_err(unread)? {
            Action::Leave(Left::Production)
        } else {
            Action::Delete
        },
    )
}

/// The record *plan* leaves once each of its retirements came out as
/// *outcomes* says (in the plan's order; a retirement with no outcome, one
/// the run did not reach, is kept as a failed one): a deleted or left id is
/// forgotten, a failed one, or one whose platform cannot yet check it, kept
/// for the next run. The caller saves it, which
/// deletes a record left holding nothing.
///
/// # Errors
///
/// A list the record refuses to hold (it cannot happen for a record
/// [`plan`] read).
pub fn settle(plan: &Plan, outcomes: &[Outcome]) -> Result<DeploymentRecord, StateError> {
    let mut record = plan.record.clone();
    for (at, retirement) in plan.retirements.iter().enumerate() {
        let outcome = match retirement.action {
            Action::Leave(_) => Outcome::Left,
            Action::Delete => outcomes.get(at).copied().unwrap_or(Outcome::Failed),
        };
        if matches!(outcome, Outcome::Failed | Outcome::Unavailable) {
            continue;
        }
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        match retirement.held {
            Held::Binding => {
                record.unbind(platform, tenant);
            }
            Held::Displaced | Held::Duplicate => {
                let section = if retirement.held == Held::Displaced {
                    &record.displaced
                } else {
                    &record.duplicates
                };
                let list: Vec<Value> = section
                    .get(platform)
                    .and_then(|tenants| tenants.get(tenant))
                    .map(|list| {
                        list.iter()
                            .filter(|item| id_of(item) != retirement.id)
                            .cloned()
                            .collect()
                    })
                    .unwrap_or_default();
                if retirement.held == Held::Displaced {
                    record.set_displaced(platform, tenant, list)?;
                } else {
                    record.set_duplicates(platform, tenant, list)?;
                }
            }
        }
    }
    Ok(record)
}

#[cfg(test)]
#[path = "retire_tests.rs"]
mod tests;
