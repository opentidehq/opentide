//! Verus: out of scope (rule 3): a finite table of decisions over one tenant's name-keyed record, held row by row by tests.
//!
//! What `opentide deploy retire-staging` does with one tenant's name-keyed
//! inflight record (deployment-state "Name-keyed state in pull requests"):
//! the Sysdig Falco macros and lists of
//! `.opentide/inflight/sysdig-falco/<tenant>.json` ([`plan_falco`]) and the
//! Splunk search macros of `.opentide/inflight/splunk-macros/<tenant>.json`
//! ([`plan_macros`]). As [`super::retire::plan`] does for a rule's record,
//! the plan does no I/O: the caller says which changes closed, whether the
//! tenant accepts `RELEASE`, which keys the fetched default-branch tip's
//! definitions or macros file holds for the tenant, and which keys or ids
//! its state file names; it sends the deletes, and [`settle_falco`] or
//! [`settle_macros`] writes the record each outcome leaves.
//!
//! 1. The closed changes leave every list. A change the record marks merged
//!    is never retired as closed ([`NamedPlan::merged`]).
//! 2. An entry no open and no merged change holds any more is retired, after
//!    the ownership check (the tenant's state file names neither its key nor,
//!    for Sysdig, its id) and, on a tenant that accepts `RELEASE`, the
//!    `RELEASE`-tenant guard (a key the tip's file holds for the tenant is
//!    left: production owns it).
//! 3. On a `PREVIEW`-only tenant, an entry only merged changes hold is
//!    retired once the tip's file no longer holds its key for the tenant:
//!    that tenant's own prune. An entry the tip's file holds for a production
//!    tenant of the same backend is left as by the guard of 2, here and there
//!    (deployment-state 1.46).
//! 4. Every Sysdig `displaced` and `duplicates` id is retired after the
//!    ownership check, without the guard: production deploys the key under
//!    the state file's id, not this one.
//! 5. A delete that fails keeps the entry (its list the changes that
//!    retired it) or the id, for the next run; a check that fails leaves the
//!    entry on the tenant and removes it from the record.
//! 6. An entry the `RELEASE`-tenant guard leaves is handed to production
//!    (deployment-state 1.40; sysdig-falco 1.4, splunk-macros 1.3): its key
//!    reached the default branch without its change merging, and the state
//!    file never named it, so the record keeps it, its list the closed
//!    changes, for production to bind and write into the state file. The
//!    next retire then finds the state file naming it and removes it.
//!
//! Sysdig appends are retired before bases, so a base is not refused for an
//! append the same run deletes. A fact that cannot be read fails the whole
//! record: nothing is planned, and it stays as it was.

use std::collections::BTreeSet;

use super::inflight::{Change, FalcoId, FalcoRecord, MacroKey, MacrosRecord};
use super::retire::{Action, Answer, Left, Outcome};
use crate::sysdig_falco::Key;

/// Where in a name-keyed record an entry to retire is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NamedHeld {
    /// An entry whose list no open and no merged change holds, or a
    /// `PREVIEW`-only tenant's entry the tip's file no longer holds.
    Entry,
    /// A Sysdig id under `displaced`.
    Displaced,
    /// A Sysdig id under `duplicates`.
    Duplicate,
}

/// One entry, or Sysdig id, the record retires.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedRetirement<K> {
    /// Its key.
    pub key: K,
    /// The Sysdig id; `None` for a Splunk macro, which has none.
    pub id: Option<String>,
    /// Where the record holds it.
    pub held: NamedHeld,
    /// The changes that retired an entry (the closed ones, or every merged
    /// one of a pruned entry); empty for an id.
    pub closed: Vec<Change>,
    /// What to do with it.
    pub action: Action,
}

/// What a plan makes of one tenant's name-keyed record.
#[derive(Clone, Debug, PartialEq)]
pub struct NamedPlan<R, K> {
    /// The record with the closed changes taken out of every list that
    /// keeps another change; an entry to retire keeps the changes that
    /// retired it until the settle knows whether its delete succeeded.
    pub record: R,
    /// What to retire, in the order to act on it: entries (Sysdig appends
    /// first), then `displaced`, then `duplicates`. The caller gives the
    /// settle one outcome each, in the same order; a retirement with no
    /// outcome counts as [`Outcome::Failed`].
    pub retirements: Vec<NamedRetirement<K>>,
    /// The changes the caller reported closed that the record marks merged:
    /// kept, and for the caller to log.
    pub merged: Vec<(K, Change)>,
}

/// What a name-keyed plan is told about one tenant. Every answer is read at
/// the fetched default-branch tip.
pub struct NamedFacts<'f, K> {
    /// Whether a change closed without merging.
    pub closed: &'f dyn Fn(&Change) -> bool,
    /// Whether the record's tenant accepts `RELEASE`.
    pub release_tenant: &'f dyn Fn() -> Answer,
    /// Whether the tip's definitions or macros file holds the key for the
    /// record's tenant.
    pub tip_holds: &'f dyn Fn(&K) -> Answer,
    /// Whether the tip's file holds the key for another tenant that accepts
    /// `RELEASE` and certainly is of the backend: production takes the entry
    /// from this record there (deployment-state 1.46), so it is left as the
    /// `RELEASE`-tenant guard leaves one.
    pub production_takes: &'f dyn Fn(&K) -> Answer,
    /// Whether the tenant's state file names the key, or (Sysdig) the id.
    pub owned_elsewhere: &'f dyn Fn(&K, Option<&str>) -> Answer,
    /// (Sysdig) Whether the tenant's state file binds the id, under any key:
    /// a displaced or duplicate id is left only then. Its key alone proves
    /// nothing: the fold displaces an id because the state file holds that
    /// key with another one.
    pub id_bound: &'f dyn Fn(&str) -> Answer,
}

/// One entry as the generic plan sees it.
struct Held<'e, K> {
    key: &'e K,
    id: Option<&'e str>,
    changes: &'e [Change],
}

/// What becomes of one entry: its new list, or its retirement.
enum Fate<K> {
    Unchanged,
    List(Vec<Change>),
    Retire(NamedRetirement<K>),
}

fn fate<K: Clone>(
    held: &Held<'_, K>,
    facts: &NamedFacts<'_, K>,
    merged: &mut Vec<(K, Change)>,
) -> Result<Fate<K>, String> {
    let mut closed = Vec::new();
    let mut kept = Vec::new();
    for change in held.changes {
        if (facts.closed)(change) {
            if change.merged {
                merged.push((held.key.clone(), change.clone()));
                kept.push(change.clone());
            } else {
                closed.push(change.clone());
            }
        } else {
            kept.push(change.clone());
        }
    }
    let pruned = !kept.is_empty()
        && kept.iter().all(|change| change.merged)
        && !(facts.release_tenant)()?
        && !(facts.tip_holds)(held.key)?;
    if !pruned {
        if closed.is_empty() {
            return Ok(Fate::Unchanged);
        }
        if !kept.is_empty() {
            return Ok(Fate::List(kept));
        }
    }
    let closed = if pruned {
        held.changes.to_vec()
    } else {
        closed
    };
    let action = if (facts.owned_elsewhere)(held.key, held.id)? {
        Action::Leave(Left::OwnedElsewhere)
    } else if ((facts.release_tenant)()? && (facts.tip_holds)(held.key)?)
        || (facts.production_takes)(held.key)?
    {
        Action::Leave(Left::Production)
    } else {
        Action::Delete
    };
    Ok(Fate::Retire(NamedRetirement {
        key: held.key.clone(),
        id: held.id.map(str::to_owned),
        held: NamedHeld::Entry,
        closed,
        action,
    }))
}

/// A displaced or duplicate id's retirement: deleted unless it is bound
/// again, by the state file or by an entry of the record (*record_bound*).
fn id_retirement(
    id: &FalcoId,
    held: NamedHeld,
    facts: &NamedFacts<'_, Key>,
    record_bound: &BTreeSet<&str>,
) -> Result<NamedRetirement<Key>, String> {
    let action = if record_bound.contains(id.id.as_str()) || (facts.id_bound)(&id.id)? {
        Action::Leave(Left::OwnedElsewhere)
    } else {
        Action::Delete
    };
    Ok(NamedRetirement {
        key: id.key.clone(),
        id: Some(id.id.clone()),
        held,
        closed: Vec::new(),
        action,
    })
}

/// Plans the retire of a Sysdig tenant's Falco *record*, as *facts* say.
///
/// # Errors
///
/// A fact could not be read: nothing is planned, and the record is kept.
pub fn plan_falco(
    record: &FalcoRecord,
    facts: &NamedFacts<'_, Key>,
) -> Result<NamedPlan<FalcoRecord, Key>, String> {
    let mut next = record.clone();
    let mut retirements = Vec::new();
    let mut merged = Vec::new();
    for entry in &mut next.entries {
        let held = Held {
            key: &entry.key,
            id: Some(&entry.id),
            changes: &entry.changes,
        };
        match fate(&held, facts, &mut merged)? {
            Fate::Unchanged => {}
            Fate::List(list) => entry.changes = list,
            Fate::Retire(retirement) => {
                entry.changes.clone_from(&retirement.closed);
                retirements.push(retirement);
            }
        }
    }
    let record_bound: BTreeSet<&str> = record
        .entries
        .iter()
        .map(|entry| entry.id.as_str())
        .collect();
    for id in &record.displaced {
        retirements.push(id_retirement(
            id,
            NamedHeld::Displaced,
            facts,
            &record_bound,
        )?);
    }
    for id in &record.duplicates {
        retirements.push(id_retirement(
            id,
            NamedHeld::Duplicate,
            facts,
            &record_bound,
        )?);
    }
    // Appends before bases, displaced and duplicate ids too: a base is
    // refused while an append remains.
    retirements.sort_by_key(|retirement| !retirement.key.append);
    Ok(NamedPlan {
        record: next,
        retirements,
        merged,
    })
}

/// Plans the retire of a Splunk tenant's macros *record*, as *facts* say.
///
/// # Errors
///
/// A fact could not be read: nothing is planned, and the record is kept.
pub fn plan_macros(
    record: &MacrosRecord,
    facts: &NamedFacts<'_, MacroKey>,
) -> Result<NamedPlan<MacrosRecord, MacroKey>, String> {
    let mut next = record.clone();
    let mut retirements = Vec::new();
    let mut merged = Vec::new();
    for entry in &mut next.entries {
        let held = Held {
            key: &entry.key,
            id: None,
            changes: &entry.changes,
        };
        match fate(&held, facts, &mut merged)? {
            Fate::Unchanged => {}
            Fate::List(list) => entry.changes = list,
            Fate::Retire(retirement) => {
                entry.changes.clone_from(&retirement.closed);
                retirements.push(retirement);
            }
        }
    }
    Ok(NamedPlan {
        record: next,
        retirements,
        merged,
    })
}

/// Whether *retirement*'s *outcome* removes it from the record: deleted, or
/// left by a check that failed. A failure keeps it for the next run, and an
/// entry handed to production ([`Left::Production`]) stays for production.
fn removes<K>(retirement: &NamedRetirement<K>, outcome: Option<&Outcome>) -> bool {
    retirement.action != Action::Leave(Left::Production)
        && matches!(outcome, Some(Outcome::Deleted | Outcome::Left))
}

/// The record *plan* leaves once its retirements came to *outcomes* (one
/// each, in order; a missing one counts as failed).
#[must_use]
pub fn settle_falco(plan: NamedPlan<FalcoRecord, Key>, outcomes: &[Outcome]) -> FalcoRecord {
    let mut record = plan.record;
    for (at, retirement) in plan.retirements.iter().enumerate() {
        if !removes(retirement, outcomes.get(at)) {
            continue;
        }
        let id = retirement.id.as_deref().unwrap_or_default();
        match retirement.held {
            NamedHeld::Entry => {
                record.unbind(&retirement.key);
            }
            NamedHeld::Displaced => record
                .displaced
                .retain(|held| !(held.key == retirement.key && held.id == id)),
            NamedHeld::Duplicate => record
                .duplicates
                .retain(|held| !(held.key == retirement.key && held.id == id)),
        }
    }
    record
}

/// The record *plan* leaves once its retirements came to *outcomes*, as
/// [`settle_falco`] says.
#[must_use]
pub fn settle_macros(
    plan: NamedPlan<MacrosRecord, MacroKey>,
    outcomes: &[Outcome],
) -> MacrosRecord {
    let mut record = plan.record;
    for (at, retirement) in plan.retirements.iter().enumerate() {
        if removes(retirement, outcomes.get(at)) {
            record.unbind(&retirement.key);
        }
    }
    record
}

#[cfg(test)]
#[path = "retire_named_tests.rs"]
mod tests;
