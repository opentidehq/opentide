//! Verus: out of scope (rule 3): a finite table of decisions over one tenant's name-keyed record, held row by row by tests.
//!
//! The production fold of one tenant's name-keyed inflight record into its
//! state file (deployment-state "Name-keyed state in pull requests"): the
//! Sysdig Falco macros and lists of `.opentide/inflight/sysdig-falco/<tenant>.json`
//! into `.opentide/states/sysdig-falco/<tenant>.json` ([`fold_falco`]), and
//! the Splunk search macros of `.opentide/inflight/splunk-macros/<tenant>.json`
//! into `.opentide/states/splunk-macros/<tenant>.json` ([`fold_macros`]).
//! Neither does I/O: the caller loads the record and the state, answers what
//! the forge says and whether the tenant accepts `RELEASE`, and writes what
//! changed.
//!
//! 1. Each change of an entry is marked merged or not as the deployment
//!    record's are ([`super::fold`]'s step 1), but with no version fallback:
//!    a change item of these records has no `version`, so a change the forge
//!    is not asked about keeps the `merged` an earlier fold gave it and is
//!    otherwise not merged. Closed changes leave the list, unless none would
//!    be left: the entry is then abandoned, for `retire-staging`.
//! 2. On a tenant that accepts `RELEASE`, an entry a merged change holds
//!    moves into the state file and leaves the record:
//!    - the state file has no entry of its key: written there (moved);
//!    - it has one with the same id (Sysdig) or of the same key (Splunk,
//!      which has no id): kept, with the later of the two `version`s or
//!      `updated`s (confirmed);
//!    - Sysdig, another id, and the forge reports a change of the list
//!      merged now: the record's entry replaces it and the former id goes to
//!      the record's `displaced`, for `staging_cleanup` (displaced). A
//!      `merged` an earlier fold stored never displaces, as in
//!      [`super::fold::fold`].
//!    - Sysdig, another id, otherwise: it stays in the record (kept).
//! 3. An entry of a `PREVIEW`-only tenant is never folded: it stays in the
//!    record as that tenant's state, its changes marked.
//!
//! The id the state file binds after the fold leaves the Sysdig record's
//! `displaced` and `duplicates`: the staging cleanup must not delete it.

use std::cmp::Ordering;

use super::fold::{Merged, mark};
use super::inflight::compare_instants;
use super::inflight::{Change, FalcoId, FalcoRecord, Forge, MacroEntry, MacroKey, MacrosRecord};
use super::shard::StateError;
use crate::sysdig_falco::{Key, State, StateEntry};

/// What became of one entry of a name-keyed record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NamedOutcome {
    /// Written to the state file, which had no entry of its key; removed
    /// from the record.
    Moved,
    /// The state file already held it (the same id, or for a Splunk macro
    /// the same key); removed from the record.
    Confirmed,
    /// Written over the state file's entry of its key, whose id (this
    /// former id) is now under the record's `displaced`; removed from the
    /// record. Sysdig only.
    Displaced(String),
    /// Stays in the record: no merged change holds it, its tenant is
    /// `PREVIEW`-only, or (Sysdig) it would displace the state file's id
    /// without the forge saying a change merged.
    Kept,
    /// Every change that held it is closed: it stays, its changes unmerged,
    /// for `retire-staging` to delete.
    Abandoned,
}

/// What the fold did with one entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedEntry<K> {
    /// Its key.
    pub key: K,
    /// What became of it.
    pub outcome: NamedOutcome,
    /// The closed changes taken out of its list.
    pub closed: Vec<(Forge, u64)>,
}

/// An entry's list after step 1, and whether step 2 folds it.
struct Step {
    list: Vec<Change>,
    closed: Vec<(Forge, u64)>,
    confirmed: bool,
    abandoned: bool,
    folds: bool,
}

/// Step 1 for one entry's *list*; `folds` when the tenant accepts
/// `RELEASE` and a merged change holds it.
fn step(list: &[Change], ask: &dyn Fn(&Change) -> Merged, release: bool) -> Step {
    let marked = mark(list, ask, None);
    let folds = release && !marked.abandoned && marked.list.iter().any(|change| change.merged);
    Step {
        list: marked.list,
        closed: marked.closed,
        confirmed: marked.confirmed,
        abandoned: marked.abandoned,
        folds,
    }
}

/// The later of two optional Sysdig versions.
fn later_version(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    a.max(b)
}

/// *list* with *id* left out, `None` when it did not hold it.
fn without(list: &[FalcoId], id: &str) -> Option<Vec<FalcoId>> {
    list.iter()
        .any(|held| held.id == id)
        .then(|| list.iter().filter(|held| held.id != id).cloned().collect())
}

/// Folds one tenant's Sysdig Falco *record* into its *state* file.
///
/// *ask* says what the forge reports of a change; *release* whether the
/// tenant accepts `RELEASE`. Afterwards the caller saves the state file and
/// the record ([`FalcoRecord::save`], which deletes an empty one) where each
/// differs from what it loaded, and commits both together.
///
/// # Errors
///
/// *record* is one [`FalcoRecord::validate`] refuses, or *state* is another
/// tenant's (`deployment_state_shape`); neither is changed then.
pub fn fold_falco(
    record: &mut FalcoRecord,
    state: &mut State,
    ask: &dyn Fn(&Change) -> Merged,
    release: bool,
) -> Result<Vec<FoldedEntry<Key>>, StateError> {
    record.validate()?;
    if state.tenant != record.tenant {
        return Err(StateError::shape(
            &record.path,
            &format!(
                "is the record of tenant {:?}, and the state file is tenant {:?}'s",
                record.tenant, state.tenant
            ),
        ));
    }
    let mut next = record.clone();
    let mut next_state = state.clone();
    let mut displaced = next.displaced.clone();
    let mut duplicates = next.duplicates.clone();
    let mut folded = Vec::with_capacity(record.entries.len());
    for entry in &record.entries {
        let step = step(&entry.changes, ask, release);
        let outcome = if step.abandoned {
            NamedOutcome::Abandoned
        } else if !step.folds {
            NamedOutcome::Kept
        } else {
            match next_state.get(&entry.key).cloned() {
                None => {
                    next_state.put(StateEntry::new(&entry.key, &entry.id, entry.version));
                    NamedOutcome::Moved
                }
                Some(held) if held.id == entry.id => {
                    let version = later_version(held.version, entry.version);
                    next_state.put(StateEntry::new(&entry.key, &entry.id, version));
                    NamedOutcome::Confirmed
                }
                Some(held) if step.confirmed => {
                    next_state.put(StateEntry::new(&entry.key, &entry.id, entry.version));
                    let former = FalcoId::new(entry.key.clone(), held.id.clone());
                    if let Err(at) = displaced.binary_search(&former) {
                        displaced.insert(at, former);
                    }
                    NamedOutcome::Displaced(held.id)
                }
                Some(_) => NamedOutcome::Kept,
            }
        };
        if matches!(
            outcome,
            NamedOutcome::Moved | NamedOutcome::Confirmed | NamedOutcome::Displaced(_)
        ) {
            next.unbind(&entry.key);
            if let Some(list) = without(&displaced, &entry.id) {
                displaced = list;
            }
            if let Some(list) = without(&duplicates, &entry.id) {
                duplicates = list;
            }
        } else if let Some(held) = next.entries.iter_mut().find(|held| held.key == entry.key) {
            held.changes = step.list;
        }
        folded.push(FoldedEntry {
            key: entry.key.clone(),
            outcome,
            closed: step.closed,
        });
    }
    next.set_displaced(displaced)?;
    next.set_duplicates(duplicates)?;
    *record = next;
    *state = next_state;
    Ok(folded)
}

/// What the Splunk macros fold did: each entry, and the entries the caller
/// writes into the state file (each replacing the one of its key there).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FoldedMacros {
    /// Each entry, in the record's order.
    pub entries: Vec<FoldedEntry<MacroKey>>,
    /// The entries to write into the state file: every moved one, and a
    /// confirmed one whose `updated` is later than the state file's.
    pub write: Vec<MacroEntry>,
}

/// Whether the record's *updated* is later than the state file's *held*
/// one: an absent `updated` is the earliest.
fn later_updated(updated: Option<&str>, held: Option<&str>) -> bool {
    match (updated, held) {
        (Some(updated), Some(held)) => compare_instants(updated, held) == Ordering::Greater,
        (Some(_), None) => true,
        (None, _) => false,
    }
}

/// Folds one tenant's Splunk macros *record*. The state file is the
/// connectors crate's; *held* says whether it holds a key and, if so, its
/// `updated` (`Some(None)`: held, with none).
///
/// A macro has no id, so nothing is displaced: an entry a merged change
/// holds moves into the state file (or is confirmed there) and leaves the
/// record. Afterwards the caller writes [`FoldedMacros::write`] into the
/// state file, saves it and the record ([`MacrosRecord::save`]) where each
/// changed, and commits both together.
///
/// # Errors
///
/// *record* is one [`MacrosRecord::validate`] refuses; it is not changed
/// then.
pub fn fold_macros(
    record: &mut MacrosRecord,
    held: &dyn Fn(&MacroKey) -> Option<Option<String>>,
    ask: &dyn Fn(&Change) -> Merged,
    release: bool,
) -> Result<FoldedMacros, StateError> {
    record.validate()?;
    let mut next = record.clone();
    let mut folded = FoldedMacros::default();
    for entry in &record.entries {
        let step = step(&entry.changes, ask, release);
        let outcome = if step.abandoned {
            NamedOutcome::Abandoned
        } else if !step.folds {
            NamedOutcome::Kept
        } else if let Some(updated) = held(&entry.key) {
            if later_updated(entry.updated.as_deref(), updated.as_deref()) {
                folded.write.push(written(entry));
            }
            NamedOutcome::Confirmed
        } else {
            folded.write.push(written(entry));
            NamedOutcome::Moved
        };
        if matches!(outcome, NamedOutcome::Moved | NamedOutcome::Confirmed) {
            next.unbind(&entry.key);
        } else if let Some(held) = next.entries.iter_mut().find(|held| held.key == entry.key) {
            held.changes = step.list;
        }
        folded.entries.push(FoldedEntry {
            key: entry.key.clone(),
            outcome,
            closed: step.closed,
        });
    }
    *record = next;
    Ok(folded)
}

/// *entry* as the state file holds it: without its changes.
fn written(entry: &MacroEntry) -> MacroEntry {
    MacroEntry {
        changes: Vec::new(),
        ..entry.clone()
    }
}

#[cfg(test)]
#[path = "fold_named_tests.rs"]
mod tests;
