//! Verus: out of scope (rule 4): the records' and state files' lists, by key; what the fold decides of an entry's id is `super::slot`'s, proved there (#4597).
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
//!      which has no id): the record's entry is dropped and the state file
//!      left as it is, since production's own deploy writes it (confirmed);
//!    - Sysdig, another id, and the forge reports a change of the list
//!      merged now: the record's entry replaces it and the former id goes to
//!      the record's `displaced`, for `staging_cleanup` (displaced). A
//!      `merged` an earlier fold stored never displaces, as in
//!      [`super::fold::fold`].
//!    - Sysdig, another id, otherwise: it stays in the record (kept).
//! 3. An entry of a `PREVIEW`-only tenant is never folded: it stays in the
//!    record as that tenant's state, its changes marked, keeping its newest
//!    merged change (by `recorded_at`) and every open one.
//!
//! Every id the state file binds after the fold leaves the Sysdig record's
//! `displaced` and `duplicates`: the staging cleanup must not delete it.
//!
//! # Saving a fold
//!
//! The caller saves in an order that never leaves an id in neither file
//! (deployment-state "Saving a fold"):
//!
//! - Sysdig: when an entry was displaced, first the record as loaded with
//!   each former id added to its `displaced` ([`with_displaced`]), then the
//!   state file, then the record as folded;
//! - Splunk: the state file with [`FoldedMacros::write`] put in, then the
//!   record.

use super::fold::{Merged, keep_newest_merged, mark};
use super::inflight::{Change, FalcoId, FalcoRecord, Forge, MacroEntry, MacroKey, MacrosRecord};
use super::shard::StateError;
use super::slot::{Fate, fold_named};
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
    /// The forge reported a change of the list merged in this run (not only
    /// an earlier fold's mark): what a Sysdig displacement needs.
    merged_now: bool,
    abandoned: bool,
    folds: bool,
}

/// Step 1 for one entry's *list*; `folds` when the tenant accepts
/// `RELEASE` and a merged change holds it. A `PREVIEW`-only tenant's list
/// keeps only its newest merged change and the open ones.
fn step(list: &[Change], ask: &dyn Fn(&Change) -> Merged, release: bool) -> Step {
    let mut marked = mark(list, ask, None);
    let folds = release && !marked.abandoned && marked.list.iter().any(|change| change.merged);
    if !release && !marked.abandoned {
        keep_newest_merged(&mut marked.list);
    }
    Step {
        list: marked.list,
        closed: marked.closed,
        merged_now: marked.confirmed,
        abandoned: marked.abandoned,
        folds,
    }
}

/// Whether a production run owns an entry a name-keyed record lists for
/// *changes* (deployment-state 1.33, "Production reads the records for
/// ownership"; sysdig-falco 1.3, splunk-macros 1.2): unless the forge reports
/// every listed change closed. An open change, a merged one (as the forge
/// answers or a stored `merged: true`) and one the forge was not asked about
/// all count, since a production job is often not told the change states.
#[must_use]
pub fn production_owns(changes: &[Change], ask: &dyn Fn(&Change) -> Merged) -> bool {
    changes.iter().any(|change| ask(change) != Merged::Closed)
}

/// *record* as loaded, with the former id of each displaced entry of
/// *folded* added to its `displaced` (sorted, one per key and id); `None`
/// when nothing was displaced. The caller saves it before the state file
/// (the module's "Saving a fold").
///
/// # Errors
///
/// The list it would set is one [`FalcoRecord::set_displaced`] refuses.
pub fn with_displaced(
    record: &FalcoRecord,
    folded: &[FoldedEntry<Key>],
) -> Result<Option<FalcoRecord>, StateError> {
    let mut staged: Option<FalcoRecord> = None;
    for entry in folded {
        let NamedOutcome::Displaced(former) = &entry.outcome else {
            continue;
        };
        let next = staged.get_or_insert_with(|| record.clone());
        let mut list = next.displaced.clone();
        insert_sorted(&mut list, FalcoId::new(entry.key.clone(), former.clone()));
        next.set_displaced(list)?;
    }
    Ok(staged)
}

/// *id* into the sorted *list*, unless it is there.
fn insert_sorted(list: &mut Vec<FalcoId>, id: FalcoId) {
    if let Err(at) = list.binary_search(&id) {
        list.insert(at, id);
    }
}

/// Folds one tenant's Sysdig Falco *record* into its *state* file.
///
/// *ask* says what the forge reports of a change; *release* whether the
/// tenant accepts `RELEASE`. Afterwards the caller saves in the order of the
/// module's "Saving a fold": the record [`with_displaced`] builds, from a
/// clone of *record* taken before this call, when an entry was displaced;
/// then the state file; then the record ([`FalcoRecord::save`], which
/// deletes an empty one), each where it differs from what was loaded; and
/// commits them together.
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
            let held = next_state.get(&entry.key).map(|held| held.id.clone());
            match fold_named(held.as_deref(), &entry.id, step.merged_now) {
                Fate::Moved => {
                    next_state.put(StateEntry::new(&entry.key, &entry.id, entry.version));
                    NamedOutcome::Moved
                }
                Fate::Confirmed => NamedOutcome::Confirmed,
                Fate::Displaced => {
                    let former = held.unwrap_or_default();
                    next_state.put(StateEntry::new(&entry.key, &entry.id, entry.version));
                    let id = FalcoId::new(entry.key.clone(), former.clone());
                    insert_sorted(&mut displaced, id);
                    NamedOutcome::Displaced(former)
                }
                // The other fates are of a deployment record's binding alone.
                _ => NamedOutcome::Kept,
            }
        };
        if matches!(
            outcome,
            NamedOutcome::Moved | NamedOutcome::Confirmed | NamedOutcome::Displaced(_)
        ) {
            next.unbind(&entry.key);
        } else if let Some(held) = next.entries.iter_mut().find(|held| held.key == entry.key) {
            held.changes = step.list;
        }
        folded.push(FoldedEntry {
            key: entry.key.clone(),
            outcome,
            closed: step.closed,
        });
    }
    // Every id the state file binds now, whichever entry put it there.
    let bound = |held: &FalcoId| next_state.entries.iter().any(|entry| entry.id == held.id);
    displaced.retain(|held| !bound(held));
    duplicates.retain(|held| !bound(held));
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
    /// The entries to put into the state file: every moved one. Each is the
    /// record's entry with its `changes` emptied; the caller converts it to
    /// the connectors crate's state entry (key, `sharing`, `updated`).
    pub write: Vec<MacroEntry>,
}

/// Folds one tenant's Splunk macros *record*. The state file is the
/// connectors crate's; *held* says whether it holds a key.
///
/// A macro has no id, so nothing is displaced: an entry a merged change
/// holds moves into the state file, or, when the state file holds its key
/// already, is dropped (confirmed); either way it leaves the record.
/// Afterwards the caller writes [`FoldedMacros::write`] into the state file,
/// saves it and then the record ([`MacrosRecord::save`]) where each changed,
/// and commits both together.
///
/// # Errors
///
/// *record* is one [`MacrosRecord::validate`] refuses; it is not changed
/// then.
pub fn fold_macros(
    record: &mut MacrosRecord,
    held: &dyn Fn(&MacroKey) -> bool,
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
        } else if held(&entry.key) {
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
