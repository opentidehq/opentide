//! Verus: out of scope (rule 3): a three-way merge of records held as maps and lists, checked by unit and property tests.
//!
//! The replay of one run's inflight-record delta onto the records the
//! default branch holds (deployment-state "Concurrency": publishing merges
//! per binding). A publish whose push was rejected because the branch moved
//! cannot copy its files over the tip's: another run's changes would be
//! lost. Only what the run changed, from *base* (the record before the run)
//! to *ours* (after it), is applied to *tip*:
//!
//! - a change this run added or updated is merged with the tip's copy (the
//!   newer `version`, then `recorded_at`, wins; `merged` set on either side
//!   stays set), unless the tip no longer holds a change the run's base held:
//!   another run removed it (a retire, a fold), and a removal wins;
//! - a change this run removed is removed from the tip;
//! - a binding this run set to another id takes it, and the tip's own id, if
//!   it is a third one, moves to `duplicates` (a `deployment_state_conflict`):
//!   this run's id is the newest record of what it created. It keeps the
//!   run's changes even when another run removed them from the tip (the
//!   fold took the old id): the new id is held by no other record. The same
//!   holds the other way: a binding the tip's run set to another id keeps
//!   the changes that run renewed, whatever this run removed;
//! - a binding whose id this run kept, and only changed what goes beside it
//!   (a Sysdig rule's policies, a Falco entry's version), sets that only
//!   while the tip binds the same id; one the tip bound to another id since
//!   keeps the tip's. The rule only the tip says that id replaces stays the
//!   one it replaces;
//! - a binding left with no change is removed: a record's lists are never
//!   empty. The id the tip bound there moves to `duplicates`, for the
//!   cleanup, unless this run took it out of its own record (it deleted it):
//!   no id is forgotten;
//! - an id this run added to `displaced` or `duplicates` is added there, one
//!   it took out is taken out, and neither list holds the id its slot binds;
//! - an id, or a rule a Sysdig entry replaces, that this run's record or the
//!   tip names and the merge above names nowhere is listed again, unless one
//!   of the two dropped what *base* named (#4754).
//!
//! Every function here does no I/O: the caller reads the three sides and
//! writes the tip.

use std::collections::BTreeSet;

use indexmap::IndexMap;
use serde_json::Value;

use super::inflight::{
    Change, DeploymentRecord, FalcoEntry, FalcoId, FalcoRecord, MacroEntry, MacrosRecord, union,
};
use super::retire::{lists_name, replaced};
use super::shard::StateError;
use super::sysdig;
use crate::sysdig_falco::Key;

/// The change lists merged: *tip* with the delta from *base* to *ours*.
///
/// A change *ours* holds unlike *base* is merged into the tip's ([`union`]),
/// or added when neither *base* nor the tip has it; one *base* held that the
/// tip no longer holds stays out (another run removed it). A change *base*
/// held that *ours* does not is removed. Every other change keeps the tip's
/// value.
#[must_use]
pub fn merge_changes(base: &[Change], ours: &[Change], tip: &[Change]) -> Vec<Change> {
    let key = |change: &Change| (change.forge, change.number);
    let find =
        |list: &[Change], at: (_, u64)| list.iter().find(|change| key(change) == at).cloned();
    let mut out: Vec<Change> = tip.to_vec();
    let keys: BTreeSet<_> = base.iter().chain(ours).map(key).collect();
    for at in keys {
        let (before, after) = (find(base, at), find(ours, at));
        if before == after {
            continue;
        }
        let held = out.iter().position(|change| key(change) == at);
        match (after, held) {
            (Some(after), Some(index)) => {
                let merged = union(&[out[index].clone()], &[after]);
                out.splice(index..=index, merged);
            }
            // The tip lost a change the run's base held: removed by another
            // run, and a removal wins.
            (Some(_), None) if before.is_some() => {}
            (Some(after), None) => out = union(&out, &[after]),
            (None, Some(index)) => {
                out.remove(index);
            }
            (None, None) => {}
        }
    }
    out
}

/// One slot as each side holds it: its value (an id, with what goes beside
/// it) and its changes.
pub type Slot<'a, V> = Option<(&'a V, &'a [Change])>;

/// A slot's changes, none when it is absent.
fn list<V>(slot: Slot<'_, V>) -> &[Change] {
    slot.map_or(&[], |(_, changes)| changes)
}

/// A side's owned slot, borrowed as [`merge_slot`] reads it.
fn as_slot<V>(side: Option<&(V, Vec<Change>)>) -> Slot<'_, V> {
    side.map(|(value, changes)| (value, changes.as_slice()))
}

/// What [`merge_slot`] decided.
#[derive(Clone, Debug, PartialEq)]
pub struct MergedSlot<V> {
    /// The slot's value and changes, `None` when it holds no change.
    pub slot: Option<(V, Vec<Change>)>,
    /// The tip's value, a third id moved aside for this run's: the conflict.
    pub aside: Option<V>,
}

/// One slot merged: *tip* with the delta from *base* to *ours*. *same* says
/// whether two values name the same remote object (a Sysdig binding whose
/// policies alone changed is the same rule).
///
/// - A run that bound another object (*ours* not the same as *base*) takes
///   the slot, and a third object the tip holds is moved aside. The slot
///   stays even when every change it held was removed from the tip (a fold
///   took the old object while this run made the new one): it keeps the
///   run's changes, or the new object would be held by no record.
/// - A slot left with no change is removed; the object the tip bound there
///   is then set aside, never forgotten (the caller drops one this run
///   retired).
/// - A slot the tip bound to another object since *base*, which this run
///   did not rebind, keeps the changes the tip's run renewed there, though
///   this run removed the base's copies (a fold, a retire): they are of the
///   new object, held by no other record.
/// - A run that changed only what goes beside the same object (a Sysdig
///   rule's policies, a Falco entry's version, a macro's sharing) sets it
///   only while the tip still holds that object; a tip bound to another
///   object since keeps it, with no conflict.
pub fn merge_slot<V: Clone + PartialEq>(
    base: Slot<'_, V>,
    ours: Slot<'_, V>,
    tip: Slot<'_, V>,
    same: impl Fn(&V, &V) -> bool,
) -> MergedSlot<V> {
    let owned = |slot: Slot<'_, V>| slot.map(|(value, changes)| (value.clone(), changes.to_vec()));
    if base == ours {
        return MergedSlot {
            slot: owned(tip),
            aside: None,
        };
    }
    let changes = merge_changes(list(base), list(ours), list(tip));
    let (before, after, held) = (base.map(|s| s.0), ours.map(|s| s.0), tip.map(|s| s.0));
    let rebound = match (before, after) {
        (Some(before), Some(after)) => !same(before, after),
        (None, Some(_)) => true,
        (_, None) => false,
    };
    let (value, aside) = match (after, held) {
        (Some(after), Some(held)) if rebound => {
            let third = !same(held, after) && before.is_none_or(|before| !same(held, before));
            (Some(after.clone()), third.then(|| held.clone()))
        }
        // The same object on every side: what this run set beside it wins.
        (Some(after), Some(held)) if before != Some(after) && same(held, after) => {
            (Some(after.clone()), None)
        }
        (Some(after), None) => (Some(after.clone()), None),
        (_, Some(held)) => (Some(held.clone()), None),
        (None, None) => (None, None),
    };
    // The tip bound another object since base (another run's rebind) while
    // this run did not: a change the tip's run renewed there (held unlike
    // base) is that run's, of the new object, and a removal this run made
    // of the base's copy (a fold, a retire) does not reach it.
    let tip_rebound = match (before, held) {
        (Some(before), Some(held)) => !same(before, held),
        (None, Some(_)) => true,
        (_, None) => false,
    };
    let changes = if changes.is_empty() && rebound {
        list(ours).to_vec()
    } else if tip_rebound && !rebound {
        let renewed: Vec<Change> = list(tip)
            .iter()
            .filter(|change| !list(base).contains(change))
            .cloned()
            .collect();
        union(&changes, &renewed)
    } else {
        changes
    };
    let slot = value
        .filter(|_| !changes.is_empty())
        .map(|value| (value, changes));
    // A slot the two sides emptied between them while the tip still binds
    // an object: neither deleted it (a retire leaves what another change
    // holds), so it is set aside rather than forgotten. The caller drops an
    // id this run retired itself.
    let aside = match (&slot, held) {
        (None, Some(held)) if aside.is_none() => Some(held.clone()),
        _ => aside,
    };
    MergedSlot { slot, aside }
}

/// An id list merged (`displaced`, `duplicates`): *tip* with the items
/// *ours* added since *base*, without those it removed; sorted and distinct
/// by *key*.
pub fn merge_ids<T: Clone, K: Ord>(
    base: &[T],
    ours: &[T],
    tip: &[T],
    key: impl Fn(&T) -> K,
) -> Vec<T> {
    let keys = |list: &[T]| list.iter().map(&key).collect::<BTreeSet<K>>();
    let (before, after) = (keys(base), keys(ours));
    let mut out: Vec<T> = tip
        .iter()
        .filter(|item| {
            let at = key(item);
            after.contains(&at) || !before.contains(&at)
        })
        .cloned()
        .collect();
    for item in ours {
        let at = key(item);
        if !before.contains(&at) && !out.iter().any(|held| key(held) == at) {
            out.push(item.clone());
        }
    }
    out.sort_by_key(|item| key(item));
    out
}

/// A `deployment_state_conflict` line: the slot, the id kept and the one the
/// default branch had, moved to `duplicates`.
fn conflict(path: &str, slot: &str, kept: &str, had: &str) -> String {
    format!(
        "deployment_state_conflict {path} {slot}: kept \"{kept}\", the default branch had \
         \"{had}\" (moved to duplicates)"
    )
}

/// A binding's id, in either form the record keeps.
fn id_of(binding: &Value) -> &str {
    binding
        .as_str()
        .or_else(|| binding.get("id").and_then(Value::as_str))
        .unwrap_or_default()
}

/// A deployment record's binding as the replay compares it: the id and, for
/// Sysdig, the object form.
#[derive(Clone, Debug, PartialEq)]
struct Bound {
    id: String,
    object: Option<Value>,
}

impl Bound {
    /// The binding as `duplicates` keeps it: a Sysdig object without the
    /// replacement it was making (deployment-state 1.25), else the id.
    fn duplicate(&self) -> Value {
        match &self.object {
            Some(Value::Object(object)) => {
                let mut object = object.clone();
                for key in ["replaces", "replaces_name", "replaces_tuning"] {
                    object.remove(key);
                }
                Value::Object(object)
            }
            _ => Value::String(self.id.clone()),
        }
    }

    /// Takes the replacement *other* is making, when this binding makes none:
    /// whether it did.
    fn replace_as(&mut self, other: &Self) -> bool {
        let (Some(Value::Object(own)), Some(Value::Object(other))) =
            (&mut self.object, &other.object)
        else {
            return false;
        };
        if own.contains_key("replaces") {
            return false;
        }
        for key in ["replaces", "replaces_name", "replaces_tuning"] {
            if let Some(value) = other.get(key) {
                own.insert(key.to_owned(), value.clone());
            }
        }
        true
    }

    /// Whether the binding is *id*, or a Sysdig rename still replacing it.
    fn holds(&self, id: &str) -> bool {
        self.id == id
            || self
                .object
                .as_ref()
                .and_then(replaced)
                .is_some_and(|(replaces, _)| replaces == id)
    }
}

fn bound(record: &DeploymentRecord, platform: &str, tenant: &str) -> Option<(Bound, Vec<Change>)> {
    let id = record.get(platform, tenant)?.to_owned();
    let object = (platform == sysdig::PLATFORM)
        .then(|| record.sysdig.get(tenant).cloned())
        .flatten();
    Some((
        Bound { id, object },
        record.changes_of(platform, tenant).to_vec(),
    ))
}

/// Every (platform, tenant) a side holds a binding, displaced or duplicate
/// for.
fn slots(record: &DeploymentRecord) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for (platform, tenants) in &record.platforms {
        for tenant in tenants.keys() {
            out.insert((platform.clone(), tenant.clone()));
        }
    }
    for held in [&record.displaced, &record.duplicates, &record.joined] {
        for (platform, tenants) in held {
            for tenant in tenants.keys() {
                out.insert((platform.clone(), tenant.clone()));
            }
        }
    }
    out
}

fn ids<'r>(
    held: &'r IndexMap<String, IndexMap<String, Vec<Value>>>,
    platform: &str,
    tenant: &str,
) -> &'r [Value] {
    held.get(platform)
        .and_then(|tenants| tenants.get(tenant))
        .map_or(&[], Vec::as_slice)
}

/// `joined` merged, policy by policy: *tip*'s entries with the policies
/// *ours* added since *base*, without those it took out. An entry left with
/// no policy goes.
fn merge_joined(base: &[Value], ours: &[Value], tip: &[Value]) -> Vec<Value> {
    let pairs = |list: &[Value]| -> Vec<(String, i64, sysdig::Recorded)> {
        list.iter()
            .filter_map(|entry| sysdig::read(entry).ok())
            .flat_map(|(id, recorded)| {
                let of = recorded.clone();
                (recorded.policies.into_iter()).map(move |policy| (id.clone(), policy, of.clone()))
            })
            .collect()
    };
    let merged = merge_ids(
        &pairs(base),
        &pairs(ours),
        &pairs(tip),
        |(id, policy, _)| (id.clone(), *policy),
    );
    let mut out: Vec<(String, sysdig::Recorded)> = Vec::new();
    for (id, policy, recorded) in merged {
        match out.last_mut() {
            Some((held, entry)) if *held == id => entry.policies.push(policy),
            _ => {
                let entry = sysdig::Recorded::new(recorded.name, vec![policy]);
                out.push((id, entry));
            }
        }
    }
    out.iter()
        .map(|(id, recorded)| sysdig::object(id, recorded))
        .collect()
}

/// *tip*'s `joined` on the tenant with what *ours* changed since *base*
/// ([`merge_joined`]).
fn replay_joined(
    base: &DeploymentRecord,
    ours: &DeploymentRecord,
    tip: &mut DeploymentRecord,
    (platform, tenant): (&str, &str),
) -> Result<(), StateError> {
    let joined = merge_joined(
        ids(&base.joined, platform, tenant),
        ids(&ours.joined, platform, tenant),
        ids(&tip.joined, platform, tenant),
    );
    if joined != ids(&tip.joined, platform, tenant) {
        tip.set_joined(tenant, joined)?;
    }
    Ok(())
}

/// Whether *record* binds or lists *id* on the tenant.
fn names(record: &DeploymentRecord, platform: &str, tenant: &str, id: &str) -> bool {
    let lists = [&record.displaced, &record.duplicates];
    record.get(platform, tenant) == Some(id)
        || lists
            .iter()
            .flat_map(|held| ids(held, platform, tenant))
            .any(|item| id_of(item) == id)
}

/// Whether *record* says that *id* is on the tenant: it binds or lists it, or
/// a Sysdig binding or entry of the record replaces it.
fn tells_of(record: &DeploymentRecord, (platform, tenant, id): (&str, &str, &str)) -> bool {
    bound(record, platform, tenant).is_some_and(|(value, _)| value.holds(id))
        || lists_name(record, (platform, tenant, id))
}

/// Lists in *merged* each id that *ours* or *tip* tells of and *merged* does
/// not, unless one of them dropped what *base* told of: a retire deleted it,
/// or the fold moved it into the shard. One a side holds under `displaced`
/// goes back there, any other under `duplicates` (#4754):
///
/// - the binding that replaced it lost its last change;
/// - the id was listed twice, and each run took out another entry;
/// - its replacement is told of by an entry the merge did not keep.
fn list_lost(
    base: &DeploymentRecord,
    ours: &DeploymentRecord,
    tip: &DeploymentRecord,
    merged: &mut DeploymentRecord,
    (platform, tenant): (&str, &str),
) -> Result<(), StateError> {
    let mut entries: Vec<(bool, Value)> = Vec::new();
    for (displaced, side) in [(true, tip), (true, ours), (false, tip), (false, ours)] {
        let section = if displaced {
            &side.displaced
        } else {
            &side.duplicates
        };
        let list = ids(section, platform, tenant).iter().cloned();
        entries.extend(list.map(|entry| (displaced, entry)));
    }
    for side in [tip, ours] {
        if let Some((value, _)) = bound(side, platform, tenant) {
            entries.push((false, value.duplicate()));
            entries.extend((value.object.as_ref().and_then(replaced)).map(|(_, old)| (false, old)));
        }
    }
    let olds: Vec<_> = entries
        .iter()
        .filter_map(|(displaced, entry)| Some((*displaced, replaced(entry)?.1)))
        .collect();
    entries.extend(olds);
    for (displaced, entry) in entries {
        let at = (platform, tenant, id_of(&entry));
        let dropped = tells_of(base, at) && !(tells_of(ours, at) && tells_of(tip, at));
        if dropped || tells_of(merged, at) {
            continue;
        }
        let section = if displaced {
            &merged.displaced
        } else {
            &merged.duplicates
        };
        let mut list = ids(section, platform, tenant).to_vec();
        list.push(entry);
        list.sort_by(|a, b| id_of(a).cmp(id_of(b)));
        if displaced {
            merged.set_displaced(platform, tenant, list)?;
        } else {
            merged.set_duplicates(platform, tenant, list)?;
        }
    }
    Ok(())
}

/// Sets *tip*'s `displaced` and `duplicates` on the tenant, neither holding
/// the id *tip* binds. Only a list that changed is set: a platform that keeps
/// no id has no `displaced` to clear.
fn set_lists(
    tip: &mut DeploymentRecord,
    (platform, tenant): (&str, &str),
    displaced: Vec<Value>,
    duplicates: Vec<Value>,
) -> Result<(), StateError> {
    let bound = tip.get(platform, tenant);
    let displaced: Vec<Value> = displaced
        .into_iter()
        .filter(|item| Some(id_of(item)) != bound)
        .collect();
    if displaced != ids(&tip.displaced, platform, tenant) {
        tip.set_displaced(platform, tenant, displaced)?;
    }
    if duplicates != ids(&tip.duplicates, platform, tenant) {
        tip.set_duplicates(platform, tenant, duplicates)?;
    }
    Ok(())
}

/// The rule only the tip says the *kept* Sysdig rule replaces: this run bound
/// the same rule before the rename's record was published, and neither its
/// base nor its own binding names the other. The kept binding takes the
/// replacement over; when it is replacing another rule itself, the answer is
/// the tip's rule, to be listed. No id is forgotten.
fn still_replaced(
    kept: &mut Bound,
    base: Option<&Bound>,
    tip: Option<&Bound>,
    retired: impl Fn(&str) -> bool,
) -> Option<Value> {
    let tip = tip.filter(|tip| tip.id == kept.id)?;
    let (id, object) = tip.object.as_ref().and_then(replaced)?;
    let known = kept.holds(&id) || base.is_some_and(|base| base.holds(&id)) || retired(&id);
    (!known && !kept.replace_as(tip)).then_some(object)
}

/// Replays *ours*' delta from *base* onto *tip*, one deployment record
/// ([module docs](self)); the `deployment_state_conflict` lines, *path* the
/// record's path as printed.
///
/// # Errors
///
/// The merged record is one the record's checks refuse
/// (`deployment_state_shape`); *tip* is then left part-way, and the caller
/// writes nothing.
pub fn replay_deployment(
    base: &DeploymentRecord,
    ours: &DeploymentRecord,
    tip: &mut DeploymentRecord,
    path: &str,
) -> Result<Vec<String>, StateError> {
    let mut conflicts = Vec::new();
    let before = tip.clone();
    let all: BTreeSet<_> = slots(base).into_iter().chain(slots(ours)).collect();
    for (platform, tenant) in &all {
        let sides = [base, ours, &*tip].map(|record| bound(record, platform, tenant));
        let mut merged = merge_slot(
            as_slot(sides[0].as_ref()),
            as_slot(sides[1].as_ref()),
            as_slot(sides[2].as_ref()),
            |a, b| a.id == b.id,
        );
        let mut duplicates = merge_ids(
            ids(&base.duplicates, platform, tenant),
            ids(&ours.duplicates, platform, tenant),
            ids(&tip.duplicates, platform, tenant),
            |item| id_of(item).to_owned(),
        );
        let displaced = merge_ids(
            ids(&base.displaced, platform, tenant),
            ids(&ours.displaced, platform, tenant),
            ids(&tip.displaced, platform, tenant),
            |item| id_of(item).to_owned(),
        );
        // An id the run took out of its own lists (a retire deleted it) is
        // not set aside again, whoever binds it at the tip.
        let retired =
            |id: &str| names(base, platform, tenant, id) && !names(ours, platform, tenant, id);
        // A displaced id stays under `displaced`: one that a side holds there
        // is no duplicate, and goes back below when the merge took it out.
        let listed = |duplicates: &[Value], id: &str| {
            (displaced.iter())
                .chain(ids(&ours.displaced, platform, tenant))
                .chain(ids(&before.displaced, platform, tenant))
                .chain(duplicates)
                .any(|item| id_of(item) == id)
        };
        let [base_bound, _, tip_bound] = sides
            .each_ref()
            .map(|side| side.as_ref().map(|(value, _)| value));
        if let Some((kept, _)) = &mut merged.slot
            && let Some(object) = still_replaced(kept, base_bound, tip_bound, retired)
            && !listed(&duplicates, id_of(&object))
        {
            duplicates.push(object);
            duplicates.sort_by(|a, b| id_of(a).cmp(id_of(b)));
        }
        if let Some(aside) = &merged.aside {
            if !retired(&aside.id) {
                if let Some((kept, _)) = &merged.slot {
                    conflicts.push(conflict(
                        path,
                        &format!("{platform}/{tenant}"),
                        &kept.id,
                        &aside.id,
                    ));
                }
                if !listed(&duplicates, &aside.id) {
                    duplicates.push(aside.duplicate());
                }
            }
            // The rule the set-aside binding was replacing (its retire has
            // not run, or failed: on a PREVIEW-only tenant no shard holds
            // it) loses its `replaces` with it, so it is listed on its own,
            // even when this run deleted the binding itself, unless the kept
            // binding is it or still replaces it.
            let kept = merged.slot.as_ref().map(|(value, _)| value);
            if let Some((id, object)) = aside.object.as_ref().and_then(replaced)
                && !kept.is_some_and(|kept| kept.holds(&id))
                && !retired(&id)
                && !listed(&duplicates, &id)
            {
                duplicates.push(object);
            }
            duplicates.sort_by(|a, b| id_of(a).cmp(id_of(b)));
        }
        tip.unbind(platform, tenant);
        if let Some((value, changes)) = &merged.slot {
            duplicates.retain(|item| id_of(item) != value.id);
            tip.platforms
                .entry(platform.clone())
                .or_default()
                .insert(tenant.clone(), value.id.clone());
            tip.changes
                .entry(platform.clone())
                .or_default()
                .insert(tenant.clone(), changes.clone());
            if let Some(object) = &value.object {
                tip.sysdig.insert(tenant.clone(), object.clone());
            }
        }
        set_lists(tip, (platform, tenant), displaced, duplicates)?;
        list_lost(base, ours, &before, tip, (platform, tenant))?;
        replay_joined(base, ours, tip, (platform, tenant))?;
    }
    for (key, value) in &ours.extra {
        tip.extra
            .entry(key.clone())
            .or_insert_with(|| value.clone());
    }
    tip.validate()?;
    Ok(conflicts)
}

/// Replays *ours*' delta from *base* onto *tip*, one Sysdig Falco
/// definitions record, entry by key; the `deployment_state_conflict` lines.
///
/// # Errors
///
/// As [`replay_deployment`].
pub fn replay_falco(
    base: &FalcoRecord,
    ours: &FalcoRecord,
    tip: &mut FalcoRecord,
    path: &str,
) -> Result<Vec<String>, StateError> {
    type Value = (String, Option<u64>);
    let entry = |record: &FalcoRecord, key: &Key| {
        record
            .entries
            .iter()
            .find(|entry| &entry.key == key)
            .map(|entry| ((entry.id.clone(), entry.version), entry.changes.clone()))
    };
    let keys: BTreeSet<Key> = [base, ours]
        .iter()
        .flat_map(|record| record.entries.iter().map(|entry| entry.key.clone()))
        .collect();
    let mut conflicts = Vec::new();
    let mut aside = Vec::new();
    for key in &keys {
        let sides: [Option<(Value, Vec<Change>)>; 3] =
            [base, ours, &*tip].map(|record| entry(record, key));
        let merged = merge_slot(
            as_slot(sides[0].as_ref()),
            as_slot(sides[1].as_ref()),
            as_slot(sides[2].as_ref()),
            |a, b| a.0 == b.0,
        );
        tip.entries.retain(|entry| &entry.key != key);
        // An id the run took out of its own lists (a retire deleted it) is
        // not set aside again, whoever binds it at the tip.
        let listed = |record: &FalcoRecord, id: &str| {
            record
                .entries
                .iter()
                .any(|entry| &entry.key == key && entry.id == id)
                || record
                    .displaced
                    .iter()
                    .chain(&record.duplicates)
                    .any(|item| &item.key == key && item.id == id)
        };
        if let Some((had, _)) = merged
            .aside
            .filter(|(had, _)| !listed(base, had) || listed(ours, had))
        {
            if let Some(((id, _), _)) = &merged.slot {
                conflicts.push(conflict(
                    path,
                    &format!("{}/{}", key.kind.as_str(), key.name),
                    id,
                    &had,
                ));
            }
            aside.push(FalcoId::new(key.clone(), had));
        }
        if let Some(((id, version), changes)) = merged.slot {
            tip.entries.push(FalcoEntry {
                key: key.clone(),
                id,
                version,
                changes,
            });
        }
    }
    tip.entries.sort_by(|a, b| a.key.cmp(&b.key));
    let bound: BTreeSet<String> = tip.entries.iter().map(|entry| entry.id.clone()).collect();
    let falco_key = |item: &FalcoId| item.clone();
    let mut displaced: Vec<FalcoId> =
        merge_ids(&base.displaced, &ours.displaced, &tip.displaced, falco_key)
            .into_iter()
            .filter(|item| !bound.contains(&item.id))
            .collect();
    let mut duplicates = merge_ids(
        &base.duplicates,
        &ours.duplicates,
        &tip.duplicates,
        falco_key,
    );
    for item in aside {
        if !displaced.iter().any(|held| held.id == item.id) && !duplicates.contains(&item) {
            duplicates.push(item);
        }
    }
    duplicates.retain(|item| !bound.contains(&item.id));
    // An id listed twice, of which each run took out another entry (#4754).
    let twice = |item: &&FalcoId| {
        let lists = |record: &FalcoRecord| {
            record.displaced.contains(item) || record.duplicates.contains(item)
        };
        lists(ours) && lists(tip) && !bound.contains(&item.id)
    };
    for item in tip.displaced.iter().chain(&ours.displaced).filter(twice) {
        if !displaced.contains(item) && !duplicates.contains(item) {
            displaced.push(item.clone());
        }
    }
    displaced.sort();
    duplicates.sort();
    tip.set_displaced(displaced)?;
    tip.set_duplicates(duplicates)?;
    for (key, value) in &ours.extra {
        tip.extra
            .entry(key.clone())
            .or_insert_with(|| value.clone());
    }
    tip.validate()?;
    Ok(conflicts)
}

/// Replays *ours*' delta from *base* onto *tip*, one Splunk search macros
/// record, entry by identity; the `deployment_state_conflict` lines. A macro
/// has no vendor id that two runs could each have created, so an entry this
/// run changed takes this run's owner, sharing and `updated`. The one
/// conflict is an entry this run held that the merge leaves with no change
/// (another run removed the rest): it has nowhere to be set aside.
///
/// # Errors
///
/// As [`replay_deployment`].
pub fn replay_macros(
    base: &MacrosRecord,
    ours: &MacrosRecord,
    tip: &mut MacrosRecord,
    path: &str,
) -> Result<Vec<String>, StateError> {
    let mut conflicts = Vec::new();
    let entry = |record: &MacrosRecord, key: &super::inflight::MacroKey| {
        record
            .entries
            .iter()
            .find(|entry| &entry.key == key)
            .map(|entry| {
                let mut fields = entry.clone();
                fields.changes = Vec::new();
                (fields, entry.changes.clone())
            })
    };
    let keys: BTreeSet<_> = [base, ours]
        .iter()
        .flat_map(|record| record.entries.iter().map(|entry| entry.key.clone()))
        .collect();
    for key in &keys {
        let sides: [Option<(MacroEntry, Vec<Change>)>; 3] =
            [base, ours, &*tip].map(|record| entry(record, key));
        let merged = merge_slot(
            as_slot(sides[0].as_ref()),
            as_slot(sides[1].as_ref()),
            as_slot(sides[2].as_ref()),
            |_, _| true,
        );
        tip.entries.retain(|entry| &entry.key != key);
        // Both sides emptied an entry this run still held: a macro has no
        // id to set aside, so the stanza is no longer recorded anywhere.
        if merged.slot.is_none() && sides[1].is_some() && sides[2].is_some() {
            conflicts.push(format!(
                "deployment_state_conflict {path} {}/{}({}): no change holds the macro any \
                 more (this run and another removed its changes); it is no longer recorded \
                 and stays on the tenant until it is removed by hand",
                key.app, key.name, key.arity
            ));
        }
        if let Some((mut entry, changes)) = merged.slot {
            entry.changes = changes;
            tip.entries.push(entry);
        }
    }
    tip.entries.sort_by(|a, b| a.key.cmp(&b.key));
    for (key, value) in &ours.extra {
        tip.extra
            .entry(key.clone())
            .or_insert_with(|| value.clone());
    }
    tip.validate()?;
    Ok(conflicts)
}

#[cfg(test)]
#[path = "replay_tests.rs"]
mod tests;
