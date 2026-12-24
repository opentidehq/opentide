//! The inflight id records of pull-request staging (deployment-state,
//! "Inflight id record"; #4502) and what the fold, the replay and the retire
//! read beside them: a rule's shard, a tenant's Falco state file, the change
//! states the CI job writes, and the facts of the tenants and the tip.
//!
//! Everything is drawn from small pools (a few tenants, four ids a platform,
//! nine changes), so that a record, a shard and another run's record meet on
//! the same binding, the same id and the same change: that is where the fold
//! displaces, the replay sets aside and the retire leaves a rule alone.
//!
//! A record is a [`Side`] (places, each a [`Slot`]) written as JSON in the
//! form the writer keeps ([`deployment_json`], [`falco_json`],
//! [`macros_json`]). [`worn`] leaves most of them so, [`broken`] breaks one
//! constraint of the reader in some, and [`altered`] changes one value
//! anywhere in others, which may still read.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Map, Value, json};

use super::Draw;
use crate::{choose, dispatch};

/// The rule the records are of.
pub const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

/// The tenants. The file names of the name-keyed records too.
pub const TENANTS: [&str; 2] = ["lab", "prod"];

/// The platforms a deployment record binds, each with the ids it takes there
/// in the record's order: two that number their rules (Sysdig's binding is an
/// object), two of free text (one of `HarfangLab`'s is the rule's own UUID, a
/// derived address), one whose ids have a pattern, and one that keeps no id.
pub const PLATFORMS: [(&str, [&str; 4]); 6] = [
    ("crowdstrike", ["a1f3", "b2 c4", "c3", "d4"]),
    (
        "exabeam",
        [
            "1f0c2f60-6e0b-4c0e-9d53-0d8f3a1b2c01",
            "1f0c2f60-6e0b-4c0e-9d53-0d8f3a1b2c02",
            "1f0c2f60-6e0b-4c0e-9d53-0d8f3a1b2c03",
            "1f0c2f60-6e0b-4c0e-9d53-0d8f3a1b2c04",
        ],
    ),
    ("harfanglab", [UUID, "5a", "6b", "7c"]),
    ("sentinel_one", ["100", "41", "42", "7"]),
    ("splunk", ["Rule A", "Rule B", "Threat - A - Rule", "é"]),
    ("sysdig", ["100", "41", "42", "7"]),
];

/// The platform that keeps no id, in [`PLATFORMS`].
pub const DERIVED: usize = 4;

/// Sysdig, in [`PLATFORMS`].
const SYSDIG: usize = 5;

/// The keys of a Falco record, in its order: kind, name, append.
pub const FALCO_KEYS: [(&str, &str, bool); 4] = [
    ("list", "ports", false),
    ("macro", "shells", false),
    ("macro", "shells", true),
    ("macro", "spawned", false),
];

/// The ids of a Falco record, in its order. An id is of one definition: a key
/// has ids of its own ([`falco_id`]), and the few drawn as one of these may
/// meet under two, which the replay refuses.
const FALCO_IDS: [&str; 4] = ["100", "41", "42", "7"];

/// The id of the definition at `at`: its own, or one any key may have.
fn falco_id(at: usize, held: &Held) -> String {
    let id = FALCO_IDS[held.id];
    if held.tuning {
        id.to_owned()
    } else {
        format!("{id}{at}")
    }
}

/// The keys of a macros record, in its order: app, name, arity.
pub const MACRO_KEYS: [(&str, &str, u64); 4] = [
    ("DA-ESS", "get_user", 0),
    ("search", "get_user", 0),
    ("search", "get_user", 2),
    ("search", "sec_index", 0),
];

/// The forges, in the record's order.
pub const FORGES: [&str; 3] = ["azure", "github", "gitlab"];

/// When a change last deployed. The second is the first's instant in another
/// offset, and the last is no instant.
const TIMES: [&str; 4] = [
    "2026-12-20T10:00:00Z",
    "2026-12-20T11:00:00+01:00",
    "2026-12-22T09:30:00Z",
    "yesterday",
];

/// A change that holds a binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    /// Its forge, of [`FORGES`].
    pub forge: usize,
    /// Its number.
    pub number: u64,
    /// The rule's version it deployed.
    pub version: u64,
    /// When, of a small pool of times.
    pub at: &'static str,
    /// Whether an earlier fold saw it merged.
    pub merged: bool,
}

/// An id as a slot holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
    /// The id, an index into the ids of its platform or record.
    pub id: usize,
    /// The id a Sysdig binding replaces.
    pub replaces: Option<usize>,
    /// Whether a Sysdig binding is a tuning (a macro: shared globally).
    pub tuning: bool,
    /// What goes beside the id: a Sysdig binding's policies, a Falco entry's
    /// version (none at 0), a macro's `updated` (none at 0).
    pub beside: u64,
}

/// One place of a record: a tenant of a platform, or a key.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Slot {
    /// Its binding, with the changes that hold it.
    pub binding: Option<(Held, Vec<Change>)>,
    /// What the fold displaced there.
    pub displaced: Vec<Held>,
    /// What was found in conflict there.
    pub duplicates: Vec<Held>,
    /// The policies a Sysdig rule was put in beside the shard, by its id.
    pub joined: Vec<Held>,
}

/// A record: its places, by index.
pub type Side = BTreeMap<usize, Slot>;

/// How a file was written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wear {
    /// As the writer writes it: it reads, and is written back byte for byte.
    Clean,
    /// With one constraint of its reader broken: it is refused.
    Broken,
    /// With one value changed, which may read or not.
    Altered,
}

/// A drawn file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    /// Its text.
    pub text: String,
    /// How it was written.
    pub wear: Wear,
}

/// What the forge, the tenants and the tip answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    /// The states file's entries: forge, number, state.
    pub states: Vec<(usize, u64, &'static str)>,
    /// The states file.
    pub text: String,
    /// The answers a question picks from ([`Facts::answer`]): `None` cannot
    /// be read.
    pub answers: Vec<Option<bool>>,
    /// The rule's version at the tip.
    pub tip_version: Option<u64>,
}

impl Facts {
    /// The answer to `question`, the same whenever it is asked.
    #[must_use]
    pub fn answer(&self, question: &str) -> Option<bool> {
        let at = crate::oracles::fingerprint(question.as_bytes());
        let len = u64::try_from(self.answers.len()).unwrap_or(1).max(1);
        // The high bits: FNV's low ones hardly mix.
        let at = usize::try_from((at >> 32) % len).unwrap_or(0);
        self.answers.get(at).copied().flatten()
    }
}

/// What a deploy run writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Act {
    /// `inflight_created`, or `inflight_sysdig` for Sysdig.
    Create,
    /// `inflight_derived`.
    Derive,
    /// `inflight_used`.
    Use,
    /// `inflight_sysdig_used`: Sysdig's alone, else [`Act::Use`].
    Keep,
    /// `inflight_deleted`.
    Delete,
    /// `record_created`, or `record_sysdig` for Sysdig.
    Release,
    /// `record_deleted`.
    Retract,
}

/// One write of a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Op {
    /// What it writes.
    pub act: Act,
    /// The platform, of [`PLATFORMS`].
    pub platform: usize,
    /// The tenant, of [`TENANTS`].
    pub tenant: usize,
    /// The binding.
    pub held: Held,
    /// The change of the run.
    pub change: Change,
    /// Whether the disk refuses the write.
    pub refused: bool,
    /// The id a Sysdig run took off the tenant, and whether it deleted it
    /// (else it found it gone).
    pub ended: Option<(usize, bool)>,
}

/// `below(n)` as a number of a record.
fn number(draw: &mut Draw<'_, '_>, lo: i64, hi: i64) -> u64 {
    draw.range(lo, hi).unsigned_abs()
}

fn change(draw: &mut Draw<'_, '_>) -> Change {
    Change {
        forge: draw.below(FORGES.len()),
        number: number(draw, 1, 3),
        version: number(draw, 1, 4),
        at: draw.pick(&TIMES),
        merged: draw.chance(1, 4),
    }
}

/// `list` sorted by forge and number, one of each (the first).
fn sorted(mut list: Vec<Change>) -> Vec<Change> {
    list.sort_by_key(|change| (change.forge, change.number));
    list.dedup_by_key(|change| (change.forge, change.number));
    list
}

/// One to three changes, as a record lists them.
fn changes(draw: &mut Draw<'_, '_>) -> Vec<Change> {
    let count = number(draw, 1, 3);
    sorted((0..count).map(|_| change(draw)).collect())
}

fn held(draw: &mut Draw<'_, '_>) -> Held {
    Held {
        id: draw.below(4),
        replaces: if draw.chance(1, 3) {
            Some(draw.below(4))
        } else {
            None
        },
        tuning: draw.chance(1, 4),
        beside: number(draw, 0, 2),
    }
}

/// None to two ids, as a record lists them: sorted, one of each.
fn listed(draw: &mut Draw<'_, '_>) -> Vec<Held> {
    if !draw.chance(1, 3) {
        return Vec::new();
    }
    let count = number(draw, 1, 2);
    let mut list: Vec<Held> = (0..count).map(|_| held(draw)).collect();
    list.sort_by_key(|held| held.id);
    list.dedup_by_key(|held| held.id);
    list
}

/// Whether the place *at* of a record of *places* has `joined`: a tenant of
/// Sysdig's.
fn joins(at: usize, places: usize) -> bool {
    places == PLACES && place(at).0 == SYSDIG
}

/// A place, with what its rule joined when it *joins* policies.
fn slot(draw: &mut Draw<'_, '_>, joins: bool) -> Slot {
    Slot {
        binding: if draw.chance(5, 6) {
            Some((held(draw), changes(draw)))
        } else {
            None
        },
        displaced: listed(draw),
        duplicates: listed(draw),
        joined: if joins { listed(draw) } else { Vec::new() },
    }
}

/// A record of one to four of `places` places.
pub fn side(draw: &mut Draw<'_, '_>, places: usize) -> Side {
    let count = number(draw, 1, 4);
    (0..count)
        .map(|_| {
            let at = draw.below(places);
            (at, slot(draw, joins(at, places)))
        })
        .collect()
}

/// `slot` with some of its changes gone, and maybe one more.
fn rechanged(draw: &mut Draw<'_, '_>, slot: &Slot) -> Slot {
    let mut out = slot.clone();
    if let Some((_, list)) = &mut out.binding {
        list.retain(|_| draw.chance(2, 3));
        if list.is_empty() || draw.flip() {
            // First, so that it is the one kept of its number.
            list.insert(0, change(draw));
        }
        *list = sorted(std::mem::take(list));
    }
    out
}

/// `slot` bound to another id, the changes kept or a run's own.
fn rebound(draw: &mut Draw<'_, '_>, slot: &Slot) -> Slot {
    let list = match &slot.binding {
        Some((_, list)) if draw.flip() => list.clone(),
        _ => changes(draw),
    };
    Slot {
        binding: Some((held(draw), list)),
        ..slot.clone()
    }
}

/// `slot` after a conflict: its binding among the duplicates.
fn set_aside(slot: &Slot) -> Slot {
    let mut out = slot.clone();
    if let Some((held, _)) = out.binding.take() {
        out.duplicates.retain(|other| other.id != held.id);
        out.duplicates.push(held);
        out.duplicates.sort_by_key(|held| held.id);
    }
    out
}

/// `slot` after a retire: its binding and its lists settled.
fn emptied(draw: &mut Draw<'_, '_>, slot: &Slot) -> Slot {
    Slot {
        binding: slot.binding.clone().filter(|_| draw.flip()),
        ..Slot::default()
    }
}

/// A record another run made of `base`: most places as they were, some with
/// other changes, another id, a binding set aside or gone, and maybe a place
/// `base` does not hold.
pub fn related(draw: &mut Draw<'_, '_>, base: &Side, places: usize) -> Side {
    let mut out = Side::new();
    for (place, held) in base {
        let next = choose!(*draw;
            4 => held.clone(),
            4 => rechanged(draw, held),
            3 => rebound(draw, held),
            1 => set_aside(held),
            1 => emptied(draw, held),
            else 1 => slot(draw, joins(*place, places)),
        );
        out.insert(*place, next);
    }
    if draw.chance(1, 3) {
        let place = draw.below(places);
        let fresh = slot(draw, joins(place, places));
        out.entry(place).or_insert(fresh);
    }
    out
}

/// `list` as a record writes it.
fn changes_json(list: &[Change], with_version: bool) -> Value {
    list.iter()
        .map(|change| {
            let forge = FORGES[change.forge];
            let mut object = json!({
                "platform": forge,
                "number": change.number,
                "url": format!("https://{forge}.example.org/{}", change.number),
                "recorded_at": change.at,
            });
            if with_version {
                object["version"] = change.version.into();
            }
            if change.merged {
                object["merged"] = true.into();
            }
            object
        })
        .collect()
}

/// `held` as `platform` keeps it: the id, or a Sysdig object.
pub fn held_json(platform: usize, held: &Held) -> Value {
    let (_, ids) = PLATFORMS[platform];
    let id = ids[held.id];
    if platform != SYSDIG {
        return id.into();
    }
    // A tuning joins no policy.
    let policies: Vec<u64> = if held.tuning {
        Vec::new()
    } else {
        (1..=held.beside).collect()
    };
    let mut object = json!({"id": id, "name": format!("Rule {id}"), "policies": policies});
    if held.tuning {
        object["tuning"] = true.into();
    }
    if let Some(replaces) = held.replaces.filter(|replaces| *replaces != held.id) {
        object["replaces"] = ids[replaces].into();
        object["replaces_name"] = format!("Rule {}", ids[replaces]).into();
        if held.beside == 2 {
            object["replaces_tuning"] = true.into();
        }
    }
    object
}

/// `held` as `joined` keeps it: a Sysdig rule and one policy or more, of its
/// own three.
fn joined_json(held: &Held) -> Value {
    let id = PLATFORMS[SYSDIG].1[held.id];
    let policies = match held.beside {
        0 => json!([3]),
        1 => json!([2, 3]),
        _ => json!([2]),
    };
    json!({"id": id, "name": format!("Rule {id}"), "policies": policies})
}

/// `value` under `platform` and `tenant` of `section`.
fn put(section: &mut Map<String, Value>, platform: &str, tenant: &str, value: Value) {
    let tenants = section
        .entry(platform.to_owned())
        .or_insert_with(|| json!({}));
    tenants[tenant] = value;
}

/// The platform and the tenant a deployment record's place is.
#[must_use]
pub fn place(at: usize) -> (usize, usize) {
    (at / TENANTS.len(), at % TENANTS.len())
}

/// How many places a deployment record has.
pub const PLACES: usize = PLATFORMS.len() * TENANTS.len();

/// `side` as a deployment record, or `None` when it holds nothing. A platform
/// that keeps no id has no `displaced`, and does not list the address it
/// binds. Only Sysdig has `joined`, each entry with a policy.
#[must_use]
pub fn deployment_json(side: &Side) -> Option<Value> {
    let (mut platforms, mut changes) = (Map::new(), Map::new());
    let (mut displaced, mut duplicates, mut joined) = (Map::new(), Map::new(), Map::new());
    for (at, slot) in side {
        let (platform, tenant) = place(*at);
        let (name, tenant) = (PLATFORMS[platform].0, TENANTS[tenant]);
        let mut bound = None;
        if let Some((held, list)) = &slot.binding {
            bound = Some(held.id);
            put(&mut platforms, name, tenant, held_json(platform, held));
            put(&mut changes, name, tenant, changes_json(list, true));
        }
        let derived = platform == DERIVED;
        for (section, list, kept) in [
            (&mut displaced, &slot.displaced, !derived),
            (&mut duplicates, &slot.duplicates, true),
        ] {
            let list: Vec<Value> = list
                .iter()
                .filter(|held| kept && !(derived && bound == Some(held.id)))
                .map(|held| held_json(platform, held))
                .collect();
            if !list.is_empty() {
                put(section, name, tenant, list.into());
            }
        }
        if platform == SYSDIG && !slot.joined.is_empty() {
            let list: Vec<Value> = slot.joined.iter().map(joined_json).collect();
            put(&mut joined, name, tenant, list.into());
        }
    }
    let mut out = json!({
        "schema": "inflight.deployment::1.0",
        "object_uuid": UUID,
        "platforms": platforms,
        "changes": changes,
    });
    for (name, section) in [
        ("displaced", &displaced),
        ("duplicates", &duplicates),
        ("joined", &joined),
    ] {
        if !section.is_empty() {
            out[name] = section.clone().into();
        }
    }
    let empty = [&platforms, &displaced, &duplicates, &joined];
    let holds = !empty.iter().all(|section| section.is_empty());
    holds.then_some(out)
}

/// The bindings of `side` as the rule's shard, which holds no address of a
/// platform that keeps no id; `None` when none is left.
#[must_use]
pub fn shard_json(side: &Side) -> Option<Value> {
    let mut platforms = Map::new();
    for (at, slot) in side {
        let (platform, tenant) = place(*at);
        if let Some((held, _)) = slot.binding.as_ref().filter(|_| platform != DERIVED) {
            let value = held_json(platform, held);
            put(
                &mut platforms,
                PLATFORMS[platform].0,
                TENANTS[tenant],
                value,
            );
        }
    }
    (!platforms.is_empty()).then(
        || json!({"schema": "deployment.state::1.0", "object_uuid": UUID, "platforms": platforms}),
    )
}

/// `id` of the Falco key at `at`, as a record names it.
fn falco_id_json(at: usize, held: &Held) -> Value {
    let (kind, name, append) = FALCO_KEYS[at];
    json!({"kind": kind, "name": name, "append": append, "id": falco_id(at, held)})
}

/// The entries of `side` whose id no earlier entry binds: a vendor's id is one
/// entry's.
fn entries(side: &Side) -> Vec<(usize, &Held, &[Change])> {
    let mut taken = BTreeSet::new();
    side.iter()
        .filter_map(|(at, slot)| {
            let (held, list) = slot.binding.as_ref()?;
            taken
                .insert(held.id)
                .then_some((*at, held, list.as_slice()))
        })
        .collect()
}

/// `side` as the Falco record of `tenant`, or `None` when it holds nothing.
/// Neither list names an entry's own id.
#[must_use]
pub fn falco_json(side: &Side, tenant: &str) -> Option<Value> {
    let bound = entries(side);
    let written: Vec<Value> = bound
        .iter()
        .map(|(at, held, list)| {
            let mut entry = falco_id_json(*at, held);
            if held.beside > 0 {
                entry["version"] = held.beside.into();
            }
            entry["changes"] = changes_json(list, false);
            entry
        })
        .collect();
    let ids = |of: fn(&Slot) -> &[Held]| -> Vec<Value> {
        side.iter()
            .flat_map(|(at, slot)| of(slot).iter().map(move |held| (*at, held)))
            .filter(|(at, held)| !bound.iter().any(|(k, own, _)| k == at && own.id == held.id))
            .map(|(at, held)| falco_id_json(at, held))
            .collect()
    };
    let lists = [
        ("displaced", ids(|slot| slot.displaced.as_slice())),
        ("duplicates", ids(|slot| slot.duplicates.as_slice())),
    ];
    let holds = !written.is_empty() || lists.iter().any(|(_, list)| !list.is_empty());
    let mut out = json!({
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": tenant,
        "entries": written,
    });
    for (name, list) in lists {
        if !list.is_empty() {
            out[name] = list.into();
        }
    }
    holds.then_some(out)
}

/// The entries of `side` as the Falco state file of `tenant`, or `None` when
/// it has none.
#[must_use]
pub fn falco_state_json(side: &Side, tenant: &str) -> Option<Value> {
    let entries: Vec<Value> = entries(side)
        .iter()
        .map(|(at, held, _)| {
            let mut entry = falco_id_json(*at, held);
            if held.beside > 0 {
                entry["version"] = held.beside.into();
            }
            entry
        })
        .collect();
    (!entries.is_empty())
        .then(|| json!({"schema": "sysdig.falco.state::1.0", "tenant": tenant, "entries": entries}))
}

/// `side` as the macros record of `tenant`, or `None` when it has no entry.
#[must_use]
pub fn macros_json(side: &Side, tenant: &str) -> Option<Value> {
    let entries: Vec<Value> = side
        .iter()
        .filter_map(|(at, slot)| {
            let (held, list) = slot.binding.as_ref()?;
            let (app, name, arity) = MACRO_KEYS[*at];
            let mut entry = json!({
                "app": app,
                "name": name,
                "arity": arity,
                "owner": "nobody",
                "sharing": if held.tuning { "global" } else { "app" },
                "changes": changes_json(list, false),
            });
            if held.beside > 0 {
                entry["updated"] = format!("2026-12-2{}T00:00:00+00:00", held.beside).into();
            }
            Some(entry)
        })
        .collect();
    (!entries.is_empty()).then(
        || json!({"schema": "splunk.macros.inflight::1.0", "tenant": tenant, "entries": entries}),
    )
}

/// `value` as a state file is written.
#[must_use]
pub fn state_text(value: &Value) -> String {
    format!("{value:#}\n")
}

/// `text` without its last `}`.
fn cut(text: &str) -> String {
    text.trim_end().trim_end_matches('}').trim_end().to_owned()
}

/// `value` with `key` set to `to`, as text.
fn with(value: &Value, key: &str, to: Value) -> String {
    let mut out = value.clone();
    out[key] = to;
    state_text(&out)
}

/// `value` without its schema, as text.
fn unnamed(value: &Value) -> String {
    let mut out = value.clone();
    if let Some(object) = out.as_object_mut() {
        object.remove("schema");
    }
    state_text(&out)
}

/// The text of the inflight record `value` with one constraint of its reader
/// broken.
pub fn broken(draw: &mut Draw<'_, '_>, value: &Value) -> String {
    let whole = state_text(value);
    choose!(*draw;
        1 => cut(&whole),
        1 => format!("[{whole}]"),
        1 => unnamed(value),
        1 => with(value, "schema", "deployment.state::1.0".into()),
        1 => with(value, "object_uuid", 7.into()).replace("\"tenant\": \"", "\"tenant\": \" "),
        1 => with(value, "displaced", json!([])),
        1 => with(value, "duplicates", json!({})),
        1 if value.get("platforms").is_some() => with(value, "joined", json!({})),
        else 1 => with(value, "entries", json!({})).replace("\"platforms\": {", "\"platforms\": [{"),
    )
}

/// Every place of `value`, as JSON pointers, itself first.
fn pointers(value: &Value) -> Vec<String> {
    let mut out = vec![String::new()];
    let mut at = 0;
    while let Some(pointer) = out.get(at).cloned() {
        match value.pointer(&pointer) {
            Some(Value::Object(object)) => out.extend(
                object
                    .keys()
                    .map(|key| format!("{pointer}/{}", key.replace('~', "~0").replace('/', "~1"))),
            ),
            Some(Value::Array(items)) => {
                out.extend((0..items.len()).map(|index| format!("{pointer}/{index}")));
            }
            _ => {}
        }
        at += 1;
    }
    out
}

/// A value to write over `old`.
fn odd(draw: &mut Draw<'_, '_>, old: &Value) -> Value {
    choose!(*draw;
        2 => "".into(),
        2 => " lab ".into(),
        2 => 0.into(),
        1 => 7.into(),
        1 => "007".into(),
        1 => "../prod".into(),
        1 => true.into(),
        1 => false.into(),
        1 => json!([]),
        1 => json!({}),
        1 => json!([old, old]),
        1 => json!({"id": "7", "name": "x", "policies": [2, 1]}),
        else 1 => Value::Null,
    )
}

/// Turns the list at `at` of `value` around; nothing for what is no list.
fn turned(value: &mut Value, at: &str) {
    if let Some(list) = value.pointer_mut(at).and_then(Value::as_array_mut) {
        list.reverse();
    }
}

/// Takes the key or item at `at` out of `value`, and gives it back under
/// `name` when one is given (an object's only).
fn moved(value: &mut Value, at: &str, name: Option<&str>) {
    let Some((parent, key)) = at.rsplit_once('/') else {
        return;
    };
    match value.pointer_mut(parent) {
        Some(Value::Object(object)) => {
            if let (Some(held), Some(name)) = (object.remove(key), name) {
                object.insert(name.to_owned(), held);
            }
        }
        Some(Value::Array(items)) => {
            if let Ok(index) = key.parse::<usize>() {
                items.remove(index);
            }
        }
        _ => {}
    }
}

/// Puts an [`odd`] value at `at` of `value`.
fn replaced(draw: &mut Draw<'_, '_>, value: &mut Value, at: &str) {
    if let Some(place) = value.pointer_mut(at) {
        *place = odd(draw, place);
    }
}

/// Gives the key at `at` of `value` another name.
fn renamed(draw: &mut Draw<'_, '_>, value: &mut Value, at: &str) {
    let name = draw.pick(&["note", "splunk", "sysdig", "nowhere", " lab", "displaced"]);
    moved(value, at, Some(name));
}

/// The text of `value` with one of its values replaced, removed, renamed or
/// turned around.
pub fn altered(draw: &mut Draw<'_, '_>, value: &Value) -> String {
    let mut out = value.clone();
    let all = pointers(value);
    let at = draw.pick_ref(&all);
    let what = choose!(*draw;
        6 => "replace",
        3 => "remove",
        2 => "rename",
        else 1 => "turn",
    );
    dispatch!(what;
        "replace" => replaced(draw, &mut out, at),
        "remove" => moved(&mut out, at, None),
        "rename" => renamed(draw, &mut out, at),
        else => turned(&mut out, at),
    );
    state_text(&out)
}

/// `value` as a file: most as the writer writes it (a few with a root key a
/// later version adds), some [`broken`], some [`altered`].
pub fn worn(draw: &mut Draw<'_, '_>, value: &Value) -> File {
    let wear = choose!(*draw;
        8 => Wear::Clean,
        1 => Wear::Broken,
        else 3 => Wear::Altered,
    );
    let text = match wear {
        Wear::Clean if draw.chance(1, 6) => with(value, "note", json!({"kept": [1]})),
        Wear::Clean => state_text(value),
        Wear::Broken => broken(draw, value),
        Wear::Altered => altered(draw, value),
    };
    File { text, wear }
}

/// The states file: the entries of `states`, each forge's together.
#[must_use]
pub fn states_text(states: &[(usize, u64, &str)]) -> String {
    let forges: Vec<String> = FORGES
        .iter()
        .enumerate()
        .filter(|(forge, _)| states.iter().any(|(of, _, _)| of == forge))
        .map(|(forge, name)| {
            let changes: Vec<String> = states
                .iter()
                .filter(|(of, _, _)| *of == forge)
                .map(|(_, number, state)| format!("\"{number}\": \"{state}\""))
                .collect();
            format!("\"{name}\": {{{}}}", changes.join(", "))
        })
        .collect();
    format!("{{{}}}\n", forges.join(", "))
}

/// What the forge, the tenants and the tip answer: most changes named, most
/// answers readable.
pub fn facts(draw: &mut Draw<'_, '_>) -> Facts {
    let mut states = Vec::new();
    for forge in 0..FORGES.len() {
        for number in 1..=3 {
            let state = choose!(*draw;
                4 => "merged",
                4 => "closed",
                2 => "open",
                else 2 => "",
            );
            if !state.is_empty() {
                states.push((forge, number, state));
            }
        }
    }
    let unreadable = draw.chance(1, 4);
    let answers = (0..16)
        .map(|_| {
            choose!(*draw;
                4 => Some(true),
                6 => Some(false),
                1 if unreadable => None,
                else 1 => Some(true),
            )
        })
        .collect();
    Facts {
        text: states_text(&states),
        states,
        answers,
        tip_version: Some(number(draw, 0, 4)).filter(|version| *version > 0),
    }
}

/// A states file with one constraint broken: `facts`' entries, and one more
/// the reader refuses.
pub fn broken_states(draw: &mut Draw<'_, '_>, facts: &Facts) -> String {
    let rest = facts.text.trim().trim_start_matches('{').to_owned();
    let and = if rest == "}" { "" } else { ", " };
    let entry = choose!(*draw;
        3 => "\"github\": {\"1\": \"open\", \"1\": \"merged\"}",
        2 => "\"github\": {}, \"github\": {}",
        1 => "\"GitHub\": {\"1\": \"open\"}",
        1 => "\"gitea\": {}",
        1 => "\"x\": [{\"a\": 1, \"a\": 1}]",
        1 => "\"azure\": {\"0\": \"open\"}",
        1 => "\"azure\": {\"07\": \"open\"}",
        1 => "\"azure\": {\"+7\": \"open\"}",
        1 => "\"azure\": {\"7\": \"Merged\"}",
        1 => "\"azure\": {\"7\": null}",
        else 1 => "\"azure\": [7]",
    );
    format!("{{{entry}{and}{rest}")
}

/// One write of a run.
pub fn op(draw: &mut Draw<'_, '_>) -> Op {
    let (platform, tenant) = place(draw.below(PLACES));
    let act = choose!(*draw;
        4 => Act::Create,
        3 => Act::Use,
        2 => Act::Keep,
        2 => Act::Delete,
        2 => Act::Release,
        1 => Act::Retract,
        else 3 => Act::Derive,
    );
    Op {
        act,
        // Only a platform that keeps no id has an address to derive.
        platform: if act == Act::Derive {
            DERIVED
        } else {
            platform
        },
        tenant,
        held: held(draw),
        change: change(draw),
        refused: draw.chance(1, 8),
        ended: if draw.chance(1, 3) {
            Some((draw.below(4), draw.flip()))
        } else {
            None
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::workspace::spread;
    use arbitrary::Unstructured;
    use opentide_workspace::MemoryFs;
    use opentide_workspace::state::fold::ChangeStates;
    use opentide_workspace::state::inflight::{
        DeploymentRecord, FalcoRecord, MacrosRecord, falco_record_dir, macros_record_dir,
        record_dir,
    };
    use opentide_workspace::state::shard::{Shard, state_dir};
    use opentide_workspace::sysdig_falco::{load_state, state_path};
    use std::path::Path;

    const ROOT: &str = "/w";

    fn with_draw<T>(bytes: &[u8], f: impl FnOnce(&mut Draw<'_, '_>) -> T) -> T {
        let mut u = Unstructured::new(bytes);
        f(&mut Draw::new(&mut u))
    }

    fn reads_deployment(text: &str) -> Result<String, String> {
        let fs = MemoryFs::new();
        let path = record_dir(Path::new(ROOT)).join(format!("{UUID}.json"));
        fs.write(&path, text);
        DeploymentRecord::from_file(&fs, &path, Some(UUID))
            .map_err(|error| error.to_string())
            .and_then(|record| record.render().map_err(|error| error.to_string()))
    }

    fn reads_falco(text: &str) -> Result<String, String> {
        let path = falco_record_dir(Path::new(ROOT)).join("lab.json");
        FalcoRecord::from_file(&path, text)
            .map_err(|error| error.to_string())
            .and_then(|record| record.render().map_err(|error| error.to_string()))
    }

    fn reads_macros(text: &str) -> Result<String, String> {
        let path = macros_record_dir(Path::new(ROOT)).join("lab.json");
        MacrosRecord::from_file(&path, text)
            .map_err(|error| error.to_string())
            .and_then(|record| record.render().map_err(|error| error.to_string()))
    }

    fn everything(bytes: &[u8]) -> String {
        with_draw(bytes, |draw| {
            let base = side(draw, PLACES);
            let ours = related(draw, &base, PLACES);
            let keyed = side(draw, FALCO_KEYS.len());
            let mut out = format!("{base:?}{ours:?}");
            for value in [
                deployment_json(&base),
                shard_json(&ours),
                falco_json(&keyed, "lab"),
                falco_state_json(&keyed, "lab"),
                macros_json(&keyed, "lab"),
            ]
            .into_iter()
            .flatten()
            {
                out.push_str(&format!("{:?}", worn(draw, &value)));
                out.push_str(&broken(draw, &value));
                out.push_str(&altered(draw, &value));
            }
            let facts = facts(draw);
            out.push_str(&broken_states(draw, &facts));
            out.push_str(&format!("{facts:?}{:?}", op(draw)));
            out
        })
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("inflight.rs"),
            0xfe67_1340_496e_8ebf,
            |written| {
                for seed in 0..900 {
                    written.add(&everything(&spread(seed)));
                }
                for byte in 0..=255u8 {
                    written.add(&everything(&[byte; 700]));
                }
            },
        );
    }

    /// Each reader gives back, byte for byte, a file as the writer writes it,
    /// and refuses a broken one.
    #[test]
    fn a_clean_file_reads_back_and_a_broken_one_is_refused() {
        type Reader = fn(&str) -> Result<String, String>;
        let mut seen = [[0; 3]; 3];
        for seed in 0..2_000 {
            with_draw(&spread(seed), |draw| {
                let deployment = side(draw, PLACES);
                let keyed = side(draw, FALCO_KEYS.len());
                for (at, (value, read)) in [
                    (deployment_json(&deployment), reads_deployment as Reader),
                    (falco_json(&keyed, "lab"), reads_falco as Reader),
                    (macros_json(&keyed, "lab"), reads_macros as Reader),
                ]
                .into_iter()
                .enumerate()
                {
                    let Some(value) = value else { continue };
                    let file = worn(draw, &value);
                    let read = read(&file.text);
                    match file.wear {
                        Wear::Clean => {
                            assert_eq!(read.as_ref(), Ok(&file.text));
                            seen[at][0] += 1;
                        }
                        Wear::Broken => {
                            assert!(read.is_err(), "read:\n{}", file.text);
                            seen[at][1] += 1;
                        }
                        Wear::Altered => seen[at][2] += usize::from(read.is_ok()),
                    }
                }
            });
        }
        for [clean, broken, altered] in seen {
            assert!(clean > 600 && broken > 60 && altered > 30, "{seen:?}");
        }
    }

    /// The shard and the Falco state file read as they are written.
    #[test]
    fn a_state_file_reads_back() {
        let root = Path::new(ROOT);
        let (mut shards, mut states) = (0, 0);
        for seed in 0..400 {
            with_draw(&spread(seed), |draw| {
                let fs = MemoryFs::new();
                if let Some(value) = shard_json(&side(draw, PLACES)) {
                    let text = state_text(&value);
                    fs.write(state_dir(root).join(format!("{UUID}.json")), text.as_str());
                    let shard = Shard::load(&fs, root, UUID).expect("the shard reads");
                    assert_eq!(shard.render().expect("renders"), text);
                    shards += 1;
                }
                let keyed = side(draw, FALCO_KEYS.len());
                if let Some(value) = falco_state_json(&keyed, "lab") {
                    fs.write(state_path(root, "lab"), state_text(&value));
                    let state = load_state(&fs, root, "lab").expect("the state file reads");
                    assert_eq!(state.entries.len(), entries(&keyed).len());
                    states += 1;
                }
            });
        }
        assert!(shards > 300 && states > 300, "{shards} {states}");
    }

    /// The states file reads and answers as drawn; a broken one is refused.
    #[test]
    fn the_states_file_reads_and_a_broken_one_is_refused() {
        for seed in 0..600 {
            with_draw(&spread(seed), |draw| {
                let facts = facts(draw);
                assert!(ChangeStates::parse(&facts.text).is_ok(), "{}", facts.text);
                let broken = broken_states(draw, &facts);
                assert!(ChangeStates::parse(&broken).is_err(), "read:\n{broken}");
            });
        }
        assert_eq!(states_text(&[]), "{}\n");
        assert_eq!(
            states_text(&[(0, 7, "open"), (2, 1, "closed"), (2, 2, "merged")]),
            "{\"azure\": {\"7\": \"open\"}, \"gitlab\": {\"1\": \"closed\", \"2\": \"merged\"}}\n"
        );
    }

    /// The same question has the same answer, and questions reach them all.
    #[test]
    fn an_answer_is_picked_by_its_question() {
        let facts = Facts {
            states: Vec::new(),
            text: String::new(),
            answers: vec![Some(true), Some(false), None],
            tip_version: None,
        };
        let mut seen = [0; 3];
        for at in 0..90 {
            let question = format!("tip|splunk|{at}");
            let answer = facts.answer(&question);
            assert_eq!(answer, facts.answer(&question));
            seen[answer.map_or(2, usize::from)] += 1;
        }
        assert!(seen.iter().all(|count| *count > 15), "{seen:?}");
        let none = Facts {
            answers: Vec::new(),
            ..facts
        };
        assert_eq!(none.answer("x"), None);
    }

    #[test]
    fn a_value_is_moved_renamed_and_turned() {
        let value = json!({"a/b": [1, 2], "c": {"d~": null}});
        assert_eq!(
            pointers(&value),
            ["", "/a~1b", "/c", "/a~1b/0", "/a~1b/1", "/c/d~0"]
        );
        let after = |f: &dyn Fn(&mut Value)| {
            let mut out = value.clone();
            f(&mut out);
            out
        };
        assert_eq!(
            after(&|v| moved(v, "/a~1b/0", None)),
            json!({"a/b": [2], "c": {"d~": null}})
        );
        assert_eq!(after(&|v| moved(v, "/c", None)), json!({"a/b": [1, 2]}));
        assert_eq!(
            after(&|v| moved(v, "/c", Some("e"))),
            json!({"a/b": [1, 2], "e": {"d~": null}})
        );
        assert_eq!(after(&|v| moved(v, "", Some("e"))), value);
        assert_eq!(
            after(&|v| turned(v, "/a~1b")),
            json!({"a/b": [2, 1], "c": {"d~": null}})
        );
        assert_eq!(after(&|v| turned(v, "/c")), value);
    }

    #[test]
    fn a_slot_set_aside_keeps_its_id_once() {
        let id = |id| Held {
            id,
            replaces: None,
            tuning: false,
            beside: 0,
        };
        let slot = Slot {
            binding: Some((id(1), Vec::new())),
            displaced: vec![id(3)],
            duplicates: vec![id(0), id(1), id(2)],
            joined: vec![id(1)],
        };
        let aside = set_aside(&slot);
        assert_eq!(aside.binding, None);
        assert_eq!(aside.displaced, slot.displaced);
        assert_eq!(aside.duplicates, slot.duplicates);
        assert_eq!(aside.joined, slot.joined);
        assert_eq!(set_aside(&aside), aside);
    }
}
