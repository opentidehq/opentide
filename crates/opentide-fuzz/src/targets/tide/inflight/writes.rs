//! The writes of a deploy run (`state::write`; deployment-state, "Where a
//! binding is recorded" and "Writes"): a pull request's run writes the
//! inflight id record and never the shard, a production run the shard and
//! never the record, but for a Sysdig rule it takes back from the record's
//! `duplicates` or `displaced`, and a write that fails leaves both files as they
//! were.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

use opentide_workspace::MemoryFs;
use opentide_workspace::fs::{DirEntry, EntryKind, FileSystem, WriteError, WriteFs};
use opentide_workspace::state::inflight::{
    Change, DeploymentRecord, Forge, RecordOwner, record_bindings, seen_id, seen_sysdig,
};
use opentide_workspace::state::shard::{ExternalId, Shard, StateError, state_dir};
use opentide_workspace::state::sysdig::{self, OffTenant, SysdigBinding};
use opentide_workspace::state::{
    inflight_created, inflight_derived, inflight_forgotten, inflight_sysdig, inflight_sysdig_used,
    inflight_used, record_created, record_deleted, record_sysdig,
};

use serde_json::Value;

use super::{ROOT, Verdict, ensure, hold, id_of, key, record_path};
use crate::generate::Draw;
use crate::generate::inflight::{
    self, Act, DERIVED, FORGES, Op, PLACES, PLATFORMS, TENANTS, UUID, state_text, worn,
};

/// The platform whose Sigma rules' address is the rule's UUID.
const HARFANGLAB: &str = "harfanglab";

/// A disk in memory that refuses every write while it is full.
struct Disk {
    files: MemoryFs,
    full: AtomicBool,
}

impl Disk {
    fn new() -> Self {
        Self {
            files: MemoryFs::new(),
            full: AtomicBool::new(false),
        }
    }

    fn room(&self) -> io::Result<()> {
        if self.full.load(Ordering::Relaxed) {
            return Err(io::Error::from(io::ErrorKind::StorageFull));
        }
        Ok(())
    }
}

impl FileSystem for Disk {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files.read(path)
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        self.files.kind(path)
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        self.files.read_dir(path)
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        self.files.resolve(path)
    }
}

impl WriteFs for Disk {
    fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
        self.room()?;
        self.files.replace(path, before, after)
    }

    fn rename_file(&self, from: &Path, to: &Path) -> io::Result<()> {
        self.room()?;
        self.files.rename_file(from, to)
    }

    fn same_file(&self, a: &Path, b: &Path) -> bool {
        self.files.same_file(a, b)
    }

    fn write_durable(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.room()?;
        self.files.write_durable(path, bytes)
    }

    fn remove_durable(&self, path: &Path) -> io::Result<()> {
        self.room()?;
        self.files.remove_durable(path)
    }
}

/// The rule's shard file.
fn shard_path() -> PathBuf {
    state_dir(Path::new(ROOT)).join(format!("{UUID}.json"))
}

/// The two files, as they are; `None` is no file.
#[derive(Clone, PartialEq, Eq)]
struct Files {
    record: Option<Vec<u8>>,
    shard: Option<Vec<u8>>,
}

impl fmt::Debug for Files {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (name, bytes) in [("record", &self.record), ("shard", &self.shard)] {
            let text = bytes.as_deref().map(String::from_utf8_lossy);
            writeln!(f, "{name}: {}", text.as_deref().unwrap_or("no file"))?;
        }
        Ok(())
    }
}

impl Files {
    fn of(fs: &dyn FileSystem) -> Self {
        Self {
            record: fs.read(&record_path()).ok(),
            shard: fs.read(&shard_path()).ok(),
        }
    }

    /// The two files read; `None` when one is refused.
    fn state(&self) -> Option<State> {
        let fs = MemoryFs::new();
        for (path, bytes) in [(record_path(), &self.record), (shard_path(), &self.shard)] {
            if let Some(bytes) = bytes {
                fs.write(path, bytes.as_slice());
            }
        }
        Some(State {
            record: DeploymentRecord::load(&fs, Path::new(ROOT), UUID).ok()?,
            shard: Shard::load(&fs, Path::new(ROOT), UUID).ok()?,
        })
    }

    /// The file a write of `production` reads and writes, alone: whether it
    /// reads.
    fn reads(&self, production: bool) -> bool {
        let own = if production {
            Self {
                record: None,
                shard: self.shard.clone(),
            }
        } else {
            Self {
                record: self.record.clone(),
                shard: None,
            }
        };
        own.state().is_some()
    }
}

/// The two files, read.
struct State {
    record: DeploymentRecord,
    shard: Shard,
}

/// One write, in the terms of the functions it calls.
struct Call<'o> {
    act: Act,
    platform: &'static str,
    tenant: &'static str,
    id: &'static str,
    change: Change,
    op: &'o Op,
}

impl<'o> Call<'o> {
    fn new(op: &'o Op) -> Option<Self> {
        let (platform, ids) = PLATFORMS[op.platform];
        // An address is written by the rename's writer: a deploy of a
        // platform that keeps no id has no id to record.
        let act = match op.act {
            Act::Create if op.platform == DERIVED => Act::Derive,
            Act::Keep if platform != sysdig::PLATFORM => Act::Use,
            act => act,
        };
        Some(Self {
            act,
            platform,
            tenant: TENANTS[op.tenant],
            id: ids[op.held.id],
            change: Change {
                forge: Forge::parse(FORGES[op.change.forge])?,
                number: op.change.number,
                url: format!("https://example.org/{}", op.change.version),
                version: Some(op.change.version),
                recorded_at: op.change.at.to_owned(),
                merged: false,
            },
            op,
        })
    }

    /// The Sysdig binding it writes.
    fn sysdig(&self) -> Option<SysdigBinding> {
        let object = inflight::held_json(self.op.platform, &self.op.held);
        let (id, recorded) = sysdig::read(&object).ok()?;
        Some(SysdigBinding::new(id, recorded))
    }

    /// The rules the run took off the tenant, never the one it binds.
    fn ended(&self) -> OffTenant {
        let mut out = OffTenant::default();
        let ids = PLATFORMS[self.op.platform].1;
        if let Some((id, retired)) = self.op.ended.filter(|(id, _)| *id != self.op.held.id) {
            let list = if retired {
                &mut out.retired
            } else {
                &mut out.gone
            };
            list.push(ids[id].to_owned());
        }
        out
    }

    /// The id, as a connector gives it: a number where the platform's is one,
    /// now and then.
    fn external(&self) -> ExternalId {
        match self.id.parse() {
            Ok(number) if self.op.held.tuning => ExternalId::Int(number),
            _ => ExternalId::Text(self.id.to_owned()),
        }
    }

    /// Runs it; the id it answers, `None` when it has none to give.
    fn run(&self, fs: &dyn WriteFs) -> Result<Option<String>, StateError> {
        let (root, platform, tenant) = (Path::new(ROOT), self.platform, self.tenant);
        let change = &self.change;
        match (self.act, self.sysdig()) {
            (Act::Create, Some(binding)) => {
                inflight_sysdig(fs, root, UUID, tenant, &binding, &self.ended(), change).map(Some)
            }
            (Act::Keep, Some(binding)) => {
                let ended = self.ended();
                inflight_sysdig_used(fs, root, UUID, tenant, &binding, &ended, change)
                    .map(|()| None)
            }
            (Act::Create, None) => {
                let id = self.external();
                inflight_created(fs, root, UUID, platform, tenant, &id, change).map(Some)
            }
            (Act::Derive, _) => {
                inflight_derived(fs, root, UUID, platform, tenant, self.id, change).map(Some)
            }
            (Act::Use | Act::Keep, _) => inflight_used(fs, root, UUID, platform, tenant, change),
            (Act::Delete, _) => inflight_forgotten(fs, root, UUID, platform, tenant).map(|()| None),
            (Act::Release, Some(binding)) => {
                record_sysdig(fs, root, UUID, tenant, &binding).map(Some)
            }
            (Act::Release, None) => {
                record_created(fs, root, UUID, platform, tenant, &self.external()).map(Some)
            }
            (Act::Retract, _) => record_deleted(fs, root, UUID, platform, tenant).map(|()| None),
        }
    }

    /// Whether it is a production run's write of a Sysdig rule the shard did
    /// not bind and the record lists under `duplicates` (deployment-state
    /// 1.38) or `displaced` (1.50).
    fn takes_back(&self, was: &State) -> bool {
        self.act == Act::Release
            && self.platform == sysdig::PLATFORM
            && was.shard.get(self.platform, self.tenant) != Some(self.id)
            && listed(&was.record, self.platform, self.tenant).any(|held| id_of(held) == self.id)
    }

    /// Whether it writes a tuning under an id the record lists as a rule with
    /// policies. An id is of one kind on a tenant, so no run meets it; the
    /// binding would be a tuning with those policies, which no file may hold.
    fn of_two_kinds(&self, was: &State) -> bool {
        let merges = matches!(self.act, Act::Create | Act::Keep) || self.takes_back(was);
        self.sysdig().is_some_and(|given| {
            merges
                && given.recorded.tuning
                && listed(&was.record, self.platform, self.tenant)
                    .filter_map(|entry| sysdig::read(entry).ok())
                    .any(|(id, listed)| id == given.id && !listed.policies.is_empty())
        })
    }

    /// The address of the HarfangLab Sigma rule the record binds, which this
    /// write of a YARA file's id leaves on the tenant (#4851): the rule's own
    /// UUID.
    fn leaves_sigma(&self, was: &State) -> Option<&'static str> {
        let writes = match self.act {
            Act::Create => self.id != UUID,
            Act::Delete => true,
            _ => false,
        };
        (writes && self.platform == HARFANGLAB)
            .then(|| was.record.get(self.platform, self.tenant))
            .flatten()
            .and_then(|had| (had == UUID).then_some(UUID))
    }

    /// The ids `duplicates` lists of its place after it, but for a Sysdig
    /// rule's: a file bound is no copy to delete, and a Sigma rule left is one.
    fn lists_after(&self, was: &State) -> BTreeSet<String> {
        duplicates(&was.record, self.platform, self.tenant)
            .iter()
            .map(|held| id_of(held).to_owned())
            .filter(|id| self.act != Act::Create || id != self.id)
            .chain(self.leaves_sigma(was).map(str::to_owned))
            .collect()
    }

    /// Whether it writes the shard: a production run's.
    fn production(&self) -> bool {
        matches!(self.act, Act::Release | Act::Retract)
    }
}

pub(super) fn run(draw: &mut Draw<'_, '_>) {
    let side = inflight::side(draw, PLACES);
    let held = inflight::related(draw, &side, PLACES);
    let disk = Disk::new();
    if draw.chance(3, 4)
        && let Some(value) = inflight::deployment_json(&side)
    {
        disk.files.write(record_path(), worn(draw, &value).text);
    }
    if draw.chance(2, 4)
        && let Some(value) = inflight::shard_json(&held)
    {
        disk.files.write(shard_path(), state_text(&value));
    }
    for _ in 0..draw.range(1, 6) {
        let op = inflight::op(draw);
        let Some(call) = Call::new(&op) else {
            continue;
        };
        let before = Files::of(&disk);
        disk.full.store(op.refused, Ordering::Relaxed);
        let answer = call.run(&disk);
        disk.full.store(false, Ordering::Relaxed);
        let after = Files::of(&disk);
        hold(
            "inflight_write",
            written(&call, &before, &after, answer.as_ref()),
        );
        hold("inflight_seen", seen(&disk, &after));
    }
}

/// A write that fails changes neither file and says so; a pull request's run
/// never writes the shard, nor a production run the record, unless it takes a
/// rule back; a write that succeeds binds what it says there and changes no
/// other place.
fn written(
    call: &Call<'_>,
    before: &Files,
    after: &Files,
    answer: Result<&Option<String>, &StateError>,
) -> Verdict {
    let show = || format!("{:?}\n was {before:?}\n now {after:?}", call.op);
    let answer = match answer {
        Ok(answer) => answer,
        Err(error) => {
            ensure(error.code == "deployment_state_write_failed", || {
                format!("a failed write has the code {}: {}", error.code, show())
            })?;
            ensure(before == after, || {
                format!("a failed write wrote: {}", show())
            })?;
            // It fails for a reason: the disk, a file that does not read, an
            // address, which no shard holds, or an id of two kinds.
            let address = call.production() && call.op.platform == DERIVED;
            let kinds = before.state().is_some_and(|was| call.of_two_kinds(&was));
            return ensure(
                call.op.refused || address || kinds || !before.reads(call.production()),
                || format!("fails for no reason ({error}): {}", show()),
            );
        }
    };
    ensure(!call.op.refused || before == after, || {
        format!("a full disk was written: {}", show())
    })?;
    let kept = if call.production() {
        let takes = (before.state()).is_some_and(|was| call.takes_back(&was));
        takes || before.record == after.record
    } else {
        before.shard == after.shard
    };
    ensure(kept, || format!("writes the other file: {}", show()))?;
    let Some(was) = before.state() else {
        // The file it does not read is not the one it wrote.
        return Ok(());
    };
    let now = after
        .state()
        .ok_or_else(|| format!("writes a file its reader refuses: {}", show()))?;
    bound(call, &was, &now, answer.as_deref()).map_err(|what| format!("{what}: {}", show()))?;
    elsewhere(call, &was, &now).map_err(|what| format!("{what}: {}", show()))
}

/// The ids `record` lists under `duplicates` on `tenant` of `platform`.
fn duplicates<'r>(record: &'r DeploymentRecord, platform: &str, tenant: &str) -> &'r [Value] {
    record
        .duplicates
        .get(platform)
        .and_then(|tenants| tenants.get(tenant))
        .map_or(&[], Vec::as_slice)
}

/// The ids `record` lists under `displaced` on `tenant` of `platform`.
fn displaced<'r>(record: &'r DeploymentRecord, platform: &str, tenant: &str) -> &'r [Value] {
    record
        .displaced
        .get(platform)
        .and_then(|tenants| tenants.get(tenant))
        .map_or(&[], Vec::as_slice)
}

/// What `record` says of the policies a rule joined beside the shard on
/// `tenant`.
fn joined<'r>(record: &'r DeploymentRecord, tenant: &str) -> &'r [Value] {
    record
        .joined
        .get(sysdig::PLATFORM)
        .and_then(|tenants| tenants.get(tenant))
        .map_or(&[], Vec::as_slice)
}

/// The ids `record` lists on `tenant` of `platform`, under either list.
fn listed<'r>(
    record: &'r DeploymentRecord,
    platform: &str,
    tenant: &str,
) -> impl Iterator<Item = &'r Value> {
    duplicates(record, platform, tenant)
        .iter()
        .chain(displaced(record, platform, tenant))
}

/// The ids a Sysdig binding names: its own and the one it replaces.
fn names(binding: Option<&SysdigBinding>) -> BTreeSet<String> {
    let replaced = |binding: &SysdigBinding| binding.recorded.replaces.clone().map(|old| old.id);
    binding
        .into_iter()
        .flat_map(|binding| std::iter::once(binding.id.clone()).chain(replaced(binding)))
        .collect()
}

/// *binding* with the policies its entries in `listed`, if any, name too: a
/// rule taken back is still in them.
fn with_listed<'r>(
    mut binding: SysdigBinding,
    listed: impl IntoIterator<Item = &'r Value>,
) -> SysdigBinding {
    for entry in listed
        .into_iter()
        .filter(|entry| id_of(entry) == binding.id)
    {
        let policies = sysdig::read(entry).map(|(_, held)| held.policies);
        binding
            .recorded
            .policies
            .extend(policies.unwrap_or_default());
    }
    binding.recorded.policies.sort_unstable();
    binding.recorded.policies.dedup();
    binding
}

/// A pull request's run binds a Sysdig rule (deployment-state 1.39): the
/// binding is recorded as given, but that it goes on replacing the shard's
/// rule once that rule is off the tenant; and each rule the record or the run
/// named is bound, listed or displaced after it, unless the run took it off
/// the tenant. None listed is in use, and none is from nowhere.
fn bound_sysdig(call: &Call<'_>, was: &State, now: &State) -> Verdict {
    let Some(given) = call.sysdig() else {
        return Err("no binding".to_owned());
    };
    let (platform, tenant) = (call.platform, call.tenant);
    let every: Vec<&Value> = listed(&was.record, platform, tenant).collect();
    let (listed, lists) = (
        duplicates(&was.record, platform, tenant),
        duplicates(&now.record, platform, tenant),
    );
    let shards = was.shard.sysdig_binding(tenant);
    let former = was.record.sysdig_binding(tenant);
    let ended = call.ended();
    // A rule either list names is still in the policies its entry says.
    let mut expected = with_listed(given.clone(), every);
    if let Some(shards) = shards.as_ref().filter(|shards| shards.id != given.id) {
        // The shard goes on binding a rule that is off the tenant: retired by
        // this run or an earlier one, or one it found gone and made a tuning.
        let tuning = given.recorded.tuning
            && shards.recorded.replaces.is_none()
            && ended.gone.contains(&shards.id);
        let kept = former
            .as_ref()
            .and_then(|former| former.recorded.replaces.clone())
            .filter(|old| old.id == shards.id);
        if kept.is_some() {
            expected.recorded.replaces = kept;
        } else if tuning || ended.retired.contains(&shards.id) {
            let (name, tuning) = (shards.recorded.name.clone(), shards.recorded.tuning);
            let old = sysdig::Replaced::new(shards.id.clone(), name).with_tuning(tuning);
            expected.recorded.replaces = Some(old);
        }
    }
    let has = now.record.sysdig_binding(tenant);
    ensure(has.as_ref() == Some(&expected), || {
        format!("binds {has:?}, not {expected:?}")
    })?;
    let ids = |list: &[Value]| -> BTreeSet<String> {
        list.iter().map(|held| id_of(held).to_owned()).collect()
    };
    let (had, left) = (ids(listed), ids(lists));
    let known: BTreeSet<String> = &(&names(former.as_ref()) | &names(Some(&given))) | &had;
    let used = &names(has.as_ref()) | &names(shards.as_ref());
    ensure(left.is_disjoint(&used), || {
        format!("lists {left:?}, of which it uses {used:?}")
    })?;
    ensure(left.is_subset(&known), || {
        format!("lists {left:?}, and knew {known:?}")
    })?;
    let displaced: BTreeSet<String> = (was.record.displaced.get(platform))
        .and_then(|tenants| tenants.get(tenant))
        .map(|list| ids(list))
        .unwrap_or_default();
    displaced_left(call, was, now)?;
    for id in &known {
        let held = used.contains(id) || left.contains(id);
        let off = ended.holds(id) || displaced.contains(id);
        ensure(held || off, || format!("forgets rule {id}"))?;
        ensure(!off || had.contains(id) || !left.contains(id), || {
            format!("lists rule {id}, which is off the tenant or displaced")
        })?;
    }
    Ok(())
}

/// The rule bound leaves the place's `displaced`, where the rule its entry
/// was still replacing takes its place when nothing else names that one.
fn displaced_left(call: &Call<'_>, was: &State, now: &State) -> Verdict {
    let (platform, tenant) = (call.platform, call.tenant);
    let (taken, mut rest): (Vec<Value>, Vec<Value>) = displaced(&was.record, platform, tenant)
        .iter()
        .cloned()
        .partition(|held| id_of(held) == call.id);
    // The rule the entry was still replacing, which only the entry named.
    let duplicates = duplicates(&now.record, platform, tenant);
    let old = (taken.first())
        .and_then(|entry| sysdig::read(entry).ok())
        .and_then(|(_, entry)| entry.replaces)
        .filter(|old| !names(call.sysdig().as_ref()).contains(&old.id))
        .filter(|old| (rest.iter().chain(duplicates)).all(|held| id_of(held) != old.id));
    if let Some(old) = old {
        let recorded = sysdig::Recorded::new(old.name, Vec::new()).with_tuning(old.tuning);
        rest.push(sysdig::object(&old.id, &recorded));
        rest.sort_by(|a, b| id_of(a).cmp(id_of(b)));
    }
    let now_displaced = displaced(&now.record, platform, tenant);
    ensure(rest == now_displaced, || {
        format!("displaces {now_displaced:?}, not {rest:?}")
    })
}

/// The policies the record names beside the shard's binding of a rule, on
/// whichever tenant that is (deployment-state 1.53). A pull request's run that
/// goes by the shard's rule leaves those it was given and no binding of the
/// shard names. One that binds a rule keeps what the record said of any other
/// a shard names, or that the binding still replaces. No other write changes them: production settles them once
/// the rule is deployed whole.
fn joined_left(call: &Call<'_>, was: &State, now: &State) -> Verdict {
    type Policies = BTreeMap<String, BTreeSet<i64>>;
    let read = |entries: &[Value]| -> Policies {
        (entries.iter().filter_map(|entry| sysdig::read(entry).ok()))
            .map(|(id, held)| (id, held.policies.into_iter().collect()))
            .collect()
    };
    let shards: Vec<SysdigBinding> = (TENANTS.iter())
        .filter_map(|tenant| was.shard.sysdig_binding(tenant))
        .collect();
    let bound = |id: &str| shards.iter().any(|shard| shard.id == id);
    let on_a_shard = |id: &str| {
        let replaces = |shard: &SysdigBinding| {
            (shard.recorded.replaces.as_ref()).is_some_and(|old| old.id == id)
        };
        bound(id) || shards.iter().any(replaces)
    };
    let beside = |id: &str, policies: &[i64]| -> BTreeSet<i64> {
        let named = |policy: &i64| {
            (shards.iter()).any(|shard| shard.id == id && shard.recorded.policies.contains(policy))
        };
        (policies.iter().copied())
            .filter(|policy| !named(policy))
            .collect()
    };
    for tenant in TENANTS {
        let mut expected = read(joined(&was.record, tenant));
        let binds = matches!(call.act, Act::Create | Act::Keep) && tenant == call.tenant;
        // The record's binding names it: production may not have written its
        // shard yet (#4855).
        let recorded = |id: &str| names(now.record.sysdig_binding(tenant).as_ref()).contains(id);
        if let Some(given) = call.sysdig().filter(|_| binds) {
            let by_shard = call.act == Act::Keep
                && was.shard.get(call.platform, tenant).is_some()
                && !(was.record).replaces_shards(&was.shard, call.platform, tenant);
            if !by_shard {
                let ended = call.ended();
                let replaced = (now.record.sysdig_binding(tenant))
                    .and_then(|own| own.recorded.replaces)
                    .map(|old| old.id);
                for (id, held) in was.record.sysdig_known(tenant) {
                    // The rule stays: a shard names it, or the new binding
                    // still replaces it.
                    let stays = on_a_shard(&id) || replaced.as_deref() == Some(id.as_str());
                    if stays && id != given.id && !ended.holds(&id) {
                        let left = beside(&id, &held.policies);
                        expected.entry(id).or_default().extend(left);
                    }
                }
                // With no shard that names the rule bound, its binding says
                // them all.
                if !on_a_shard(&given.id) {
                    expected.remove(&given.id);
                }
            } else if bound(&given.id) || recorded(&given.id) {
                let left = beside(&given.id, &given.recorded.policies);
                expected.insert(given.id, left);
            }
            expected.retain(|_, policies| !policies.is_empty());
        }
        let has = read(joined(&now.record, tenant));
        ensure(has == expected, || {
            format!("{tenant} joined {has:?}, not {expected:?}")
        })?;
    }
    Ok(())
}

/// What the write's own place holds after it.
fn bound(call: &Call<'_>, was: &State, now: &State, answer: Option<&str>) -> Verdict {
    let (platform, tenant) = (call.platform, call.tenant);
    let shards = was.shard.get(platform, tenant).is_some();
    let had = was.record.get(platform, tenant);
    let has = now.record.get(platform, tenant);
    let changes = now.record.changes_of(platform, tenant);
    let listed = changes.iter().any(|held| {
        let same = Change {
            merged: held.merged,
            ..call.change.clone()
        };
        *held == same
    });
    // Two pull requests share one id: each adds itself, and leaves the other
    // changes that hold it.
    let others = |state: &State| -> Vec<Change> {
        let list = state.record.changes_of(platform, tenant).iter();
        list.filter(|held| key(held) != key(&call.change))
            .cloned()
            .collect()
    };
    let shared = others(was) == others(now);
    // The record's rename of the shard's own rule, which a run reads over the
    // shard's (row 3c, "Who reads it").
    let of_shards = was.record.replaces_shards(&was.shard, platform, tenant);
    let lists = platform == sysdig::PLATFORM || {
        let lists = duplicates(&now.record, platform, tenant).iter();
        let lists: BTreeSet<String> = lists.map(|held| id_of(held).to_owned()).collect();
        lists == call.lists_after(was)
    };
    let expected = match call.act {
        Act::Create => {
            if platform == sysdig::PLATFORM {
                bound_sysdig(call, was, now)?;
            }
            // Those that listed the shard's own rule go by the shard.
            let left = platform == sysdig::PLATFORM
                && had.is_some_and(|had| had != call.id)
                && had == was.shard.get(platform, tenant);
            let shared = if left || call.leaves_sigma(was).is_some() {
                others(now).is_empty()
            } else {
                shared
            };
            answer == Some(call.id) && has == answer && listed && shared && lists
        }
        // The shard's binding is the one used.
        Act::Keep if shards && !of_shards => return older_left(call, was, now),
        Act::Keep => {
            bound_sysdig(call, was, now)?;
            listed && shared
        }
        Act::Derive => {
            let lists = |record: &DeploymentRecord, id: &str| {
                record
                    .duplicates
                    .get(platform)
                    .and_then(|tenants| tenants.get(tenant))
                    .is_some_and(|list| list.iter().any(|held| id_of(held) == id))
            };
            let renamed = had.filter(|had| *had != call.id);
            answer == Some(call.id)
                && has == answer
                && listed
                && !lists(&now.record, call.id)
                // The old copy is left for the cleanup, and the changes that
                // held it do not follow (deployment-state 1.25).
                && match renamed {
                    Some(had) => lists(&now.record, had) && changes.len() == 1,
                    None => shared,
                }
        }
        // The record's rename of the shard's rule is the one a run uses.
        Act::Use if of_shards => answer == had && has == had && listed && shared,
        Act::Delete if of_shards => has.is_none(),
        // The Sigma rule the record binds is left to the cleanup.
        Act::Delete if call.leaves_sigma(was).is_some() => has.is_none() && lists,
        // The shard's binding wins: the record is left alone.
        Act::Use if shards || had.is_none() => answer.is_none() && was.record == now.record,
        Act::Use => answer == had && has == had && listed && shared,
        Act::Delete if shards => was.record == now.record,
        Act::Delete => has.is_none(),
        Act::Release => {
            if call.takes_back(was) {
                taken_back(call, was, now)?;
            }
            answer == Some(call.id) && now.shard.get(platform, tenant) == answer
        }
        Act::Retract => now.shard.get(platform, tenant).is_none(),
    };
    ensure(expected, || {
        format!("holds {has:?} with {changes:?}, answered {answer:?}")
    })
}

/// A run that went by the shard's Sysdig rule takes its change off an older
/// binding of the record, of a rule the shard does not name; with no change
/// left, the rules that binding names are listed, but for those the shard
/// names, the run ended or `displaced` holds (deployment-state 1.39). Any
/// other record is left alone.
fn older_left(call: &Call<'_>, was: &State, now: &State) -> Verdict {
    let (platform, tenant) = (call.platform, call.tenant);
    let shards = names(was.shard.sysdig_binding(tenant).as_ref());
    let ids = |list: &[Value]| -> BTreeSet<String> {
        list.iter().map(|held| id_of(held).to_owned()).collect()
    };
    let changes = was.record.changes_of(platform, tenant);
    let older = (was.record.sysdig_binding(tenant)).filter(|older| {
        !shards.contains(&older.id) && changes.iter().any(|held| key(held) == key(&call.change))
    });
    let Some(older) = older else {
        // But for `joined`, which [`joined_left`] holds.
        let (mut was, mut now) = (was.record.clone(), now.record.clone());
        for record in [&mut was, &mut now] {
            record.joined.clear();
            record.exists = true;
        }
        return ensure(was == now, || "writes a record it did not use".to_owned());
    };
    let others: Vec<Change> = (changes.iter())
        .filter(|held| key(held) != key(&call.change))
        .cloned()
        .collect();
    let (had, lists) = (
        ids(duplicates(&was.record, platform, tenant)),
        ids(duplicates(&now.record, platform, tenant)),
    );
    let expected = if others.is_empty() {
        let displaced = (was.record.displaced.get(platform))
            .and_then(|tenants| tenants.get(tenant))
            .map(|list| ids(list))
            .unwrap_or_default();
        let ended = call.ended();
        let mut listed: BTreeSet<String> = (names(Some(&older)).into_iter())
            .filter(|id| !ended.holds(id) && !displaced.contains(id))
            .collect();
        listed.extend(had);
        &listed - &shards
    } else {
        had
    };
    let bound = (!others.is_empty()).then_some(older.id.as_str());
    ensure(
        now.record.get(platform, tenant) == bound
            && now.record.changes_of(platform, tenant) == others
            && lists == expected,
        || format!("lists {lists:?}, not {expected:?}, or keeps the change on {bound:?}"),
    )
}

/// A production run takes a rule back from the record's `duplicates`
/// (deployment-state 1.39) or `displaced` (1.50): the shard binds it with its
/// entry's policies, and a record binding of the rule the shard bound before,
/// which the run retired, goes. It leaves `duplicates`, unless the record
/// binds another rule: the fold tells by the entry which is older. It always
/// leaves `displaced`, where the rule its entry replaced takes its place when
/// nothing else names that one. Nothing else of the place changes.
fn taken_back(call: &Call<'_>, was: &State, now: &State) -> Verdict {
    let (platform, tenant) = (call.platform, call.tenant);
    let expected =
        (call.sysdig()).map(|binding| with_listed(binding, listed(&was.record, platform, tenant)));
    let has = now.shard.sysdig_binding(tenant);
    ensure(has == expected, || {
        format!("the shard binds {has:?}, not {expected:?}")
    })?;
    let bound = was.record.get(platform, tenant);
    let former = was.shard.get(platform, tenant);
    let expected = bound.filter(|_| former.is_none() || bound != former);
    let older = expected.is_some_and(|bound| bound != call.id);
    let left: Vec<&Value> = duplicates(&was.record, platform, tenant)
        .iter()
        .filter(|held| older || id_of(held) != call.id)
        .collect();
    let lists: Vec<&Value> = duplicates(&now.record, platform, tenant).iter().collect();
    ensure(left == lists, || format!("lists {lists:?}, not {left:?}"))?;
    displaced_left(call, was, now)?;
    ensure(now.record.get(platform, tenant) == expected, || {
        format!("the record binds another rule than {expected:?}")
    })
}

/// Every other place of both files is as it was.
fn elsewhere(call: &Call<'_>, was: &State, now: &State) -> Verdict {
    for (platform, _) in PLATFORMS {
        for tenant in TENANTS {
            if (platform, tenant) == (call.platform, call.tenant) {
                continue;
            }
            let same = was.record.get(platform, tenant) == now.record.get(platform, tenant)
                && was.record.changes_of(platform, tenant)
                    == now.record.changes_of(platform, tenant)
                && was.shard.get(platform, tenant) == now.shard.get(platform, tenant);
            ensure(same, || format!("changes {platform} on {tenant}"))?;
        }
    }
    joined_left(call, was, now)?;
    // Only the place of a rule taken back, which [`displaced_left`] holds.
    let binds = call.platform == sysdig::PLATFORM && matches!(call.act, Act::Create | Act::Keep);
    let own = (binds || call.takes_back(was)).then_some((call.platform, call.tenant));
    let displaced = |state: &State| {
        let mut out = Vec::new();
        for (platform, tenants) in &state.record.displaced {
            for (tenant, list) in tenants {
                if Some((platform.as_str(), tenant.as_str())) != own {
                    out.push((platform.clone(), tenant.clone(), list.clone()));
                }
            }
        }
        out
    };
    ensure(displaced(was) == displaced(now), || {
        "changes what the fold displaced".to_owned()
    })?;
    // A rename leaves its old address or Sysdig rule in its own place's list,
    // a change of kind its Sigma rule, and a rule bound leaves it: [`bound`]
    // holds them.
    let duplicates = |state: &State| {
        let sysdig = call.platform == sysdig::PLATFORM
            && matches!(call.act, Act::Create | Act::Keep | Act::Release);
        let lists =
            matches!(call.act, Act::Create | Act::Derive) || call.leaves_sigma(was).is_some();
        let own = (lists || sysdig).then_some((call.platform, call.tenant));
        let mut out = Vec::new();
        for (platform, tenants) in &state.record.duplicates {
            for (tenant, list) in tenants {
                if Some((platform.as_str(), tenant.as_str())) != own {
                    out.push((platform.clone(), tenant.clone(), list.clone()));
                }
            }
        }
        out
    };
    ensure(duplicates(was) == duplicates(now), || {
        "changes the duplicates".to_owned()
    })?;
    ensure(
        was.record.extra == now.record.extra || now.record.is_empty(),
        || "loses a root key".to_owned(),
    )
}

/// What a run reads of the files `after` a write: a tenant's id is the
/// shard's, unless the record's Sysdig binding replaces that very rule, else
/// the record's; without the records, the shard's alone. And the ids of every
/// record are the ones the record holds.
fn seen(fs: &dyn FileSystem, after: &Files) -> Verdict {
    let state = after.state();
    let root = Path::new(ROOT);
    for (platform, _) in PLATFORMS {
        for tenant in TENANTS {
            let read = |records| seen_id(fs, root, UUID, platform, tenant, records);
            let Some(state) = &state else {
                ensure(read(true).is_err(), || "a refused file is read".to_owned())?;
                continue;
            };
            let shards = state.shard.get(platform, tenant);
            // A HarfangLab Sigma rule's address is no id a run goes by.
            let record = (state.record.get(platform, tenant))
                .filter(|id| platform != HARFANGLAB || *id != UUID);
            let replaces = state.record.replaces_shards(&state.shard, platform, tenant);
            let expected = if replaces { record } else { shards.or(record) };
            agrees(read(true), expected)?;
            agrees(read(false), shards)?;
            if platform == sysdig::PLATFORM {
                let read = |records| {
                    seen_sysdig(fs, root, UUID, tenant, records)
                        .map(|binding| binding.map(|binding| binding.id))
                };
                agrees(read(true), expected)?;
                agrees(read(false), shards)?;
            }
        }
    }
    let unread = Cell::new(false);
    let fs = MemoryFs::new();
    if let Some(record) = &after.record {
        fs.write(record_path(), record.as_slice());
    }
    let record = DeploymentRecord::load(&fs, root, UUID)
        .inspect_err(|_| unread.set(true))
        .ok();
    let (bindings, unusable) = record_bindings(&fs, root);
    ensure(unusable.is_empty() != unread.get(), || {
        format!(
            "{unusable:?} unusable, and the record reads: {}",
            !unread.get()
        )
    })?;
    let mut listed: Vec<(&str, &str, &str, bool)> = bindings
        .iter()
        .map(|held| {
            let rule = held.owner == RecordOwner::Rule(UUID.to_owned());
            (
                held.platform.as_str(),
                held.tenant.as_str(),
                held.id.as_str(),
                rule,
            )
        })
        .collect();
    let mut held = Vec::new();
    if let Some(record) = &record {
        for (platform, tenants) in &record.platforms {
            held.extend(
                tenants
                    .iter()
                    .map(|(tenant, id)| (platform.as_str(), tenant.as_str(), id.as_str(), true)),
            );
        }
        for section in [&record.displaced, &record.duplicates] {
            for (platform, tenants) in section {
                for (tenant, list) in tenants {
                    held.extend(
                        list.iter()
                            .map(|held| (platform.as_str(), tenant.as_str(), id_of(held), false)),
                    );
                }
            }
        }
    }
    listed.sort_unstable();
    held.sort_unstable();
    ensure(listed == held, || {
        format!("lists {listed:?}, and holds {held:?}")
    })
}

fn agrees(read: Result<Option<String>, StateError>, expected: Option<&str>) -> Verdict {
    let read = read.map_err(|error| format!("a file that reads is refused: {error}"))?;
    ensure(read.as_deref() == expected, || {
        format!("a run sees {read:?}, not {expected:?}")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::inflight::Held;

    fn op(act: Act, platform: usize, id: usize) -> Op {
        Op {
            act,
            platform,
            tenant: 0,
            held: Held {
                id,
                replaces: None,
                tuning: false,
                beside: 1,
            },
            change: inflight::Change {
                forge: 1,
                number: 7,
                version: 2,
                at: "2026-12-20T10:00:00Z",
                merged: false,
            },
            refused: false,
            ended: None,
        }
    }

    /// The files after each of `ops`, run in order.
    fn after(ops: &[Op]) -> (Disk, Files) {
        let disk = Disk::new();
        for op in ops {
            Call::new(op).expect("a call").run(&disk).expect("writes");
        }
        let files = Files::of(&disk);
        (disk, files)
    }

    /// What [`written`] says of `op` that took `ops`' files to `now`.
    fn judged(ops: &[Op], op: &Op, now: &Files, answer: Option<&str>) -> Verdict {
        let call = Call::new(op).expect("a call");
        written(&call, &after(ops).1, now, Ok(&answer.map(str::to_owned)))
    }

    #[test]
    fn a_write_that_does_not_do_what_it_says_is_seen() {
        let none = after(&[]).1;
        for (platform, id) in [(3, 1), (5, 1), (0, 0)] {
            let create = op(Act::Create, platform, id);
            let id = PLATFORMS[platform].1[id];
            let now = after(std::slice::from_ref(&create)).1;
            assert_eq!(judged(&[], &create, &now, Some(id)), Ok(()));
            assert!(judged(&[], &create, &now, None).is_err());
            assert!(judged(&[], &create, &none, Some(id)).is_err());
            // It wrote the shard.
            let release = after(&[op(Act::Release, platform, 1)]).1;
            assert!(judged(&[], &create, &release, Some(id)).is_err());
            // Deleted, and not.
            let delete = op(Act::Delete, platform, 1);
            let created = std::slice::from_ref(&create);
            assert_eq!(judged(created, &delete, &none, None), Ok(()));
            assert!(judged(created, &delete, &now, None).is_err());
            // Another place changed.
            let mut other = create.clone();
            other.tenant = 1;
            let both = after(&[create.clone(), other]).1;
            assert!(judged(&[], &create, &both, Some(id)).is_err());
        }
    }

    #[test]
    fn a_rename_that_forgets_the_old_address_is_seen() {
        let (old, new) = (op(Act::Derive, 4, 0), op(Act::Derive, 4, 1));
        let now = after(&[old.clone(), new.clone()]).1;
        let before = std::slice::from_ref(&old);
        assert_eq!(judged(before, &new, &now, Some("Rule B")), Ok(()));
        let only = after(std::slice::from_ref(&new)).1;
        assert!(judged(before, &new, &only, Some("Rule B")).is_err());
    }

    #[test]
    fn a_used_binding_and_a_production_write_are_held() {
        let create = op(Act::Create, 3, 1);
        let mut used = op(Act::Use, 3, 0);
        used.change.number = 9;
        let created = std::slice::from_ref(&create);
        let now = after(&[create.clone(), used.clone()]).1;
        assert_eq!(judged(created, &used, &now, Some("41")), Ok(()));
        assert!(judged(created, &used, &now, None).is_err());
        assert!(judged(created, &used, &after(created).1, Some("41")).is_err());
        assert_eq!(judged(&[], &used, &after(&[]).1, None), Ok(()));
        let release = op(Act::Release, 3, 2);
        let shard = after(std::slice::from_ref(&release)).1;
        assert_eq!(judged(&[], &release, &shard, Some("42")), Ok(()));
        assert!(judged(&[], &release, &shard, Some("41")).is_err());
        let retract = op(Act::Retract, 3, 0);
        let released = std::slice::from_ref(&release);
        assert_eq!(judged(released, &retract, &after(&[]).1, None), Ok(()));
        assert!(judged(released, &retract, &shard, None).is_err());
        assert_eq!(judged(released, &used, &shard, None), Ok(()));
    }

    #[test]
    fn a_write_that_drops_another_change_is_seen() {
        let create = op(Act::Create, 3, 1);
        let mut second = create.clone();
        second.change.number = 9;
        let created = std::slice::from_ref(&create);
        let alone = after(std::slice::from_ref(&second)).1;
        for act in [Act::Create, Act::Use] {
            second.act = act;
            let both = after(&[create.clone(), second.clone()]).1;
            assert_eq!(judged(created, &second, &both, Some("41")), Ok(()));
            assert!(judged(created, &second, &alone, Some("41")).is_err());
        }
        // The duplicates of another place go.
        let (old, new) = (op(Act::Derive, 4, 0), op(Act::Derive, 4, 1));
        let renamed = [old, new.clone()];
        let now = after(&[renamed[0].clone(), new.clone(), create.clone()]).1;
        assert_eq!(judged(&renamed, &create, &now, Some("41")), Ok(()));
        let fewer = after(&[new, create.clone()]).1;
        assert!(judged(&renamed, &create, &fewer, Some("41")).is_err());
        // The other file does not read: no reason for a production write to fail.
        let broken = Files {
            record: Some(b"{".to_vec()),
            shard: None,
        };
        assert!(broken.reads(true) && !broken.reads(false));
    }

    /// A pull request's Sysdig write, judged: what it did, and what a writer
    /// that forgets, keeps or relists a rule would have left.
    #[test]
    fn a_sysdig_rule_the_record_forgets_or_wrongly_lists_is_seen() {
        const SYSDIG: usize = 5;
        let ids = PLATFORMS[SYSDIG].1;
        let bind = |id| op(Act::Create, SYSDIG, id);
        // Renamed again: the first is listed, or off the tenant.
        let renamed = [bind(1), bind(2)];
        let now = after(&renamed).1;
        let one = std::slice::from_ref(&renamed[0]);
        assert_eq!(judged(one, &renamed[1], &now, Some(ids[2])), Ok(()));
        let alone = after(&renamed[1..]).1;
        assert!(judged(one, &renamed[1], &alone, Some(ids[2])).is_err());
        for retired in [true, false] {
            let mut ends = renamed[1].clone();
            ends.ended = Some((1, retired));
            assert!(judged(one, &ends, &now, Some(ids[2])).is_err());
        }
        // Taken back: it leaves the list, which holds the other.
        let back = after(&[renamed[0].clone(), renamed[1].clone(), bind(1)]).1;
        assert_eq!(judged(&renamed, &bind(1), &back, Some(ids[1])), Ok(()));
        let first = after(one).1;
        assert!(judged(&renamed, &bind(1), &first, Some(ids[1])).is_err());

        // The shard's rule, deleted by the run: the record replaces it.
        let shard = op(Act::Release, SYSDIG, 0);
        let mut over = bind(1);
        over.ended = Some((0, true));
        let bound = std::slice::from_ref(&shard);
        let kept = after(&[shard.clone(), over.clone()]).1;
        assert_eq!(judged(bound, &over, &kept, Some(ids[1])), Ok(()));
        let dropped = after(&[shard.clone(), bind(1)]).1;
        assert!(judged(bound, &over, &dropped, Some(ids[1])).is_err());
        // A run that used the record's binding then records its own, and one
        // that used the shard's records nothing.
        let mut used = bind(1);
        used.act = Act::Keep;
        let again = [shard.clone(), over.clone()];
        assert_eq!(judged(&again, &used, &kept, None), Ok(()));
        assert!(judged(&again, &used, &after(bound).1, None).is_err());
        assert_eq!(judged(bound, &used, &after(bound).1, None), Ok(()));
        assert!(judged(bound, &used, &dropped, None).is_err());
        // It is the one a use and a delete go by.
        let mut other = op(Act::Use, SYSDIG, 0);
        other.change.number = 9;
        let shares = after(&[shard.clone(), over.clone(), other.clone()]).1;
        assert_eq!(judged(&again, &other, &shares, Some(ids[1])), Ok(()));
        assert!(judged(&again, &other, &kept, Some(ids[1])).is_err());
        other.act = Act::Delete;
        assert_eq!(judged(&again, &other, &after(bound).1, None), Ok(()));
        assert!(judged(&again, &other, &kept, None).is_err());
    }

    /// Production takes a listed rule back: out of the list, with a record
    /// binding of the rule the shard bound before.
    #[test]
    fn a_rule_production_takes_back_and_leaves_listed_is_seen() {
        const SYSDIG: usize = 5;
        let ids = PLATFORMS[SYSDIG].1;
        let [old, new] = [0, 1].map(|id| op(Act::Create, SYSDIG, id));
        let [shard, takes] = [0, 1].map(|id| op(Act::Release, SYSDIG, id));
        // 1 is listed, the record and the shard bind 0.
        let before = [new, old, shard];
        let now = after(&[&before[..], std::slice::from_ref(&takes)].concat()).1;
        assert_eq!(judged(&before, &takes, &now, Some(ids[1])), Ok(()));
        assert_eq!(now.record, None);
        let was = after(&before).1;
        let left = Files {
            record: was.record,
            shard: now.shard.clone(),
        };
        assert!(judged(&before, &takes, &left, Some(ids[1])).is_err());
        // Not listed: the record is no production run's to write.
        let released = op(Act::Release, SYSDIG, 2);
        assert!(judged(&before, &released, &now, Some(ids[2])).is_err());
    }

    /// #4779: production takes a displaced rule back (#4702): out of the
    /// list, where the rule it was replacing takes its place.
    #[test]
    fn a_displaced_rule_production_takes_back_wrongly_is_seen() {
        const SYSDIG: usize = 5;
        let ids = PLATFORMS[SYSDIG].1;
        let rule = |id: usize| serde_json::json!({"id": ids[id], "name": "n", "policies": [3]});
        let old = serde_json::json!({"id": ids[2], "name": "o", "policies": []});
        let mut former = rule(1);
        former["replaces"] = ids[2].into();
        former["replaces_name"] = "o".into();
        let with = |displaced: &[Value]| {
            let record = serde_json::json!({
                "schema": "inflight.deployment::1.0", "object_uuid": UUID,
                "platforms": {}, "changes": {},
                "displaced": {PLATFORMS[SYSDIG].0: {TENANTS[0]: displaced}},
            });
            Some(state_text(&record))
        };
        let takes = op(Act::Release, SYSDIG, 1);
        let call = Call::new(&takes).expect("a call");
        let disk = Disk::new();
        disk.files
            .write(record_path(), with(&[rule(0), former]).expect("a text"));
        let before = Files::of(&disk);
        assert!(before.state().is_some(), "{before:?}");
        let answer = call.run(&disk).expect("writes");
        let now = Files::of(&disk);
        assert_ne!(before.record, now.record);
        let judged = |record: Option<Vec<u8>>| {
            let shard = now.shard.clone();
            written(&call, &before, &Files { record, shard }, Ok(&answer))
        };
        assert_eq!(judged(now.record.clone()), Ok(()));
        let bytes = |displaced: &[Value]| with(displaced).map(Into::into);
        assert_eq!(judged(bytes(&[rule(0), old.clone()])), Ok(()));
        // Still listed, the rule it replaced forgotten, or another entry.
        assert!(judged(before.record.clone()).is_err());
        assert!(judged(bytes(&[rule(0)])).is_err());
        assert!(judged(bytes(&[old])).is_err());
    }

    #[test]
    fn a_failed_write_that_wrote_is_seen() {
        let mut create = op(Act::Create, 3, 1);
        let (none, now) = (after(&[]).1, after(std::slice::from_ref(&create)).1);
        let failed = StateError::new("deployment_state_write_failed", "no room");
        let judged = |op: &Op, now: &Files, error: &StateError| {
            written(&Call::new(op).expect("a call"), &none, now, Err(error))
        };
        assert!(judged(&create, &none, &failed).is_err());
        create.refused = true;
        assert_eq!(judged(&create, &none, &failed), Ok(()));
        assert!(judged(&create, &now, &failed).is_err());
        assert!(judged(&create, &none, &StateError::new("x", "y")).is_err());
        let call = Call::new(&create).expect("a call");
        assert!(written(&call, &none, &now, Ok(&Some("41".into()))).is_err());

        let disk = Disk::new();
        disk.full.store(true, Ordering::Relaxed);
        let path = Path::new("/w/x");
        assert!(disk.write_durable(path, b"x").is_err() && disk.remove_durable(path).is_err());
        assert!(disk.replace(path, b"", b"x").is_err() && disk.rename_file(path, path).is_err());
    }

    /// #4620: a tuning under an id listed as a rule with policies is refused,
    /// and nothing else is refused for it.
    #[test]
    fn a_tuning_listed_as_a_rule_with_policies_may_be_refused() {
        let rule = op(Act::Create, 5, 1);
        let (disk, before) = after(&[rule.clone(), op(Act::Create, 5, 2)]);
        let mut tuning = rule.clone();
        tuning.held.tuning = true;
        let call = Call::new(&tuning).expect("a call");
        let error = call.run(&disk).expect_err("refused");
        let judged = |op: &Op, before: &Files| {
            written(&Call::new(op).expect("a call"), before, before, Err(&error))
        };
        assert_eq!(judged(&tuning, &before), Ok(()));
        assert!(judged(&rule, &before).is_err());
        assert!(judged(&tuning, &after(&[]).1).is_err());
        let mut deleted = tuning.clone();
        deleted.act = Act::Delete;
        assert!(judged(&deleted, &before).is_err());
        let mut other = tuning.clone();
        other.held.id = 3;
        assert!(judged(&other, &before).is_err());
    }

    #[test]
    fn a_run_that_sees_another_id_is_seen() {
        let (disk, files) = after(&[op(Act::Create, 3, 1), op(Act::Release, 5, 2)]);
        assert_eq!(seen(&disk, &files), Ok(()));
        let (_, other) = after(&[op(Act::Create, 3, 2)]);
        assert!(seen(&disk, &other).is_err());
        let refused = Files {
            record: Some(b"{".to_vec()),
            shard: None,
        };
        assert!(seen(&disk, &refused).is_err());
        assert!(agrees(Err(StateError::new("x", "y")), None).is_err());
        disk.files.write(record_path(), "{");
        assert_eq!(seen(&disk, &Files::of(&disk)), Ok(()));
    }
}
