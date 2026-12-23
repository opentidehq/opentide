//! The writes of a deploy run (`state::write`; deployment-state, "Where a
//! binding is recorded" and "Writes"): a pull request's run writes the
//! inflight id record and never the shard, a production run the shard and
//! never the record, and a write that fails leaves both files as they were.

use std::cell::Cell;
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
use opentide_workspace::state::sysdig::{self, SysdigBinding};
use opentide_workspace::state::{
    inflight_created, inflight_deleted, inflight_derived, inflight_sysdig, inflight_used,
    record_created, record_deleted, record_sysdig,
};

use super::{ROOT, Verdict, ensure, hold, id_of, key, record_path};
use crate::generate::Draw;
use crate::generate::inflight::{
    self, Act, DERIVED, FORGES, Op, PLACES, PLATFORMS, TENANTS, UUID, state_text, worn,
};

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
        let act = if op.act == Act::Create && op.platform == DERIVED {
            Act::Derive
        } else {
            op.act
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
                inflight_sysdig(fs, root, UUID, tenant, &binding, change).map(Some)
            }
            (Act::Create, None) => {
                let id = self.external();
                inflight_created(fs, root, UUID, platform, tenant, &id, change).map(Some)
            }
            (Act::Derive, _) => {
                inflight_derived(fs, root, UUID, platform, tenant, self.id, change).map(Some)
            }
            (Act::Use, _) => inflight_used(fs, root, UUID, platform, tenant, change),
            (Act::Delete, _) => inflight_deleted(fs, root, UUID, platform, tenant).map(|()| None),
            (Act::Release, Some(binding)) => {
                record_sysdig(fs, root, UUID, tenant, &binding).map(Some)
            }
            (Act::Release, None) => {
                record_created(fs, root, UUID, platform, tenant, &self.external()).map(Some)
            }
            (Act::Retract, _) => record_deleted(fs, root, UUID, platform, tenant).map(|()| None),
        }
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
/// never writes the shard, nor a production run the record; a write that
/// succeeds binds what it says there and changes no other place.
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
            // It fails for a reason: the disk, a file that does not read, or
            // an address, which no shard holds.
            let address = call.production() && call.op.platform == DERIVED;
            return ensure(
                call.op.refused || address || !before.reads(call.production()),
                || format!("fails for no reason ({error}): {}", show()),
            );
        }
    };
    ensure(!call.op.refused || before == after, || {
        format!("a full disk was written: {}", show())
    })?;
    let kept = if call.production() {
        before.record == after.record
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
    let expected = match call.act {
        Act::Create => {
            let object = call
                .sysdig()
                .is_none_or(|binding| now.record.sysdig_binding(tenant) == Some(binding));
            answer == Some(call.id) && has == answer && listed && shared && object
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
        // Whether the run is added to a rename's changes is not held: the
        // writers leave the record alone here too, which the spec does not say
        // (#4527).
        Act::Use if of_shards => has == had && shared,
        Act::Delete if of_shards => true,
        // The shard's binding wins: the record is left alone.
        Act::Use if shards || had.is_none() => answer.is_none() && was.record == now.record,
        Act::Use => answer == had && has == had && listed && shared,
        Act::Delete if shards => was.record == now.record,
        Act::Delete => has.is_none(),
        Act::Release => answer == Some(call.id) && now.shard.get(platform, tenant) == answer,
        Act::Retract => now.shard.get(platform, tenant).is_none(),
    };
    ensure(expected, || {
        format!("holds {has:?} with {changes:?}, answered {answer:?}")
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
    ensure(was.record.displaced == now.record.displaced, || {
        "changes what the fold displaced".to_owned()
    })?;
    // A rename leaves its old address in its own place's list, which [`bound`]
    // holds.
    let duplicates = |state: &State| {
        let own = (call.act == Act::Derive).then_some((call.platform, call.tenant));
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
            let record = state.record.get(platform, tenant);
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
