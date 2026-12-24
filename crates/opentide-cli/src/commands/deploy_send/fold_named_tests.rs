//! The name-keyed fold's files: what is written, in which order, and a
//! record that cannot be folded.

use std::path::{Path, PathBuf};
use std::sync::Mutex;

use opentide_connectors::splunk::macros::state::{MacroState, load_state as load_macros};
use opentide_core::splunk_macros::Sharing;
use opentide_workspace::OsFs;
use opentide_workspace::fs::{DirEntry, EntryKind, FileSystem, WriteError, WriteFs};
use opentide_workspace::state::fold::Merged;
use opentide_workspace::state::fold_named::NamedOutcome;
use opentide_workspace::state::inflight::{
    Change, FalcoId, FalcoRecord, Forge, MacroKey, MacrosRecord,
};
use opentide_workspace::sysdig_falco::{self, Key, Kind, State, StateEntry};

use super::super::fold::Events;
use super::{fold_falco_one, fold_macros_one, fold_named_records};

/// A filesystem on disk whose writes to *failing* fail from the *from*-th
/// on (counting from 1).
struct FailsLater {
    failing: PathBuf,
    from: usize,
    seen: Mutex<usize>,
}

impl FailsLater {
    fn new(failing: PathBuf, from: usize) -> Self {
        Self {
            failing,
            from,
            seen: Mutex::new(0),
        }
    }

    fn refuses(&self, path: &Path) -> bool {
        if path != self.failing {
            return false;
        }
        let mut seen = self.seen.lock().unwrap();
        *seen += 1;
        *seen >= self.from
    }
}

impl FileSystem for FailsLater {
    fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
        OsFs.read(path)
    }
    fn kind(&self, path: &Path) -> std::io::Result<EntryKind> {
        OsFs.kind(path)
    }
    fn read_dir(&self, path: &Path) -> std::io::Result<Vec<DirEntry>> {
        OsFs.read_dir(path)
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        OsFs.resolve(path)
    }
}

impl WriteFs for FailsLater {
    fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
        if self.refuses(path) {
            return Err(WriteError::Io(std::io::Error::other("refused")));
        }
        OsFs.replace(path, before, after)
    }
    fn write_durable(&self, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        if self.refuses(path) {
            return Err(std::io::Error::other("refused"));
        }
        OsFs.write_durable(path, bytes)
    }
    fn remove_durable(&self, path: &Path) -> std::io::Result<()> {
        if self.refuses(path) {
            return Err(std::io::Error::other("refused"));
        }
        OsFs.remove_durable(path)
    }
    fn rename_file(&self, from: &Path, to: &Path) -> std::io::Result<()> {
        OsFs.rename_file(from, to)
    }
    fn same_file(&self, a: &Path, b: &Path) -> bool {
        OsFs.same_file(a, b)
    }
}

const MERGED: u64 = 41;

fn merged(change: &Change) -> Merged {
    if change.number == MERGED {
        Merged::MergedIntoDefault
    } else {
        Merged::Unknown
    }
}

fn change(number: u64) -> Change {
    Change {
        forge: Forge::GitHub,
        number,
        url: format!("https://github.com/o/r/pull/{number}"),
        version: None,
        recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
        merged: false,
    }
}

fn key(name: &str) -> Key {
    Key {
        kind: Kind::Macro,
        name: name.to_owned(),
        append: false,
    }
}

/// `eu3`'s Falco record binding `m` to *id* for *number*, and its state
/// file binding `m` to *held* (none when `None`).
fn falco(root: &Path, id: &str, number: u64, held: Option<&str>) {
    let mut record = FalcoRecord::load(&OsFs, root, "eu3").unwrap();
    record.bind(&key("m"), id, Some(2), change(number)).unwrap();
    std::fs::create_dir_all(record.path.parent().unwrap()).unwrap();
    record.save(&OsFs).unwrap();
    if let Some(held) = held {
        let mut state = State::empty("eu3");
        state.put(StateEntry::new(&key("m"), held, Some(5)));
        std::fs::create_dir_all(sysdig_falco::state_path(root, "eu3").parent().unwrap()).unwrap();
        sysdig_falco::save_state(&OsFs, root, &state).unwrap();
    }
}

fn record_path(root: &Path) -> PathBuf {
    root.join(".opentide/inflight/sysdig-falco/eu3.json")
}

fn state_id(root: &Path) -> String {
    sysdig_falco::load_state(&OsFs, root, "eu3")
        .unwrap()
        .get(&key("m"))
        .unwrap()
        .id
        .clone()
}

/// On a displacement, whichever write fails, the state file's former id is
/// bound by the state file or listed under the record's `displaced`.
#[test]
fn a_displaced_falco_id_is_never_lost_to_a_failed_write() {
    // The state file's save fails: it still binds 90, which is also listed.
    let dir = tempfile::tempdir().unwrap();
    falco(dir.path(), "100", MERGED, Some("90"));
    let fs = FailsLater::new(sysdig_falco::state_path(dir.path(), "eu3"), 1);
    let error = fold_falco_one(&fs, dir.path(), "eu3", &merged, true).unwrap_err();
    assert_eq!(error.code, "deployment_state_write_failed");
    assert_eq!(state_id(dir.path()), "90");
    let record = FalcoRecord::load(&OsFs, dir.path(), "eu3").unwrap();
    assert_eq!(record.displaced, [FalcoId::new(key("m"), "90")]);
    assert_eq!(record.get(&key("m")).unwrap().id, "100");
    // The record's final save fails: the state file binds 100, 90 is listed.
    let dir = tempfile::tempdir().unwrap();
    falco(dir.path(), "100", MERGED, Some("90"));
    let fs = FailsLater::new(record_path(dir.path()), 2);
    fold_falco_one(&fs, dir.path(), "eu3", &merged, true).unwrap_err();
    assert_eq!(state_id(dir.path()), "100");
    let record = FalcoRecord::load(&OsFs, dir.path(), "eu3").unwrap();
    assert_eq!(record.displaced, [FalcoId::new(key("m"), "90")]);
    // Every write goes through: the state binds 100, the record lists 90
    // and holds no entry.
    let dir = tempfile::tempdir().unwrap();
    falco(dir.path(), "100", MERGED, Some("90"));
    let folded = fold_falco_one(&OsFs, dir.path(), "eu3", &merged, true).unwrap();
    assert_eq!(folded[0].outcome, NamedOutcome::Displaced("90".to_owned()));
    assert_eq!(state_id(dir.path()), "100");
    let record = FalcoRecord::load(&OsFs, dir.path(), "eu3").unwrap();
    assert!(record.entries.is_empty());
    assert_eq!(record.displaced, [FalcoId::new(key("m"), "90")]);
}

/// A move into an empty state file writes it and deletes the record, which
/// then holds nothing.
#[test]
fn a_moved_falco_entry_writes_the_state_file_and_deletes_the_record() {
    let dir = tempfile::tempdir().unwrap();
    falco(dir.path(), "100", MERGED, None);
    let folded = fold_falco_one(&OsFs, dir.path(), "eu3", &merged, true).unwrap();
    assert_eq!(folded[0].outcome, NamedOutcome::Moved);
    assert_eq!(state_id(dir.path()), "100");
    assert!(!record_path(dir.path()).exists());
}

/// An entry the fold keeps writes neither file.
#[test]
fn a_kept_falco_entry_writes_nothing() {
    let dir = tempfile::tempdir().unwrap();
    falco(dir.path(), "100", 7, None);
    let before = std::fs::read(record_path(dir.path())).unwrap();
    let fs = FailsLater::new(record_path(dir.path()), 1);
    let folded = fold_falco_one(&fs, dir.path(), "eu3", &merged, true).unwrap();
    assert_eq!(folded[0].outcome, NamedOutcome::Kept);
    assert_eq!(std::fs::read(record_path(dir.path())).unwrap(), before);
    assert!(!sysdig_falco::state_path(dir.path(), "eu3").exists());
}

fn macro_key() -> MacroKey {
    MacroKey {
        app: "search".to_owned(),
        name: "corp".to_owned(),
        arity: 0,
    }
}

fn macros(root: &Path) -> PathBuf {
    macros_updated(root, None)
}

/// `lab`'s macros record binding `corp` for the merged change, its stanza's
/// `updated` *updated*.
fn macros_updated(root: &Path, updated: Option<&str>) -> PathBuf {
    let mut record = MacrosRecord::load(&OsFs, root, "lab").unwrap();
    record
        .bind(&macro_key(), Sharing::Global, updated, change(MERGED))
        .unwrap();
    std::fs::create_dir_all(record.path.parent().unwrap()).unwrap();
    record.save(&OsFs).unwrap();
    record.path
}

fn macro_state(root: &Path) -> MacroState {
    load_macros(&OsFs, root, "lab").unwrap()
}

/// A merged macro is written to the state file before the record lets go
/// of it: a state file that cannot be written leaves the record as it was.
#[test]
fn a_macro_reaches_the_state_file_before_it_leaves_the_record() {
    let dir = tempfile::tempdir().unwrap();
    let record = macros(dir.path());
    let before = std::fs::read(&record).unwrap();
    let state_path = opentide_connectors::splunk::macros::state::state_path(dir.path(), "lab");
    let fs = FailsLater::new(state_path.clone(), 1);
    let error = fold_macros_one(&fs, dir.path(), "lab", &merged, true).unwrap_err();
    assert_eq!(error.code, "deployment_state_write_failed");
    assert_eq!(std::fs::read(&record).unwrap(), before);
    let dir = tempfile::tempdir().unwrap();
    let record = macros(dir.path());
    let folded = fold_macros_one(&OsFs, dir.path(), "lab", &merged, true).unwrap();
    assert_eq!(folded[0].outcome, NamedOutcome::Moved);
    let state = macro_state(dir.path());
    assert_eq!(state.entries.len(), 1);
    assert_eq!(state.entries[0].sharing, "global");
    assert!(!record.exists());
}

/// A record that does not read is reported by its path and left as it is;
/// the other tenants fold.
#[test]
fn a_record_that_does_not_read_is_reported_and_the_others_fold() {
    let dir = tempfile::tempdir().unwrap();
    falco(dir.path(), "100", MERGED, None);
    let broken = dir.path().join(".opentide/inflight/sysdig-falco/eu1.json");
    std::fs::write(&broken, "{}").unwrap();
    let failed = fold_named_records(&OsFs, dir.path(), &merged, &|_, _| true, Events::DONE);
    assert_eq!(failed.len(), 1);
    assert_eq!(failed[0].0, ".opentide/inflight/sysdig-falco/eu1.json");
    assert_eq!(failed[0].1.code, "deployment_state_shape");
    assert_eq!(std::fs::read_to_string(&broken).unwrap(), "{}");
    assert_eq!(state_id(dir.path()), "100");
}

/// A `PREVIEW`-only tenant's record is not folded: the tenant's answer is
/// asked under its platform.
#[test]
fn the_tenant_is_asked_under_its_platform() {
    let dir = tempfile::tempdir().unwrap();
    falco(dir.path(), "100", MERGED, None);
    let record = macros(dir.path());
    let asked = Mutex::new(Vec::new());
    let release = |platform: &str, tenant: &str| {
        asked.lock().unwrap().push(format!("{platform}/{tenant}"));
        false
    };
    let failed = fold_named_records(&OsFs, dir.path(), &merged, &release, Events::DONE);
    assert!(failed.is_empty());
    assert_eq!(*asked.lock().unwrap(), ["sysdig/eu3", "splunk/lab"]);
    assert!(record_path(dir.path()).exists());
    assert!(record.exists());
    assert!(!sysdig_falco::state_path(dir.path(), "eu3").exists());
}

/// A moved macro carries its stanza's `updated` into the state file: the
/// next update's check reads it.
#[test]
fn a_moved_macro_keeps_its_updated() {
    let dir = tempfile::tempdir().unwrap();
    macros_updated(dir.path(), Some("2026-12-20T09:00:00+00:00"));
    let folded = fold_macros_one(&OsFs, dir.path(), "lab", &merged, true).unwrap();
    assert_eq!(folded[0].outcome, NamedOutcome::Moved);
    let state = macro_state(dir.path());
    assert_eq!(
        state.entries[0].updated.as_deref(),
        Some("2026-12-20T09:00:00+00:00")
    );
}

/// A merged macro the state file already holds is confirmed: the record
/// lets go of it, and the state file, its own `updated` and `sharing` and
/// every other entry, is left byte for byte.
#[test]
fn a_macro_the_state_file_holds_is_confirmed_and_the_state_left_alone() {
    use opentide_connectors::splunk::macros::state::{StateEntry as Stanza, save_state};
    use opentide_connectors::splunk::macros::{Identity, Sharing as Wire};
    let dir = tempfile::tempdir().unwrap();
    let record = macros_updated(dir.path(), Some("2026-12-20T09:00:00+00:00"));
    let mut state = MacroState::empty("lab");
    state.put(Stanza::new(
        &Identity::new("search", "corp", 0),
        Wire::App,
        Some("2026-12-01T00:00:00+00:00".to_owned()),
    ));
    state.put(Stanza::new(
        &Identity::new("search", "other", 1),
        Wire::Global,
        None,
    ));
    let path = opentide_connectors::splunk::macros::state::state_path(dir.path(), "lab");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    save_state(&OsFs, dir.path(), &state).unwrap();
    let before = std::fs::read(&path).unwrap();
    let folded = fold_macros_one(&OsFs, dir.path(), "lab", &merged, true).unwrap();
    assert_eq!(folded[0].outcome, NamedOutcome::Confirmed);
    assert_eq!(std::fs::read(&path).unwrap(), before);
    assert!(!record.exists());
}

/// A tenant's record is a file the folder holds: a link, or a name that is
/// not UTF-8, is none, in the deploy's fold and its dry run's alike.
#[cfg(unix)]
#[test]
fn a_link_or_a_name_that_is_not_utf8_is_no_tenants_record() {
    use std::os::unix::ffi::OsStrExt;

    use super::tenants;
    let dir = tempfile::tempdir().unwrap();
    let folder = dir.path().join("records");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("prod.json"), "{}").unwrap();
    std::fs::write(dir.path().join("elsewhere.json"), "{}").unwrap();
    std::os::unix::fs::symlink(dir.path().join("elsewhere.json"), folder.join("lab.json")).unwrap();
    let odd = std::ffi::OsStr::from_bytes(b"odd\xff.json");
    // macOS (APFS) refuses to create such a name; anywhere else it is there.
    let created = std::fs::write(folder.join(odd), "{}");
    assert!(created.is_ok() || cfg!(target_os = "macos"), "{created:?}");
    let mut failed = Vec::new();
    assert_eq!(
        tenants(&OsFs, &folder, &mut failed, dir.path()),
        [("prod".to_owned(), folder.join("prod.json"))]
    );
    assert!(failed.is_empty(), "{failed:?}");
}
