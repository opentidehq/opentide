//! A file or folder that is there and cannot be read is never taken for one
//! that is not there (#4682).

use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use opentide_workspace::discover::{self, FolderProblem};
use opentide_workspace::fs::{DirEntry, EntryKind};
use opentide_workspace::{ConfigError, FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn object(name: &str) -> String {
    format!("name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8000-00000000000{name}\n")
}

fn options(root: &str) -> Options {
    Options {
        roots: RootOptions {
            repo: Some(PathBuf::from(root)),
            cwd: PathBuf::from(root),
            ..RootOptions::default()
        },
    }
}

/// A tree where `denied` answers "permission denied" to everything.
struct Denied {
    inner: MemoryFs,
    denied: PathBuf,
}

impl Denied {
    fn check(&self, path: &Path) -> io::Result<()> {
        if path == self.denied {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        Ok(())
    }
}

impl FileSystem for Denied {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.check(path)?;
        self.inner.read(path)
    }
    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        self.inner.kind(path)
    }
    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        self.check(path)?;
        self.inner.read_dir(path)
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        self.inner.resolve(path)
    }
}

fn denied(path: &str) -> Arc<Denied> {
    let inner = MemoryFs::new();
    inner.write("/ws/objects/rules/a.yaml", object("1"));
    inner.write("/ws/objects/rules/team/b.yaml", object("2"));
    inner.write("/ws/objects/rules/.hidden/c.yaml", object("3"));
    Arc::new(Denied {
        inner,
        denied: PathBuf::from(path),
    })
}

#[test]
fn a_folder_that_cannot_be_listed_is_a_load_error() {
    for folder in ["/ws/objects/rules", "/ws/objects/rules/team"] {
        let workspace = Workspace::open(denied(folder), options("/ws")).unwrap();
        let errors = &workspace.index().load_errors;
        assert_eq!(errors.len(), 1, "{folder}: {errors:?}");
        assert_eq!(errors[0].path, Path::new(folder));
        assert_eq!(errors[0].family, "rule");
        let message = errors[0].message();
        assert!(
            message.starts_with("Could not read object folder "),
            "{message}"
        );
        assert!(message.contains("permission denied"), "{message}");
    }
    // A hidden folder holds no object.
    let workspace = Workspace::open(denied("/ws/objects/rules/.hidden"), options("/ws")).unwrap();
    assert!(workspace.index().load_errors.is_empty());
}

/// The browser: what the page supplied, over a disk that supports nothing.
struct NoDisk(MemoryFs);

impl FileSystem for NoDisk {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        (self.0.read(path)).map_err(|_| io::ErrorKind::Unsupported.into())
    }
    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        (self.0.kind(path)).map_err(|_| io::ErrorKind::Unsupported.into())
    }
    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        (self.0.read_dir(path)).map_err(|_| io::ErrorKind::Unsupported.into())
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        self.0.resolve(path)
    }
}

/// A host with no filesystem holds no file: the workspace loads what the page
/// supplied, and its checks run (#4768).
#[test]
fn a_host_with_no_filesystem_holds_nothing_and_still_loads() {
    use opentide_workspace::state::{inflight, shard, shard_bindings_whole};

    let inner = MemoryFs::new();
    inner.write("/ws/objects/rules/a.yaml", object("1"));
    let ws = Path::new("/ws");
    let fs = NoDisk(inner);
    let missing = fs.kind(Path::new("/ws/none")).unwrap_err();
    assert_eq!(missing.kind(), io::ErrorKind::Unsupported);
    assert_eq!(fs.kind_if_present(Path::new("/ws/none")).unwrap(), None);
    assert_eq!(fs.read_if_present(Path::new("/ws/none")).unwrap(), None);
    let uuid = "00000000-0000-4000-8000-000000000001";
    assert!(shard::Shard::load(&fs, ws, uuid).is_ok());
    assert!(shard_bindings_whole(&fs, ws).1.is_empty());
    assert!(inflight::record_bindings(&fs, ws).1.is_empty());

    let workspace = Workspace::open(Arc::new(fs), options("/ws")).unwrap();
    assert!(workspace.index().load_errors.is_empty());
    assert_eq!(workspace.index().rules().count(), 1);
}

/// A state folder that cannot be listed may hold the rule's ids: it is never
/// read as "not deployed".
#[test]
fn a_state_folder_that_cannot_be_listed_is_refused() {
    use opentide_workspace::state::inflight::{self, DeploymentRecord};
    use opentide_workspace::state::shard::Shard;
    use opentide_workspace::state::shard_bindings_whole;

    const UUID: &str = "00000000-0000-4000-8000-000000000001";
    let (ws, states, records) = (
        Path::new("/ws"),
        "/ws/.opentide/states/deployment",
        "/ws/.opentide/inflight/deployment",
    );
    let tree = |denied: &str| {
        let inner = MemoryFs::new();
        inner.create_dir(states);
        inner.create_dir(records);
        Denied {
            inner,
            denied: PathBuf::from(denied),
        }
    };
    // Compared as paths: Windows writes the same one with backslashes.
    let paths = |listed: Vec<String>| listed.into_iter().map(PathBuf::from).collect::<Vec<_>>();
    let error = Shard::load(&tree(states), ws, UUID).unwrap_err();
    assert!(error.to_string().contains("cannot be read"), "{error}");
    assert_eq!(
        paths(shard_bindings_whole(&tree(states), ws).1),
        [Path::new(states)]
    );
    let error = DeploymentRecord::load(&tree(records), ws, UUID).unwrap_err();
    assert!(error.to_string().contains("cannot be read"), "{error}");
    assert_eq!(
        paths(inflight::record_bindings(&tree(records), ws).1),
        [Path::new(records)]
    );

    // Folders that list, or that are not there, hold no ids.
    for fs in [
        tree("/ws/other"),
        Denied {
            inner: MemoryFs::new(),
            denied: PathBuf::new(),
        },
    ] {
        assert!(Shard::load(&fs, ws, UUID).is_ok());
        assert!(DeploymentRecord::load(&fs, ws, UUID).is_ok());
        assert!(shard_bindings_whole(&fs, ws).1.is_empty());
        assert!(inflight::record_bindings(&fs, ws).1.is_empty());
    }
}

/// A workspace another tenant of the run changes between two reads (#6018):
/// `created` is not there for the first `misses` listings of it, and `deleted`
/// is gone once something reads it.
struct Changing {
    inner: MemoryFs,
    created: PathBuf,
    misses: AtomicUsize,
    deleted: PathBuf,
    gone: AtomicBool,
}

impl FileSystem for Changing {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.deleted {
            self.gone.store(true, Ordering::SeqCst);
            return Err(io::ErrorKind::NotFound.into());
        }
        self.inner.read(path)
    }
    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        if path == self.deleted && self.gone.load(Ordering::SeqCst) {
            return Err(io::ErrorKind::NotFound.into());
        }
        self.inner.kind(path)
    }
    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        let missed = |left: usize| left.checked_sub(1);
        if path == self.created
            && (self.misses)
                .try_update(Ordering::SeqCst, Ordering::SeqCst, missed)
                .is_ok()
        {
            return Err(io::ErrorKind::NotFound.into());
        }
        self.inner.read_dir(path)
    }
    // As the disk answers it: without listing the folder.
    fn is_link(&self, _: &Path) -> bool {
        false
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        self.inner.resolve(path)
    }
}

/// Tenants deploy in parallel: a state folder the first one creates, or a file
/// one deletes, between two reads of another is no fault of the folder (#6018).
#[test]
fn a_state_folder_that_changes_between_two_reads_is_no_failure() {
    use opentide_workspace::state::inflight::{self, DeploymentRecord};
    use opentide_workspace::state::shard::Shard;
    use opentide_workspace::state::shard_bindings_whole;

    const UUID: &str = "00000000-0000-4000-8000-000000000001";
    const OTHER: &str = "00000000-0000-4000-8000-000000000002";
    let ws = Path::new("/ws");
    // Joined name by name: a finding names a folder with the system's own separators.
    let folder = |kind: &str| ws.join(".opentide").join(kind).join("deployment");
    let (states, records) = (folder("states"), folder("inflight"));
    let tree = |folder: &Path, misses: usize, deleted: &str| {
        let inner = MemoryFs::new();
        let change = r#", "changes": {"sentinel_one": {"prod": [{"platform": "github", "number": 7, "url": "https://github.com/acme/rules/pull/7", "version": 1, "recorded_at": "2027-01-01T00:00:00+00:00"}]}}"#;
        for (dir, schema, changes) in [
            (&states, "deployment.state::1.0", ""),
            (&records, "inflight.deployment::1.0", change),
        ] {
            for uuid in [UUID, OTHER] {
                let text = format!(
                    r#"{{"schema": "{schema}", "object_uuid": "{uuid}", "platforms": {{"sentinel_one": {{"prod": "17"}}}}{changes}}}"#
                );
                inner.write(dir.join(format!("{uuid}.json")), text);
            }
        }
        Changing {
            inner,
            created: folder.to_owned(),
            misses: AtomicUsize::new(misses),
            deleted: folder.join(format!("{deleted}.json")),
            gone: AtomicBool::new(false),
        }
    };
    let bound = |fs: &Changing| {
        let (found, unusable) = shard_bindings_whole(fs, ws);
        let mut found: Vec<String> = found.into_keys().collect();
        found.sort();
        (found, unusable)
    };
    let recorded = |fs: &Changing| {
        let (found, unusable) = inflight::record_bindings(fs, ws);
        let owner = |found: inflight::RecordBinding| match found.owner {
            inflight::RecordOwner::Rule(uuid) => uuid,
            inflight::RecordOwner::Retiring => panic!("{}", found.id),
        };
        let found: Vec<String> = found.into_iter().map(owner).collect();
        (found, unusable)
    };
    let both = vec![UUID.to_owned(), OTHER.to_owned()];

    // Created after the first listing: what it holds by then is read.
    assert_eq!(bound(&tree(&states, 1, "")), (both.clone(), vec![]));
    assert_eq!(recorded(&tree(&records, 1, "")), (both, vec![]));
    // A folder that is there and never lists holds unknown ids.
    let named = |folder: &Path| vec![folder.to_string_lossy().into_owned()];
    assert_eq!(bound(&tree(&states, 2, "")), (vec![], named(&states)));
    assert_eq!(recorded(&tree(&records, 2, "")), (vec![], named(&records)));
    // One rule's file: its folder is listed for the name, then again where
    // that found nothing.
    let none = "00000000-0000-4000-8000-000000000003";
    assert!(!Shard::load(&tree(&states, 2, ""), ws, none).unwrap().exists);
    assert!(Shard::load(&tree(&states, 3, ""), ws, none).is_err());
    let record = |misses| DeploymentRecord::load(&tree(&records, misses, ""), ws, none);
    assert!(!record(2).unwrap().exists);
    assert!(record(3).is_err());

    // Deleted after the listing: it binds nothing, and the others count.
    let other = vec![OTHER.to_owned()];
    assert_eq!(bound(&tree(&states, 0, UUID)), (other.clone(), vec![]));
    assert_eq!(recorded(&tree(&records, 0, UUID)), (other, vec![]));
    let shard = Shard::load(&tree(&states, 0, UUID), ws, UUID).unwrap();
    assert!(!shard.exists && shard.platforms.is_empty());
    let record = DeploymentRecord::load(&tree(&records, 0, UUID), ws, UUID).unwrap();
    assert!(!record.exists && record.platforms.is_empty());
}

/// A tree with one path that cannot be examined: looking at it answers
/// `error`. A `link` is one its folder lists and that leads nowhere;
/// anything else cannot be listed either.
struct Broken {
    inner: MemoryFs,
    path: PathBuf,
    error: io::ErrorKind,
    link: bool,
}

impl Broken {
    fn new(path: &str, error: io::ErrorKind, link: bool) -> Self {
        let inner = MemoryFs::new();
        if let Some(parent) = Path::new(path).parent() {
            inner.create_dir(parent);
        }
        Self {
            inner,
            path: PathBuf::from(path),
            error,
            link,
        }
    }

    /// A link to nothing at `path`.
    fn link(path: &str) -> Self {
        Self::new(path, io::ErrorKind::NotFound, true)
    }
}

impl FileSystem for Broken {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.inner.read(path)
    }
    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        if path == self.path {
            return Err(self.error.into());
        }
        self.inner.kind(path)
    }
    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        if path == self.path && !self.link {
            return Err(self.error.into());
        }
        let mut entries = self.inner.read_dir(path)?;
        if self.link
            && self.path.parent() == Some(path)
            && let Some(name) = self.path.file_name()
        {
            entries.push(DirEntry {
                name: name.to_string_lossy().into_owned(),
                file_name: name.to_os_string(),
                kind: EntryKind::Other,
                symlink: true,
            });
        }
        Ok(entries)
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        self.inner.resolve(path)
    }
}

/// The path the load of `fs` stops on, if it does.
fn stops_on(fs: impl FileSystem + 'static) -> Option<PathBuf> {
    match Workspace::open(Arc::new(fs), options("/ws")) {
        Ok(_) => None,
        Err(ConfigError::Unreadable { path, .. }) => Some(PathBuf::from(path)),
        Err(error) => panic!("{error}"),
    }
}

/// The workspace's own configuration folder must be examined; the parent's is
/// left alone unless it is a link to nothing (an error of kind `Other`).
#[test]
fn a_configuration_folder_that_cannot_be_examined_stops_the_load() {
    let own = "/ws/.opentide/configurations";
    let parent = "/.opentide/configurations";
    for (folder, error, stops) in [
        (own, io::ErrorKind::PermissionDenied, true),
        (own, io::ErrorKind::Other, true),
        (parent, io::ErrorKind::PermissionDenied, false),
        (parent, io::ErrorKind::Other, true),
    ] {
        assert_eq!(
            stops_on(Broken::new(folder, error, false)),
            stops.then(|| PathBuf::from(folder)),
            "{folder}: {error:?}"
        );
    }
}

#[test]
fn a_folder_where_a_configuration_file_goes_stops_the_load() {
    for (folder, stops) in [
        ("/ws/.opentide/configurations/deployment.toml", true),
        ("/ws/.opentide/configurations/platforms/splunk.toml", true),
        ("/ws/.opentide/configurations/.hidden.toml", false),
        ("/ws/.opentide/configurations/sharing.toml", false),
        ("/ws/.opentide/configurations/backtest.toml", false),
        ("/ws/.opentide/configurations/notes", false),
        ("/ws/.opentide/configurations/platforms/notes", false),
        ("/ws/.opentide/configurations/other/x.toml", false),
        ("/.opentide/configurations/deployment.toml", false),
        ("/.opentide/configurations/platforms/splunk.toml", false),
    ] {
        let fs = MemoryFs::new();
        fs.create_dir(folder);
        assert_eq!(
            stops_on(fs),
            stops.then(|| PathBuf::from(folder)),
            "{folder}"
        );
    }
}

/// Only what would be merged is examined; `.#name` is an editor's lock.
#[test]
fn a_configuration_file_that_is_a_link_to_nothing_stops_the_load() {
    for (name, stops) in [
        ("deployment.toml", true),
        ("platforms", true),
        ("platforms/splunk.toml", true),
        ("sharing.toml", false),
        ("backtest.toml", false),
        ("notes.txt", false),
        ("platforms/notes.txt", false),
        (".#deployment.toml", false),
    ] {
        let path = format!("/ws/.opentide/configurations/{name}");
        assert_eq!(
            stops_on(Broken::link(&path)),
            stops.then(|| PathBuf::from(path.as_str())),
            "{name}"
        );
    }
}

#[test]
fn an_object_folder_removed_since_it_was_listed_holds_nothing() {
    let team = "/ws/objects/rules/team";
    let fs = Broken::new(team, io::ErrorKind::NotFound, false);
    fs.inner.create_dir(team);
    let found = discover::scan(&fs, Path::new("/ws/objects/rules")).unwrap();
    assert_eq!(found.unreadable, []);
}

#[test]
fn a_link_to_nothing_is_an_object_file_unless_it_is_an_editors_lock() {
    for (name, listed) in [("a.yaml", true), (".#a.yaml", false)] {
        let path = format!("/ws/objects/rules/{name}");
        let found = discover::scan(&Broken::link(&path), Path::new("/ws/objects/rules")).unwrap();
        let expected: Vec<PathBuf> = listed.then(|| PathBuf::from(path)).into_iter().collect();
        assert_eq!(found.files, expected, "{name}");
        assert_eq!(found.links, expected, "{name}");
    }
}

#[test]
fn a_state_shard_that_is_a_link_to_nothing_is_a_finding_unless_it_is_an_editors_lock() {
    let uuid = "00000000-0000-4000-8000-000000000001";
    for (name, found) in [(format!("{uuid}.json"), 1), (format!(".#{uuid}.json"), 0)] {
        let path = format!("/ws/.opentide/states/deployment/{name}");
        let workspace = Workspace::open(Arc::new(Broken::link(&path)), options("/ws")).unwrap();
        let validation = workspace.validate(&opentide_workspace::validate::Options::default());
        let findings = validation
            .report
            .issues
            .iter()
            .filter(|finding| finding.code.starts_with("deployment_state_"))
            .count();
        assert_eq!(findings, found, "{name}");
    }
}

#[test]
fn a_missing_folder_is_still_no_objects() {
    let fs = MemoryFs::new();
    fs.create_dir("/ws/.opentide");
    assert_eq!(
        discover::scan(&fs, Path::new("/ws/objects/rules")),
        Err(FolderProblem::Missing)
    );
    assert_eq!(fs.read_if_present(Path::new("/ws/none")).unwrap(), None);
    assert_eq!(fs.kind_if_present(Path::new("/ws/none/x")).unwrap(), None);
    let workspace = Workspace::open(Arc::new(fs), options("/ws")).unwrap();
    assert!(workspace.index().load_errors.is_empty());
}

#[cfg(unix)]
#[expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]
mod links {
    use std::os::unix::fs::symlink;

    use opentide_workspace::Change;
    use opentide_workspace::OsFs;

    use super::*;

    fn root() -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let root = OsFs.resolve(dir.path());
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        (dir, root)
    }

    fn open(root: &Path) -> Workspace {
        Workspace::open(Arc::new(OsFs), options(root.to_str().unwrap())).unwrap()
    }

    #[test]
    fn a_link_to_nothing_is_there_and_cannot_be_read() {
        let (_dir, root) = root();
        symlink(root.join("gone"), root.join("link")).unwrap();
        for path in [root.join("link"), root.join("link/under.toml")] {
            let error = OsFs.read_if_present(&path).unwrap_err();
            assert!(error.to_string().contains("symbolic link"), "{error}");
        }
        assert_eq!(OsFs.read_if_present(&root.join("none")).unwrap(), None);
        // A link to a file that is there reads as the file.
        std::fs::write(root.join("gone"), "x").unwrap();
        assert_eq!(
            OsFs.read_if_present(&root.join("link")).unwrap().unwrap(),
            b"x"
        );
    }

    /// A workspace opened through a linked folder, whose configuration is also
    /// looked for beside it, in the folder the link leads to.
    #[test]
    fn what_a_linked_folder_does_not_hold_is_missing_not_broken() {
        let (_dir, root) = root();
        let (real, link) = (root.join("real"), root.join("link"));
        std::fs::create_dir_all(real.join("team/objects/rules")).unwrap();
        std::fs::write(real.join("team/objects/rules/a.yaml"), object("1")).unwrap();
        symlink(&real, &link).unwrap();
        for path in [link.join("none"), link.join("none/under.toml")] {
            assert_eq!(OsFs.kind_if_present(&path).unwrap(), None);
            assert_eq!(OsFs.read_if_present(&path).unwrap(), None);
        }
        let workspace = open(&link.join("team"));
        assert!(workspace.index().load_errors.is_empty());
        assert_eq!(workspace.index().rules().count(), 1);
        // A link under a linked folder that leads to nothing still is broken.
        symlink(root.join("gone"), real.join("broken")).unwrap();
        assert!(OsFs.kind_if_present(&link.join("broken/x")).is_err());
    }

    #[test]
    fn an_edit_that_gives_a_link_its_target_loads_as_a_fresh_load_does() {
        let (_dir, root) = root();
        std::fs::create_dir(root.join("shared")).unwrap();
        let target = root.join("shared/rule.yaml");
        let link = root.join("objects/rules/a.yaml");
        symlink(&target, &link).unwrap();
        let mut workspace = open(&root);
        assert_eq!(workspace.index().load_errors.len(), 1);
        assert_eq!(workspace.index().rules().count(), 0);

        // Only the target is named: the link is not.
        std::fs::write(&target, object("1")).unwrap();
        workspace
            .invalidate(&[Change::created(target.clone())])
            .unwrap();
        assert!(workspace.index().load_errors.is_empty());
        assert_eq!(workspace.index().rules().count(), 1);
        assert_eq!(open(&root).index().rules().count(), 1);

        std::fs::remove_file(&target).unwrap();
        workspace.invalidate(&[Change::deleted(target)]).unwrap();
        assert_eq!(workspace.index().load_errors.len(), 1);
        assert_eq!(workspace.index().rules().count(), 0);
    }

    #[test]
    fn a_platforms_folder_that_is_a_link_to_nothing_stops_the_load() {
        let (_dir, root) = root();
        let configurations = root.join(".opentide/configurations");
        std::fs::create_dir_all(&configurations).unwrap();
        symlink(root.join("gone"), configurations.join("platforms")).unwrap();
        let error = Workspace::open(Arc::new(OsFs), options(root.to_str().unwrap())).unwrap_err();
        assert!(error.to_string().contains("platforms"), "{error}");
    }

    /// A state shard or an inflight record that is a link to nothing is named
    /// as unusable, not read as nothing deployed.
    #[test]
    fn a_deployment_record_that_is_a_link_to_nothing_is_unusable() {
        use opentide_workspace::state::{inflight, shard_bindings_whole};
        let (_dir, root) = root();
        let name = "00000000-0000-4000-8000-000000000001.json";
        let states = root.join(".opentide/states/deployment");
        let records = root.join(".opentide/inflight/deployment");
        for folder in [&states, &records] {
            std::fs::create_dir_all(folder).unwrap();
            symlink(root.join("gone"), folder.join(name)).unwrap();
        }
        assert_eq!(shard_bindings_whole(&OsFs, &root).1, [name]);
        assert_eq!(inflight::record_bindings(&OsFs, &root).1, [name]);
    }
}
