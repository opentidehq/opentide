//! The checks the editor shows are the command line's: a root's Tide
//! objects are validated by `opentide-workspace` (`validate`, as `opentide
//! validate` runs it), and a configuration buffer by `opentide-schema`'s
//! configuration checks (UC-2.6, #821). This module holds a root's
//! [`Workspace`], kept up to date through its invalidation API, over the
//! disk with the editor's buffers in place of their files ([`OverlayFs`]),
//! and turns each finding into a range the editor reads (UTF-16).

mod kept;

use opentide_core::{Diagnostic as EngineDiagnostic, Position, Range, Severity};
use opentide_workspace::fs::{DirEntry, EntryKind};
use opentide_workspace::lint;
use opentide_workspace::lint::TenantReach;
use opentide_workspace::lint::levels::{Levels, Shown, severity_of};
use opentide_workspace::validate::{
    ObjectMemo, Options as ValidateOptions, QueriesMode, Selection, without_engine_reported_yara,
};
use opentide_workspace::{
    Change, Crossed, Diagnostic, FileSystem, MemoryFs, OpenError, Options, OsFs, Renamed,
    RootOptions, Workspace,
};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use self::kept::{Others, Owed, Plan};
use crate::session::{path_key, workspace_path};

/// The disk as the server reads it between two messages that may say it
/// changed: what a folder lists, what a file holds and where a path leads
/// (its links resolved, a call a folder of the path), read once and kept
/// until [`forget`](Self::forget), which the session calls at the start and
/// the end of each batch and before each notification
/// (`Session::forget_disk`). The server's walk of a root's object files
/// (`DiskObjects`), the workspace's discovery and its read of each file, and
/// lint's scan of the object folders then list and read the disk once a
/// batch, not three times: under WASI each entry of a listing crosses to the
/// host (27 ms for a folder of a thousand files under a Wasm runtime, #1767).
pub(crate) struct Disk {
    /// The disk itself (another filesystem in tests).
    os: Box<dyn FileSystem>,
    seen: Mutex<Seen>,
}

impl Default for Disk {
    fn default() -> Self {
        Self::over(OsFs)
    }
}

/// What [`Disk`] read since it last forgot.
#[derive(Default)]
struct Seen {
    /// Counts the forgets: what a read that began before one found is not
    /// kept (a workspace loads on a thread of its own on native hosts).
    generation: u64,
    listings: HashMap<PathBuf, Vec<DirEntry>>,
    files: HashMap<PathBuf, Vec<u8>>,
    /// Where each path leads, its links resolved.
    resolved: HashMap<PathBuf, PathBuf>,
}

impl Disk {
    /// `fs` read once between two forgets.
    fn over(fs: impl FileSystem + 'static) -> Self {
        Self {
            os: Box::new(fs),
            seen: Mutex::default(),
        }
    }

    /// Read the disk again from now on.
    pub(crate) fn forget(&self) {
        let mut seen = self.seen();
        seen.generation += 1;
        seen.listings.clear();
        seen.files.clear();
        seen.resolved.clear();
    }

    fn seen(&self) -> std::sync::MutexGuard<'_, Seen> {
        // What was kept is whole whatever panicked while it was held.
        self.seen.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// What `look` finds kept, else `read` from the disk, kept unless the
    /// disk was forgotten meanwhile.
    fn once<T: Clone>(
        &self,
        look: impl Fn(&mut Seen) -> &mut HashMap<PathBuf, T>,
        path: &Path,
        read: impl FnOnce() -> io::Result<T>,
    ) -> io::Result<T> {
        let generation = {
            let mut seen = self.seen();
            if let Some(kept) = look(&mut seen).get(path) {
                return Ok(kept.clone());
            }
            seen.generation
        };
        let value = read()?;
        let mut seen = self.seen();
        if seen.generation == generation {
            look(&mut seen).insert(path.to_path_buf(), value.clone());
        }
        Ok(value)
    }
}

impl FileSystem for Disk {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.once(|seen| &mut seen.files, path, || self.os.read(path))
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        self.os.kind(path)
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        self.once(|seen| &mut seen.listings, path, || self.os.read_dir(path))
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        self.once(
            |seen| &mut seen.resolved,
            path,
            || Ok(self.os.resolve(path)),
        )
        .unwrap_or_else(|_| path.to_path_buf())
    }
}

/// The disk ([`Disk`]), with the editor's buffers (and what a host with no
/// filesystem supplied) in place of their files: a buffer is read for its
/// path, and its folders exist, whatever the disk holds.
pub(crate) struct OverlayFs {
    base: Disk,
    buffers: MemoryFs,
}

impl OverlayFs {
    fn new() -> Self {
        Self {
            base: Disk::default(),
            buffers: MemoryFs::new(),
        }
    }
}

impl FileSystem for OverlayFs {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.buffers.read(path).or_else(|_| self.base.read(path))
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        self.buffers.kind(path).or_else(|_| self.base.kind(path))
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        let disk = self.base.read_dir(path);
        let buffers = self.buffers.read_dir(path);
        if disk.is_err() && buffers.is_err() {
            return disk;
        }
        let mut entries: BTreeMap<String, DirEntry> = BTreeMap::new();
        for mut entry in disk.into_iter().chain(buffers).flatten() {
            // A buffer in place of a link is still listed as the link: the
            // workspace names each file by the link, and reads what it
            // points at once (#2267).
            if let Some(on_disk) = entries.get(&entry.name) {
                entry.symlink |= on_disk.symlink;
            }
            entries.insert(entry.name.clone(), entry);
        }
        Ok(entries.into_values().collect())
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        self.base.resolve(path)
    }
}

/// `validate`'s findings by file, resolved, shared between requests.
pub(crate) type Findings = Arc<HashMap<PathBuf, Vec<Diagnostic>>>;

/// An object a host knows by its metadata alone (`opentide-object:<uuid>`):
/// the workspace reads it as a file of its family's folder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Stub {
    pub family: String,
    pub uuid: String,
    pub schema: String,
    pub name: String,
}

impl Stub {
    /// The file that stands for it in `folder`, and its text.
    fn file(&self, folder: &Path) -> (PathBuf, String) {
        let text = serde_json::json!({
            "name": self.name,
            "metadata": { "uuid": self.uuid, "schema": self.schema },
        })
        .to_string();
        (
            folder.join(format!("opentide-supplied-{}.yaml", self.uuid)),
            text,
        )
    }
}

/// What the editor and the host hold for a root: files in place of their
/// paths, and objects known by their metadata alone.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Buffers {
    pub files: BTreeMap<PathBuf, String>,
    pub stubs: Vec<Stub>,
    /// Whether the host gave the text of `visibility.toml` for every root.
    pub visibility: bool,
}

/// Whether a change at `path` is to a configuration file, or to the folder that holds them
/// (`.opentide/configurations`, the root's or a layered one's).
fn is_configuration_change(path: &Path) -> bool {
    let parts: Vec<_> = path.components().collect();
    parts
        .windows(2)
        .any(|pair| pair[0].as_os_str() == ".opentide" && pair[1].as_os_str() == "configurations")
}

/// How the workspace at `root` is opened: `validate` run there.
fn open_options(root: &Path) -> Options {
    Options {
        roots: RootOptions {
            repo: Some(root.to_path_buf()),
            cwd: root.to_path_buf(),
            ..RootOptions::default()
        },
    }
}

/// The folders the loaded workspace reads that a fixed glob does not name:
/// where `paths.toml` put the object families. (The configuration folder
/// layered in is the root's parent's, which needs no workspace to name.)
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(crate) struct WatchScope {
    pub object_folders: Vec<PathBuf>,
}

/// The findings of every object, and what they were made in.
struct Kept {
    generation: u64,
    /// The server's environment epoch (`Session::env_epoch`): what an analysis
    /// reads besides the objects.
    epoch: u64,
    found: Findings,
}

/// A root's workspace, loaded once and kept current: what changed since
/// (an edit, a watcher's event, a file the host supplied) is handed to
/// [`Workspace::invalidate`] before the next check.
pub(crate) struct RootChecks {
    fs: Arc<OverlayFs>,
    /// The buffers the workspace reads, by the file each stands in place of
    /// (its path resolved): one for each file, though two open documents may
    /// name it ([`set_buffers`](Self::set_buffers)).
    buffers: BTreeMap<PathBuf, String>,
    /// The file each open document's path resolved to when it was last put in
    /// place ([`names_another_file`](Self::names_another_file)).
    named: BTreeMap<PathBuf, PathBuf>,
    /// What [`OverlayFs`] holds for them: each buffer under every name of its
    /// file, the resolved path and the path of each open document that names
    /// it, which the workspace reads a link by.
    overlay: BTreeMap<PathBuf, String>,
    /// Whether the host gave the text of `visibility.toml` for every root
    /// ([`Buffers::visibility`]).
    supplies_visibility: bool,
    workspace: Option<Workspace>,
    /// The workspace being loaded on a thread of its own, for its root
    /// ([`prefetch`](Self::prefetch)).
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    opening: Option<(
        PathBuf,
        std::thread::JoinHandle<Result<Workspace, OpenError>>,
    )>,
    /// The client watches no files, so nothing reports what changed on disk
    /// while the workspace loads on its thread
    /// ([`changed_since_read`](Self::changed_since_read)).
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    pub(crate) unwatched: bool,
    /// Paths changed since the workspace last saw them.
    pending: Vec<Change>,
    /// The paths among [`pending`](Self::pending) a watcher reported: a
    /// workspace loaded on a thread of its own may have read them before
    /// they changed, so an open buffer that now holds what the disk does is
    /// no reason to skip them.
    reported: std::collections::BTreeSet<PathBuf>,
    /// The findings of the last run, by file, for the buffers and generation
    /// they were computed for.
    findings: Option<(u64, Vec<PathBuf>, Findings)>,
    /// The findings of every object, kept up to date across edits
    /// ([`refresh_all`](Self::refresh_all)).
    all: Option<Kept>,
    /// What a run over every object that stopped had checked, and the epoch
    /// it is for: the next run goes on from it. Dropped when anything the
    /// workspace reads changes ([`update`](Self::update)).
    memo: (u64, ObjectMemo),
    /// What the changes since [`all`](Self::all) was last made current mean
    /// for it.
    owed: Owed,
    /// How many times every object was checked, and how many times only the
    /// files that changed were (the tests' counters, `opentide/__stats`).
    pub(crate) validations: (u64, u64),
    /// How many times a run over every object stopped to let the messages
    /// behind it go first, and went on later.
    pub(crate) validate_stops: u64,
    /// Counts the changes to [`all`](Self::all): its entry for a file is
    /// the one made at the revision [`stamp_of`](Self::stamp_of) says.
    revision: u64,
    /// The revision of the last run over every object.
    base_stamp: u64,
    /// The revision of the last change to a file's findings since.
    stamps: HashMap<PathBuf, u64>,
    /// Why the configuration does not resolve, when it does not.
    pub failure: Option<String>,
    /// The folders the last workspace that loaded read, for the watchers.
    scope: WatchScope,
    /// Each family's object folder, as the configuration the loaded workspace read resolved
    /// it: the folders `validate` reads object files from. Held only while that workspace
    /// stands: emptied when the configuration stops resolving ([`update`](Self::update)) and
    /// when a change to a configuration file comes in, which the workspace has not taken yet
    /// ([`note_configuration_change`](Self::note_configuration_change)).
    pub(crate) families: Vec<(String, PathBuf)>,
    /// The object folders the configuration on disk resolves to, read once, for as long as the
    /// workspace's own are not to be had ([`object_families`](Self::object_families)); empty for
    /// a configuration that does not resolve. Cleared by a change to a configuration file
    /// ([`changed`](Self::changed)).
    resolved_families: std::cell::RefCell<Option<Vec<(String, PathBuf)>>>,
    /// The field catalogs generated for the workspace.
    catalog: crate::models::FieldCatalog,
}

impl Default for RootChecks {
    fn default() -> Self {
        Self {
            fs: Arc::new(OverlayFs::new()),
            buffers: BTreeMap::new(),
            overlay: BTreeMap::new(),
            supplies_visibility: false,
            named: BTreeMap::new(),
            workspace: None,
            #[cfg(not(any(target_family = "wasm", fuzzing)))]
            opening: None,
            #[cfg(not(any(target_family = "wasm", fuzzing)))]
            unwatched: false,
            pending: Vec::new(),
            reported: std::collections::BTreeSet::new(),
            findings: None,
            all: None,
            memo: (0, ObjectMemo::default()),
            validate_stops: 0,
            owed: Owed::nothing(),
            validations: (0, 0),
            revision: 0,
            base_stamp: 0,
            stamps: HashMap::new(),
            failure: None,
            scope: WatchScope::default(),
            resolved_families: std::cell::RefCell::new(None),
            families: Vec::new(),
            catalog: crate::models::FieldCatalog::default(),
        }
    }
}

impl RootChecks {
    /// The folders the workspace read, as the configuration last resolved them
    /// (none before the first load): kept across a configuration that does not
    /// resolve, so what watches them is not dropped while it is being mended.
    pub(crate) fn watch_scope(&self) -> WatchScope {
        self.scope.clone()
    }

    /// Each family's object folder at `root` (resolved, [`resolve`](Self::resolve)):
    /// the folders `validate` indexes. Those the loaded workspace read, while it
    /// stands and no change to a configuration file waits for it; else those the
    /// configuration resolves to now (before the workspace has loaded, while a thread
    /// of its own is reading it, or after a configuration change it has not taken),
    /// read from the root's `.opentide/configurations` and no object file: a few small
    /// files, so a request need not wait for the load to know which files count. That
    /// is read once and kept until a configuration file changes ([`changed`](Self::changed)),
    /// not on every request. Empty while the configuration does not resolve, as
    /// `validate` stops there and indexes nothing: the caller then counts every object
    /// under its schema's family, and a configuration that broke after a load is
    /// counted so too, whatever the workspace read before.
    pub(crate) fn object_families(&self, root: &Path) -> Vec<(String, PathBuf)> {
        if !self.families.is_empty() {
            return self.families.clone();
        }
        self.resolved_families
            .borrow_mut()
            .get_or_insert_with(|| {
                let fs: &dyn FileSystem = &*self.fs;
                let roots = opentide_workspace::root::resolve(fs, &open_options(root).roots);
                opentide_workspace::config::load(fs, &roots)
                    .map(|configuration| {
                        configuration
                            .object_folders
                            .into_iter()
                            .filter_map(|folder| Some((folder.family, folder.path?)))
                            .collect()
                    })
                    .unwrap_or_default()
            })
            .clone()
    }

    /// Take [`WatchScope`] from the workspace as it is.
    fn note_scope(&mut self) {
        let Some(workspace) = self.workspace.as_ref() else {
            return;
        };
        let configuration = workspace.configuration();
        self.scope = WatchScope {
            object_folders: configuration
                .object_folders
                .iter()
                .filter_map(|folder| folder.path.clone())
                .collect(),
        };
        self.families = configuration
            .object_folders
            .iter()
            .filter_map(|folder| Some((folder.family.clone(), folder.path.clone()?)))
            .collect();
    }

    /// What the workspace read and parsed so far, once loaded.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub(crate) fn stats(&self) -> Option<opentide_workspace::Stats> {
        self.workspace.as_ref().map(Workspace::stats)
    }

    /// The levels `lint.toml` gives the findings of the object files `files`
    /// (resolved), or of every one: the catalogue's while no workspace is
    /// loaded.
    // unproved(pending #5284)
    pub(crate) fn levels(&self, files: Option<&[PathBuf]>) -> Levels {
        self.workspace
            .as_ref()
            .map_or_else(Levels::default, |held| {
                with_routes(held, |reach| Levels::of(held, files, reach))
            })
            .supplied(self.supplies_visibility)
    }

    /// The levels of a query that is in no object.
    pub(crate) fn query_levels(&self) -> Levels {
        self.workspace
            .as_ref()
            .map_or_else(Levels::default, Levels::of_configuration)
            .supplied(self.supplies_visibility)
    }

    /// `path` as the workspace names its files: a path that is not
    /// absolute on this platform (a browser host's, or `/a` on Windows)
    /// under the virtual root ([`workspace_path`]), then resolved as the
    /// workspace resolves what it reads (symbolic links, macOS's `/var` for
    /// `/private/var`, Windows' long form of a short name such as
    /// `RUNNER~1`). A buffer, a change, a root and a finding then name one
    /// file whatever spelling the editor used for it.
    pub(crate) fn resolve(&self, path: &Path) -> PathBuf {
        self.fs.resolve(&workspace_path(&path.to_string_lossy()))
    }

    /// The disk under the editor's buffers, as this batch reads it
    /// ([`Disk`]).
    pub(crate) fn disk(&self) -> &Disk {
        &self.fs.base
    }

    /// `paths` changed on disk (a watcher's events). What [`Disk`] kept is
    /// read again: the session forgets it before each message that may say
    /// the disk changed, and so does any change reported here. Each is handed
    /// to the workspace with its folder resolved but not itself: a file that
    /// is (or was, or became) a symbolic link is the link, which the
    /// workspace reads again under both names (#1777).
    pub(crate) fn changed(&mut self, paths: impl IntoIterator<Item = PathBuf>) {
        self.fs.base.forget();
        let changes: Vec<Change> = paths
            .into_iter()
            .map(|path| Change::changed(self.resolve_folder(&path)))
            .collect();

        // Nothing the workspace parses reads a shard: `validate` scans them
        // on a full run only, so the kept findings scan them again.
        if changes
            .iter()
            .any(|change| is_state_shard(&change.path.to_string_lossy().replace('\\', "/")))
        {
            self.owed.state_change();
        }
        self.reported
            .extend(changes.iter().map(|change| change.path.clone()));
        self.pending.extend(changes);
        self.note_configuration_change();
    }

    /// A configuration file (or the folder that holds them) among what waits for the workspace:
    /// the folders it names are read again, and the workspace's own are the old ones until it
    /// takes the change. A watcher's event and an edited buffer both come here.
    fn note_configuration_change(&mut self) {
        if self
            .pending
            .iter()
            .any(|change| is_configuration_change(&change.path))
        {
            self.families.clear();
            self.resolved_families.take();
        }
    }

    /// [`resolve`](Self::resolve) for `path`'s folder, with its own name kept.
    fn resolve_folder(&self, path: &Path) -> PathBuf {
        let path = workspace_path(&path.to_string_lossy());
        match (path.parent(), path.file_name()) {
            (Some(folder), Some(name)) => self.fs.resolve(folder).join(name),
            _ => self.fs.resolve(&path),
        }
    }

    /// Whether the open document at `path` names another file than the one
    /// its buffer was last put in place of ([`set_buffers`](Self::set_buffers)
    /// keys each buffer by the file its path resolves to): the disk made the
    /// path a link, pointed the link elsewhere, or made it a file again
    /// (#2267). A watcher's event for an open document is otherwise nothing
    /// to the workspace: the buffer is its text, saved or not.
    pub(crate) fn names_another_file(&self, path: &Path) -> bool {
        self.named
            .get(&workspace_path(&path.to_string_lossy()))
            .is_some_and(|file| *file != self.resolve(path))
    }

    /// The open documents that name another file than the one their buffers
    /// were last put in place of, among `path`'s, those that named the file
    /// `path` did and those that lead to the file `path` leads to now: an open
    /// link to an open file is another file's buffer when the file it names is
    /// deleted, or made a link, and is the file's again when it returns,
    /// though the event is for the file (#2345).
    pub(crate) fn documents_naming_another_file(&self, path: &Path) -> Vec<PathBuf> {
        let own = workspace_path(&path.to_string_lossy());
        let file = self.named.get(&own);
        let resolved = self.resolve(path);
        self.named
            .iter()
            .filter(|(document, named)| {
                (**document == own || file == Some(*named) || self.resolve(document) == resolved)
                    && self.names_another_file(document)
            })
            .map(|(document, _)| document.clone())
            .collect()
    }

    /// The text of `path` as the workspace reads it (an open buffer, else the
    /// disk), when it is UTF-8 text: where a shard's findings are placed.
    pub(crate) fn read_text(&self, path: &Path) -> Option<String> {
        let bytes = self.fs.read(path).ok()?;
        let text = String::from_utf8(bytes).ok()?;
        Some(opentide_core::strip_bom(&text).to_string())
    }

    /// Put `buffers` in place of their files: the ones that changed, came or
    /// went since the last call are changes for the workspace.
    ///
    /// A buffer stands in place of the file its path resolves to, so two open
    /// documents (a link and the file it names) can name one file. The
    /// workspace then reads the buffer of the one whose path sorts first,
    /// byte by byte as [`path_key`] spells it, so that a server which kept the
    /// documents open and one that starts with them agree, whichever was
    /// opened first. It reads that buffer under every name of the file that
    /// an open document gives it. When that document closes, the next one
    /// takes over, and with none the file on disk is read (#2267).
    fn set_buffers(&mut self, buffers: BTreeMap<PathBuf, String>) {
        let named: BTreeMap<PathBuf, PathBuf> = buffers
            .keys()
            .map(|path| (workspace_path(&path.to_string_lossy()), self.resolve(path)))
            .collect();
        let mut documents: Vec<(String, PathBuf, PathBuf, String)> = buffers
            .into_iter()
            .map(|(path, text)| {
                let entry = self.resolve_folder(&path);
                (
                    path_key(&path.to_string_lossy()),
                    self.resolve(&path),
                    entry,
                    text,
                )
            })
            .collect();
        documents.sort_by(|a, b| a.0.cmp(&b.0));
        let mut keyed: BTreeMap<PathBuf, String> = BTreeMap::new();
        for (_, file, _, text) in &documents {
            keyed.entry(file.clone()).or_insert_with(|| text.clone());
        }
        let mut overlay = keyed.clone();
        for (_, file, entry, _) in &documents {
            if let Some(text) = keyed.get(file) {
                overlay.entry(entry.clone()).or_insert_with(|| text.clone());
            }
        }
        self.named = named;
        if overlay == self.overlay && keyed == self.buffers {
            return;
        }
        for (path, text) in &self.overlay {
            if overlay.get(path) != Some(text) {
                if !overlay.contains_key(path) {
                    self.fs.buffers.remove(path);
                }
                self.pending.push(Change::changed(path.clone()));
            }
        }
        for (path, text) in &overlay {
            if self.overlay.get(path) != Some(text) {
                self.fs.buffers.write(path, text.as_bytes().to_vec());
                if !self.overlay.contains_key(path) {
                    self.pending.push(Change::changed(path.clone()));
                }
            }
        }
        self.buffers = keyed;
        self.overlay = overlay;
        self.note_configuration_change();
    }

    /// The workspace at `root` with `buffers` in place of their files,
    /// brought up to date. `None` while its configuration does not resolve
    /// ([`failure`](Self::failure) says why).
    // unproved(pending #5284)
    pub(crate) fn workspace(&mut self, root: &Path, buffers: Buffers) -> Option<&Workspace> {
        let root = &self.resolve(root);
        let mut files = buffers.files.clone();
        self.set_buffers(buffers.files);
        self.supplies_visibility = buffers.visibility;
        self.update(root);
        if buffers.stubs.is_empty() {
            return self.workspace.as_ref();
        }
        // The stubs go where the configuration puts their families' files.
        let folders: HashMap<String, PathBuf> = self
            .workspace
            .as_ref()
            .map(|workspace| {
                workspace
                    .configuration()
                    .object_folders
                    .iter()
                    .filter_map(|folder| Some((folder.family.clone(), folder.path.clone()?)))
                    .collect()
            })
            .unwrap_or_default();
        for stub in &buffers.stubs {
            if let Some(folder) = folders.get(&stub.family) {
                let (path, text) = stub.file(folder);
                files.entry(path).or_insert(text);
            }
        }
        self.set_buffers(files);
        self.update(root);
        self.workspace.as_ref()
    }

    /// Start loading the workspace at `root` on a thread of its own, while
    /// the server reads the editor's index and answers the first requests:
    /// [`update`](Self::update) takes it then, with what changed since
    /// handed to [`Workspace::invalidate`]. Nothing to do once loaded or
    /// loading, or where a thread cannot start.
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    pub(crate) fn prefetch(&mut self, root: &Path) {
        if self.workspace.is_some() || self.opening.is_some() {
            return;
        }
        let root = self.resolve(root);
        let fs: Arc<dyn FileSystem> = Arc::clone(&self.fs) as Arc<dyn FileSystem>;
        let options = open_options(&root);
        self.opening = std::thread::Builder::new()
            .name("opentide-lsp-load".to_owned())
            .spawn(move || Workspace::open(fs, options))
            .ok()
            .map(|handle| (root, handle));
    }

    /// The workspace [`prefetch`](Self::prefetch) loaded for `root`, if it
    /// did and the load succeeded; `None` otherwise (the caller loads it).
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    fn prefetched(&mut self, root: &Path) -> Option<Workspace> {
        let (at, handle) = self.opening.take()?;
        let workspace = handle.join().ok()?.ok()?;
        (at == root).then_some(workspace)
    }

    /// Whether `change` names an open buffer whose text is the file's on
    /// disk, and no watcher reported the file since: a workspace loaded
    /// meanwhile read the same bytes either way, if it read the file at all
    /// (`loaded_missed`: a file made after the load listed its folder is one
    /// it never saw, #2839).
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    fn is_unchanged_buffer(&self, change: &Change) -> bool {
        !self.reported.contains(&change.path)
            && self.buffers.get(&change.path).is_some_and(|text| {
                self.fs
                    .base
                    .read(&change.path)
                    .is_ok_and(|bytes| bytes == text.as_bytes())
            })
    }

    /// Hand what changed to the workspace, or load it.
    fn update(&mut self, root: &Path) {
        let current = self.pending.is_empty() && self.workspace.is_some();
        if !current {
            let changes = std::mem::take(&mut self.pending);
            self.findings = None;
            self.memo.1 = ObjectMemo::default();
            let result = match self.workspace.as_mut() {
                Some(workspace) => workspace.invalidate(&changes).map(|invalidation| {
                    // What the kept findings of every object need: the files
                    // that changed, and whether the others' checks read
                    // something that did. (A configuration change and a
                    // load from scratch cross everything.)
                    let stale = invalidation.crossed == Crossed::Everything
                        || (invalidation.identity_changed && invalidation.renamed.is_none());
                    let now = match &invalidation.renamed {
                        _ if stale => Others::Stale,
                        Some(_) => Others::MayWordAName,
                        None => Others::Stand,
                    };
                    let mut files = invalidation.changed;
                    if let Crossed::Files(crossed) = invalidation.crossed {
                        files.extend(crossed);
                    }
                    files.extend(invalidation.renamed.into_iter().flat_map(|to| to.restemmed));
                    self.owed.change(now, files);
                }),
                None => {
                    self.all = None;
                    self.load(root, changes)
                }
            };
            self.reported.clear();
            if let Some(workspace) = self.workspace.as_mut() {
                workspace.set_read_base(crate::server::read_base());
            }
            // Whatever the configuration said is in the workspace now, or is refused.
            self.resolved_families.take();
            match result {
                Ok(()) => {
                    self.failure = None;
                    self.note_scope();
                }
                Err(error) => {
                    // The configuration stops every command: nothing is
                    // checked until it resolves again. `validate` indexes nothing
                    // then, so no folder counts (`object_families` reads the
                    // configuration, which does not resolve); the folders the
                    // watchers have are kept while it is being mended.
                    self.failure = Some(error.to_string());
                    self.workspace = None;
                    self.all = None;
                    self.families.clear();
                }
            }
            if self.all.is_none() {
                self.owed = Owed::nothing();
            }
        }
    }

    /// Load the workspace at `root`: the one [`prefetch`](Self::prefetch)
    /// loaded, with `changes` (what came in meanwhile) handed to it, but
    /// for the buffers that hold what the disk does; else read it now.
    fn load(&mut self, root: &Path, changes: Vec<Change>) -> Result<(), OpenError> {
        #[cfg(not(any(target_family = "wasm", fuzzing)))]
        if let Some(mut workspace) = self.prefetched(root) {
            let mut changes: Vec<Change> = changes
                .into_iter()
                .filter(|change| {
                    !self.is_unchanged_buffer(change)
                        || loaded_missed(&workspace, change, self.buffers.get(&change.path))
                })
                .collect();
            if self.unwatched {
                changes.extend(self.changed_since_read(&workspace, root));
            }
            workspace.invalidate(&changes)?;
            self.workspace = Some(workspace);
            return Ok(());
        }
        // Read now, the buffers in place: what changed is in what it reads.
        drop(changes);
        let fs: Arc<dyn FileSystem> = Arc::clone(&self.fs) as Arc<dyn FileSystem>;
        self.workspace = Some(Workspace::open(fs, open_options(root))?);
        Ok(())
    }

    /// What changed on disk since a workspace loaded on its thread read it,
    /// for a client that watches no files: nothing reported it, and the
    /// batches that follow compare the disk only with what the editor's index
    /// read, so a change made while the load ran would stay unseen. Each
    /// object file whose text is not the one the workspace parsed, each one
    /// it did not parse, each file below a family's folder that came or went
    /// (`nested_object_file`), each one that became a symbolic link, stopped
    /// being one or points elsewhere (its text may be the same: #2565), and
    /// the configuration, which is read again with each batch of such a
    /// client. Reads only; the files that changed are the ones parsed again.
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    fn changed_since_read(&self, workspace: &Workspace, root: &Path) -> Vec<Change> {
        use std::collections::{BTreeSet, HashMap, HashSet};
        let sources = &workspace.index().sources;
        let mut paths: BTreeSet<PathBuf> = sources
            .iter()
            .filter(|source| {
                let now = self.fs.read(&source.path).ok();
                let now = now
                    .as_deref()
                    .and_then(|bytes| std::str::from_utf8(bytes).ok());
                now.map(opentide_core::strip_bom) != Some(source.document.source())
            })
            .map(|source| source.path.clone())
            .collect();
        let known: HashSet<&PathBuf> = sources.iter().map(|source| &source.path).collect();
        let scans: Vec<opentide_workspace::discover::Scan> = workspace
            .configuration()
            .object_folders
            .iter()
            .filter_map(|folder| folder.path.as_deref())
            .filter_map(|folder| opentide_workspace::discover::scan(self.fs.as_ref(), folder).ok())
            .collect();
        paths.extend(
            scans
                .iter()
                .flat_map(|scan| &scan.files)
                .filter(|path| !known.contains(path))
                .cloned(),
        );
        let nested_then: BTreeSet<&PathBuf> = workspace
            .index()
            .nested
            .iter()
            .map(|nested| &nested.path)
            .collect();
        let nested_now: BTreeSet<&PathBuf> = scans.iter().flat_map(|scan| &scan.nested).collect();
        paths.extend(
            nested_then
                .symmetric_difference(&nested_now)
                .map(|path| (*path).clone()),
        );
        let links_then = workspace.links();
        let links_now: HashMap<PathBuf, PathBuf> = scans
            .iter()
            .flat_map(|scan| &scan.links)
            .map(|link| (link.clone(), self.fs.resolve(link)))
            .collect();
        paths.extend(
            links_then
                .iter()
                .filter(|(link, target)| links_now.get(*link) != Some(*target))
                .map(|(link, _)| link.clone()),
        );
        paths.extend(
            links_now
                .iter()
                .filter(|(link, target)| links_then.get(*link) != Some(*target))
                .map(|(link, _)| link.clone()),
        );
        let mut changes: Vec<Change> = paths.iter().map(Change::changed).collect();
        // A configuration change lists and indexes every object again, and
        // holds the old index beside the new one while it does (#2458): named
        // only when the files merge to something else than the workspace read.
        if workspace.configuration_changed() {
            changes.push(Change::changed(
                root.join(".opentide").join("configurations"),
            ));
        }
        changes
    }

    /// What `validate` reports for `files` (the open Tide documents of the
    /// root), by file: run once per `generation` and set of files. Read from
    /// the findings of every object when those are kept up to date
    /// ([`all_findings`](Self::all_findings)) and hold every one of `files`.
    pub(crate) fn findings(
        &mut self,
        root: &Path,
        buffers: Buffers,
        files: Vec<PathBuf>,
        generation: u64,
        epoch: u64,
    ) -> Findings {
        let files: Vec<PathBuf> = files.iter().map(|file| self.resolve(file)).collect();
        let cached = self.findings.as_ref().filter(|(at, wanted, _)| {
            *at == generation && files.iter().all(|file| wanted.contains(file))
        });
        if let Some((_, _, found)) = cached
            && self.pending.is_empty()
        {
            return Arc::clone(found);
        }
        if self.workspace(root, buffers).is_none() {
            return Arc::default();
        }
        if self.all.as_ref().is_some_and(|kept| kept.epoch == epoch)
            && let Ok(Some(kept)) = self.refresh_all(generation, epoch, None)
        {
            let holds = self.workspace.as_ref().is_some_and(|workspace| {
                let wanted: HashSet<PathBuf> = files.iter().cloned().collect();
                let held = workspace.held(&wanted);
                held.len() == wanted.len()
                    && !workspace
                        .index()
                        .load_errors
                        .iter()
                        .any(|error| wanted.contains(&error.path))
            });
            if holds {
                let mut found: HashMap<PathBuf, Vec<Diagnostic>> = files
                    .iter()
                    .filter_map(|file| Some((file.clone(), kept.get(file)?.clone())))
                    .collect();
                // `validate --file` files an open rule's shard finding on the
                // rule, among its errors; the kept findings, a full run's,
                // have it on the shard.
                if let Some(workspace) = self.workspace.as_ref() {
                    let fs = workspace.fs();
                    for finding in workspace.rule_shard_findings(&files) {
                        if let Some(file) = finding.file_path.as_deref() {
                            let list = found.entry(fs.resolve(file)).or_default();
                            let errors = list.iter().take_while(|d| d.is_error()).count();
                            list.insert(errors, finding);
                            opentide_workspace::validate::sort_errors(&mut list[..=errors]);
                        }
                    }
                }
                let found = Arc::new(found);
                self.findings = Some((generation, files, Arc::clone(&found)));
                return found;
            }
        }
        let Some(workspace) = self.workspace.as_ref() else {
            return Arc::default();
        };
        let _span = crate::timing::Span::new("validate: the open files");
        let found = Arc::new(validate_files(workspace, &files));
        self.findings = Some((generation, files, Arc::clone(&found)));
        found
    }
}

/// The family a Tide object names (`rule` of `metadata.schema:
/// rule::1.0`), if it names one. A text the YAML loader refuses (a tag, an
/// integer past 64 bits, a key that is a collection, a syntax error) names
/// its family on its `schema:` line, so that `validate` checks it as an
/// object of that family and reports why its YAML does not load
/// (`yaml_parse`), as it does for the same file in a workspace.
fn family_of(text: &str) -> Option<String> {
    let schema = match opentide_schema::node::load(text) {
        Ok(document) => document
            .root_node()?
            .get("metadata")?
            .get("schema")?
            .as_str()?
            .to_owned(),
        Err(_) => opentide_analysis::tide::document_schema_id(opentide_core::strip_bom(text)),
    };
    let family = schema.split("::").next()?.trim();
    (!family.is_empty()).then(|| family.to_string())
}

impl RootChecks {
    /// Where a Tide object outside every workspace (an unsaved buffer, a
    /// file with no `objects/` or `.opentide/` around it) is checked: as a
    /// file of its family's folder in the workspace at `root` (the virtual
    /// root, which holds what a host supplied), named after `id` (its URI),
    /// so `validate` reports on it what it would on that object in a
    /// workspace of its own, a reference to an object it does not hold
    /// included. `None` for a text that names no family, or a family the
    /// configuration gives no folder.
    pub(crate) fn standalone_path(
        &mut self,
        root: &Path,
        buffers: &Buffers,
        id: &str,
        text: &str,
    ) -> Option<PathBuf> {
        use std::hash::{Hash, Hasher};
        let family = family_of(text)?;
        if self.workspace.is_none() {
            self.workspace(root, buffers.clone());
        }
        let folder = self
            .workspace
            .as_ref()?
            .configuration()
            .object_folders
            .iter()
            .find(|folder| folder.family == family)?
            .path
            .clone()?;
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        id.hash(&mut hasher);
        Some(folder.join(format!("opentide-standalone-{:016x}.yaml", hasher.finish())))
    }
}

impl RootChecks {
    /// The workspace's parse of each object file it read, by the
    /// [`path_key`](crate::session::path_key) of the file under `root` as
    /// the editor names it (the walk's path): what the editor's index reads
    /// instead of parsing the files again (#926). Empty until the workspace
    /// has loaded. It never loads the workspace or hands it what changed.
    pub(crate) fn parses_under(
        &self,
        root: &Path,
    ) -> HashMap<String, Arc<opentide_schema::node::Document>> {
        let Some(workspace) = self.workspace.as_ref() else {
            return HashMap::new();
        };
        let resolved = self.resolve(root);
        workspace
            .index()
            .sources
            .iter()
            .filter_map(|source| {
                let relative = source.path.strip_prefix(&resolved).ok()?;
                let path = root.join(relative).display().to_string();
                Some((
                    crate::session::path_key(&path),
                    Arc::clone(&source.document),
                ))
            })
            .collect()
    }

    /// The Tide field catalogs the models generate for this root's
    /// configuration, as the workspace last resolved it
    /// ([`crate::models::FieldCatalog`]). `None` until the workspace has
    /// loaded and they are generated, and while its configuration does not
    /// resolve. It never loads the workspace or hands it what changed: the
    /// checks do.
    pub(crate) fn field_catalog(&mut self) -> Option<Arc<opentide_analysis::Catalog>> {
        let workspace = self.workspace.as_ref()?;
        self.catalog.for_workspace(workspace)
    }
}

/// Whether the workspace did not read what `buffer` holds for `change`'s file,
/// although the buffer equals the disk: a file it parsed with other text, or
/// a file below one of its object folders that it neither parsed nor listed
/// (made after the load listed the folder, #2839). Anything else (a
/// configuration file, a file outside the object folders) was read as it is,
/// or is no concern of the load's, and is not handed on again: the workspace
/// would resolve its configuration a second time (#2458).
#[cfg(not(any(target_family = "wasm", fuzzing)))]
fn loaded_missed(workspace: &Workspace, change: &Change, buffer: Option<&String>) -> bool {
    let index = workspace.index();
    if let Some(source) = index
        .sources
        .iter()
        .find(|source| source.path == change.path)
    {
        return buffer
            .is_none_or(|text| opentide_core::strip_bom(text) != source.document.source());
    }
    if index.nested.iter().any(|nested| nested.path == change.path) {
        return false;
    }
    workspace
        .configuration()
        .object_folders
        .iter()
        .filter_map(|folder| folder.path.as_deref())
        .any(|folder| change.path.starts_with(folder))
}

impl RootChecks {
    /// What `validate` reports on every object of the root, by file: made once
    /// for the whole workspace, then kept up to date across edits by checking
    /// again only the files that changed (an editor pulls the workspace's
    /// diagnostics every two seconds, and an edit changes one file).
    pub(crate) fn all_findings(
        &mut self,
        root: &Path,
        buffers: Buffers,
        generation: u64,
        epoch: u64,
    ) -> Findings {
        self.all_findings_until(root, buffers, generation, epoch, None)
            .unwrap_or_default()
    }

    /// [`all_findings`](Self::all_findings) that may stop, when `stop` (given
    /// only where the run may) says so between two batches of objects: `None`
    /// then, with what was checked kept for the next call, which reports what
    /// a run that never stopped would. Without `stop` nothing is kept and the
    /// objects are checked in one go.
    pub(crate) fn all_findings_until(
        &mut self,
        root: &Path,
        buffers: Buffers,
        generation: u64,
        epoch: u64,
        stop: Option<&dyn Fn() -> bool>,
    ) -> Option<Findings> {
        if let Some(kept) = &self.all
            && kept.generation == generation
            && kept.epoch == epoch
            && self.pending.is_empty()
        {
            return Some(Arc::clone(&kept.found));
        }
        if self.workspace(root, buffers).is_none() {
            return Some(Arc::default());
        }
        if self.all.as_ref().is_none_or(|kept| kept.epoch != epoch) {
            self.all = None;
            self.owed = Owed::nothing();
        }
        if self.memo.0 != epoch {
            self.memo = (epoch, ObjectMemo::default());
        }
        match self.refresh_all(generation, epoch, stop) {
            Ok(found) => Some(found.unwrap_or_default()),
            Err(Stopped) => {
                self.validate_stops += 1;
                None
            }
        }
    }

    /// The revision the findings are at and the base stamp (the revision of
    /// the last run over every object).
    pub(crate) fn revision(&self) -> (u64, u64) {
        (self.revision, self.base_stamp)
    }

    /// The files whose findings changed since `at` ([`revision`](Self::revision)
    /// then), or `None` when a run over every object came since.
    pub(crate) fn changed_since(&self, at: (u64, u64)) -> Option<Vec<&Path>> {
        (self.base_stamp == at.1).then(|| {
            self.stamps
                .iter()
                .filter(|(_, stamp)| **stamp > at.0)
                .map(|(file, _)| file.as_path())
                .collect()
        })
    }

    /// What identifies `file`'s entry of [`all_findings`](Self::all_findings):
    /// the same number for as long as the findings of that file are the same.
    pub(crate) fn stamp_of(&self, file: &Path) -> u64 {
        self.stamps.get(file).copied().unwrap_or(self.base_stamp)
    }

    /// The findings of every object, current for the workspace as it is: the
    /// kept ones with the files that changed checked again; every object
    /// checked again when none are kept, or something other objects' checks
    /// read changed (an object's UUID or name, a platform block the cross-rule
    /// checks compare, the configuration).
    fn refresh_all(
        &mut self,
        generation: u64,
        epoch: u64,
        stop: Option<&dyn Fn() -> bool>,
    ) -> Result<Option<Findings>, Stopped> {
        let Some(workspace) = self.workspace.as_ref() else {
            return Ok(None);
        };
        if self.owed.asks_for_words()
            && let Some(kept) = &self.all
        {
            let worded = files_that_may_word_a_name(workspace, &kept.found);
            self.owed.word(worded);
        }
        // Past this many, one run over every object is the cheaper one.
        let most = NARROWED.max(workspace.index().sources.len() / 4);
        let kept = self.all.take();
        let plan = self.owed.plan(kept.is_some(), most);
        let found = match (kept, plan) {
            (
                Some(Kept { mut found, .. }),
                Plan::Kept {
                    files: false,
                    states,
                },
            ) => {
                if states {
                    self.rescan_states(Arc::make_mut(&mut found));
                }
                found
            }
            (
                Some(Kept { mut found, .. }),
                Plan::Kept {
                    files: true,
                    states,
                },
            ) => {
                let map = Arc::make_mut(&mut found);
                // The findings are kept by the file's resolved path (a
                // symbolic link's target), the files that changed are named as
                // the index names them.
                let keys: Vec<PathBuf> = self
                    .owed
                    .files()
                    .iter()
                    .map(|file| self.resolve(file))
                    .collect();
                for key in &keys {
                    map.remove(key);
                }
                let files = workspace.held(&self.owed.files().iter().cloned().collect());
                let _span = crate::timing::Span::new("validate: the files that changed");
                self.revision += 1;
                for key in &keys {
                    self.stamps.insert(key.clone(), self.revision);
                }
                // Only the files that changed take what the narrowed run
                // found: it may put a finding on another file (a duplicate's
                // later file), whose own entry is the kept one.
                map.extend(
                    validate_changed(workspace, &files)
                        .into_iter()
                        .filter(|(key, _)| keys.contains(key)),
                );
                self.validations.1 += 1;
                if states {
                    self.rescan_states(map);
                }
                found
            }
            (None, _) | (_, Plan::Every) => {
                let _span = crate::timing::Span::new("validate: every object");
                let run = workspace
                    .validate_resumable(&ValidateOptions {
                        queries: QueriesMode::Off,
                        memo: stop.map(|_| &self.memo.1),
                        stop,
                        ..ValidateOptions::default()
                    })
                    .ok_or(Stopped)?;
                self.revision += 1;
                self.base_stamp = self.revision;
                self.stamps.clear();
                self.validations.0 += 1;
                self.memo.1 = ObjectMemo::default();
                let _span = crate::timing::Span::new("validate: lint and placing");
                let mut found = by_file(workspace, run, None);
                // A finding on a configuration file may read every rule, and
                // is no object's: nothing here would make it again.
                found.retain(|_, findings| {
                    findings.retain(|finding| finding.object_type != "configuration");
                    !findings.is_empty()
                });
                Arc::new(found)
            }
        };
        self.owed = Owed::nothing();
        self.all = Some(Kept {
            generation,
            epoch,
            found: Arc::clone(&found),
        });
        Ok(Some(found))
    }
}

/// How many files an edit may have checked again by themselves in any
/// workspace; in a larger one, a quarter of its files.
const NARROWED: usize = 16;

/// The files whose findings in `found` may hold another object's name, as
/// the index names them: `found` is keyed by the path a file resolves to, a
/// symbolic link's target. Object files alone: what is found in a deployment
/// state file or a nested one names no object, and a check of the objects
/// would not find it again.
fn files_that_may_word_a_name(
    workspace: &Workspace,
    found: &HashMap<PathBuf, Vec<Diagnostic>>,
) -> Vec<PathBuf> {
    let worded: HashSet<&PathBuf> = found
        .iter()
        .filter(|(_, findings)| findings.iter().any(Renamed::may_word))
        .map(|(file, _)| file)
        .collect();
    let links = workspace
        .links()
        .iter()
        .filter(|(_, target)| worded.contains(target))
        .map(|(link, _)| link);
    workspace.held(&worded.iter().copied().chain(links).cloned().collect())
}

/// A run over every object stopped ([`RootChecks::all_findings_until`]).
struct Stopped;

impl RootChecks {
    /// Put the `deployment_state_*` findings of the shards as they are now in
    /// place of the ones `found` holds: each shard whose findings came, went
    /// or changed gets a new stamp, so the workspace pull reports it again.
    fn rescan_states(&mut self, found: &mut HashMap<PathBuf, Vec<Diagnostic>>) {
        let Some(workspace) = self.workspace.as_ref() else {
            return;
        };
        let _span = crate::timing::Span::new("validate: the deployment state shards");
        let states = workspace.root().join(".opentide").join("states");
        let mut fresh: HashMap<PathBuf, Vec<Diagnostic>> = HashMap::new();
        let fs = workspace.fs();
        for finding in workspace.deployment_state_findings() {
            if let Some(file) = finding.file_path.as_deref() {
                fresh.entry(fs.resolve(file)).or_default().push(finding);
            }
        }
        // The shards' entries: a key under the states folder holds only what
        // the scan finds (no object lives there).
        let old: Vec<PathBuf> = found
            .keys()
            .filter(|key| key.starts_with(&states) || fresh.contains_key(*key))
            .cloned()
            .collect();
        let mut touched: Vec<PathBuf> = Vec::new();
        for key in old {
            let before = found.remove(&key);
            let after = fresh.remove(&key);
            if before != after {
                touched.push(key.clone());
            }
            if let Some(after) = after {
                found.insert(key, after);
            }
        }
        for (key, after) in fresh {
            touched.push(key.clone());
            found.insert(key, after);
        }
        if !touched.is_empty() {
            self.revision += 1;
            for key in touched {
                self.stamps.insert(key, self.revision);
            }
        }
    }
}

/// Whether `path` (with `/` separators) is a deployment state shard, or a
/// folder that holds them: anything under `.opentide/states/deployment/`,
/// whose folders `validate` walks (it reports a shard in a folder below it),
/// and the two folders themselves. A client reports a deleted folder as one
/// event for the folder, not for each file in it.
pub(crate) fn is_state_shard(path: &str) -> bool {
    let path = path.trim_end_matches('/');
    path.ends_with("/.opentide/states")
        || path.ends_with("/.opentide/states/deployment")
        || path.contains("/.opentide/states/deployment/")
}

/// Whether `finding` is a `deployment_state_*` finding filed on a file other
/// than a shard. A run narrowed to some objects checks each one's shard and
/// files what it finds on the object (`validate --file`); a full run files it
/// on the shard alone ([`RootChecks::all_findings`] keeps the shards'
/// findings current). The findings of every object are a full run's: kept on
/// a closed rule, it would stay there after the shard is fixed. An open rule
/// shows it, as `validate --file` does ([`RootChecks::findings`]).
fn is_shard_finding_on_an_object(finding: &Diagnostic, file: &Path) -> bool {
    finding.code.starts_with("deployment_state_")
        && !is_state_shard(&file.to_string_lossy().replace('\\', "/"))
}

/// `read`, given where the rules of `workspace` deploy, for the `tenants` of an
/// `[[overrides]]` entry.
#[cfg(not(target_family = "wasm"))]
// unproved(pending #5284)
fn with_routes<T>(workspace: &Workspace, read: impl FnOnce(Option<&dyn TenantReach>) -> T) -> T {
    let routes = opentide_compile::lint::Routes::new(&workspace.configuration().resolved);
    read(Some(&routes))
}

/// `read`, without where the rules deploy: the browser build has no deploy
/// routing, so an entry with `tenants` applies to nothing there.
#[cfg(target_family = "wasm")]
fn with_routes<T>(_: &Workspace, read: impl FnOnce(Option<&dyn TenantReach>) -> T) -> T {
    read(None)
}

/// A run's findings by file, resolved, and lint's file name and metadata
/// findings on the same files (`files`, or every object file for `None`).
// unproved(pending #5284)
fn by_file(
    workspace: &Workspace,
    run: opentide_workspace::validate::Validation,
    files: Option<&[PathBuf]>,
) -> HashMap<PathBuf, Vec<Diagnostic>> {
    let mut by_file: HashMap<PathBuf, Vec<Diagnostic>> = HashMap::new();
    let fs = workspace.fs();
    // KG-03 and KG-05 (#893): the editor shows lint's `filename_mismatch`
    // and `metadata_recommended` (#926), `reviewed_before_modified`, and
    // `recommended_field_missing`
    // as a note (opentide 0.28.1, language-server #250).
    let lint = with_routes(workspace, |reach| workspace.editor_lint(files, reach));
    let lint = lint.into_iter().map(|finding| {
        let mut diagnostic = finding.diagnostic;
        if diagnostic.code == lint::codes::FILENAME {
            // The rename quick fix's suggestion: the file name the object
            // should have, beside the file.
            diagnostic.suggestion = finding
                .entry
                .expected
                .as_deref()
                .and_then(|expected| Path::new(expected).file_name())
                .map(|name| name.to_string_lossy().into_owned());
        }
        diagnostic
    });
    for finding in run
        .report
        .issues
        .into_iter()
        .chain(run.report.warnings)
        .chain(lint)
    {
        let Some(file) = finding.file_path.as_deref() else {
            continue;
        };
        by_file.entry(fs.resolve(file)).or_default().push(finding);
    }
    by_file
}

/// `validate`'s findings on `files`, as `opentide validate --file` reports
/// them (the queries check is the editor's own analysis), and lint's file
/// name and metadata findings on them, by file, resolved.
pub(crate) fn validate_files(
    workspace: &Workspace,
    files: &[PathBuf],
) -> HashMap<PathBuf, Vec<Diagnostic>> {
    if files.is_empty() {
        return HashMap::new();
    }
    let selection = Selection {
        files: files.iter().map(|f| f.display().to_string()).collect(),
        ..Selection::default()
    };
    let run = workspace.validate(&ValidateOptions {
        selection: Some(&selection),
        queries: QueriesMode::Off,
        ..ValidateOptions::default()
    });
    by_file(workspace, run, Some(files))
}

/// [`validate_files`] for the files an edit changed, which hold every finding
/// the workspace has about them: those `validate` makes of the objects in
/// them, and lint's of the ones lint reads (a file in a folder `paths.toml`
/// moved has none, and does not keep lint from the others).
fn validate_changed(workspace: &Workspace, files: &[PathBuf]) -> HashMap<PathBuf, Vec<Diagnostic>> {
    if files.is_empty() {
        return HashMap::new();
    }
    let selection = Selection {
        files: files.iter().map(|f| f.display().to_string()).collect(),
        ..Selection::default()
    };
    let run = {
        let _span = crate::timing::Span::new("validate: the narrowed run");
        workspace.validate(&ValidateOptions {
            selection: Some(&selection),
            queries: QueriesMode::Off,
            ..ValidateOptions::default()
        })
    };
    let linted: Vec<PathBuf> = files
        .iter()
        .filter(|file| workspace.is_lint_candidate(file))
        .cloned()
        .collect();
    let _span = crate::timing::Span::new("validate: lint and placing");
    let mut found = by_file(workspace, run, Some(&linted));
    // These findings stand in for a full run's, which files a rule's shard
    // finding on the shard alone ([`RootChecks::rescan_states`] keeps it).
    for (file, findings) in &mut found {
        findings.retain(|finding| !is_shard_finding_on_an_object(finding, file));
    }
    found
}

/// The range of a finding in `text` (its file, without a byte-order mark),
/// from its 1-based line and code-point columns (`end_column` exclusive):
/// LSP's 0-based lines and UTF-16 columns. A finding without a line is at
/// the start of the file; one with a line and no column covers the line.
#[expect(
    clippy::cast_possible_truncation,
    reason = "LSP positions are u32: a document of more than 4 billion lines is not one an editor holds"
)]
pub(crate) fn finding_range(text: &str, finding: &Diagnostic) -> Range {
    let Some(line) = finding.line.filter(|line| *line > 0) else {
        return Range::point(0, 0);
    };
    let lines = text_lines(text);
    // `split` always yields a line; the guard keeps the call total without a panic path.
    if lines.is_empty() {
        return Range::point(0, 0);
    }
    // Clamped into the text, start never after end: `opentide_core::clamp_finding_range`,
    // proved with Verus (#2807).
    let (start_line, start, end_line, end) = opentide_core::clamp_finding_range(
        &lines,
        line,
        finding.column,
        finding.end_line,
        finding.end_column,
    );
    Range {
        start: Position::new(start_line as u32, start as u32),
        end: Position::new(end_line as u32, end as u32),
    }
}

/// The lines of `text` as LSP 3.17 ends them (`\n`, `\r\n` as one break, a
/// lone `\r`), without their breaks; a text that ends in a break, or is
/// empty, ends in an empty line (#2849).
fn text_lines(text: &str) -> Vec<&str> {
    let mut lines: Vec<&str> = opentide_core::text::lines(text).collect();
    if text.is_empty() || text.ends_with(['\n', '\r']) {
        lines.push("");
    }
    lines
}

/// The findings of one file, if `validate` has any, as the editor's
/// diagnostics, placed in `text`, its text.
pub(crate) fn engine_diagnostics(
    text: &str,
    findings: Option<&Vec<Diagnostic>>,
) -> Vec<EngineDiagnostic> {
    findings
        .into_iter()
        .flatten()
        .map(|finding| engine_diagnostic(text, finding))
        .collect()
}

/// What the server shows on a Tide object: `validate`'s findings, placed in
/// `text`, then the engine's `analysis` of it at its `levels`
/// ([`at_levels`]), a fault both find once, by `validate`'s own rule (#4772).
// unproved(pending #5284)
pub(crate) fn object_diagnostics(
    text: &str,
    findings: Option<&Vec<Diagnostic>>,
    analysis: &[EngineDiagnostic],
    levels: &Levels,
    file: Option<&Path>,
) -> Vec<EngineDiagnostic> {
    let findings = findings.cloned().unwrap_or_default();
    // The analysis is of this one file, however the findings name it.
    let files: HashSet<Option<PathBuf>> = findings.iter().map(|f| f.file_path.clone()).collect();
    let errors = files.iter().flat_map(|file| {
        analysis
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .filter_map(move |d| Some((file.as_deref(), d.field_path.as_deref()?, d.code.as_str())))
    });
    let mut shown: Vec<EngineDiagnostic> = without_engine_reported_yara(findings, errors)
        .iter()
        .map(|finding| engine_diagnostic(text, finding))
        .collect();
    shown.extend(at_levels(analysis, levels, file));
    settled(text, shown, analysis, levels, file)
}

/// Whether an error on `range` is `validate`'s, which no comment allows, and not
/// a lint that `lint.toml` raised to one: lint's own, or a finding that the
/// engine's `analysis` has at a lower severity.
// unproved(library): the lints are named by `str`s, which Verus does not compare by their text
pub(crate) fn is_validates(code: &str, range: Range, analysis: &[EngineDiagnostic]) -> bool {
    let raised = |found: &EngineDiagnostic| {
        found.severity != Severity::Error && found.code == code && found.range == range
    };
    !lint::EDITOR_CODES.contains(&code) && !analysis.iter().any(raised)
}

/// `shown` without the findings that an allow comment of `text` accepts, and
/// with those about the comments themselves. `analysis` is the engine's, before
/// the levels of `lint.toml`.
// unproved(library): `Levels::settle` answers, from the proved `split`; the text is read by saphyr-parser
fn settled(
    text: &str,
    mut shown: Vec<EngineDiagnostic>,
    analysis: &[EngineDiagnostic],
    levels: &Levels,
    file: Option<&Path>,
) -> Vec<EngineDiagnostic> {
    let places: Vec<Shown<'_>> = shown
        .iter()
        .map(|found| Shown {
            code: &found.code,
            field_path: found.field_path.as_deref().unwrap_or_default(),
            line: found.range.start.line as usize + 1,
            error: found.severity == Severity::Error
                && is_validates(&found.code, found.range, analysis),
        })
        .collect();
    let rejected = analysis
        .iter()
        .any(|found| found.severity == Severity::Error);
    let (allowed, faults) = levels.settle(file, text, &places, rejected);
    let mut allowed = allowed.into_iter();
    shown.retain(|_| !allowed.next().unwrap_or_default());
    shown.extend(faults.iter().map(|fault| engine_diagnostic(text, fault)));
    shown
}

/// The engine's `analysis` of the object in `file` (resolved), or of a query
/// of no object, each lint at the level `opentide lint` gives it, without the
/// ones that are off. An error is `validate`'s, and stays one.
// unproved(pending #5284)
pub(crate) fn at_levels(
    analysis: &[EngineDiagnostic],
    levels: &Levels,
    file: Option<&Path>,
) -> Vec<EngineDiagnostic> {
    analysis
        .iter()
        .filter_map(|found| {
            if found.severity == Severity::Error {
                return Some(found.clone());
            }
            let level = levels.level_of(
                file,
                &found.code,
                found.severity != Severity::Warning,
                found.field_path.as_deref().unwrap_or_default(),
                None,
            );
            let severity = match level {
                Some(level) => shown_severity(severity_of(level.level)?),
                None => found.severity,
            };
            Some(EngineDiagnostic {
                severity,
                ..found.clone()
            })
        })
        .collect()
}

/// A finding's severity in the editor: an advisory is an Information, and a
/// note a Hint.
// unproved(pending #5284)
const fn shown_severity(severity: opentide_workspace::Severity) -> Severity {
    match severity {
        opentide_workspace::Severity::Error => Severity::Error,
        opentide_workspace::Severity::Warning => Severity::Warning,
        opentide_workspace::Severity::Advisory => Severity::Information,
        _ => Severity::Hint,
    }
}

/// A finding as the editor's diagnostic: its code, severity, message and
/// field path, placed in `text`. A fix of one edit (it replaces the value
/// the finding underlines) is the suggestion a quick fix applies; lint's
/// `filename_mismatch` suggests the file name, which the quick fix renames
/// the file to.
// unproved(pending #5284)
fn engine_diagnostic(text: &str, finding: &Diagnostic) -> EngineDiagnostic {
    let severity = shown_severity(finding.severity);
    let suggestion = finding
        .fix
        .as_ref()
        .filter(|fix| fix.edits.len() == 1)
        .and_then(|fix| fix.edits.first())
        .map(|edit| edit.replacement.clone())
        .or_else(|| {
            (finding.code == lint::codes::FILENAME)
                .then(|| finding.suggestion.clone())
                .flatten()
        });
    EngineDiagnostic {
        code: finding.code.clone(),
        severity,
        message: finding.message.clone(),
        range: finding_range(text, finding),
        field_path: (!finding.field_path.is_empty()).then(|| finding.field_path.clone()),
        suggestion,
        object_uuid: (!finding.object_uuid.is_empty()).then(|| finding.object_uuid.clone()),
        object_type: (!finding.object_type.is_empty()).then(|| finding.object_type.clone()),
        // Only the engines' own findings name one: `validate`'s objects read no dataset.
        undeclared: None,
    }
}

/// The findings `opentide-schema`'s configuration checks report on a buffer
/// under `.opentide/configurations/`, as an editor sees it: the buffer
/// merged onto the bundled file, then the parent instance's file of the
/// same name; for `sharing.toml`, the statuses an open `deployment.toml`
/// buffer (else the file) declares, and whether `configurations/sharing/`
/// exists. `read` reads a file the editor has not open (the disk, or what a
/// host supplied); `is_dir` says whether a folder exists.
pub(crate) fn configuration_issues(
    path: &str,
    text: &str,
    open: &[(String, String)],
    read: &dyn Fn(&Path) -> Option<String>,
    is_dir: &dyn Fn(&Path) -> bool,
) -> Vec<opentide_analysis::ConfigIssue> {
    use opentide_schema::configuration::checks::{
        BufferContext, buffer_issues, configurations_directory,
    };
    let mut context = BufferContext::default();
    if let Some((configurations, relative)) = configurations_directory(path) {
        let configurations = PathBuf::from(configurations);
        // `<workspace>/.opentide/configurations` → `<workspace>/../.opentide/configurations`.
        let parent = configurations
            .parent()
            .and_then(Path::parent)
            .and_then(Path::parent)
            .map(|above| above.join(".opentide").join("configurations"));
        if let Some(parent) = parent.filter(|p| *p != configurations && is_dir(p)) {
            context.parent = read(&parent.join(&relative));
        }
        if relative == "sharing.toml" {
            let deployment = configurations.join("deployment.toml");
            let key = crate::session::path_key(&deployment.display().to_string());
            context.deployment = open
                .iter()
                .find(|(open, _)| crate::session::path_key(open) == key)
                .map(|(_, text)| text.clone())
                .or_else(|| read(&deployment));
            context.sharing_directory = is_dir(&configurations.join("sharing"));
        }
    }
    buffer_issues(path, text, &context)
        .into_iter()
        .map(|finding| opentide_analysis::ConfigIssue {
            code: finding.code,
            field_path: finding.field_path,
            severity: finding.severity,
            message: finding.message,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::{Just, prop_oneof};

    /// A configuration change is one under a `.opentide/configurations` pair, never either name
    /// alone or the two apart.
    #[test]
    fn a_configuration_change_is_under_the_configurations_of_a_dot_opentide() {
        for (path, is) in [
            ("/w/.opentide/configurations", true),
            ("/w/.opentide/configurations/deployment.toml", true),
            (
                "/w/child/.opentide/configurations/platforms/splunk.toml",
                true,
            ),
            ("/w/.opentide/states/configurations", false),
            ("/w/configurations/deployment.toml", false),
            ("/w/.opentide/deployment.toml", false),
            ("/w/objects/rules/r.yaml", false),
        ] {
            assert_eq!(is_configuration_change(Path::new(path)), is, "{path}");
        }
    }

    /// `finding_range` as it was before its arithmetic moved into
    /// `opentide_core::clamp_finding_range` (#2807): the reference the property
    /// below holds the new one to.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "the reference is the old code, as it was"
    )]
    fn finding_range_before(text: &str, finding: &Diagnostic) -> Range {
        let Some(line) = finding.line.filter(|line| *line > 0) else {
            return Range::point(0, 0);
        };
        // The arithmetic is the old code's; the lines are LSP 3.17's (#2849).
        let lines = text_lines(text);
        let last = lines.len();
        let line_text = |line: usize| lines.get(line - 1).copied().unwrap_or("");
        // A loader reports an error at the end of its input as the line after
        // the last one (`line 2, column 1` for `name: [[`, with no final
        // newline): such a line is the end of the text, not a line past it.
        let past = line > last;
        let line = line.min(last);
        let start_text = line_text(line);
        let start = if past {
            utf16_column_before(start_text, usize::MAX)
        } else {
            utf16_column_before(start_text, finding.column.unwrap_or(1).saturating_sub(1))
        };
        let named_end = finding.end_line.unwrap_or(line).max(line);
        let end_past = named_end > last;
        let end_line = named_end.min(last);
        let end_text = line_text(end_line);
        let end = match finding.end_column {
            _ if end_past => utf16_column_before(end_text, usize::MAX),
            Some(column) => utf16_column_before(end_text, column.saturating_sub(1)),
            None if finding.column.is_some() && end_line == line => start,
            None => utf16_column_before(end_text, usize::MAX),
        };
        let (start_line, end_line) = ((line - 1) as u32, (end_line - 1) as u32);
        let end = if end_line == start_line {
            end.max(start)
        } else {
            end
        };
        Range {
            start: Position::new(start_line, start),
            end: Position::new(end_line, end),
        }
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "the reference is the old code, as it was"
    )]
    fn utf16_column_before(line: &str, column: usize) -> u32 {
        opentide_core::utf16_prefix(line, column) as u32
    }

    proptest::proptest! {
        /// The verified core is the old expression: the same range for any text
        /// (with `\r`, astral and multi-byte chars) and any finding place,
        /// small and huge.
        #[test]
        fn finding_range_is_the_range_it_was_before_the_proof(
            text in "[a-z é𝄞\\r\\n]{0,40}",
            line in proptest::option::of(0usize..8),
            column in proptest::option::of(prop_oneof![0usize..14, Just(usize::MAX)]),
            end_line in proptest::option::of(prop_oneof![0usize..9, Just(usize::MAX)]),
            end_column in proptest::option::of(prop_oneof![0usize..14, Just(usize::MAX)]),
        ) {
            let mut finding = Diagnostic::error("vocab_unknown", "unknown");
            finding.line = line;
            finding.column = column;
            finding.end_line = end_line;
            finding.end_column = end_column;
            proptest::prop_assert_eq!(
                finding_range(&text, &finding),
                finding_range_before(&text, &finding)
            );
        }
    }

    fn at(line: usize, column: usize, end_column: usize) -> Diagnostic {
        let mut finding = Diagnostic::error("vocab_unknown", "unknown");
        finding.line = Some(line);
        finding.column = Some(column);
        finding.end_line = Some(line);
        finding.end_column = Some(end_column);
        finding
    }

    #[test]
    fn code_point_columns_become_utf16_columns() {
        // `é` is one code point and one UTF-16 unit; `𝄞` one code point and two units.
        let text = "name: é𝄞 x\ntlp: clearr\n";
        let range = finding_range(text, &at(1, 9, 10));
        assert_eq!(range.start, Position::new(0, 9));
        assert_eq!(range.end, Position::new(0, 10));
        let range = finding_range(text, &at(1, 8, 9));
        assert_eq!((range.start.character, range.end.character), (7, 9));
        let range = finding_range(text, &at(2, 6, 12));
        assert_eq!(range.start, Position::new(1, 5));
        assert_eq!(range.end, Position::new(1, 11));
    }

    #[test]
    fn a_finding_without_a_place_is_at_the_start_and_a_line_alone_covers_it() {
        let text = "a: 1\nbb: 22\r\n";
        let mut finding = Diagnostic::error("yaml_parse", "broken");
        assert_eq!(finding_range(text, &finding), Range::point(0, 0));
        finding.line = Some(2);
        assert_eq!(
            finding_range(text, &finding),
            Range {
                start: Position::new(1, 0),
                end: Position::new(1, 6),
            }
        );
    }

    #[test]
    fn a_line_past_the_end_of_the_text_is_clamped_to_its_end() {
        // The loader's `line 2, column 1` for `name: [[`, with no final newline.
        let mut finding = Diagnostic::error("yaml_parse", "broken");
        finding.line = Some(2);
        finding.column = Some(1);
        assert_eq!(finding_range("name: [[", &finding), Range::point(0, 8));
        // A `\r` ends a line (LSP 3.17): the line after it is the empty last one; a
        // multi-byte last line counts UTF-16 units.
        assert_eq!(finding_range("a: [\r", &finding), Range::point(1, 0));
        assert_eq!(finding_range("a: [\r\n", &finding), Range::point(1, 0));
        assert_eq!(finding_range("k: é𝄞 [[", &finding), Range::point(0, 9));
        // Several lines: the last one. Far past the end, and an end line past it too.
        finding.line = Some(40);
        finding.end_line = Some(41);
        finding.end_column = Some(3);
        assert_eq!(finding_range("a: 1\nb: [[", &finding), Range::point(1, 5));
        // An empty text.
        assert_eq!(finding_range("", &finding), Range::point(0, 0));
        // An end line past the text and no end column: to the end of the text.
        finding.line = Some(2);
        finding.column = Some(1);
        finding.end_line = Some(9);
        finding.end_column = None;
        assert_eq!(
            finding_range("a: 1\nb: [[", &finding),
            Range {
                start: Position::new(1, 0),
                end: Position::new(1, 5),
            }
        );
        finding.line = Some(40);
        finding.end_line = Some(41);
        finding.end_column = Some(3);
        // A start in the text and an end line past it: to the end of the text.
        finding.line = Some(1);
        finding.column = Some(2);
        assert_eq!(
            finding_range("a: 1\nb: [[", &finding),
            Range {
                start: Position::new(0, 1),
                end: Position::new(1, 5),
            }
        );
    }

    #[test]
    fn a_column_without_an_end_column_is_a_point() {
        // `𝄞` is two UTF-16 units: column 4 (from 1) is UTF-16 unit 4.
        let text = "a𝄞 key: value\n";
        let mut finding = Diagnostic::error("schema_validation", "point");
        finding.line = Some(1);
        finding.column = Some(4);
        let point = Range::point(0, 4);
        assert_eq!(finding_range(text, &finding), point);
        // The same with the end line named, on the start's line.
        finding.end_line = Some(1);
        assert_eq!(finding_range(text, &finding), point);
        // An end line further down and no end column: to that line's end.
        let text = "a𝄞 key: value\nnext line\n";
        finding.end_line = Some(2);
        assert_eq!(
            finding_range(text, &finding),
            Range {
                start: Position::new(0, 4),
                end: Position::new(1, 9),
            }
        );
    }

    /// A nested workspace's configuration buffer is merged with the parent
    /// instance's file of the same name before it is checked, as `validate`
    /// resolves it: a key only the parent supplies is not a finding.
    #[test]
    fn a_configuration_buffer_takes_the_parent_instance_s_file() {
        let child = "/w/child/.opentide/configurations/deployment.toml";
        let text = "[promotion]\npromotion_target = \"NOPE\"\n";
        let parent_folder = PathBuf::from("/w/.opentide/configurations");
        let parent_file = parent_folder.join("deployment.toml");
        let read = |path: &Path| {
            (path == parent_file).then(|| "[promotion]\npromotion_target = \"DESIGN\"\n".to_owned())
        };
        let codes = |is_dir: &dyn Fn(&Path) -> bool| {
            configuration_issues(child, text, &[], &read, is_dir)
                .into_iter()
                .map(|issue| issue.code)
                .collect::<Vec<_>>()
        };
        // No parent instance: the child's own value is checked.
        assert_eq!(codes(&|_| false), ["promotion_target_unknown"]);
        // The parent instance's file is the later layer.
        assert_eq!(codes(&|path| path == parent_folder), Vec::<String>::new());
    }

    /// An error is `validate`'s, unless it is a lint of `opentide lint`'s own or
    /// the engine found the same thing in the same place at a lower severity.
    #[test]
    fn a_comment_allows_a_lint_raised_to_an_error_and_no_error_of_validate() {
        let code = "kql_unscoped_search";
        let found = |code: &str, line: usize, severity: Severity| {
            let mut finding = Diagnostic::warning(code, "found");
            finding.line = Some(line);
            let mut found = engine_diagnostic("a: 1\nb: 2\n", &finding);
            found.severity = severity;
            found
        };
        let warning = found(code, 1, Severity::Warning);
        for (analysis, expected) in [
            (vec![], true),
            (vec![warning.clone()], false),
            (vec![found(code, 1, Severity::Error)], true),
            (
                vec![found("kql_unscoped_union", 1, Severity::Warning)],
                true,
            ),
            (vec![found(code, 2, Severity::Warning)], true),
            (
                vec![found(code, 2, Severity::Warning), warning.clone()],
                false,
            ),
        ] {
            assert_eq!(
                is_validates(code, warning.range, &analysis),
                expected,
                "{analysis:?}"
            );
        }
        // `opentide lint`'s own: the engine finds none.
        assert!(!is_validates("filename_mismatch", warning.range, &[]));

        let text = format!("a: 1 # opentide:allow {code} -- why\nb: 2\n");
        let shown = || vec![found(code, 1, Severity::Error)];
        let left = |analysis: &[EngineDiagnostic]| {
            settled(&text, shown(), analysis, &Levels::default(), None).len()
        };
        assert_eq!(left(&[warning]), 0);
        assert_eq!(left(&shown()), 1);
    }

    #[test]
    fn a_one_edit_fix_is_the_suggestion_and_the_severity_is_kept() {
        let mut finding = at(1, 6, 12);
        finding.fix = Some(opentide_workspace::Fix::new(
            true,
            vec![opentide_workspace::TextEdit::new(1, 6, 1, 12, "clear")],
        ));
        finding.field_path = vec!["metadata".into(), "tlp".into()];
        let diagnostic = engine_diagnostic("tlp: clearr\n", &finding);
        assert_eq!(diagnostic.suggestion.as_deref(), Some("clear"));
        assert_eq!(diagnostic.severity, Severity::Error);
        assert_eq!(
            diagnostic.field_path,
            Some(vec!["metadata".to_string(), "tlp".to_string()])
        );
        let warning = engine_diagnostic(
            "",
            &Diagnostic::warning("nested_object_file", "not indexed"),
        );
        assert_eq!(warning.severity, Severity::Warning);
        assert_eq!(warning.suggestion, None);
        assert_eq!(warning.field_path, None);
    }

    /// A filesystem that counts what is asked of it, and can run a hook in
    /// the middle of a listing.
    #[derive(Default)]
    struct Counting {
        inner: MemoryFs,
        listings: std::sync::atomic::AtomicUsize,
        reads: std::sync::atomic::AtomicUsize,
        resolves: std::sync::atomic::AtomicUsize,
        during_listing: std::sync::OnceLock<Box<dyn Fn() + Send + Sync>>,
    }

    /// A [`Counting`] the test keeps a handle on.
    struct Shared(Arc<Counting>);

    impl FileSystem for Shared {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            self.0
                .reads
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            self.0.inner.read(path)
        }

        fn kind(&self, path: &Path) -> io::Result<EntryKind> {
            self.0.inner.kind(path)
        }

        fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
            self.0
                .listings
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            let entries = self.0.inner.read_dir(path);
            if let Some(hook) = self.0.during_listing.get() {
                hook();
            }
            entries
        }

        fn resolve(&self, path: &Path) -> PathBuf {
            self.0
                .resolves
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            self.0.inner.resolve(path)
        }
    }

    fn counts(fs: &Counting) -> (usize, usize) {
        (
            fs.listings.load(std::sync::atomic::Ordering::SeqCst),
            fs.reads.load(std::sync::atomic::Ordering::SeqCst),
        )
    }

    /// #1767, #4816: what a folder lists, what a file holds and where a path
    /// leads is read from the disk once until the session forgets it, and
    /// read again after: a file changed on disk meanwhile is then seen as it
    /// is.
    #[test]
    fn the_disk_is_read_once_until_it_is_forgotten() {
        let counting = Arc::new(Counting::default());
        let file = Path::new("/w/objects/rules/r.yaml");
        counting.inner.write(file, b"name: a\n".to_vec());
        let disk = Disk::over(Shared(Arc::clone(&counting)));
        let folder = Path::new("/w/objects/rules");
        for _ in 0..3 {
            assert_eq!(disk.read_dir(folder).unwrap().len(), 1);
            assert_eq!(disk.read(file).unwrap(), b"name: a\n");
            assert_eq!(disk.resolve(file), file);
        }
        let resolves = || counting.resolves.load(std::sync::atomic::Ordering::SeqCst);
        assert_eq!(counts(&counting), (1, 1));
        assert_eq!(resolves(), 1);
        // What is not there is asked again each time: nothing is kept of it.
        assert!(disk.read(Path::new("/w/objects/rules/none.yaml")).is_err());
        assert!(disk.read(Path::new("/w/objects/rules/none.yaml")).is_err());
        assert_eq!(counts(&counting), (1, 3));

        counting.inner.write(file, b"name: b\n".to_vec());
        counting
            .inner
            .write(folder.join("s.yaml"), b"name: s\n".to_vec());
        // Not seen until the disk is forgotten.
        assert_eq!(disk.read(file).unwrap(), b"name: a\n");
        assert_eq!(disk.read_dir(folder).unwrap().len(), 1);
        disk.forget();
        assert_eq!(disk.resolve(file), file);
        assert_eq!(resolves(), 2);
        assert_eq!(disk.read(file).unwrap(), b"name: b\n");
        assert_eq!(disk.read_dir(folder).unwrap().len(), 2);
        assert_eq!(counts(&counting), (2, 4));
    }

    /// A listing that began before the disk was forgotten is not kept: the
    /// next one reads the disk (a workspace loads on a thread of its own on
    /// native hosts, while the session forgets).
    #[test]
    fn a_read_begun_before_a_forget_is_not_kept() {
        let counting = Arc::new(Counting::default());
        let folder = Path::new("/w/objects");
        counting
            .inner
            .write(folder.join("r.yaml"), b"name: a\n".to_vec());
        let disk = Arc::new(Disk::over(Shared(Arc::clone(&counting))));
        let weak = Arc::downgrade(&disk);
        let forgot = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let once = Arc::clone(&forgot);
        let _ = counting.during_listing.set(Box::new(move || {
            if !once.swap(true, std::sync::atomic::Ordering::SeqCst)
                && let Some(disk) = weak.upgrade()
            {
                disk.forget();
            }
        }));
        disk.read_dir(folder).unwrap();
        disk.read_dir(folder).unwrap();
        disk.read_dir(folder).unwrap();
        // The first listing straddled a forget; the second was kept.
        assert_eq!(counts(&counting).0, 2);
    }

    #[test]
    fn a_buffer_stands_in_for_its_file_and_its_folders() {
        let fs = OverlayFs::new();
        let base =
            std::env::temp_dir().join(format!("opentide-lsp-overlay-{}", std::process::id()));
        let file = base.join("objects/rules/new.yaml");
        fs.buffers.write(&file, b"name: x\n".to_vec());
        assert_eq!(fs.read(&file).unwrap(), b"name: x\n");
        assert_eq!(fs.kind(&base.join("objects")).unwrap(), EntryKind::Dir);
        let listed: Vec<String> = fs
            .read_dir(&base.join("objects/rules"))
            .unwrap()
            .into_iter()
            .map(|entry| entry.name)
            .collect();
        assert_eq!(listed, ["new.yaml"]);
        assert!(fs.read(&base.join("objects/rules/other.yaml")).is_err());
    }

    /// #850: a standalone object whose YAML the loader refuses is still
    /// checked as its family, so `validate` reports its `yaml_parse`.
    #[test]
    fn the_family_of_an_object_the_loader_refuses_is_its_schema_line() {
        let rule = "name: R\nmetadata:\n  schema: rule::1.0\n";
        assert_eq!(family_of(rule).as_deref(), Some("rule"));
        assert_eq!(
            family_of("{name: R, metadata: {schema: objective::1.0}}").as_deref(),
            Some("objective")
        );
        for refused in [
            format!("{rule}query: !Ref x\n"),
            format!("{rule}big: 18446744073709551615\n"),
            format!("{rule}? [a]\n: b\n"),
            format!("\u{feff}{rule}name: S\n"),
        ] {
            assert_eq!(family_of(&refused).as_deref(), Some("rule"), "{refused}");
        }
        assert_eq!(family_of("name: R\n"), None);
        assert_eq!(family_of("name: R\nmetadata:\n  schema: 12\n"), None);
    }

    type Edit = Box<dyn Fn() -> Vec<PathBuf>>;
    /// An edit: what it is, whether it changes only a file's own text, and
    /// the change itself.
    type Step = (&'static str, bool, Edit);

    fn write(path: &Path, text: String) -> impl Fn() -> Vec<PathBuf> + use<> {
        let path = path.to_path_buf();
        move || {
            std::fs::write(&path, &text).unwrap();
            vec![path.clone()]
        }
    }

    fn remove(path: &Path) -> impl Fn() -> Vec<PathBuf> + use<> {
        let path = path.to_path_buf();
        move || {
            let _ = std::fs::remove_file(&path);
            vec![path.clone()]
        }
    }

    /// The workspace the edits of
    /// `kept_findings_equal_a_fresh_run_after_each_kind_of_edit` run in.
    struct KeptFixture {
        root: PathBuf,
        rule: PathBuf,
        objective: PathBuf,
        rule_text: String,
        objective_text: String,
        copy: PathBuf,
        renamed: PathBuf,
        // Two more rules whose Google SecOps blocks may share a name: a
        // finding on each, whichever is edited.
        second: PathBuf,
        third: PathBuf,
        nameless: PathBuf,
    }

    impl KeptFixture {
        fn new() -> Self {
            let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
            let root = std::env::temp_dir().join(format!("opentide-kept-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&root);
            for folder in ["rules", "objectives", "threats"] {
                std::fs::create_dir_all(root.join("objects").join(folder)).unwrap();
            }
            let rule = root.join("objects/rules/rule-1.0.yaml");
            let objective = root.join("objects/objectives/objective-1.0.yaml");
            let threat = root.join("objects/threats/threat-1.0.yaml");
            std::fs::copy(source.join("rules/rule-1.0.yaml"), &rule).unwrap();
            std::fs::copy(source.join("objective-1.0.yaml"), &objective).unwrap();
            std::fs::copy(source.join("threat-1.0.yaml"), &threat).unwrap();
            let rule_text = std::fs::read_to_string(&rule).unwrap();
            let objective_text = std::fs::read_to_string(&objective).unwrap();
            // A deployment state file with an error, which no edit of an
            // object changes.
            let states = root.join(".opentide/states/deployment");
            std::fs::create_dir_all(&states).unwrap();
            let uuid = "00000000-0000-4000-8003-000000000009";
            std::fs::write(
                states.join(format!("{uuid}.json")),
                format!(
                    r#"{{"schema": "deployment.state::1.0", "object_uuid": "{uuid}", "platforms": {{"nowhere": {{}}}}}}"#
                ),
            )
            .unwrap();
            Self {
                copy: root.join("objects/rules/rule-copy.yaml"),
                renamed: root.join("objects/rules/some-other-name.yaml"),
                second: root.join("objects/rules/rule-2.yaml"),
                third: root.join("objects/rules/rule-3.yaml"),
                nameless: root.join("objects/rules/no-uuid.yaml"),
                root,
                rule,
                objective,
                rule_text,
                objective_text,
            }
        }

        fn no_uuid(&self, name: &str) -> String {
            self.rule_text
                .replace("  uuid: 00000000-0000-4000-8003-000000000001\n", "")
                .replace("name: Sentinel KQL Rule", &format!("name: {name}"))
        }

        fn with_block(&self, number: &str, name: &str) -> String {
            self.rule_text
                .replace("8003-000000000001", &format!("8003-00000000000{number}"))
                .replace("name: Sentinel KQL Rule", &format!("name: Rule {number}"))
                .replacen(
                    "configurations:\n",
                    &format!(
                        "configurations:\n  google_secops:\n    enabled: true\n    name: {name}\n    \
                         status: X\n    events: $e.metadata.event_type = \"X\"\n    condition: $e\n"
                    ),
                    1,
                )
        }
    }

    /// `text`, an object's file, with its name `name`.
    fn renamed(text: &str, name: &str) -> String {
        let line = text
            .lines()
            .find(|line| line.starts_with("name: "))
            .unwrap();
        text.replacen(line, &format!("name: {name}"), 1)
    }

    /// The steps editing a rule and its neighbours.
    fn edits_to_the_rule(fx: &KeptFixture) -> Vec<Step> {
        let rule = fx.rule.clone();
        let objective = fx.objective.clone();
        let rule_text = &fx.rule_text;
        let objective_text = &fx.objective_text;
        vec![
            ("nothing changed", true, Box::new(Vec::new)),
            (
                "a typed line in the rule",
                true,
                Box::new(write(&rule, format!("{rule_text}\n# typed\n"))),
            ),
            (
                "a typed line in the objective",
                true,
                Box::new(write(&objective, format!("{objective_text}\n# typed\n"))),
            ),
            (
                "the rule's severity",
                true,
                Box::new(write(
                    &rule,
                    rule_text.replace("severity: High", "severity: Nope"),
                )),
            ),
            (
                "the rule names an objective that is not there",
                true,
                Box::new(write(
                    &rule,
                    rule_text.replace("8002-000000000001", "8002-0000000000ff"),
                )),
            ),
            (
                "the rule as it was",
                true,
                Box::new(write(&rule, rule_text.clone())),
            ),
            (
                "the rule's name",
                true,
                Box::new(write(
                    &rule,
                    rule_text.replacen("name: Sentinel KQL Rule", "name: Another rule", 1),
                )),
            ),
            (
                "the rule's name as it was",
                true,
                Box::new(write(&rule, rule_text.clone())),
            ),
            (
                "the rule names an objective that is not there, by its name",
                true,
                Box::new(write(
                    &rule,
                    rule_text.replace("00000000-0000-4000-8002-000000000001", "Minimal objective"),
                )),
            ),
            (
                "the objective renamed to what the rule calls it",
                true,
                Box::new(write(
                    &objective,
                    renamed(objective_text, "Minimal objective"),
                )),
            ),
            (
                "the objective renamed to something else",
                true,
                Box::new(write(&objective, renamed(objective_text, "Quite another"))),
            ),
            (
                "the objective's name gone",
                true,
                Box::new(write(&objective, renamed(objective_text, "\"\""))),
            ),
            (
                "the objective as it was",
                true,
                Box::new(write(&objective, objective_text.clone())),
            ),
            (
                "the rule naming its objective again",
                true,
                Box::new(write(&rule, rule_text.clone())),
            ),
        ]
    }

    /// The steps editing a second file with the rule's UUID.
    fn edits_with_a_copy(fx: &KeptFixture) -> Vec<Step> {
        let rule = fx.rule.clone();
        let objective = fx.objective.clone();
        let copy = fx.copy.clone();
        let rule_text = &fx.rule_text;
        let objective_text = &fx.objective_text;
        vec![
            ("the objective deleted", false, Box::new(remove(&objective))),
            (
                "the objective again",
                false,
                Box::new(write(&objective, objective_text.clone())),
            ),
            (
                "the rule's UUID written by a second file",
                false,
                Box::new(write(&copy, rule_text.clone())),
            ),
            (
                "the rule's severity while a copy has its UUID",
                true,
                Box::new(write(
                    &rule,
                    rule_text.replace("severity: High", "severity: Nope"),
                )),
            ),
            (
                "a typed line in the copy",
                true,
                Box::new(write(&copy, format!("{rule_text}\n# typed\n"))),
            ),
            (
                "the copy's severity",
                true,
                Box::new(write(
                    &copy,
                    rule_text.replace("severity: High", "severity: Nope"),
                )),
            ),
            (
                "a typed line in the rule, which the copy duplicates",
                true,
                Box::new(write(
                    &rule,
                    format!(
                        "{}\n# typed\n",
                        rule_text.replace("severity: High", "severity: Nope")
                    ),
                )),
            ),
            (
                "the copy renamed, which the rule's finding names",
                false,
                Box::new(write(&copy, renamed(rule_text, "A copy"))),
            ),
            (
                "the rule renamed, which the copy's finding names",
                false,
                Box::new(write(&rule, renamed(rule_text, "The first"))),
            ),
            (
                "the objective renamed, which shares no UUID",
                true,
                Box::new(write(&objective, renamed(objective_text, "A new name"))),
            ),
            (
                "the objective's name as it was",
                true,
                Box::new(write(&objective, objective_text.clone())),
            ),
            (
                "the rule mended",
                false,
                Box::new(write(&rule, rule_text.clone())),
            ),
            ("the second file deleted", false, Box::new(remove(&copy))),
        ]
    }

    /// The steps editing a rule with no UUID.
    fn edits_with_no_uuid(fx: &KeptFixture) -> Vec<Step> {
        let nameless = fx.nameless.clone();
        let no_uuid = |name: &str| fx.no_uuid(name);
        vec![
            (
                "a rule with no UUID",
                false,
                Box::new(write(&nameless, no_uuid("A rule with no UUID"))),
            ),
            (
                "its name changed",
                false,
                Box::new(write(&nameless, no_uuid("Another rule with no UUID"))),
            ),
            (
                "its name is the first rule's",
                false,
                Box::new(write(&nameless, no_uuid("Sentinel KQL Rule"))),
            ),
            (
                "its name is its own again",
                false,
                Box::new(write(&nameless, no_uuid("A rule with no UUID"))),
            ),
            (
                "the rule with no UUID deleted",
                false,
                Box::new(remove(&nameless)),
            ),
        ]
    }

    /// The steps editing the rule's file renamed and its YAML broken.
    fn edits_renaming_the_rule(fx: &KeptFixture) -> Vec<Step> {
        let renamed_to = renamed;
        let rule = fx.rule.clone();
        let renamed = fx.renamed.clone();
        let rule_text = &fx.rule_text;
        vec![
            (
                "the rule's file renamed",
                false,
                Box::new({
                    let (from, to, text) = (rule.clone(), renamed.clone(), rule_text.clone());
                    move || {
                        let _ = std::fs::remove_file(&from);
                        std::fs::write(&to, &text).unwrap();
                        vec![from.clone(), to.clone()]
                    }
                }),
            ),
            (
                "the rule's file renamed back",
                false,
                Box::new({
                    let (from, to, text) = (rule.clone(), renamed.clone(), rule_text.clone());
                    move || {
                        let _ = std::fs::remove_file(&to);
                        std::fs::write(&from, &text).unwrap();
                        vec![from.clone(), to.clone()]
                    }
                }),
            ),
            (
                "the rule's YAML broken",
                false,
                Box::new(write(&rule, format!("{rule_text}\n\tbroken: [\n"))),
            ),
            (
                "the rule's YAML mended",
                false,
                Box::new(write(&rule, rule_text.clone())),
            ),
            (
                "the rule's name a number",
                true,
                Box::new(write(&rule, renamed_to(rule_text, "7"))),
            ),
            (
                "the number written as text",
                true,
                Box::new(write(&rule, renamed_to(rule_text, "\"7\""))),
            ),
            (
                "the rule's name put back",
                true,
                Box::new(write(&rule, rule_text.clone())),
            ),
        ]
    }

    /// The steps editing objects with a top-level `uuid` and another
    /// `metadata.uuid`: the index names an object by the first, its signals
    /// and the duplicate check by the second.
    fn edits_under_two_uuids(fx: &KeptFixture) -> Vec<Step> {
        let rules = fx.root.join("objects/rules");
        let (one, two, bound) = (
            rules.join("one.yaml"),
            rules.join("two.yaml"),
            rules.join("bound.yaml"),
        );
        let library = fx.root.join("objects/objectives/library.yaml");
        let twice = |name: &str, own: u8| {
            format!(
                "uuid: 00000000-0000-4000-8003-000000000050\n{}",
                renamed(&fx.rule_text, name)
                    .replace("8003-000000000001", &format!("8003-00000000005{own}"))
            )
        };
        let signalling = |signal: u8| {
            format!(
                "uuid: 00000000-0000-4000-8002-000000000060\n{}",
                renamed(&fx.objective_text, "Library")
                    .replace("8002-000000000001", "8002-000000000061")
                    .replace("8099-000000000001", &format!("8099-00000000006{signal}"))
            )
        };
        let binding = renamed(&fx.rule_text, "Bound")
            .replace("8003-000000000001", "8003-000000000062")
            .replace(
                "detection_model: 00000000-0000-4000-8002-000000000001",
                "detection_model: 00000000-0000-4000-8099-000000000061",
            );
        vec![
            (
                "a rule with two UUIDs",
                false,
                Box::new(write(&one, twice("One", 1))),
            ),
            (
                "a second rule indexed under its first",
                false,
                Box::new(write(&two, twice("Two", 2))),
            ),
            (
                "the displaced rule renamed",
                false,
                Box::new(write(&one, twice("Three", 1))),
            ),
            (
                "an objective with two UUIDs",
                false,
                Box::new(write(&library, signalling(1))),
            ),
            (
                "a rule of its signal",
                false,
                Box::new(write(&bound, binding)),
            ),
            (
                "the signal's UUID changed",
                false,
                Box::new(write(&library, signalling(2))),
            ),
            (
                "the signal's UUID put back",
                false,
                Box::new(write(&library, signalling(1))),
            ),
        ]
    }

    /// The steps renaming a rule whose new file name moves the one expected
    /// of a symbolic link, and not that of the file it leads to.
    #[cfg(unix)]
    fn edits_beside_a_link(fx: &KeptFixture) -> Vec<Step> {
        let rules = fx.root.join("objects/rules");
        let (file, link, beside) = (
            rules.join("r.yaml"),
            rules.join("z.yaml"),
            rules.join("0.yaml"),
        );
        let rule = |name: &str, own: u8| {
            renamed(&fx.rule_text, name)
                .replace("8003-000000000001", &format!("8003-00000000007{own}"))
        };
        vec![
            (
                "a rule and a link to it",
                false,
                Box::new({
                    let (file, link, text) = (file, link, rule("r", 1));
                    move || {
                        std::fs::write(&file, &text).unwrap();
                        std::os::unix::fs::symlink(&file, &link).unwrap();
                        vec![file.clone(), link.clone()]
                    }
                }),
            ),
            (
                "a rule beside them",
                false,
                Box::new(write(&beside, rule("x", 2))),
            ),
            (
                "that rule given the linked one's name",
                true,
                Box::new(write(&beside, rule("r", 2))),
            ),
        ]
    }

    /// The steps editing Google SecOps names two rules may share.
    fn edits_to_google_secops_names(fx: &KeptFixture) -> Vec<Step> {
        let second = fx.second.clone();
        let third = fx.third.clone();
        let with_block = |number: &str, name: &str| fx.with_block(number, name);
        vec![
            (
                "a second rule with a Google SecOps name",
                false,
                Box::new(write(&second, with_block("2", "shared_name"))),
            ),
            (
                "a third rule with another",
                false,
                Box::new(write(&third, with_block("3", "other_name"))),
            ),
            (
                "the third rule takes the second's name",
                true,
                Box::new(write(&third, with_block("3", "SHARED_NAME"))),
            ),
            (
                "the third rule's own text",
                true,
                Box::new(write(
                    &third,
                    with_block("3", "SHARED_NAME").replace(
                        "Minimal valid detection rule",
                        "A different description of the rule",
                    ),
                )),
            ),
            (
                "the third rule names another again",
                true,
                Box::new(write(&third, with_block("3", "other_name"))),
            ),
            (
                "the third rule is named as the first (a file name both want)",
                true,
                Box::new(write(
                    &third,
                    with_block("3", "other_name")
                        .replace("name: Rule 3", "name: Sentinel KQL Rule"),
                )),
            ),
            (
                "a typed line in the third rule, which shares a name",
                true,
                Box::new(write(
                    &third,
                    format!(
                        "{}\n# typed\n",
                        with_block("3", "other_name")
                            .replace("name: Rule 3", "name: Sentinel KQL Rule")
                    ),
                )),
            ),
        ]
    }

    /// The steps editing the rule's file renamed while another rule has its name.
    fn edits_renaming_with_a_shared_name(fx: &KeptFixture) -> Vec<Step> {
        let rule = fx.rule.clone();
        let renamed = fx.renamed.clone();
        let third = fx.third.clone();
        let rule_text = &fx.rule_text;
        let with_block = |number: &str, name: &str| fx.with_block(number, name);
        vec![
            (
                "the first rule's file renamed while the third has its name",
                false,
                Box::new({
                    let (from, to, text) = (rule.clone(), renamed.clone(), rule_text.clone());
                    move || {
                        let _ = std::fs::remove_file(&from);
                        std::fs::write(&to, &text).unwrap();
                        vec![from.clone(), to.clone()]
                    }
                }),
            ),
            (
                "and renamed back",
                false,
                Box::new({
                    let (from, to, text) = (rule.clone(), renamed.clone(), rule_text.clone());
                    move || {
                        let _ = std::fs::remove_file(&to);
                        std::fs::write(&from, &text).unwrap();
                        vec![from.clone(), to.clone()]
                    }
                }),
            ),
            (
                "the third rule's name as it was",
                true,
                Box::new(write(&third, with_block("3", "other_name"))),
            ),
        ]
    }

    /// The steps editing what a rule reads of another rule's platform block.
    fn edits_to_blocks_other_rules_read(fx: &KeptFixture) -> Vec<Step> {
        let (second, third, copy) = (fx.second.clone(), fx.third.clone(), fx.copy.clone());
        let other = |block: &str| {
            fx.with_block("3", "other_name").replacen(
                "configurations:\n",
                &format!("configurations:\n{block}"),
                1,
            )
        };
        let counting = fx.with_block("2", "shared_name").replacen(
            "configurations:\n",
            "configurations:\n  datadog:\n    enabled: true\n    queries:\n      - query: \"*\"\n        \
             from: signals\n        rules: [00000000-0000-4000-8003-000000000003]\n  \
             exabeam:\n    enabled: true\n    name: One name\n",
            1,
        );
        let datadog = "  datadog:\n    enabled: true\n    queries:\n      - query: \"*\"\n";
        let exabeam = "  exabeam:\n    enabled: true\n    name: One name\n";
        vec![
            (
                "a rule counts the signals of one with no Datadog block",
                false,
                Box::new(write(&second, counting)),
            ),
            (
                "a key in a Google SecOps query",
                true,
                Box::new(write(&third, other("").replace("= \"X\"", "= \"XY\""))),
            ),
            (
                "the rule counted gets a Datadog block",
                false,
                Box::new(write(&third, other(datadog))),
            ),
            (
                "a key in its Datadog query",
                true,
                Box::new(write(&third, other(&datadog.replace('*', "a")))),
            ),
            (
                "it loses the block",
                false,
                Box::new(write(&third, other(""))),
            ),
            (
                "a later file takes its UUID",
                false,
                Box::new(write(&copy, other(""))),
            ),
            (
                "the displaced file takes another rule's Exabeam name",
                true,
                Box::new(write(&third, other(exabeam))),
            ),
            (
                "the displaced file names another",
                true,
                Box::new(write(&third, other(&exabeam.replace("One", "Another")))),
            ),
        ]
    }

    /// What an edit leaves to check: the kept findings of every object, with
    /// the files that changed checked again, are the findings a fresh run over
    /// the workspace makes, after each kind of edit, and an edit that only
    /// changes a file's own text checks that file alone.
    #[test]
    fn kept_findings_equal_a_fresh_run_after_each_kind_of_edit() {
        let fx = KeptFixture::new();
        let root = fx.root.clone();
        let steps: Vec<Step> = [
            edits_to_the_rule(&fx),
            edits_with_a_copy(&fx),
            edits_with_no_uuid(&fx),
            edits_renaming_the_rule(&fx),
            edits_to_google_secops_names(&fx),
            edits_renaming_with_a_shared_name(&fx),
            edits_to_blocks_other_rules_read(&fx),
            edits_under_two_uuids(&fx),
            #[cfg(unix)]
            edits_beside_a_link(&fx),
        ]
        .into_iter()
        .flatten()
        .collect();

        let fresh =
            |root: &Path| RootChecks::default().all_findings(root, Buffers::default(), 0, 0);
        let mut kept = RootChecks::default();
        let first = kept.all_findings(&root, Buffers::default(), 0, 0);
        assert_eq!(first, fresh(&root), "the first run");
        for (generation, (what, partial, edit)) in (1..).zip(&steps) {
            let (full_before, partial_before) = kept.validations;
            let changed = edit();
            kept.changed(changed);
            let found = kept.all_findings(&root, Buffers::default(), generation, 0);
            let expected = fresh(&root);
            let mut keys: Vec<_> = found.keys().collect();
            keys.sort();
            let mut want: Vec<_> = expected.keys().collect();
            want.sort();
            assert_eq!(keys, want, "{what}: the files with findings");
            for (file, findings) in expected.iter() {
                assert_eq!(
                    found.get(file),
                    Some(findings),
                    "{what}: {}",
                    file.display()
                );
            }
            let (full_after, partial_after) = kept.validations;
            if *what == "nothing changed" {
                assert_eq!((full_after, partial_after), (full_before, partial_before));
            } else if *partial {
                assert_eq!(
                    (full_after, partial_after),
                    (full_before, partial_before + 1),
                    "{what}: only the files that changed are checked"
                );
            } else {
                assert_eq!(
                    (full_after, partial_after),
                    (full_before + 1, partial_before),
                    "{what}: every object is checked again"
                );
            }
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A choice below `n`, from a xorshift state: the series of edits a seed names is always the
    /// same one.
    fn pick(state: &mut u64, n: usize) -> usize {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        usize::try_from(*state % n as u64).unwrap()
    }

    /// One of `from`.
    fn one_of<'a>(state: &mut u64, from: &[&'a str]) -> &'a str {
        from[pick(state, from.len())]
    }

    /// A rule's text: every field another object's checks read, at random from a few values, so
    /// that rules often share one.
    fn random_rule(state: &mut u64) -> String {
        const NAMES: [&str; 6] = ["Alpha", "alpha", "Beta", "7", "\"7\"", "Logon signal"];
        const UUIDS: [&str; 5] = [
            "00000000-0000-4000-8003-000000000001",
            "00000000-0000-4000-8003-000000000002",
            "00000000-0000-4000-8003-000000000003",
            "00000000-0000-4000-8003-00000000000A",
            "00000000-0000-4000-8003-00000000000a",
        ];
        let mut text = String::new();
        if pick(state, 12) == 0 {
            text += &format!("uuid: {}\n", one_of(state, &UUIDS));
        }
        if pick(state, 12) != 0 {
            text += &format!("name: {}\n", one_of(state, &NAMES));
        }
        text += "metadata:\n";
        if pick(state, 10) != 0 {
            text += &format!("  uuid: {}\n", one_of(state, &UUIDS));
        }
        text += &format!(
            "  schema: rule::1.0\n  version: 1\n  created: \"2026-01-01\"\n  modified: \
             \"2026-01-02\"\n  tlp: {}\ndescription: |\n  A rule.\nstatus: STAGING\nseverity: \
             {}\ntechniques:\n  - T1059\n",
            one_of(state, &["clear", "red"]),
            one_of(state, &["High", "High", "Nope"]),
        );
        text += &format!(
            "detection_model: {}\nresponse:\n  alert_severity: High\nconfigurations:\n",
            one_of(
                state,
                &[
                    "00000000-0000-4000-8002-000000000001",
                    "00000000-0000-4000-8002-000000000002",
                    "00000000-0000-4000-8099-000000000001",
                    "00000000-0000-4000-8099-000000000002",
                    "Gamma",
                    "Logon signal",
                ]
            )
        );
        let blocks = [
            "  google_secops:\n    enabled: true\n    name: NAME\n    status: X\n    events: \
             $e.metadata.event_type = \"X\"\n    condition: $e\n",
            "  exabeam:\n    enabled: true\n    name: NAME\n",
            "  exabeam:\n    enabled: true\n",
            "  graylog:\n    enabled: true\n    title: NAME\n",
            "  bitdefender:\n    enabled: true\n    name: NAME\n",
            "  carbon_black_cloud:\n    enabled: true\n    query: x\n    report:\n      name: \
             NAME\n",
            "  harfanglab:\n    enabled: true\n    sigma:\n      detection:\n        \
             condition: a\n",
            "  datadog:\n    enabled: true\n    queries:\n      - query: \"*\"\n",
            "  datadog:\n    enabled: true\n    queries:\n      - query: \"*\"\n        from: \
             signals\n        rules: [RULE]\n",
        ];
        let first = pick(state, blocks.len());
        let second = pick(state, blocks.len());
        let key = |block: &str| block.split(':').next().map(str::to_owned);
        text += blocks[first];
        if key(blocks[first]) != key(blocks[second]) {
            text += blocks[second];
        }
        text.replace("NAME", one_of(state, &["one_name", "ONE_NAME", "other"]))
            .replace("RULE", one_of(state, &UUIDS))
    }

    /// An objective's text: definitions, bindings and threats at random from a few values.
    fn random_objective(state: &mut u64) -> String {
        const SIGNALS: [&str; 4] = [
            "00000000-0000-4000-8099-000000000001",
            "00000000-0000-4000-8099-000000000002",
            "00000000-0000-4000-8099-00000000000A",
            "00000000-0000-4000-8099-00000000000a",
        ];
        let mut text = format!(
            "name: {}\nmetadata:\n  uuid: {}\n  schema: objective::1.{}\n  version: 1\n  \
             created: \"2026-01-01\"\n  modified: \"2026-01-02\"\n",
            one_of(state, &["Gamma", "Delta", "\"\"", "Alpha"]),
            one_of(
                state,
                &[
                    "00000000-0000-4000-8002-000000000001",
                    "00000000-0000-4000-8002-000000000002",
                ]
            ),
            pick(state, 4).min(1),
        );
        if pick(state, 6) != 0 {
            text += &format!("  tlp: {}\n", one_of(state, &["clear", "red", "amber"]));
        }
        text += &format!(
            "objective:\n  priority: High\n  type: Threat\n  description: d\n  composition:\n    \
             strategy: synergetic\n    description: d\n  threats:\n    - {}\n  signals:\n",
            one_of(
                state,
                &[
                    "00000000-0000-4000-8001-000000000001",
                    "00000000-0000-4000-8001-0000000000ff",
                    "Simulated Actor",
                ]
            )
        );
        for _ in 0..=pick(state, 3) {
            if pick(state, 2) == 0 {
                text += &format!("    - reuse: {}\n", one_of(state, &SIGNALS));
            } else {
                text += &format!(
                    "    - name: {}\n      uuid: {}\n      description: d\n      severity: \
                     Medium\n      methodology: analytics\n      entities:\n        - host\n      \
                     data:\n        availability: Complete\n        requirements: logs\n",
                    one_of(state, &["Logon signal", "Other signal"]),
                    one_of(state, &SIGNALS),
                );
                if pick(state, 3) == 0 {
                    text += &format!("      parent: {}\n", one_of(state, &SIGNALS));
                }
            }
        }
        text
    }

    /// One edit of the workspace at `root`, at random: a file of an object written, changed in one
    /// line, broken or deleted. The path that changed, and what was done.
    fn random_edit(state: &mut u64, root: &Path) -> (PathBuf, String) {
        let objects = root.join("objects");
        let (path, fresh): (PathBuf, fn(&mut u64) -> String) = match pick(state, 8) {
            at @ 0..5 => (objects.join(format!("rules/r{at}.yaml")), random_rule),
            at @ (5 | 6) => (
                objects.join(format!("objectives/o{at}.yaml")),
                random_objective,
            ),
            _ => (objects.join("threats/t.yaml"), |state| {
                let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
                let text = std::fs::read_to_string(source.join("threat-1.0.yaml")).unwrap();
                renamed(&text, one_of(state, &["Simulated Actor", "Gamma"]))
            }),
        };
        let now = std::fs::read_to_string(&path).ok();
        let what = match (pick(state, 10), now) {
            (0, Some(_)) => {
                std::fs::remove_file(&path).unwrap();
                "deleted".to_owned()
            }
            (1, Some(text)) => {
                std::fs::write(&path, format!("{text}\n\tbroken: [\n")).unwrap();
                "broken".to_owned()
            }
            (2, Some(text)) => {
                std::fs::write(&path, format!("{text}# typed\n")).unwrap();
                "a comment".to_owned()
            }
            // One line taken from another random text of the same kind.
            (3..=7, Some(text)) => {
                let other = fresh(state);
                let lines: Vec<&str> = text.lines().collect();
                let at = pick(state, lines.len());
                let key = lines[at].split(':').next().unwrap_or_default();
                let line = other
                    .lines()
                    .find(|line| line.split(':').next() == Some(key))
                    .unwrap_or(lines[at]);
                let mut edited = lines.clone();
                edited[at] = line;
                std::fs::write(&path, edited.join("\n") + "\n").unwrap();
                format!("{:?} is now {line:?}", lines[at])
            }
            _ => {
                let text = fresh(state);
                std::fs::write(&path, &text).unwrap();
                format!("written:\n{text}")
            }
        };
        (path, what)
    }

    /// After any series of edits, one or several between two checks, the kept findings are what a
    /// fresh run finds. The edits are random, on objects that share names, UUIDs, signals and
    /// platform names. `OPENTIDE_KEPT_SERIES` plays more series than the default.
    #[test]
    fn kept_findings_equal_a_fresh_run_after_random_edits() {
        let series = std::env::var("OPENTIDE_KEPT_SERIES")
            .ok()
            .and_then(|n| n.parse().ok())
            .unwrap_or(12_u64);
        let fresh =
            |root: &Path| RootChecks::default().all_findings(root, Buffers::default(), 0, 0);
        let mut narrowed = 0;
        for seed in 1..=series {
            let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let root = std::env::temp_dir().join(format!(
                "opentide-kept-random-{}-{seed}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&root);
            for folder in ["rules", "objectives", "threats"] {
                std::fs::create_dir_all(root.join("objects").join(folder)).unwrap();
            }
            for _ in 0..12 {
                random_edit(&mut state, &root);
            }
            let mut kept = RootChecks::default();
            assert_eq!(
                kept.all_findings(&root, Buffers::default(), 0, 0),
                fresh(&root),
                "seed {seed}: the first run"
            );
            for generation in 1..=25 {
                let edits: Vec<_> = (0..=pick(&mut state, 3))
                    .map(|_| random_edit(&mut state, &root))
                    .collect();
                // One batch, or one for each edit with only the last one checked.
                if pick(&mut state, 2) == 0 {
                    kept.changed(edits.iter().map(|(path, _)| path.clone()));
                } else {
                    for (path, _) in &edits {
                        kept.changed([path.clone()]);
                        kept.workspace(&root, Buffers::default());
                    }
                }
                let found = kept.all_findings(&root, Buffers::default(), generation, 0);
                let expected = fresh(&root);
                let files: std::collections::BTreeSet<_> =
                    found.keys().chain(expected.keys()).collect();
                for file in files {
                    let of = |all: &Findings| all.get(file).cloned().unwrap_or_default();
                    assert_eq!(
                        of(&found),
                        of(&expected),
                        "seed {seed}, check {generation}: {}, after {edits:#?}",
                        file.display()
                    );
                }
            }
            narrowed += kept.validations.1;
            let _ = std::fs::remove_dir_all(&root);
        }
        // Not vacuous: many of the checks were of the files that changed alone.
        assert!(narrowed > series * 5, "{narrowed} narrowed checks");
    }

    /// An object file that is a symbolic link: its findings are kept by the
    /// file it points to, and mending it replaces them, as a fresh run does,
    /// with the entry's stamp bumped.
    #[cfg(unix)]
    #[test]
    fn kept_findings_follow_a_symbolic_link_to_an_object_file() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-kept-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::create_dir_all(root.join("elsewhere")).unwrap();
        let rule_text = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let target = root.join("elsewhere/rule.yaml");
        let link = root.join("objects/rules/linked.yaml");
        std::fs::write(
            &target,
            rule_text.replace("severity: High", "severity: Nope"),
        )
        .unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();

        let fresh =
            |root: &Path| RootChecks::default().all_findings(root, Buffers::default(), 0, 0);
        let mut kept = RootChecks::default();
        let first = kept.all_findings(&root, Buffers::default(), 0, 0);
        assert_eq!(first, fresh(&root), "the first run");
        assert!(
            first.values().any(|findings| !findings.is_empty()),
            "the broken severity is a finding: {first:?}"
        );
        let key = kept.resolve(&link);
        let stamp = kept.stamp_of(&key);
        for (generation, (what, text)) in (1..).zip([
            ("mended", rule_text.clone()),
            (
                "broken again",
                rule_text.replace("severity: High", "severity: Nope"),
            ),
        ]) {
            std::fs::write(&target, text).unwrap();
            kept.changed([link.clone()]);
            let found = kept.all_findings(&root, Buffers::default(), generation, 0);
            assert_eq!(found, fresh(&root), "{what}");
            assert_ne!(kept.stamp_of(&key), stamp, "{what}: the entry's stamp");
        }
        // Changed through the file it points to.
        std::fs::write(&target, rule_text).unwrap();
        kept.changed([target.clone()]);
        let found = kept.all_findings(&root, Buffers::default(), 9, 0);
        assert_eq!(found, fresh(&root), "mended through the target");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// The levels of a file and of a query in no object are `lint.toml`'s, and
    /// follow what the host says of `visibility.toml`.
    #[test]
    fn levels_are_the_workspace_s_and_know_the_host_s_visibility() {
        let root = std::env::temp_dir().join(format!("opentide-levels-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        let settings = root.join(".opentide/configurations/lint.toml");
        std::fs::write(settings, "[codes]\nkql_unscoped_search = \"advisory\"\n").unwrap();
        let mut kept = RootChecks::default();
        for (visibility, unknown) in [(false, "info"), (true, "warning")] {
            let buffers = Buffers {
                visibility,
                ..Buffers::default()
            };
            assert!(kept.workspace(&root, buffers).is_some());
            for levels in [kept.levels(None), kept.query_levels()] {
                let level = |code| {
                    let found = levels.level_of(None, code, false, &[], None);
                    found.unwrap().level.name()
                };
                assert_eq!(level("kql_unknown_table"), unknown);
                assert_eq!(level("kql_unscoped_search"), "advisory");
            }
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #1777: a file a watcher reports changed after the workspace loading on
    /// its own thread read it, then opened with what the disk now holds, is
    /// read again: the buffer equals the disk, not what the load read.
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    #[test]
    fn a_file_changed_after_the_load_read_it_is_read_again_when_opened() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-prefetch-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let mended = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let rule = root.join("objects/rules/rule-1.0.yaml");
        std::fs::write(&rule, mended.replace("severity: High", "severity: Nope")).unwrap();

        let mut kept = RootChecks::default();
        kept.prefetch(&root);
        assert!(kept.opening.is_some(), "the load is on a thread of its own");
        while kept
            .opening
            .as_ref()
            .is_some_and(|(_, handle)| !handle.is_finished())
        {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        // Mended on disk once the load read it, then opened.
        std::fs::write(&rule, &mended).unwrap();
        kept.changed([rule.clone()]);
        let buffers = Buffers {
            files: [(rule.clone(), mended)].into(),
            stubs: Vec::new(),
            visibility: false,
        };
        let found = kept.findings(&root, buffers.clone(), vec![rule.clone()], 1, 0);
        let fresh = RootChecks::default().findings(&root, buffers, vec![rule], 1, 0);
        assert_eq!(*found, *fresh);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #2839: a file made after the load listed its folder, opened as a
    /// buffer with the text the disk now holds, is a file the load did not
    /// see: the buffer equals the disk, but the workspace never listed the
    /// file, so it is not "unchanged" and is handed to the workspace.
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    #[test]
    fn a_nested_file_made_after_the_load_and_opened_as_it_is_on_disk_is_seen() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-nested-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let rule = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        std::fs::write(root.join("objects/rules/a.yaml"), &rule).unwrap();

        let mut kept = RootChecks::default();
        kept.prefetch(&root);
        assert!(kept.opening.is_some(), "the load is on a thread of its own");
        while kept
            .opening
            .as_ref()
            .is_some_and(|(_, handle)| !handle.is_finished())
        {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        // Made after the load listed `objects/rules`, and opened as it is.
        let nested = root.join("objects/rules/team/c.yaml");
        std::fs::create_dir_all(nested.parent().unwrap()).unwrap();
        std::fs::write(&nested, &rule).unwrap();
        let buffers = Buffers {
            files: [(nested.clone(), rule)].into(),
            stubs: Vec::new(),
            visibility: false,
        };
        // The workspace lists resolved paths: macOS's temporary directory is a
        // link (`/var` to `/private/var`).
        let listed = kept.resolve(&nested);
        let kept_has = kept
            .workspace(&root, buffers)
            .is_some_and(|workspace| workspace.index().nested.iter().any(|n| n.path == listed));
        assert!(kept_has, "the kept workspace lists the nested file");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #2839: the load parsed an older text of a file, the disk and the buffer
    /// then hold a newer one before any watcher event: the buffer equals the
    /// disk, but not what the workspace parsed, so the change is handed on and
    /// the workspace holds the newer text.
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    #[test]
    fn a_file_the_load_parsed_with_older_text_is_read_again_when_opened_with_newer() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-older-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let newer = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let older = newer.replace("severity: High", "severity: Nope");
        let path = root.join("objects/rules/a.yaml");
        std::fs::write(&path, &older).unwrap();

        let mut kept = RootChecks::default();
        kept.prefetch(&root);
        while kept
            .opening
            .as_ref()
            .is_some_and(|(_, handle)| !handle.is_finished())
        {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        // Mended on disk after the load parsed it, no event yet, then opened.
        std::fs::write(&path, &newer).unwrap();
        kept.disk().forget();
        let buffers = Buffers {
            files: [(path.clone(), newer.clone())].into(),
            stubs: Vec::new(),
            visibility: false,
        };
        // The workspace holds resolved paths (macOS: `/var` is `/private/var`).
        let listed = kept.resolve(&path);
        let holds_newer = kept.workspace(&root, buffers).is_some_and(|workspace| {
            workspace
                .index()
                .sources
                .iter()
                .any(|source| source.path == listed && source.document.source() == newer)
        });
        assert!(holds_newer, "the kept workspace parsed the newer text");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #2320: a client that watches no files is told of nothing that changes
    /// on disk while the workspace loads on its own thread: a file mended,
    /// one deleted and one added after the load read them are what the kept
    /// workspace finds, as a fresh one does.
    #[cfg(not(any(target_family = "wasm", fuzzing)))]
    #[test]
    fn what_changed_while_the_load_ran_is_found_when_no_watcher_reports_it() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-unwatched-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let mended = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let broken = mended.replace("severity: High", "severity: Nope");
        let (a, b, c) = (
            root.join("objects/rules/a.yaml"),
            root.join("objects/rules/b.yaml"),
            root.join("objects/rules/c.yaml"),
        );
        std::fs::write(&a, &broken).unwrap();
        std::fs::write(&b, &mended).unwrap();

        let mut kept = RootChecks {
            unwatched: true,
            ..RootChecks::default()
        };
        kept.prefetch(&root);
        assert!(kept.opening.is_some(), "the load is on a thread of its own");
        while kept
            .opening
            .as_ref()
            .is_some_and(|(_, handle)| !handle.is_finished())
        {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        // After the load read the files, and nothing says so.
        std::fs::write(&a, &mended).unwrap();
        std::fs::remove_file(&b).unwrap();
        std::fs::write(&c, &mended).unwrap();
        // The next batch reads the disk again, as the session does.
        kept.disk().forget();
        let files = vec![a.clone(), c.clone()];
        let found = kept.findings(&root, Buffers::default(), files.clone(), 1, 0);
        let fresh = RootChecks::default().findings(&root, Buffers::default(), files, 1, 0);
        assert!(
            found.values().flatten().any(|d| d.code == "duplicate_id"),
            "{found:?}"
        );
        assert_eq!(*found, *fresh);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// The workspace of `root` for a client that watches no files, loaded on
    /// its thread and waited for, and the checks of it after `during` ran
    /// (the disk changing after the load read it) and one batch of findings.
    #[cfg(all(debug_assertions, not(any(target_family = "wasm", fuzzing))))]
    fn unwatched_resolutions(during: impl FnOnce(&Path)) -> usize {
        unwatched_resolutions_with(|_| {}, during, |_| Vec::new())
    }

    /// [`unwatched_resolutions`] with `before` run on the root before the
    /// load starts, and the buffers `open` names open when the checks run.
    #[cfg(all(debug_assertions, not(any(target_family = "wasm", fuzzing))))]
    fn unwatched_resolutions_with(
        before: impl FnOnce(&Path),
        during: impl FnOnce(&Path),
        open: impl FnOnce(&Path) -> Vec<(PathBuf, String)>,
    ) -> usize {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!(
            "opentide-unwatched-config-{}-{}",
            std::process::id(),
            std::thread::current()
                .name()
                .unwrap_or("t")
                .replace("::", "-")
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        let rule = root.join("objects/rules/a.yaml");
        std::fs::copy(source.join("rules/rule-1.0.yaml"), &rule).unwrap();
        before(&root);
        let mut kept = RootChecks {
            unwatched: true,
            ..RootChecks::default()
        };
        kept.prefetch(&root);
        while kept
            .opening
            .as_ref()
            .is_some_and(|(_, handle)| !handle.is_finished())
        {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        during(&root);
        kept.disk().forget();
        let buffers = Buffers {
            files: open(&root).into_iter().collect(),
            stubs: Vec::new(),
            visibility: false,
        };
        let _ = kept.findings(&root, buffers, vec![rule], 1, 0);
        let resolutions = kept.stats().unwrap().config_resolutions;
        let _ = std::fs::remove_dir_all(&root);
        resolutions
    }

    /// #2458: a client that watches no files is not told the configuration
    /// changed when it did not: the workspace its load made is kept as it is,
    /// not listed and indexed again (which held two indexes at once and
    /// raised the first diagnostics' peak memory by a tenth).
    #[cfg(all(debug_assertions, not(any(target_family = "wasm", fuzzing))))]
    #[test]
    fn an_unchanged_configuration_is_not_resolved_again_after_the_load() {
        assert_eq!(unwatched_resolutions(|_| {}), 1);
    }

    /// #2458 beside #2839: an open configuration buffer that holds what the
    /// disk holds is not a change the load missed: it is not handed to the
    /// workspace, which would resolve the configuration a second time.
    #[cfg(all(debug_assertions, not(any(target_family = "wasm", fuzzing))))]
    #[test]
    fn an_open_unchanged_configuration_is_not_resolved_again_after_the_load() {
        const TEXT: &str =
            "[[logsources]]\nname = \"Other_CL\"\ndescription = \"Other\"\nsystem = \"sentinel\"\n";
        let resolutions = unwatched_resolutions_with(
            |root| {
                std::fs::write(root.join(".opentide/configurations/visibility.toml"), TEXT)
                    .unwrap();
            },
            |_| {},
            |root| {
                vec![(
                    root.join(".opentide/configurations/visibility.toml"),
                    TEXT.to_owned(),
                )]
            },
        );
        assert_eq!(resolutions, 1);
    }

    /// #2320 beside #2458: a configuration file written after the load read
    /// the folder is still resolved again.
    #[cfg(all(debug_assertions, not(any(target_family = "wasm", fuzzing))))]
    #[test]
    fn a_configuration_written_while_the_load_ran_is_resolved_again() {
        let resolutions = unwatched_resolutions(|root| {
            std::fs::write(
                root.join(".opentide/configurations/visibility.toml"),
                "[[logsources]]\nname = \"Other_CL\"\ndescription = \"Other\"\nsystem = \"sentinel\"\n",
            )
            .unwrap();
        });
        assert_eq!(resolutions, 2);
    }

    /// #1777: a file that comes below a family's folder (no object: the
    /// workspace lists it as nested) has the finding a fresh run has on it,
    /// and loses it when it goes, with the findings of every object kept.
    #[test]
    fn kept_findings_follow_a_nested_file_that_comes_and_goes() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root =
            std::env::temp_dir().join(format!("opentide-kept-nested-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules/team")).unwrap();
        let text = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        std::fs::write(root.join("objects/rules/rule-1.0.yaml"), &text).unwrap();
        let nested = root.join("objects/rules/team/nested.yaml");
        let fresh =
            |root: &Path| RootChecks::default().all_findings(root, Buffers::default(), 0, 0);
        let mut kept = RootChecks::default();
        kept.all_findings(&root, Buffers::default(), 0, 0);
        std::fs::write(&nested, &text).unwrap();
        kept.changed([nested.clone()]);
        let found = kept.all_findings(&root, Buffers::default(), 1, 0);
        assert_eq!(found, fresh(&root), "the nested file came");
        assert!(
            found
                .values()
                .flatten()
                .any(|d| d.code == "nested_object_file"),
            "{found:?}"
        );
        std::fs::remove_file(&nested).unwrap();
        kept.changed([nested]);
        let found = kept.all_findings(&root, Buffers::default(), 2, 0);
        assert_eq!(found, fresh(&root), "the nested file went");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #1777: an object file replaced by a symbolic link to another file is
    /// read again under its own name: the watcher reports the link, which
    /// resolves to a file the workspace never read.
    #[cfg(unix)]
    #[test]
    fn kept_findings_follow_a_file_replaced_by_a_symbolic_link() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root =
            std::env::temp_dir().join(format!("opentide-kept-relink-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::create_dir_all(root.join("elsewhere")).unwrap();
        let text = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let file = root.join("objects/rules/rule-1.0.yaml");
        std::fs::write(&file, &text).unwrap();
        let target = root.join("elsewhere/rule.yaml");
        std::fs::write(&target, text.replace("severity: High", "severity: Nope")).unwrap();
        let fresh =
            |root: &Path| RootChecks::default().all_findings(root, Buffers::default(), 0, 0);
        let mut kept = RootChecks::default();
        let first = kept.all_findings(&root, Buffers::default(), 0, 0);
        assert_eq!(first, fresh(&root));
        std::fs::remove_file(&file).unwrap();
        std::os::unix::fs::symlink(&target, &file).unwrap();
        kept.changed([file]);
        let found = kept.all_findings(&root, Buffers::default(), 1, 0);
        assert_eq!(found, fresh(&root));
        assert_ne!(found, first, "the link's severity is a finding");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #1777: an open rule's findings read from the kept findings of every
    /// object, with its shard's finding added, are in the order a run
    /// narrowed to the rule reports them: the shard's error among the errors.
    #[test]
    fn a_rules_shard_finding_is_among_its_errors_in_the_kept_findings() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-kept-shard-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::create_dir_all(root.join(".opentide/states/deployment")).unwrap();
        let rule = root.join("objects/rules/rule-1.0.yaml");
        std::fs::copy(source.join("rules/rule-1.0.yaml"), &rule).unwrap();
        let uuid = "00000000-0000-4000-8003-000000000001";
        std::fs::write(
            root.join(format!(".opentide/states/deployment/{uuid}.json")),
            format!(
                r#"{{"schema":"deployment.state::1.0","object_uuid":"{uuid}","platforms":{{"sentinel":{{"prod":"12"}}}}}}"#
            ),
        )
        .unwrap();
        let mut kept = RootChecks::default();
        kept.all_findings(&root, Buffers::default(), 0, 0);
        let found = kept.findings(&root, Buffers::default(), vec![rule.clone()], 0, 0);
        let narrowed =
            RootChecks::default().findings(&root, Buffers::default(), vec![rule.clone()], 0, 0);
        let codes = |found: &Findings| -> Vec<String> {
            found.values().flatten().map(|d| d.code.clone()).collect()
        };
        assert!(
            codes(&narrowed)
                .iter()
                .any(|code| code.starts_with("deployment_state_")),
            "{narrowed:?}"
        );
        assert_eq!(codes(&found), codes(&narrowed));
        assert_eq!(*found, *narrowed);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #2267: an open document names another file than its buffer stands in
    /// place of when the disk makes its path a link, points the link
    /// elsewhere, or makes it a file again; a save changes nothing.
    #[cfg(unix)]
    #[test]
    fn an_open_document_names_another_file_when_the_disk_changes_what_its_path_leads_to() {
        let root = std::env::temp_dir().join(format!("opentide-names-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::create_dir_all(root.join("objects/linked")).unwrap();
        let (one, two) = (
            root.join("objects/linked/one.yaml"),
            root.join("objects/linked/two.yaml"),
        );
        let path = root.join("objects/rules/r0.yaml");
        for file in [&one, &two, &path] {
            std::fs::write(file, "name: x\n").unwrap();
        }
        let mut kept = RootChecks::default();
        // The session forgets the disk before each message that may say it changed.
        let names_another = |kept: &RootChecks, path: &Path| {
            kept.disk().forget();
            kept.names_another_file(path)
        };
        let open = |kept: &mut RootChecks| {
            kept.set_buffers([(path.clone(), "name: y\n".to_string())].into());
        };
        // Nothing is open: nothing stands in place of anything.
        assert!(!names_another(&kept, &path));
        open(&mut kept);
        assert!(!names_another(&kept, &path), "a file, as it was");
        std::fs::write(&path, "name: saved\n").unwrap();
        assert!(!names_another(&kept, &path), "saved");
        let link = |to: &Path| {
            std::fs::remove_file(&path).unwrap();
            std::os::unix::fs::symlink(to, &path).unwrap();
        };
        link(&one);
        assert!(names_another(&kept, &path), "it became a link");
        open(&mut kept);
        kept.set_buffers([(path.clone(), "name: z\n".to_string())].into());
        assert!(!names_another(&kept, &path), "put in place of that file");
        assert!(!names_another(&kept, &one), "a link's target is the file");
        link(&two);
        assert!(
            names_another(&kept, &path),
            "the link was pointed elsewhere"
        );
        kept.set_buffers([(path.clone(), "name: w\n".to_string())].into());
        assert!(!names_another(&kept, &path));
        std::fs::remove_file(&path).unwrap();
        std::fs::write(&path, "name: again\n").unwrap();
        assert!(names_another(&kept, &path), "it is a file again");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #2267: of two open documents that name one file the workspace reads
    /// the buffer of the one whose path sorts first, byte by byte: `a-b/c`
    /// before `a/b`, where comparing the paths component by component puts
    /// `a/b` first. It reads that buffer under both names.
    #[cfg(unix)]
    #[test]
    fn of_two_buffers_naming_one_file_the_first_path_by_bytes_is_read() {
        let root = std::env::temp_dir().join(format!("opentide-first-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for folder in ["objects/a", "objects/a-b", "objects/linked"] {
            std::fs::create_dir_all(root.join(folder)).unwrap();
        }
        let target = root.join("objects/linked/t.yaml");
        std::fs::write(&target, "name: disk\n").unwrap();
        let (slash, dash) = (
            root.join("objects/a/b.yaml"),
            root.join("objects/a-b/c.yaml"),
        );
        for link in [&slash, &dash] {
            std::os::unix::fs::symlink(&target, link).unwrap();
        }
        // By components `objects/a/b.yaml` sorts first; by bytes `-` (0x2D)
        // sorts before `/` (0x2F).
        assert!(slash < dash);
        let mut kept = RootChecks::default();
        let resolved = kept.resolve(&target);
        for order in [[0, 1], [1, 0]] {
            let documents = [
                (slash.clone(), "name: slash\n".to_string()),
                (dash.clone(), "name: dash\n".to_string()),
            ];
            kept.set_buffers(order.iter().map(|i| documents[*i].clone()).collect());
            assert_eq!(
                kept.buffers.get(&resolved).map(String::as_str),
                Some("name: dash\n")
            );
            for name in [&slash, &dash, &resolved] {
                let read = kept.fs.read(&kept.resolve_folder(name)).unwrap();
                assert_eq!(read, b"name: dash\n", "{name:?}");
            }
        }
        // The first closes: the other's buffer is the file's.
        kept.set_buffers([(slash.clone(), "name: slash\n".to_string())].into());
        assert_eq!(
            kept.buffers.get(&resolved).map(String::as_str),
            Some("name: slash\n")
        );
        // A name no open document gives the file reads the disk.
        assert_eq!(
            kept.fs.read(&kept.resolve_folder(&dash)).ok().as_deref(),
            Some(&b"name: disk\n"[..])
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A run over every object that stops between batches and goes on
    /// reports what one that never stops does, however often it stops, and
    /// an edit between two attempts is in what it reports. It holds on one
    /// thread and on 20, past the 18 where a fixed workspace stopped too few
    /// times (#3914): the workspace is sized in batches, so it stops as often
    /// whatever the host's cores. More threads would each reserve a malloc
    /// arena of 64 MiB against CI's 2 GiB address-space cap.
    #[test]
    fn a_run_over_every_object_that_stops_and_goes_on_equals_one_that_does_not() {
        for threads in [1, 20] {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap()
                .install(|| stops_and_goes_on(threads));
        }
    }

    fn stops_and_goes_on(threads: usize) {
        use std::cell::Cell;
        let batch = opentide_workspace::validate::batch_len();
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root =
            std::env::temp_dir().join(format!("opentide-resume-{threads}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let text = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let write = |i: usize, text: &str| {
            let path = root.join(format!("objects/rules/rule-{i:04}.yaml"));
            std::fs::write(&path, text).unwrap();
            path
        };
        // Three whole batches and part of a fourth: 100 rules on one thread.
        for i in 1..=3 * batch + 4 {
            let mut one = text.replace("8003-000000000001", &format!("8003-{i:012}"));
            if i % 7 == 0 {
                one = one.replace("severity: High", "severity: Nope");
            }
            write(i, &one);
        }
        let fresh = RootChecks::default().all_findings(&root, Buffers::default(), 0, 0);
        assert!(fresh.values().any(|findings| !findings.is_empty()));

        let mut kept = RootChecks::default();
        let stops = Cell::new(0_usize);
        // Stops at every ask: each attempt checks one batch (a call is not
        // asked before its first), so the run needs one per batch.
        let stop = || {
            stops.set(stops.get() + 1);
            true
        };
        let mut attempts = 0;
        let found = loop {
            attempts += 1;
            assert!(attempts < 50, "{threads} threads: it never finishes");
            if let Some(found) =
                kept.all_findings_until(&root, Buffers::default(), 0, 0, Some(&stop))
            {
                break found;
            }
        };
        assert_eq!(attempts, 4, "{threads} threads");
        assert_eq!(stops.get(), 3, "{threads} threads");
        assert_eq!(kept.validate_stops, attempts - 1);
        assert_eq!(
            found, fresh,
            "{threads} threads: resumed equals uninterrupted"
        );
        assert_eq!(kept.validations, (1, 0), "every object is checked once");

        // An edit between two attempts: the objects checked before it are
        // checked again. The first attempt checks the first batch, which holds
        // `rule-0001`.
        let mut kept = RootChecks::default();
        assert!(
            kept.all_findings_until(&root, Buffers::default(), 0, 0, Some(&stop))
                .is_none()
        );
        assert_eq!(kept.memo.1.len(), batch, "{threads} threads: kept");
        let edited = write(1, &text.replace("severity: High", "severity: Nope"));
        kept.changed([edited]);
        let found = loop {
            if let Some(found) =
                kept.all_findings_until(&root, Buffers::default(), 1, 0, Some(&stop))
            {
                break found;
            }
        };
        let fresh = RootChecks::default().all_findings(&root, Buffers::default(), 0, 0);
        assert_eq!(found, fresh, "an edit between two attempts");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A workspace of two rules, each with findings of its own (a name that is not its
    /// file's), opened as the server opens one.
    fn two_rule_workspace(name: &str) -> (Workspace, PathBuf, PathBuf, PathBuf) {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let text = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let (first, second) = (
            root.join("objects/rules/rule-1.0.yaml"),
            root.join("objects/rules/rule-2.0.yaml"),
        );
        std::fs::write(&first, &text).unwrap();
        std::fs::write(
            &second,
            text.replace("8003-000000000001", "8003-000000000002")
                .replace("name: Sentinel KQL Rule", "name: Second Rule"),
        )
        .unwrap();
        let fs: Arc<dyn FileSystem> = Arc::new(opentide_workspace::OsFs);
        let workspace = Workspace::open(fs, open_options(&root)).expect("a workspace");
        // The server's files are as the workspace resolves them.
        let resolve = |file: &Path| workspace.fs().resolve(file);
        let (first, second) = (resolve(&first), resolve(&second));
        (workspace, root, first, second)
    }

    /// `loaded_missed`: a file below an object folder that the load did not list is one it
    /// missed; a nested file (never read) and a file the load read as it is, are not.
    #[test]
    fn a_file_the_load_did_not_list_is_missed_and_a_nested_one_is_not() {
        let (_, root, _, _) = two_rule_workspace("missed");
        let nested = root.join("objects/rules/team/n.yaml");
        std::fs::create_dir_all(nested.parent().unwrap()).unwrap();
        std::fs::write(&nested, "name: x\n").unwrap();
        let fs: Arc<dyn FileSystem> = Arc::new(opentide_workspace::OsFs);
        let workspace = Workspace::open(fs, open_options(&root)).expect("a workspace");
        let nested = workspace.fs().resolve(&nested);
        assert!(
            workspace.index().nested.iter().any(|n| n.path == nested),
            "the load lists the nested file"
        );
        assert!(!loaded_missed(&workspace, &Change::created(nested), None));
        // A new file in an object folder the load did not list.
        let fresh = workspace.fs().resolve(&root.join("objects/rules/new.yaml"));
        assert!(loaded_missed(&workspace, &Change::created(fresh), None));
        // A file outside the object folders is no concern of the load's.
        let outside = workspace.fs().resolve(&root.join("notes/n.yaml"));
        assert!(!loaded_missed(&workspace, &Change::created(outside), None));
    }

    #[test]
    fn a_root_is_opened_at_itself_whatever_is_above_it() {
        let root = Path::new("/work/tree/inner");
        let options = open_options(root);
        assert_eq!(options.roots.repo.as_deref(), Some(root));
        assert_eq!(options.roots.cwd, root);
    }

    /// Open files are read from the findings of every object when those are kept, and a file
    /// whose load failed is checked by itself.
    #[test]
    fn open_files_are_read_from_the_findings_of_every_object_unless_their_load_failed() {
        let (workspace, root, first, second) = two_rule_workspace("kept-open");
        drop(workspace);
        std::fs::write(&second, "name: [").unwrap();
        let mut checks = RootChecks::default();
        let mut all = checks.all_findings(&root, Buffers::default(), 0, 0);
        let mut marker = all[&first][0].clone();
        marker.message = "kept é😀".to_owned();
        for file in [&first, &second] {
            Arc::make_mut(&mut all).insert(file.clone(), vec![marker.clone()]);
        }
        checks.all.as_mut().expect("kept").found = all;
        let mut open = |file: &PathBuf, generation| {
            let found =
                checks.findings(&root, Buffers::default(), vec![file.clone()], generation, 0);
            found.get(file).cloned().unwrap_or_default()
        };
        assert_eq!(
            open(&first, 1),
            std::slice::from_ref(&marker),
            "the kept ones"
        );
        let checked = open(&second, 2);
        assert!(
            !checked.is_empty() && !checked.contains(&marker),
            "{checked:?}"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// An edit has the files it changed checked again by themselves, up to a quarter of the
    /// workspace's files (and 16 in a small one); past that every object is checked.
    #[test]
    fn an_edit_of_more_than_a_quarter_of_the_files_checks_every_object() {
        let (workspace, root, first, second) = two_rule_workspace("quarter");
        drop(workspace);
        let text = std::fs::read_to_string(&first).unwrap();
        let mut files = vec![first, second];
        for n in 3..=80 {
            let file = files[0].with_file_name(format!("rule-{n}.0.yaml"));
            let text = text
                .replace("8003-000000000001", &format!("8003-{n:012}"))
                .replace("name: Sentinel KQL Rule", &format!("name: Rule {n}"));
            std::fs::write(&file, text).unwrap();
            files.push(file);
        }
        let mut checks = RootChecks::default();
        checks.all_findings(&root, Buffers::default(), 0, 0);
        assert_eq!(checks.validations, (1, 0));
        checks.changed(files[..20].to_vec());
        checks.all_findings(&root, Buffers::default(), 1, 0);
        assert_eq!(checks.validations, (1, 1), "20 of 80 files");
        checks.changed(files[..21].to_vec());
        checks.all_findings(&root, Buffers::default(), 2, 0);
        assert_eq!(checks.validations, (2, 1), "21 of 80 files");
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_narrowed_run_reports_the_files_it_was_asked_about_and_no_others() {
        let (workspace, root, first, second) = two_rule_workspace("narrowed");
        let keys = |found: HashMap<PathBuf, Vec<Diagnostic>>| {
            let mut keys: Vec<PathBuf> = found
                .into_iter()
                .filter(|(_, findings)| !findings.is_empty())
                .map(|(file, _)| file)
                .collect();
            keys.sort();
            keys
        };
        let both = [first.clone(), second.clone()];
        assert_eq!(
            keys(validate_changed(&workspace, &both)),
            [first.clone(), second.clone()]
        );
        assert_eq!(
            keys(validate_files(&workspace, &both)),
            [first.clone(), second.clone()]
        );
        assert_eq!(
            keys(validate_changed(&workspace, std::slice::from_ref(&first))),
            std::slice::from_ref(&first)
        );
        assert_eq!(
            keys(validate_files(&workspace, std::slice::from_ref(&second))),
            [second]
        );
        assert!(validate_changed(&workspace, &[]).is_empty());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A workspace of one rule with a deployment state shard that has a finding (a
    /// rule published to a tenant it has no block for), and its path.
    fn rule_with_a_shard(name: &str) -> (PathBuf, PathBuf) {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
        let root = std::env::temp_dir().join(format!("opentide-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::create_dir_all(root.join(".opentide/states/deployment")).unwrap();
        std::fs::copy(
            source.join("rules/rule-1.0.yaml"),
            root.join("objects/rules/rule-1.0.yaml"),
        )
        .unwrap();
        let uuid = "00000000-0000-4000-8003-000000000001";
        let shard = root.join(format!(".opentide/states/deployment/{uuid}.json"));
        std::fs::write(
            &shard,
            format!(
                r#"{{"schema":"deployment.state::1.0","object_uuid":"{uuid}","platforms":{{"sentinel":{{"prod":"12"}}}}}}"#
            ),
        )
        .unwrap();
        (root, shard)
    }

    fn state_codes(found: &Findings) -> Vec<String> {
        let mut codes: Vec<String> = found
            .values()
            .flatten()
            .filter(|d| d.code.starts_with("deployment_state_"))
            .map(|d| d.code.clone())
            .collect();
        codes.sort();
        codes
    }

    /// The kept findings scan the deployment state shards again only when one was reported
    /// as changed: not when nothing changed, and not as a run of the objects.
    #[test]
    fn a_shard_is_scanned_again_only_when_it_was_reported_as_changed() {
        let (root, shard) = rule_with_a_shard("kept-shard-scan");
        let mut kept = RootChecks::default();
        let first = kept.all_findings(&root, Buffers::default(), 0, 0);
        assert!(
            !state_codes(&first).is_empty(),
            "the shard has a finding: {first:?}"
        );
        assert_eq!(kept.validations, (1, 0));

        // The shard goes, and the disk is read again (an unrelated file is reported), but no
        // shard was reported: the kept findings are not scanned for shards.
        std::fs::remove_file(&shard).unwrap();
        kept.changed([root.join("README.md")]);
        let unscanned = kept.all_findings(&root, Buffers::default(), 1, 0);
        assert_eq!(unscanned, first, "no shard was reported as changed");
        assert_eq!(kept.validations, (1, 0));

        // Now it is reported: the shards are scanned, and only they: no object is checked.
        kept.changed([shard.clone()]);
        let scanned = kept.all_findings(&root, Buffers::default(), 2, 0);
        assert!(state_codes(&scanned).is_empty(), "{scanned:?}");
        assert_eq!(
            scanned,
            RootChecks::default().all_findings(&root, Buffers::default(), 0, 0)
        );
        assert_eq!(kept.validations, (1, 0), "a shard change checks no object");
        let _ = std::fs::remove_dir_all(&root);
    }
}
