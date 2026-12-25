//! What the server knows between messages: the open documents, the
//! workspace roots and their files on disk, the client's capabilities, the
//! analyses already run, and the messages waiting to be written.

use crate::checks::{
    Buffers, Findings, RootChecks, Stub, at_levels, configuration_issues, engine_diagnostics,
    object_diagnostics, validate_files,
};
use crate::server::{collect_objects, workspace_root};
use crate::uri::uri_to_path;
use lsp_server::{Message, Notification, ReqQueue, Response};
use opentide_analysis::{
    AnalyzeRequest, AnalyzeResponse, IndexedObject, SysdigPolicy, SysdigTenantPolicies,
    VISIBILITY_CONFIGURATION, WorkspaceHost, analyze, install_visibility, is_configuration_path,
    place_configuration_issues, tide_diagnostics,
};
use opentide_core::{LanguageId, Severity};
use opentide_workspace::lint::Levels;
use rayon::prelude::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

/// An open document.
pub(crate) struct Document {
    pub language: LanguageId,
    pub text: String,
    /// The editor's version, echoed on `publishDiagnostics`.
    pub version: Option<i32>,
    /// The root the document belongs to ([`Session::root_for`]).
    pub root: Option<usize>,
    /// Which text this is: a number no other text of any document had in
    /// this session ([`Session::next_text`]), so an analysis of the text
    /// is known current without comparing it.
    pub serial: u64,
}

/// The engine's analysis of one text of a document, and what it was made
/// under ([`Session::engine_cache`]).
struct EngineAnalysis {
    serial: u64,
    root: Option<usize>,
    epoch: u64,
    response: Arc<AnalyzeResponse>,
}

/// What the checks of a workspace say of one object.
struct Checked {
    /// The findings of every file checked with it.
    found: Findings,
    /// Its file, resolved.
    key: PathBuf,
    /// Why the configuration does not resolve, when it does not.
    failure: Option<String>,
    /// The levels of its lints.
    levels: Levels,
}

impl Checked {
    /// Its findings and the engine's `analysis` of it, placed in `text`
    /// ([`object_diagnostics`]).
    fn diagnostics(
        &self,
        text: &str,
        analysis: &[opentide_core::Diagnostic],
    ) -> Vec<opentide_core::Diagnostic> {
        object_diagnostics(
            text,
            self.found.get(&self.key),
            analysis,
            &self.levels,
            Some(&self.key),
        )
    }
}

/// What the client said it can do, read once at `initialize`.
#[derive(Default, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per client capability read at initialize"
)]
pub(crate) struct ClientCaps {
    /// The client watches files for the server (`didChangeWatchedFiles`).
    pub watch_files: bool,
    /// A watcher may be a folder and a pattern under it
    /// (`relativePatternSupport`): the way to watch a folder outside every
    /// workspace folder.
    pub relative_watch_patterns: bool,
    /// The client pulls diagnostics and can be told to pull again: the server
    /// then publishes none (#185 P0.8).
    pub pull_diagnostics: bool,
    /// Hover and completion documentation as plain text, not Markdown.
    pub plaintext_hover: bool,
    pub plaintext_completion: bool,
    /// The client asks `completionItem/resolve` for an item's documentation,
    /// and for its detail (`completionItem.resolveSupport`): a list of a few
    /// hundred values need not carry either.
    pub resolve_completion_documentation: bool,
    pub resolve_completion_detail: bool,
    /// The client takes the `data` and the edit range of a completion list's
    /// items from its `itemDefaults` (`completionList.itemDefaults`).
    pub completion_item_defaults: bool,
    /// The client shows an item's `labelDetails` beside its label
    /// (`completionItem.labelDetailsSupport`): a vocabulary value's name.
    pub completion_label_details: bool,
    /// A workspace edit may create a file (`documentChanges` with the
    /// `create` resource operation).
    pub create_files: bool,
    /// The client applies `RenameFile` operations (`workspaceEdit.documentChanges`
    /// and `resourceOperations: ["rename"]`): a `filename_slug` fix renames the file.
    pub rename_files: bool,
    /// The client shows a code action with a `disabled` reason, and does not
    /// apply it (`codeAction.disabledSupport`): `visibility.toml` that cannot
    /// be edited safely is explained rather than left without an action.
    pub disabled_code_actions: bool,
    pub code_description: bool,
    pub deprecated_tag: bool,
    pub unnecessary_tag: bool,
    pub related_information: bool,
    pub diagnostic_version: bool,
    pub semantic_tokens_refresh: bool,
    pub inlay_hint_refresh: bool,
    pub code_lens_refresh: bool,
    pub workspace_folders: bool,
    /// `initializationOptions.holdWorkspaceDiagnostics`: a workspace pull with
    /// nothing new to say is answered once there is something. LSP has no
    /// capability for it, and a client that pulls once and waits for the
    /// answer (Zed's agent) must not be held, so the host asks.
    pub hold_pulls: bool,
}

impl ClientCaps {
    /// Whether a workspace pull may be held: not for a client that watches no
    /// files, whose every pull reads the disk.
    pub(crate) fn holds_pulls(&self) -> bool {
        self.hold_pulls && self.watch_files
    }
}

/// A workspace root: a workspace folder, or the `.opentide/` (or `objects/`)
/// ancestor of a document opened outside every folder.
pub(crate) struct Root {
    pub path: PathBuf,
    /// The workspace's object files on disk, each read and indexed once
    /// (#181). With a file watcher, a file is read again when it changes;
    /// without one, each batch reads the files again and re-indexes those
    /// whose text changed.
    disk: RefCell<DiskObjects>,
    /// The batch that last looked at the disk.
    checked: Cell<u64>,
    /// The index the analysis sees: the disk objects, with the open
    /// documents of this root in place of their files, and its
    /// [catalog digest](catalog_digest).
    index: RefCell<Option<DigestedIndex>>,
    /// The part of `index` the files on disk make, kept while the disk and
    /// the set of open documents are as they were: a keystroke in an open
    /// document drops `index`, not this (#2002).
    base: RefCell<Option<DiskBase>>,
    /// The editor's `visibility.toml` buffer while the file is open: it wins
    /// over the file on disk.
    pub visibility: Option<String>,
    /// Whether this root's catalog may have changed (#198).
    catalog: CatalogState,
    /// The root's snapshotted Sysdig tenants (`.opentide/catalogs/sysdig/`),
    /// read on the first request that needs them (sysdig-1.1 1.7, #3493):
    /// `Some(None)` when no tenant has a snapshot. Dropped when a file there
    /// changes, or every batch when no watcher reports changes.
    #[expect(
        clippy::option_option,
        reason = "None: not read yet; Some(None): read, no snapshot; Some(Some(tenants)): read"
    )]
    sysdig: RefCell<Option<Option<Arc<opentide_core::sysdig::Tenants>>>>,
    /// The root's Falco definitions (the `[[macros]]` and `[[lists]]` of
    /// `platforms/sysdig.toml`), read from disk on the first request that
    /// needs them (sysdig-1.1 1.13, #3493, #3560): `Some(None)` when there
    /// are none. Dropped when a configuration file changes on disk, or every
    /// batch when no watcher reports changes.
    #[expect(
        clippy::option_option,
        reason = "None: not read yet; Some(None): read, no definitions; Some(Some(definitions)): read"
    )]
    falco: RefCell<Option<Option<Arc<opentide_core::sysdig::FalcoWorkspace>>>>,
    /// The root's Splunk search macros (the `[[macros]]` of
    /// `platforms/splunk.toml`, the Splunk tenants and their snapshots under
    /// `.opentide/catalogs/splunk/`), read from disk on the first request
    /// that needs them (splunk-macros-1.0, #3554): `Some(None)` when there
    /// is neither an entry nor a snapshot. Dropped as [`Root::falco`] is, and
    /// when a Splunk snapshot changes.
    #[expect(
        clippy::option_option,
        reason = "None: not read yet; Some(None): read, nothing; Some(Some(macros)): read"
    )]
    splunk: RefCell<Option<Option<Arc<opentide_core::splunk_macros::MacroWorkspace>>>>,
    /// The last `visibility.toml` text that parsed: a buffer that is not
    /// TOML yet (mid-edit) keeps these declarations.
    #[expect(
        clippy::option_option,
        reason = "None: nothing installed yet; Some(None): no visibility.toml was found, which declares nothing; Some(Some(text)): the last text that parsed"
    )]
    good_visibility: RefCell<Option<Option<String>>>,
    /// What `visibility.toml` held on disk when a batch of a client that
    /// watches no files last read it ([`visibility_changed_on_disk`](Self::visibility_changed_on_disk)).
    #[expect(
        clippy::option_option,
        reason = "None: not read yet; Some(None): there was no file; Some(Some(text)): its text"
    )]
    disk_visibility: RefCell<Option<Option<String>>>,
    /// The root's workspace, which `validate` checks (UC-2.6, #821).
    pub(crate) checks: RefCell<RootChecks>,
    /// The entries of the last complete workspace pull of this root's closed
    /// files, kept while nothing they read changed ([`ClosedMemo`]).
    closed_memo: RefCell<Option<ClosedMemo>>,
}

/// What a workspace pull reported for the closed files of a root, and what
/// it was made from: kept so that a pull that finds all of it the same, or
/// changed only in the open documents (a keystroke), visits no file (#2502).
struct ClosedMemo {
    /// The [`Session::state_key`]'s environment epoch.
    epoch: u64,
    /// [`DiskObjects::generation`]: the files on disk and their text.
    disk: u64,
    /// The open documents' [`path_key`]s, which the entries leave out.
    open: BTreeSet<String>,
    /// The findings' revision and base stamp ([`RootChecks::revision`]).
    revision: (u64, u64),
    /// One entry per closed object file.
    entries: Vec<ReportEntry>,
}

impl Root {
    /// Whether the level of a finding on a rule can change with its objective,
    /// another file ([`Levels::follows_objectives`]): also when the settings
    /// cannot be read now, so that nothing stale is kept.
    // unproved(pending #5284)
    fn follows_objectives(&self) -> bool {
        self.checks
            .try_borrow()
            .map_or(true, |checks| checks.query_levels().follows_objectives())
    }

    /// The levels of `lint.toml` on every object of the root.
    // unproved(pending #5284)
    fn object_levels(&self) -> Levels {
        self.checks
            .try_borrow()
            .map(|checks| checks.levels(None))
            .unwrap_or_default()
    }

    /// A file under `.opentide/catalogs/sysdig/` changed: the tenants are
    /// read again on the next request.
    pub(crate) fn drop_sysdig(&self) {
        self.sysdig.borrow_mut().take();
    }

    /// A configuration file changed on disk (`sysdig.toml`, whose
    /// `[[macros]]` and `[[lists]]` the definitions are and whose tenants
    /// they name): the Falco definitions are read again on the next request.
    pub(crate) fn drop_falco(&self) {
        self.falco.borrow_mut().take();
    }

    /// A configuration file or a Splunk snapshot changed on disk: the
    /// Splunk macros are read again on the next request.
    pub(crate) fn drop_splunk(&self) {
        self.splunk.borrow_mut().take();
    }

    /// The root's Splunk macros, read once ([`Root::splunk`]).
    pub(crate) fn splunk_macros(
        &self,
        warn: impl Fn(&str),
    ) -> Option<Arc<opentide_core::splunk_macros::MacroWorkspace>> {
        if let Some(read) = self.splunk.borrow().as_ref() {
            return read.clone();
        }
        let workspace = opentide_workspace::splunk_macros::workspace(
            &opentide_workspace::OsFs,
            &self.path,
            |tenant, error| warn(&format!("Splunk snapshot of {tenant} not read: {error}")),
        )
        .inspect_err(|error| {
            warn(&format!(
                "Splunk macros not read, the configuration is not usable: {error}"
            ));
        })
        .ok();
        let read = workspace
            .filter(|workspace| !workspace.is_empty())
            .map(Arc::new);
        *self.splunk.borrow_mut() = Some(read.clone());
        read
    }

    /// The root's Falco definitions, read once ([`Root::falco`]).
    fn falco_definitions(
        &self,
        warn: impl Fn(&str),
    ) -> Option<Arc<opentide_core::sysdig::FalcoWorkspace>> {
        if let Some(read) = self.falco.borrow().as_ref() {
            return read.clone();
        }
        let workspace =
            opentide_workspace::catalogs::falco::workspace(&opentide_workspace::OsFs, &self.path)
                .inspect_err(|error| {
                    warn(&format!(
                        "Falco definitions not read, the configuration is not usable: {error}"
                    ));
                })
                .ok();
        let read: Option<Arc<opentide_core::sysdig::FalcoWorkspace>> = workspace
            .filter(|workspace| !workspace.definitions.is_empty())
            .map(Arc::new);
        *self.falco.borrow_mut() = Some(read.clone());
        read
    }

    /// The root's snapshotted Sysdig tenants, read once ([`Root::sysdig`]);
    /// `warn` hears of each snapshot that does not read, once per read.
    fn sysdig_tenants(&self, warn: impl Fn(&str)) -> Option<Arc<opentide_core::sysdig::Tenants>> {
        if let Some(read) = self.sysdig.borrow().as_ref() {
            return read.clone();
        }
        let tenants = opentide_workspace::catalogs::sysdig::tenant_names(
            &opentide_workspace::OsFs,
            &self.path,
            |tenant, error| warn(&format!("Sysdig snapshot of {tenant} not read: {error}")),
        );
        let read = (!tenants.is_empty()).then(|| Arc::new(tenants));
        *self.sysdig.borrow_mut() = Some(read.clone());
        read
    }

    pub(crate) fn new(path: PathBuf) -> Self {
        Self {
            path,
            disk: RefCell::default(),
            checked: Cell::new(0),
            index: RefCell::default(),
            base: RefCell::default(),
            visibility: None,
            catalog: CatalogState::default(),
            sysdig: RefCell::default(),
            falco: RefCell::default(),
            splunk: RefCell::default(),
            good_visibility: RefCell::default(),
            disk_visibility: RefCell::default(),
            checks: RefCell::default(),
            closed_memo: RefCell::default(),
        }
    }

    /// The index is out of date: it is rebuilt on the next request, and the
    /// catalog is compared again at the end of the batch.
    fn drop_index(&self) {
        self.index.borrow_mut().take();
        self.catalog.dirty.set(true);
    }

    /// Each object family's folder, as the editor spells the root
    /// ([`RootChecks::object_families`](crate::checks::RootChecks::object_families)):
    /// none while the configuration does not resolve, `None` while the checks
    /// are being changed.
    fn object_folders(&self) -> Option<Vec<(String, PathBuf)>> {
        let checks = self.checks.try_borrow().ok()?;
        let resolved_root = checks.resolve(&self.path);
        let folders = checks.object_families(&resolved_root).into_iter();
        Some(
            folders
                .map(
                    |(family, folder)| match folder.strip_prefix(&resolved_root) {
                        Ok(under) => (family, self.path.join(under)),
                        Err(_) => (family, folder),
                    },
                )
                .collect(),
        )
    }

    /// The object folders `paths.toml` put outside `objects/`; `None` when the
    /// configuration does not say (it is being mended): the last ones stand.
    fn moved_folders(&self) -> Option<Vec<PathBuf>> {
        let folders = self.object_folders().filter(|all| !all.is_empty())?;
        let own = self.path.join("objects");
        // `objects/` can be a symbolic link: its folders are then named by
        // where it leads, and are read through it all the same.
        let resolved_own = self.checks.try_borrow().ok()?.resolve(&own);
        let mut moved: Vec<PathBuf> = folders
            .into_iter()
            .map(|(_, folder)| folder)
            .filter(|folder| !folder.starts_with(&own) && !folder.starts_with(&resolved_own))
            // Not a whole filesystem or drive: `/shared` being typed.
            .filter(|folder| folder.parent().is_some())
            .collect();
        moved.sort();
        moved.dedup();
        Some(moved)
    }

    /// What the index calls the file or folder at `path`, in a folder
    /// `paths.toml` put outside `objects/`: the path itself, or the one under
    /// the folder as the index spells it when `path` reaches it another way (a
    /// symbolic link). So too where `path` is in the folder that `objects/`
    /// is a link to. `None` for any other path.
    pub(crate) fn moved_name(&self, path: &str) -> Option<String> {
        let disk = self.disk.borrow();
        let path_of = Path::new(path);
        if disk
            .moved
            .iter()
            .any(|folder| object_path_in(folder, path_of).is_some())
        {
            return Some(path.to_owned());
        }
        let own = self.path.join("objects");
        if disk.moved.is_empty() && path_of.starts_with(&own) {
            return None;
        }
        let checks = self.checks.try_borrow().ok()?;
        // The folder's links, not the file's own: a link is an entry too.
        let resolved = match (path_of.parent(), path_of.file_name()) {
            (Some(parent), Some(name)) => checks.resolve(parent).join(name),
            _ => checks.resolve(path_of),
        };
        disk.moved.iter().chain([&own]).find_map(|folder| {
            let resolved_folder = checks.resolve(folder);
            let under = object_path_in(&resolved_folder, &resolved)?;
            Some(folder.join(under).to_string_lossy().into_owned())
        })
    }

    /// The file or folder the index calls `name` ([`moved_name`](Self::moved_name))
    /// may have changed on disk: it is read again.
    pub(crate) fn refresh_moved(&self, name: &str) {
        if is_yaml(Path::new(name)) {
            self.refresh_object(name);
        } else {
            self.refresh_folder(name);
        }
    }

    /// Whether the index holds the file or folder at `path` by that name, in
    /// the root's `objects/`: not in a folder there that is a symbolic link
    /// out of it, whose files have another name ([`moved_name`](Self::moved_name)).
    fn holds(&self, path: &str) -> bool {
        Path::new(path).starts_with(self.path.join("objects"))
            && self.moved_name(path).is_none_or(|name| name == path)
    }

    /// Whether `path` is an object file under the root's `objects/`.
    pub(crate) fn holds_object(&self, path: &str) -> bool {
        is_yaml(Path::new(path)) && self.holds(path)
    }

    /// Whether `path` is the root's `objects/` or under it without being an
    /// object file: a folder whose files a watcher does not report one by
    /// one.
    pub(crate) fn holds_folder(&self, path: &str) -> bool {
        !is_yaml(Path::new(path)) && self.holds(path)
    }

    /// A watcher reported `path`, in an object folder but no object file: a
    /// folder created, deleted or moved, which a client reports as one event
    /// for the folder (VS Code drops the events of the files in a deleted
    /// folder). When it is a folder now, or held object files, the root's
    /// objects are read again. Whether they changed.
    pub(crate) fn refresh_folder(&self, path: &str) -> bool {
        let mut disk = self.disk.borrow_mut();
        // Not read yet: the next request reads every file.
        if !disk.loaded {
            return false;
        }
        let prefix = format!("{}/", path_key(path).trim_end_matches('/'));
        let held = disk.files.keys().any(|k| k.starts_with(&prefix));
        if !held && !Path::new(path).is_dir() {
            return false;
        }
        let moved = disk.moved.clone();
        let changed = disk.refresh(&self.path, moved, self.checks.borrow().disk());
        drop(disk);
        self.checks.borrow_mut().changed([PathBuf::from(path)]);
        if !changed.is_empty() {
            self.drop_index();
        }
        !changed.is_empty()
    }

    /// A watcher reported the open document at `path`: its own entry is the
    /// buffer, but the other names of its file, links to it that no document
    /// holds (`open`), are read from the disk, which the event says
    /// changed. Whether any of them held another text, or named another file
    /// (the open file became a link, or was pointed elsewhere: the links to
    /// it lead to the file it leads to now, #2345).
    pub(crate) fn refresh_links_to(&self, path: &str, open: &dyn Fn(&str) -> bool) -> bool {
        let own = path_key(path);
        let names: Vec<String> = self
            .disk
            .borrow()
            .names_of_file_at(path)
            .into_iter()
            .filter(|name| path_key(name) != own && !open(name))
            .filter(|name| {
                let held = self
                    .disk
                    .borrow()
                    .files
                    .get(&path_key(name))
                    .map(|file| (file.text.clone(), file.link.clone()));
                DiskObjects::on_disk(name) != held
            })
            .collect();
        for name in &names {
            self.refresh_object(name);
        }
        !names.is_empty()
    }

    /// Read one object file again (a watcher event, or the editor closed
    /// it), or forget it when it is gone.
    pub(crate) fn refresh_object(&self, path: &str) {
        let names = self.disk.borrow_mut().refresh_path(path);
        self.checks
            .borrow_mut()
            .changed(names.into_iter().map(PathBuf::from));
        self.drop_index();
    }

    fn visibility_path(&self) -> PathBuf {
        self.path.join(VISIBILITY_CONFIGURATION)
    }

    /// Whether `visibility.toml` on disk is not what it was when this was
    /// last asked: the declared datasets are installed again then. Nothing
    /// tells a client that watches no files, so each of its batches asks.
    /// An open `visibility.toml` is the editor's buffer, not the disk's.
    fn visibility_changed_on_disk(&self) -> bool {
        if self.visibility.is_some() {
            return false;
        }
        let text = read_text(self.visibility_path()).ok();
        self.disk_visibility
            .replace(Some(text.clone()))
            .is_some_and(|seen| seen != text)
    }
}

/// Whether a root's index changed since its catalog was last compared with
/// what the client was told (`opentide/catalog`, #198). What it was told is
/// kept by the session ([`CatalogSent`]), by the root's URI, so a root that
/// is removed or re-created keeps it.
#[derive(Default)]
pub(crate) struct CatalogState {
    dirty: Cell<bool>,
}

/// What the client was told of the catalog (#198): the digest of each root's
/// catalog it got, from a response or since a `opentide/catalogChanged`, by
/// the root's `opentide/catalog` URI (`""` for the documents outside every
/// root), and whether it asked for every root, so a root that appears is
/// announced.
#[derive(Default)]
pub(crate) struct CatalogSent {
    digests: BTreeMap<String, u64>,
    every_root: bool,
}

/// The digest of what `opentide/catalog` reports of an index that
/// `opentide/catalogChanged` follows: each object's file, identity, name and
/// the UUIDs it names. Ranges are left out: they move with every edit above
/// them, and the client asks again for them. It is the sum of each object's
/// own digest ([`object_digest`]), so the order the index lists them in
/// does not count, and an object on disk is digested once, not on every
/// edit of another (#2002).
pub(crate) fn catalog_digest(digests: impl IntoIterator<Item = u64>) -> u64 {
    digests.into_iter().fold(0, u64::wrapping_add)
}

/// An index and its [`catalog_digest`], built together.
type DigestedIndex = (Arc<[IndexedObject]>, u64);

/// A root's index entries of its files on disk but the open ones, in the
/// order of their [`path_key`]s, with the sum of their [`object_digest`]s:
/// what a root's index starts from, made again only when the disk
/// ([`DiskObjects::generation`]) or the open documents it leaves out change.
struct DiskBase {
    generation: u64,
    /// The [`path_key`]s of the root's open Tide documents, in order.
    open: Vec<String>,
    objects: Vec<IndexedObject>,
    digest: u64,
}

/// One object's part of [`catalog_digest`]: its file (by [`path_key`]),
/// identity, name and references.
fn object_digest(object: &IndexedObject) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    path_key(&object.path).hash(&mut hasher);
    (
        &object.uuid,
        &object.identifier,
        &object.name,
        &object.schema,
        &object.object_type,
    )
        .hash(&mut hasher);
    for r in &object.refs {
        (&r.uuid, &r.field_path).hash(&mut hasher);
    }
    hasher.finish()
}

pub(crate) use opentide_core::text::{names_sigma, names_tide_schema};

/// Where in the object folder `folder` the file or folder at `path` is; `None`
/// when it is not in it, or is configuration or state in a `.opentide/` the
/// folder holds (`objective = "."`). A YAML file there is read as an object,
/// as `validate` reads it.
fn object_path_in<'a>(folder: &Path, path: &'a Path) -> Option<&'a Path> {
    let under = path.strip_prefix(folder).ok()?;
    (is_yaml(path) || !in_opentide(under)).then_some(under)
}

/// Whether `path` is a `.opentide/` or in one.
fn in_opentide(path: &Path) -> bool {
    path.components()
        .any(|component| component.as_os_str() == ".opentide")
}

/// Whether `path` is named as a YAML file.
fn is_yaml(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("yaml" | "yml")
    )
}

/// The key a file is cached under: `/` separators and a lower-case drive
/// letter, so the directory walk (`C:\\w\\x.yaml`) and a URI
/// (`file:///c%3A/w/x.yaml`) name one file once.
pub(crate) fn path_key(path: &str) -> String {
    let mut key = path.replace('\\', "/");
    // An ASCII second byte: the first is a whole character.
    if key.as_bytes().get(1) == Some(&b':')
        && let Some(drive) = key.get_mut(..1)
    {
        drive.make_ascii_lowercase();
    }
    key
}

/// The key a root is compared under: its [`path_key`] without trailing
/// separators, so `/w/` (a client that sends its folder with a slash) and
/// `/w` are one root. A bare `/` and a drive root (`c:/`) keep theirs.
pub(crate) fn root_key(path: &str) -> String {
    let key = path_key(path);
    let trimmed = key.trim_end_matches('/');
    if trimmed.is_empty() && !key.is_empty() {
        return "/".to_string();
    }
    if trimmed.len() == 2 && trimmed.as_bytes()[1] == b':' {
        return format!("{trimmed}/");
    }
    trimmed.to_string()
}

/// What happened to the catalog a root is analysed with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sighting {
    /// The root had this catalog already.
    Same,
    /// The first catalog the root has had, and it holds something else than
    /// the engine's compiled-in snapshot, which is what an analysis read
    /// before it.
    First,
    /// Another catalog than the root had: every analysis of it reads it.
    Changed,
}

/// `folder` as the front of a glob: its separators `/`, and the characters a
/// glob reads (`[`, `*`, `?`) as one-character classes, which match only
/// themselves. A brace cannot be escaped in an LSP glob: the folder is
/// then its nearest ancestor with none (`true`), and the glob matches
/// everything under that, provided that ancestor is a `floor` or below one:
/// a workspace never has a glob reach the top of a filesystem or a drive.
/// `None` when it would.
fn glob_path(folder: &str, floors: &[PathBuf]) -> Option<(String, bool)> {
    let folder = folder.replace('\\', "/");
    let mut kept: Vec<&str> = Vec::new();
    let mut coarse = false;
    for part in folder.trim_end_matches('/').split('/') {
        if part.contains(['{', '}']) {
            coarse = true;
            break;
        }
        kept.push(part);
    }
    let ancestor = kept.join("/");
    if coarse
        && !floors
            .iter()
            .any(|floor| Path::new(&ancestor).starts_with(floor))
    {
        return None;
    }
    let mut escaped = String::new();
    for (i, part) in kept.iter().enumerate() {
        if i > 0 {
            escaped.push('/');
        }
        for c in part.chars() {
            match c {
                '[' | '*' | '?' => {
                    escaped.push('[');
                    escaped.push(c);
                    escaped.push(']');
                }
                other => escaped.push(other),
            }
        }
    }
    Some((escaped, coarse))
}

/// The catalog each root (`None`: a document outside every root) last had
/// installed for it, so that installing the catalog of another root, which
/// happens each time requests alternate between roots, is not mistaken for
/// a catalog that changed.
#[derive(Default)]
pub(crate) struct CatalogSightings(HashMap<Option<usize>, Arc<opentide_analysis::Catalog>>);

impl CatalogSightings {
    /// `installed` is what the engine has installed (what the analyses made
    /// so far read; `None`: its compiled-in snapshot): a root whose catalog
    /// is that is not a root whose analyses change, however it is the first
    /// the session sees of it (#2169).
    pub(crate) fn saw(
        &mut self,
        root: Option<usize>,
        catalog: &Arc<opentide_analysis::Catalog>,
        installed: Option<&Arc<opentide_analysis::Catalog>>,
    ) -> Sighting {
        let same = |known: &Arc<opentide_analysis::Catalog>| {
            Arc::ptr_eq(known, catalog) || known.fields == catalog.fields
        };
        match self.0.get(&root) {
            Some(known) if same(known) => Sighting::Same,
            known => {
                let first = known.is_none();
                self.0.insert(root, Arc::clone(catalog));
                if first && installed.map_or_else(|| crate::models::is_compiled_in(catalog), same) {
                    Sighting::Same
                } else if first {
                    Sighting::First
                } else {
                    Sighting::Changed
                }
            }
        }
    }
}

/// One closed file's entry of a workspace pull: its URI, the id of its
/// diagnostics and the diagnostics.
pub(crate) type ReportEntry = Arc<(lsp_types::Uri, String, Vec<lsp_types::Diagnostic>)>;

/// A workspace pull's report, and the [`Session::state_key`] it was made in.
pub(crate) type CachedReport = ((u64, u64), Arc<Vec<ReportEntry>>);

/// A workspace pull and its answer as the client reads it: a client repeats
/// the pull every two seconds, and an answer of a few thousand unchanged
/// files is the same bytes until the workspace changes.
pub(crate) struct AnsweredPull {
    /// The [`Session::state_key`] it was answered in.
    pub key: (u64, u64),
    /// The pull's `previousResultIds`, as sent: the rest of its params
    /// (a token for each pull) is not read.
    pub previous: serde_json::Value,
    /// The result, as JSON.
    pub result: Vec<u8>,
    /// Whether it told the client nothing it did not hold.
    pub nothing_new: bool,
}

/// The workspace's parse of each object file, by [`path_key`]
/// ([`RootChecks::parses_under`]).
type Parses = HashMap<String, Arc<opentide_schema::node::Document>>;

/// An object file on disk: its path and text, indexed on first use (the
/// first request that reads the editor's index: a hover, a completion, the
/// catalog, an Elastic rule's advisories), not when it is read.
struct DiskFile {
    path: String,
    text: String,
    indexed: OnceLock<Option<IndexedObject>>,
    /// Its entry's [`object_digest`], once a catalog digest needed it.
    digest: OnceLock<u64>,
    /// What the engine's analysis of this text found (the queries it carries),
    /// and the [`Session::env_epoch`] it was made in: a workspace pull
    /// repeats every two seconds for as long as the editor runs, and an
    /// analysis reads nothing but the text and the epoch's catalogs.
    analysis: Mutex<Option<(u64, Arc<Vec<opentide_core::Diagnostic>>)>>,
    /// This file's entry of the last workspace pull that held it, with the
    /// epoch and the stamp of the workspace's findings it was made from
    /// ([`RootChecks::stamp_of`]): an edit elsewhere leaves it as it was.
    reported: Mutex<Option<(u64, u64, ReportEntry)>>,
    /// The path as the workspace names the file ([`RootChecks::resolve`]).
    resolved: OnceLock<PathBuf>,
    /// The [`path_key`] of the file this one is a symbolic link to, as it
    /// resolves when the link is read; `None` for a file that is no link. A
    /// link and the file it names are two entries of one file
    /// ([`DiskObjects::refresh_path`]).
    link: Option<String>,
}

impl DiskFile {
    /// Where `path`, this file's, leads under `root`: resolved once.
    fn leads_to(&self, path: &str, root: &Root) -> &Path {
        self.resolved.get_or_init(|| {
            root.checks.try_borrow().map_or_else(
                |_| PathBuf::from(path),
                |checks| checks.resolve(Path::new(path)),
            )
        })
    }

    fn new(path: String, text: String) -> Self {
        Self {
            path,
            text,
            indexed: OnceLock::new(),
            digest: OnceLock::new(),
            analysis: Mutex::new(None),
            reported: Mutex::new(None),
            resolved: OnceLock::new(),
            link: None,
        }
    }

    /// This file, a link to `target` (a [`path_key`]) or none.
    fn linked(mut self, target: Option<String>) -> Self {
        self.link = target;
        self
    }

    /// The analysis made in `epoch`, if there is one.
    fn cached_analysis(&self, epoch: u64) -> Option<Arc<Vec<opentide_core::Diagnostic>>> {
        let held = self
            .analysis
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        held.as_ref()
            .filter(|(at, _)| *at == epoch)
            .map(|(_, found)| Arc::clone(found))
    }

    fn keep_analysis(&self, epoch: u64, found: Arc<Vec<opentide_core::Diagnostic>>) {
        *self
            .analysis
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = Some((epoch, found));
    }

    /// Its index entry; `None` for a file that is no object. It is read
    /// from `parsed`, the workspace's parse of the file, when that is of
    /// this text; else the file is parsed here, with the same parser, and
    /// `parsed_here` counts it (#926).
    fn indexed(
        &self,
        parsed: Option<&Arc<opentide_schema::node::Document>>,
        parsed_here: &AtomicUsize,
    ) -> Option<&IndexedObject> {
        self.indexed
            .get_or_init(|| match self.parse_of(parsed, parsed_here) {
                Some(document) => crate::index::index_document(&self.path, document),
                None => crate::index::index_text(&self.path, &self.text),
            })
            .as_ref()
    }

    /// `parsed`, the workspace's parse of the file, when it is of this text;
    /// else the caller parses the text itself, and `parsed_here` counts it.
    fn parse_of<'d>(
        &self,
        parsed: Option<&'d Arc<opentide_schema::node::Document>>,
        parsed_here: &AtomicUsize,
    ) -> Option<&'d Arc<opentide_schema::node::Document>> {
        let held = parsed.filter(|document| document.source() == self.text);
        if held.is_none() {
            parsed_here.fetch_add(1, Ordering::Relaxed);
        }
        held
    }

    /// Its index entry, once indexed.
    fn entry(&self) -> Option<&IndexedObject> {
        self.indexed.get().and_then(Option::as_ref)
    }

    /// The workspace pull's entry kept for this file, when it was made at
    /// `epoch` from findings stamped `stamp`.
    fn kept_entry(&self, epoch: u64, stamp: u64) -> Option<ReportEntry> {
        self.reported
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_ref()
            .filter(|(at, from, _)| *at == epoch && *from == stamp)
            .map(|(_, _, entry)| Arc::clone(entry))
    }

    /// Keeps `entry`, made at `epoch` from findings stamped `stamp`, for
    /// [`kept_entry`](Self::kept_entry).
    fn keep_entry(&self, epoch: u64, stamp: u64, entry: &ReportEntry) {
        *self
            .reported
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner) =
            Some((epoch, stamp, Arc::clone(entry)));
    }

    /// Its entry's [`object_digest`], made once; `digested` counts it.
    fn digest(&self, entry: &IndexedObject, digested: &Cell<u64>) -> u64 {
        *self.digest.get_or_init(|| {
            digested.set(digested.get() + 1);
            object_digest(entry)
        })
    }
}

/// Object files under a root, by [`path_key`].
#[derive(Default)]
struct DiskObjects {
    loaded: bool,
    files: BTreeMap<String, DiskFile>,
    /// Bumped whenever `files` changes: a [`DiskBase`] of another
    /// generation is out of date.
    generation: u64,
    /// How many files the index parsed itself, not reading the workspace's
    /// parse (`opentide/__stats`).
    parsed_here: AtomicUsize,
    /// The root as the walk spells it, and resolved: the files are keyed by
    /// the first, a link's target is known by the second.
    root: Option<(PathBuf, PathBuf)>,
    /// The folders read beside the root's `objects/` ([`Root::moved_folders`]).
    moved: Vec<PathBuf>,
    /// The YAML links in the object folders that lead to no file, by [`path_key`]:
    /// no entry until the file they lead to comes ([`refresh_path`](Self::refresh_path)).
    dangling: BTreeMap<String, String>,
}

impl DiskObjects {
    /// The key a file of this root, named by its resolved path (a link's
    /// target), has in `files`: the walk spells it from the root as it was
    /// given, which may reach it through a symbolic link (macOS's `/var`) or
    /// in another case.
    fn walk_key(&self, resolved: &str) -> String {
        self.root
            .as_ref()
            .and_then(|(walked, canonical)| {
                let rest = Path::new(resolved).strip_prefix(canonical).ok()?;
                Some(path_key(&walked.join(rest).to_string_lossy()))
            })
            .unwrap_or_else(|| resolved.to_owned())
    }

    /// Read every object file again, through `fs` (the root's
    /// [`Disk`](crate::checks::Disk)); keep the index entry of those whose
    /// text did not change. The files that changed, came or went (every
    /// file on the first read).
    fn refresh(
        &mut self,
        root: &Path,
        moved: Vec<PathBuf>,
        fs: &dyn opentide_workspace::FileSystem,
    ) -> Vec<PathBuf> {
        self.root = Some((root.to_path_buf(), fs.resolve(root)));
        let walk = collect_objects(fs, root, &moved);
        self.moved = moved;
        self.dangling = walk
            .dangling
            .into_iter()
            .map(|path| (path_key(&path), path))
            .collect();
        let found: BTreeMap<String, (String, String, Option<String>)> = walk
            .files
            .into_iter()
            .map(|file| {
                let link = file.symlink.then(|| link_target(fs, Path::new(&file.path)));
                (path_key(&file.path), (file.path, file.text, link))
            })
            .collect();
        let mut changed: Vec<PathBuf> = self
            .files
            .iter()
            .filter(|(key, _)| !found.contains_key(*key))
            .map(|(_, file)| PathBuf::from(&file.path))
            .collect();
        if !self.loaded && found.is_empty() {
            changed.push(root.join("objects"));
        }
        self.loaded = true;
        self.files.retain(|path, _| found.contains_key(path));
        for (key, (path, text, link)) in found {
            match self.files.get_mut(&key) {
                // A file that stopped being a link has the text the link
                // read, and a link pointed at another file may too: it is a
                // new entry all the same, which the workspace reads again
                // and which resolves anew (#2316).
                Some(known) if known.text == text && known.link == link => {}
                _ => {
                    changed.push(PathBuf::from(&path));
                    self.files
                        .insert(key, DiskFile::new(path, text).linked(link));
                }
            }
        }
        if !changed.is_empty() {
            self.generation += 1;
        }
        changed
    }

    /// Index the files that are not indexed yet, in parallel, from the
    /// workspace's parse of each (`parses`, by [`path_key`], read only when
    /// a file needs it): every object file of the root, on the first
    /// request that reads the editor's index.
    fn index_pending(&self, parses: &dyn Fn() -> Arc<Parses>) -> &BTreeMap<String, DiskFile> {
        let pending = |file: &DiskFile| file.indexed.get().is_none();
        if !self.files.values().any(pending) {
            return &self.files;
        }
        let parses = parses();
        self.files
            .par_iter()
            .filter(|(_, file)| pending(file))
            .for_each(|(key, file)| {
                file.indexed(parses.get(key), &self.parsed_here);
            });
        &self.files
    }

    /// Read the file at `path` again, and every file that names the same
    /// one (#2266): a link to another object file and the file it names are
    /// two entries, each with its own text and analysis, and a watcher
    /// reports the one that was written (a write through the link reports
    /// the target, a write to the target the target alone). So `path` is
    /// read again together with the entry for the file it leads to and the
    /// entries that are links to that file, looked up by the targets the
    /// links resolved to when they were read ([`names_of_file_at`](Self::names_of_file_at)).
    /// The paths it read again.
    fn refresh_path(&mut self, path: &str) -> Vec<String> {
        self.generation += 1;
        let names = self.names_of_file_at(path);
        for name in &names {
            self.read_again(name);
        }
        names
    }

    /// `path` and the paths of the other entries that name the same file, or
    /// that did and no longer do: a link to a link that was pointed elsewhere
    /// (a link records the file it resolved to when it was read, so every
    /// link is resolved again), and a link that led to no file, which `path`
    /// may now be (#2318).
    ///
    /// shortcut: one resolve for each link under `objects/` for each event.
    /// A resolve measured 124 us on a loaded host, so a hundred links cost
    /// about 12 ms an event, and a branch switch reports hundreds of events.
    /// Index the links by each path of their chain when a workspace has more
    /// than a few hundred.
    fn names_of_file_at(&self, path: &str) -> Vec<String> {
        let mut names = vec![path.to_owned()];
        // Resolved even when the file is gone: the links to it are too.
        let target = link_target(&opentide_workspace::OsFs, Path::new(path));
        let own = path_key(path);
        if target != own
            && let Some(file) = self.files.get(&self.walk_key(&target))
        {
            names.push(file.path.clone());
        }
        names.extend(
            self.files
                .iter()
                .filter(|(key, file)| {
                    **key != own
                        && file.link.as_deref().is_some_and(|recorded| {
                            recorded == target
                                || link_target(&opentide_workspace::OsFs, Path::new(&file.path))
                                    != recorded
                        })
                })
                .map(|(_, file)| file.path.clone()),
        );
        names.extend(
            self.dangling
                .iter()
                .filter(|(key, link)| **key != own && Path::new(link).metadata().is_ok())
                .map(|(_, link)| link.clone()),
        );
        let mut seen = std::collections::HashSet::new();
        names.retain(|name| seen.insert(path_key(name)));
        names
    }

    /// The text of the object file at `path` on disk, and the file it is a
    /// link to (a [`path_key`]) when it is one; `None` for a file that cannot
    /// be read.
    fn on_disk(path: &str) -> Option<(String, Option<String>)> {
        let text = read_text(path).ok()?;
        let text = opentide_core::strip_bom(&text).to_string();
        let link = std::fs::symlink_metadata(path)
            .is_ok_and(|meta| meta.file_type().is_symlink())
            .then(|| link_target(&opentide_workspace::OsFs, Path::new(path)));
        Some((text, link))
    }

    /// The text of the object file at `path` on disk, or the file forgotten
    /// when it is gone.
    fn read_again(&mut self, path: &str) {
        match Self::on_disk(path) {
            Some((text, link)) => {
                self.dangling.remove(&path_key(path));
                self.files.insert(
                    path_key(path),
                    DiskFile::new(path.to_owned(), text).linked(link),
                );
            }
            None => {
                self.files.remove(&path_key(path));
                // Dangling: a link that leads to nothing, not one that leads
                // to a folder or a file that cannot be read.
                let is_link =
                    std::fs::symlink_metadata(path).is_ok_and(|meta| meta.file_type().is_symlink());
                if is_link && std::fs::metadata(path).is_err() {
                    self.dangling.insert(path_key(path), path.to_owned());
                } else {
                    self.dangling.remove(&path_key(path));
                }
            }
        }
    }
}

/// The [`path_key`] of the file `path` leads to, links resolved as far as it
/// exists.
fn link_target(fs: &dyn opentide_workspace::FileSystem, path: &Path) -> String {
    path_key(&fs.resolve(path).to_string_lossy())
}

/// A file a host supplied: its path, its text, its index entry, and the
/// entry's [`object_digest`] once an index needed it (a supplied object is
/// digested once, not on every rebuild of the index, #2002).
pub(crate) type SuppliedFile = (String, String, Option<IndexedObject>, OnceLock<u64>);

/// The workspace a host with no filesystem supplies on `initialize`
/// (`initializationOptions.workspace`): a browser worker
/// ([`MessageSession`](crate::MessageSession)). Its objects are indexed as
/// if they were on disk: a file under a root's folder in that root, one
/// outside every root in every root and outside them. A root's
/// `.opentide/configurations/visibility.toml` among the documents declares
/// that root's datasets. They are never checked or published.
#[derive(Default)]
pub(crate) struct Supplied {
    /// [`path_key`] → the file.
    pub files: BTreeMap<String, SuppliedFile>,
    /// The text of `visibility.toml`, used where no root has one on disk.
    pub visibility: Option<String>,
}

impl Supplied {
    /// Read `initializationOptions.workspace`:
    ///
    /// - `documents`: `[{ "uri", "text" }]`, object files;
    /// - `objects`: `[{ "uuid", "schema", "name"?, "uri"? }]`, objects the
    ///   host knows by their metadata alone, indexed with just those keys;
    /// - `visibility`: the text of `visibility.toml`.
    ///
    /// Entries that lack what they need are skipped.
    pub(crate) fn from_options(workspace: Option<&serde_json::Value>) -> Self {
        use serde_json::Value;
        let mut supplied = Self::default();
        let Some(workspace) = workspace else {
            return supplied;
        };
        let entries = |key: &str| {
            workspace
                .get(key)
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
        };
        let mut add = |path: String, text: String| {
            let indexed = crate::index::index_text(&path, &text);
            supplied
                .files
                .insert(path_key(&path), (path, text, indexed, OnceLock::new()));
        };
        for document in entries("documents") {
            let field = |key: &str| document.get(key).and_then(Value::as_str);
            if let (Some(uri), Some(text)) = (field("uri"), field("text")) {
                add(uri_to_path(uri), opentide_core::strip_bom(text).to_string());
            }
        }
        for object in entries("objects") {
            let field = |key: &str| object.get(key).and_then(Value::as_str);
            let (Some(uuid), Some(schema)) = (field("uuid"), field("schema")) else {
                continue;
            };
            let path = field("uri").map_or_else(|| format!("opentide-object:{uuid}"), uri_to_path);
            // JSON is YAML: the stub indexes like an object file with these
            // keys alone.
            let stub = serde_json::json!({
                "name": field("name").unwrap_or(""),
                "metadata": { "uuid": uuid, "schema": schema },
            });
            add(path, stub.to_string());
        }
        supplied.visibility = workspace
            .get("visibility")
            .and_then(Value::as_str)
            .map(str::to_string);
        supplied
    }

    /// Apply `opentide/didChangeWorkspace`: what the host's workspace holds
    /// now, as a change to what it supplied.
    ///
    /// - `documents`: `[{ "uri", "text" }]`, object files added or changed;
    /// - `objects`: `[{ "uuid", "schema", "name"?, "uri"? }]`, objects known by
    ///   their metadata, added or changed;
    /// - `removed`: `[uri]`, files gone (an object known by its metadata alone
    ///   and no `uri` is `opentide-object:<uuid>`);
    /// - `visibility`: the new text of `visibility.toml`, or `null` when it is
    ///   gone; absent, it is unchanged.
    ///
    /// Entries that lack what they need are skipped. Whether anything changed.
    pub(crate) fn apply(&mut self, change: &serde_json::Value) -> bool {
        use serde_json::Value;
        let entries = |key: &str| {
            change
                .get(key)
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
        };
        let mut changed = false;
        for uri in entries("removed").filter_map(Value::as_str) {
            changed |= self.files.remove(&path_key(&uri_to_path(uri))).is_some();
        }
        // The same reading as `initialize`, then merged: a newer text replaces
        // an older one of the same file.
        let added = Self::from_options(Some(change));
        for (key, entry) in added.files {
            let same = self
                .files
                .get(&key)
                .is_some_and(|(_, text, ..)| *text == entry.1);
            if !same {
                self.files.insert(key, entry);
                changed = true;
            }
        }
        if let Some(visibility) = change.get("visibility") {
            let next = visibility.as_str().map(str::to_string);
            if next != self.visibility {
                self.visibility = next;
                changed = true;
            }
        }
        changed
    }
}

/// What a watched folder is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ScopeKind {
    /// Object files `paths.toml` put elsewhere than `objects/`.
    Objects,
    /// Configuration files layered in from a folder outside the root.
    Configuration,
}

/// The folders of one root a fixed glob does not name.
#[derive(Default)]
struct ExtraFolders {
    /// Object folders `paths.toml` put outside `objects/`, as the editor
    /// spells the root.
    objects: Vec<PathBuf>,
    /// The configuration folder layered in from above the root: as the editor
    /// spells the root's parent where that is the same folder, else as the
    /// workspace names it.
    layered: Vec<PathBuf>,
    /// The same folders, as the workspace names them.
    layered_resolved: Vec<PathBuf>,
    /// See [`WatchTarget::floors`].
    floors: Vec<PathBuf>,
    /// The root's own `.opentide/configurations/`, resolved.
    own_configuration: PathBuf,
}

/// A folder the client is asked to watch, and the files under it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct WatchTarget {
    folder: PathBuf,
    pattern: &'static str,
    /// The folders above which a glob that cannot name `folder` (a brace in
    /// its path) may not reach: the root's parent, as the editor spells it and
    /// as the workspace does.
    floors: Vec<PathBuf>,
}

/// The registration that watches the loaded workspaces' own folders.
#[derive(Default)]
struct Watched {
    targets: Vec<WatchTarget>,
    /// The registration's id while one is in place.
    id: Option<String>,
    serial: u32,
}

/// The text of the file at `path`, or why it is not text: unreadable, not
/// UTF-8, or at or past the text bound (`opentide_core::text_bound`, #2713),
/// which is refused before it is read and noted on stderr (never a panic).
/// Every disk read of a document the server analyses goes through this.
pub(crate) fn read_text(path: impl AsRef<Path>) -> std::io::Result<String> {
    let path = path.as_ref();
    let bytes = opentide_workspace::read_bounded(path).inspect_err(|error| {
        if error.kind() == std::io::ErrorKind::InvalidData {
            eprintln!("opentide-lsp: cannot read {}: {error}", path.display());
        }
    })?;
    String::from_utf8(bytes)
        .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))
}

#[derive(Default)]
pub(crate) struct Session {
    pub docs: HashMap<String, Document>,
    pub roots: Vec<Root>,
    /// How many of [`roots`](Self::roots), from the start, are workspace
    /// folders; the others were found around documents.
    pub folders: usize,
    pub caps: ClientCaps,
    /// `initialize` was answered: logs go to the client.
    pub initialized: bool,
    /// A lower text bound than the 4 GiB one, which tests set to try the
    /// edge without a 4 GiB text (#2713); not in the server's build.
    #[cfg(test)]
    pub text_limit: Option<u64>,
    /// Bumped by anything that can change an analysis: an edit, a file on
    /// disk, `visibility.toml`, the roots. A cached analysis is current only
    /// for the generation it ran in (#185 P1.3).
    generation: Cell<u64>,
    /// Bumped by what changes how *any* object is analysed: the same causes as
    /// [`generation`](Self::generation) except an edit of, or a change to, an
    /// object file, which no other object's analysis reads. A closed file's
    /// analysis is current for the epoch it ran in, so typing in one rule
    /// does not make the editor's workspace pull analyse every other again.
    env_epoch: Cell<u64>,
    cache: RefCell<HashMap<String, (u64, Arc<AnalyzeResponse>)>>,
    /// The engine's analysis of each open document ([`opentide_analysis::analyze`]:
    /// its queries, highlighting and symbols), which reads no other object:
    /// current for the same text ([`Document::serial`]), root and
    /// [`env_epoch`](Self::env_epoch), so typing in one object does not run
    /// the engine on every other open one again (#1943).
    engine_cache: RefCell<HashMap<String, EngineAnalysis>>,
    /// Each root's Sysdig tenants' policies (`.opentide/catalogs/sysdig/`,
    /// #3453), read once per [`env_epoch`](Self::env_epoch): a snapshot
    /// written by `opentide sync sysdig` is a watched file, which bumps it.
    sysdig_cache: RefCell<HashMap<Option<usize>, SysdigCached>>,
    /// The last [`Document::serial`] handed out.
    text_serial: Cell<u64>,
    /// How many analyses ran, for the tests (`opentide/__stats`).
    pub analyses: Cell<u64>,
    /// How many index entries were digested for [`catalog_digest`], for
    /// the tests (`opentide/__stats`).
    pub digested_objects: Cell<u64>,
    /// How many disk entries were gathered into a root's [`DiskBase`], for
    /// the tests (`opentide/__stats`).
    pub base_objects: Cell<u64>,
    /// The open document each path names, by [`path_key`], built when a
    /// lookup by path needs it after the open documents changed
    /// ([`docs_changed`](Self::docs_changed)): a lookup does not compare
    /// the path of every open document (#1944).
    doc_paths: RefCell<Option<HashMap<String, String>>>,
    /// How many open documents' paths were keyed for
    /// [`doc_paths`](Self::doc_paths), for the tests (`opentide/__stats`).
    pub doc_path_keys: Cell<u64>,
    /// How many whole files [`WorkspaceHost::document`] copied, for the
    /// tests (`opentide/__stats`).
    pub text_copies: Cell<u64>,
    /// How many of them ran the engine, not read its analysis from
    /// [`engine_cache`](Self::engine_cache), for the tests (`opentide/__stats`).
    pub engine_analyses: Cell<u64>,
    /// How many closed object files were analysed (not read from their
    /// entry), for the tests (`opentide/__stats`).
    pub closed_analyses: Cell<u64>,
    /// What the last workspace pull answered for each closed file, and the
    /// [`state_key`](Self::state_key) it was made in: the client asks again
    /// two seconds after every answer, and when nothing changed since, the
    /// answer is the same.
    pub workspace_report: RefCell<Option<CachedReport>>,
    /// The last pull [`workspace_report`](Self::workspace_report) answered, and its answer.
    pub answered_pull: RefCell<Option<AnsweredPull>>,
    /// How many workspace pulls were answered from [`answered_pull`](Self::answered_pull),
    /// for the tests (`opentide/__stats`).
    pub repeated_pulls: Cell<u64>,
    /// How many times a workspace pull was held until something changes.
    pub held_pulls: Cell<u64>,
    /// How many workspace pulls were answered from [`workspace_report`](Self::workspace_report),
    /// for the tests (`opentide/__stats`).
    pub workspace_report_hits: Cell<u64>,
    /// How many closed files workspace pulls visited to make their entries,
    /// for the tests (`opentide/__stats`): a pull that finds nothing changed
    /// visits none (#2502).
    pub files_visited: Cell<u64>,
    /// Whether the client sent more while a request runs, where the source
    /// can tell ([`crate::protocol::InputProbe`]).
    input_probe: Option<crate::protocol::InputProbe>,
    /// While a workspace pull may yield ([`should_yield`](Self::should_yield)):
    /// when it began, when the input was last asked about, and whether it
    /// yielded.
    pull_began: Cell<Option<Instant>>,
    last_probe: Cell<Option<Instant>>,
    yielded: Cell<bool>,
    /// Whether the workspace pull being answered may yield at all
    /// ([`begin_yieldable`](Self::begin_yieldable)).
    may_yield: Cell<bool>,
    /// How many times a workspace pull yielded, for the tests
    /// (`opentide/__stats`).
    pub pull_yields: Cell<u64>,
    /// The folders the client was last asked to watch beyond the fixed
    /// globs ([`sync_watchers`](Self::sync_watchers)).
    watched: RefCell<Watched>,
    /// The client sent `initialized`: only then may the server ask it
    /// anything.
    pub(crate) client_initialized: Cell<bool>,
    batch: Cell<u64>,
    /// The root whose catalogs and declared datasets the engine has
    /// installed; `None` until the first request, and again after they
    /// change.
    #[expect(
        clippy::option_option,
        reason = "None: nothing installed yet, or reset; Some(root): the root installed, None for a document outside every root"
    )]
    active: Cell<Option<Option<usize>>>,
    /// Documents whose diagnostics changed in this batch, and whether every
    /// open document's did.
    pending: RefCell<BTreeSet<String>>,
    everything: Cell<bool>,
    open_documents: Cell<bool>,
    /// A client that pulls is asked to pull again at the end of the batch: a
    /// document it pulled before it was opened (the pull overtook its
    /// `didOpen`, as a client's replay of its open documents does) was
    /// answered without the text it opens with, which may not be the file's.
    refresh_pulls: Cell<bool>,
    /// The documents a pull was answered for (or refused) before the server
    /// had seen them opened: the next `didOpen` of one asks for that pull again.
    pulled_unopened: RefCell<HashSet<String>>,
    /// The documents a pull was refused for (`ServerCancelled` with
    /// `retriggerRequest`) since they were last opened. The client asks again
    /// at once, with no delay, for as long as the answer is a refusal: a
    /// document that never opens (some other YAML, which `didOpen` leaves
    /// alone) would be asked about in a loop. The second pull is answered.
    retriggered: RefCell<HashSet<String>>,
    outbox: RefCell<Vec<Message>>,
    requests: RefCell<ReqQueue<(), &'static str>>,
    /// The broken-file warning was shown (once per session).
    warned: Cell<bool>,
    loose_index: RefCell<Option<DigestedIndex>>,
    /// The catalog of the documents outside every root, when there is no root.
    loose_catalog: CatalogState,
    /// What the client was told of the catalog (#198).
    catalog_sent: RefCell<CatalogSent>,
    /// What a host with no filesystem supplied on `initialize`.
    pub supplied: Supplied,
    /// The workspaces of documents outside every root, by the folder that
    /// holds their `objects/`.
    loose_checks: RefCell<HashMap<PathBuf, RootChecks>>,
    /// The Tide field catalogs the engine has installed: the ones the models
    /// generate for the root of the last request ([`Session::host`]).
    installed_catalog: RefCell<Option<Arc<opentide_analysis::Catalog>>>,
    /// The fields of the catalog last installed for each root, by its place
    /// among the roots, kept built until the root has another or the folders
    /// change: requests that alternate between roots install each root's in
    /// turn, and parse neither again.
    held_fields: RefCell<HashMap<Option<usize>, opentide_highlight::TideFieldsHold>>,
    /// The catalog each root last had installed for it ([`install_field_catalog`](Self::install_field_catalog)).
    sightings: RefCell<CatalogSightings>,
}

/// `path` as the workspace reads it: an absolute path as it is; anything
/// else (an editor buffer's URI of another scheme, a path a browser host
/// supplied relative to its workspace) under [`VIRTUAL_ROOT`], where no disk
/// file is, so its folders and `objects/` are the buffers' alone.
pub(crate) fn workspace_path(path: &str) -> PathBuf {
    let native = Path::new(path);
    if is_absolute(native) {
        native.to_path_buf()
    } else {
        Path::new(VIRTUAL_ROOT).join(path.trim_start_matches(['/', '\\']))
    }
}

/// Whether `path` is absolute here. The browser build (wasm32-unknown-unknown)
/// is neither Unix nor Windows, and std calls no path absolute there, not
/// even [`VIRTUAL_ROOT`]'s: a rooted path is, as on Unix, or every call
/// would put the path under the virtual root once more.
fn is_absolute(path: &Path) -> bool {
    if cfg!(all(target_family = "wasm", target_os = "unknown")) {
        path.has_root()
    } else {
        path.is_absolute()
    }
}

/// The workspace an object file outside every root belongs to: the folder
/// that holds the nearest `objects/` above it.
fn objects_root(path: &Path) -> Option<PathBuf> {
    path.ancestors()
        .skip(1)
        .find(|a| a.file_name().is_some_and(|name| name == "objects"))
        .and_then(Path::parent)
        .map(Path::to_path_buf)
}

/// Where [`workspace_path`] puts what is not an absolute path.
#[cfg(windows)]
pub(crate) const VIRTUAL_ROOT: &str = "C:\\opentide-virtual";
/// Where [`workspace_path`] puts what is not an absolute path.
#[cfg(not(windows))]
pub(crate) const VIRTUAL_ROOT: &str = "/opentide-virtual";

/// A root's Sysdig tenants' policies and the [`Session::env_epoch`] they
/// were read in, and what the tenants' `sysdig.toml` listed then
/// ([`Session::sysdig_policies`]), which a changed list renews alone.
struct SysdigCached {
    epoch: u64,
    /// The snapshots, without the tenants' listings.
    snapshots: Arc<[SysdigTenantPolicies]>,
    /// The listings read, by tenant, and the snapshots with them.
    listed: Option<Vec<(String, Vec<i64>)>>,
    merged: Arc<[SysdigTenantPolicies]>,
}

/// What a request sees of the workspace: the open documents, the object
/// files of one root on disk, and their index.
pub(crate) struct SessionHost<'a> {
    session: &'a Session,
    root: Option<usize>,
}

impl WorkspaceHost for SessionHost<'_> {
    fn document(&self, uri: &str) -> Option<String> {
        let text = self.with_text(uri, str::to_string);
        if text.is_some() {
            self.session
                .text_copies
                .set(self.session.text_copies.get() + 1);
        }
        text
    }

    /// The root's open documents and its Elastic tenants file. Object files
    /// on disk come through [`indexed_objects`](WorkspaceHost::indexed_objects).
    fn documents(&self) -> Vec<(String, String)> {
        let session = self.session;
        let mut uris: Vec<&String> = session
            .docs
            .iter()
            .filter(|(_, doc)| doc.root == self.root)
            .map(|(uri, _)| uri)
            .collect();
        uris.sort();
        let mut files: Vec<(String, String)> = uris
            .into_iter()
            .map(|uri| (uri_to_path(uri), session.docs[uri].text.clone()))
            .collect();
        if let Some((path, text)) = session.elastic_configuration(self.root)
            && !files
                .iter()
                .any(|(open, _)| path_key(open) == path_key(&path))
        {
            files.push((path, text));
        }
        files
    }

    fn sysdig_policies(&self) -> Arc<[SysdigTenantPolicies]> {
        self.session.sysdig_policies(self.root)
    }

    /// What [`documents`](WorkspaceHost::documents) would hold at the
    /// configuration's path, without copying the other documents (#1943):
    /// the first open document of the root there, else the root's file.
    fn elastic_configuration(&self) -> Option<String> {
        let session = self.session;
        let open = session
            .docs
            .iter()
            .filter(|(uri, doc)| {
                doc.root == self.root
                    && opentide_analysis::is_elastic_configuration(&uri_to_path(uri))
            })
            .min_by(|a, b| a.0.cmp(b.0));
        if let Some((_, doc)) = open {
            return Some(doc.text.clone());
        }
        session
            .elastic_configuration(self.root)
            .map(|(_, text)| text)
    }

    fn indexed_objects(&self) -> Option<Arc<[IndexedObject]>> {
        Some(self.indexed().0)
    }

    /// The root's object folders, spelled as the editor spells the root: what
    /// `validate` indexes, which decides whose claim on a signal's UUID is the
    /// first. The folders the workspace read, else (before it has loaded, or
    /// once a change to a configuration file is waiting for it) the ones the
    /// configuration resolves to now ([`RootChecks::object_families`], read once
    /// and kept until a configuration file changes), so the answer is the same
    /// as soon as the document is open.
    ///
    /// `None` outside every root, where no configuration says which folders are
    /// object folders and `validate` runs on nothing: the library then counts
    /// every object the editor knows under its schema's family
    /// ([`SignalLibrary::new`](opentide_analysis::tide::SignalLibrary::new)),
    /// the best that can be said of a loose file. Also `None` while the
    /// configuration does not resolve (`validate` stops on it, indexing nothing),
    /// whether it never did or broke after the workspace loaded.
    fn signal_scope(&self) -> Option<opentide_analysis::tide::SignalScope> {
        let root = self.root.and_then(|i| self.session.roots.get(i))?;
        let scope = opentide_analysis::tide::SignalScope::new(root.object_folders()?);
        (!scope.is_empty()).then_some(scope)
    }

    fn sysdig_tenants(&self) -> Option<Arc<opentide_core::sysdig::Tenants>> {
        self.root
            .and_then(|i| self.session.roots.get(i))
            .and_then(|root| root.sysdig_tenants(|message| self.session.log_warning(message)))
    }

    fn falco_definitions(&self) -> Option<Arc<opentide_core::sysdig::FalcoWorkspace>> {
        self.root
            .and_then(|i| self.session.roots.get(i))
            .and_then(|root| root.falco_definitions(|message| self.session.log_warning(message)))
    }

    fn splunk_macros(&self) -> Option<Arc<opentide_core::splunk_macros::MacroWorkspace>> {
        self.root
            .and_then(|i| self.session.roots.get(i))
            .and_then(|root| root.splunk_macros(|message| self.session.log_warning(message)))
    }
}

/// What the analysis of a closed object file reads of the workspace, taken
/// from a host once: the files of one pull are then analysed on several
/// threads, which a session is not shared between. The analysis reads no
/// other object ([`opentide_analysis::analyze`]), so this host holds none.
struct ClosedHost {
    elastic_configuration: Option<String>,
    sysdig_policies: Arc<[SysdigTenantPolicies]>,
    sysdig_tenants: Option<Arc<opentide_core::sysdig::Tenants>>,
    falco_definitions: Option<Arc<opentide_core::sysdig::FalcoWorkspace>>,
    splunk_macros: Option<Arc<opentide_core::splunk_macros::MacroWorkspace>>,
}

impl ClosedHost {
    fn of(host: &dyn WorkspaceHost) -> Self {
        Self {
            elastic_configuration: host.elastic_configuration(),
            sysdig_policies: host.sysdig_policies(),
            sysdig_tenants: host.sysdig_tenants(),
            falco_definitions: host.falco_definitions(),
            splunk_macros: host.splunk_macros(),
        }
    }
}

impl WorkspaceHost for ClosedHost {
    fn document(&self, _: &str) -> Option<String> {
        None
    }

    fn documents(&self) -> Vec<(String, String)> {
        Vec::new()
    }

    fn elastic_configuration(&self) -> Option<String> {
        self.elastic_configuration.clone()
    }

    fn sysdig_policies(&self) -> Arc<[SysdigTenantPolicies]> {
        Arc::clone(&self.sysdig_policies)
    }

    fn sysdig_tenants(&self) -> Option<Arc<opentide_core::sysdig::Tenants>> {
        self.sysdig_tenants.clone()
    }

    fn falco_definitions(&self) -> Option<Arc<opentide_core::sysdig::FalcoWorkspace>> {
        self.falco_definitions.clone()
    }

    fn splunk_macros(&self) -> Option<Arc<opentide_core::splunk_macros::MacroWorkspace>> {
        self.splunk_macros.clone()
    }
}

impl SessionHost<'_> {
    /// `f` of the text [`document`](WorkspaceHost::document) returns for
    /// `uri`, read where it is kept rather than copied (#1944): the open
    /// document, else the open document at that path, the file on disk, what
    /// the host supplied, the root's Elastic configuration.
    pub(crate) fn with_text<R>(&self, uri: &str, f: impl FnOnce(&str) -> R) -> Option<R> {
        let session = self.session;
        if let Some(doc) = session.docs.get(uri) {
            return Some(f(&doc.text));
        }
        let key = path_key(uri);
        if let Some(doc) = session.open_at(&key) {
            return Some(f(&doc.text));
        }
        for root in &session.roots {
            if let Some(file) = root.disk.borrow().files.get(&key) {
                return Some(f(&file.text));
            }
        }
        if let Some((_, text, ..)) = session.supplied.files.get(&key) {
            return Some(f(text));
        }
        let elastic = session.elastic_configuration(self.root)?;
        (path_key(&elastic.0) == key).then(|| f(&elastic.1))
    }

    /// The root's index ([`indexed_objects`](WorkspaceHost::indexed_objects))
    /// and its [`catalog_digest`], built together on the first request that
    /// reads either.
    pub(crate) fn indexed(&self) -> (Arc<[IndexedObject]>, u64) {
        let slot = self.slot();
        if let Some((index, digest)) = slot.borrow().as_ref() {
            return (Arc::clone(index), *digest);
        }
        let (index, digest) = self.collect_index();
        let index: Arc<[IndexedObject]> = index.into();
        *slot.borrow_mut() = Some((Arc::clone(&index), digest));
        (index, digest)
    }

    /// Where the root's index is kept.
    fn slot(&self) -> &RefCell<Option<DigestedIndex>> {
        match self.root {
            Some(i) => &self.session.roots[i].index,
            None => &self.session.loose_index,
        }
    }

    /// The index entries of the root's objects: the files on disk (but the
    /// open ones), the open documents, then what the host supplied that no
    /// file holds. The files on disk come from the root's [`DiskBase`],
    /// gathered again only when the disk or the open documents changed. A
    /// file on disk is indexed once, whichever call indexes it first, and a
    /// file on disk or supplied is digested once; only the open documents
    /// are indexed and digested on each call.
    fn collect_index(&self) -> (Vec<IndexedObject>, u64) {
        let session = self.session;
        let open: BTreeMap<String, (String, &String)> = session
            .docs
            .iter()
            .filter(|(_, doc)| doc.root == self.root && doc.language == LanguageId::TideYaml)
            .map(|(uri, doc)| {
                let path = uri_to_path(uri);
                let name = self
                    .root
                    .and_then(|i| session.roots[i].moved_name(&path))
                    .unwrap_or_else(|| path.clone());
                (path_key(&name), (path, &doc.text))
            })
            .collect();
        let digested = &session.digested_objects;
        let (mut index, base_digest) = match self.root {
            Some(i) => self.disk_base(i, &open),
            None => (Vec::new(), 0),
        };
        let mut digests: Vec<u64> = vec![base_digest];
        let fresh = index.len();
        index.extend(
            open.values()
                .filter_map(|(path, text)| crate::index::index_text(path, text)),
        );
        // The open documents: digested here.
        for object in &index[fresh..] {
            digested.set(digested.get() + 1);
            digests.push(object_digest(object));
        }
        // What the host supplied stands in for objects the session has no
        // file for: an object open or on disk is itself, not a duplicate of
        // its own metadata. A supplied file under a root's folder is that
        // root's alone, as a file on disk would be; one outside every root
        // (an object known by its metadata, `opentide-object:<uuid>`) is
        // every root's.
        let known: HashSet<&str> = index.iter().map(|o| o.uuid.as_str()).collect();
        let on_disk = |key: &String| {
            self.root
                .is_some_and(|i| session.roots[i].disk.borrow().files.contains_key(key))
        };
        let supplied: Vec<IndexedObject> = session
            .supplied
            .files
            .iter()
            .filter(|(key, _)| !open.contains_key(*key) && !on_disk(key))
            .filter(|(_, (path, ..))| {
                let owner = session.owning_root(path);
                owner.is_none() || owner == self.root
            })
            .filter_map(|(_, (_, _, indexed, digest))| {
                let object = indexed
                    .as_ref()
                    .filter(|o| !known.contains(o.uuid.as_str()))?;
                digests.push(*digest.get_or_init(|| {
                    digested.set(digested.get() + 1);
                    object_digest(object)
                }));
                Some(object.clone())
            })
            .collect();
        index.extend(supplied);
        (index, catalog_digest(digests))
    }

    /// Root `i`'s [`DiskBase`] for the open documents `open`, its entries
    /// and their digest: the one kept, else one gathered from the root's
    /// files on disk (each indexed and digested once) and kept.
    fn disk_base(
        &self,
        i: usize,
        open: &BTreeMap<String, (String, &String)>,
    ) -> (Vec<IndexedObject>, u64) {
        let session = self.session;
        let root = &session.roots[i];
        let generation = root.disk.borrow().generation;
        if let Some(base) = root.base.borrow().as_ref()
            && base.generation == generation
            && base.open.iter().eq(open.keys())
        {
            return (base.objects.clone(), base.digest);
        }
        let parses = || {
            root.checks
                .try_borrow()
                .map(|checks| Arc::new(checks.parses_under(&root.path)))
                .unwrap_or_default()
        };
        let digested = &session.digested_objects;
        let disk = root.disk.borrow();
        let mut digests = Vec::new();
        let objects: Vec<IndexedObject> = disk
            .index_pending(&parses)
            .iter()
            .filter(|(path, _)| !open.contains_key(*path))
            .filter_map(|(_, file)| {
                let entry = file.entry()?;
                digests.push(file.digest(entry, digested));
                Some(entry.clone())
            })
            .collect();
        session
            .base_objects
            .set(session.base_objects.get() + objects.len() as u64);
        let digest = catalog_digest(digests);
        *root.base.borrow_mut() = Some(DiskBase {
            generation,
            open: open.keys().cloned().collect(),
            objects: objects.clone(),
            digest,
        });
        (objects, digest)
    }
}

impl Session {
    /// The view of the workspace for a document of `root`: its files on
    /// disk are read again when no watcher reports changes, and its
    /// catalogs and declared datasets are installed in the engine.
    pub(crate) fn host(&self, root: Option<usize>) -> SessionHost<'_> {
        if let Some(r) = root.and_then(|i| self.roots.get(i))
            && r.checked.get() != self.batch.get()
        {
            r.checked.set(self.batch.get());
            if !self.caps.watch_files {
                // Nothing reports a sync or a saved definition: the
                // snapshots and the definitions are read again.
                r.drop_sysdig();
                r.drop_falco();
                r.drop_splunk();
            }
            let mut disk = r.disk.borrow_mut();
            if !self.caps.watch_files && disk.loaded {
                // Nothing reports a change of the configuration: it is
                // resolved again.
                let configurations = r.path.join(".opentide").join("configurations");
                r.checks.borrow_mut().changed([configurations]);
            }
            // The folders `paths.toml` names now, which a change to it moves.
            let moved = r.moved_folders().unwrap_or_else(|| disk.moved.clone());
            if !disk.loaded || !self.caps.watch_files || disk.moved != moved {
                let first = !disk.loaded;
                let changed = disk.refresh(&r.path, moved, r.checks.borrow().disk());
                if !self.caps.watch_files && !first {
                    // Nor the object files, which the walk found changed.
                    r.checks.borrow_mut().changed(changed.iter().cloned());
                }
                if !self.caps.watch_files && r.visibility_changed_on_disk() {
                    self.reactivate();
                }
                if !changed.is_empty() {
                    r.drop_index();
                    self.touch();
                }
            }
        }
        // The catalogs first: installing them resets the declared datasets,
        // which `activate` then installs again.
        self.install_field_catalog(root);
        self.activate(root);
        SessionHost {
            session: self,
            root,
        }
    }

    /// The view of the workspace for a document.
    pub(crate) fn host_for(&self, uri: &str) -> SessionHost<'_> {
        let root = match self.docs.get(uri) {
            Some(doc) => doc.root,
            None => self.root_for(&uri_to_path(uri)),
        };
        self.host(root)
    }

    /// Install `root`'s catalogs and declared datasets in the engine, unless
    /// they are installed already. With one root this happens once.
    ///
    /// The installation is process-wide and takes no lock. A `validate` or
    /// `lint` run in the same process neither reads nor replaces it: each
    /// carries its own workspace's datasets (`opentide_analysis::Datasets`,
    /// #1142).
    fn activate(&self, root: Option<usize>) {
        #[cfg(test)]
        assert!(
            installation::is_mine(),
            "a test whose session installs datasets takes `installation::turn()` first"
        );
        if self.active.get() == Some(root) {
            return;
        }
        self.active.set(Some(root));
        let r = root.and_then(|i| self.roots.get(i));
        let Some(r) = r else {
            if let Err(err) = install_visibility(self.supplied.visibility.as_deref()) {
                self.log_warning(&format!("opentide-lsp: {err}; no datasets are declared"));
                let _ = install_visibility(None);
            }
            return;
        };
        // The editor's buffer, else the file on disk, else the root's own
        // `visibility.toml` among the supplied documents, else the one
        // `visibility` the host supplied for every root.
        let text = r
            .visibility
            .clone()
            .or_else(|| read_text(r.visibility_path()).ok())
            .or_else(|| {
                self.supplied
                    .files
                    .get(&path_key(&r.visibility_path().display().to_string()))
                    .map(|(_, text, ..)| text.clone())
            })
            .or_else(|| self.supplied.visibility.clone());
        match install_visibility(text.as_deref()) {
            Ok(()) => {
                let previous = r.good_visibility.replace(Some(text.clone()));
                if r.visibility.is_none() && text.is_some() && previous != Some(text) {
                    self.log_info(&format!("read {}", r.visibility_path().display()));
                }
            }
            Err(err) => {
                let kept = r.good_visibility.borrow().clone();
                let message = match &kept {
                    Some(_) => format!("{err}; the last declarations that parsed stay in use"),
                    None => format!("{err}; no datasets are declared"),
                };
                self.log_warning(&format!("opentide-lsp: {message}"));
                if r.visibility.is_none() {
                    // The file on disk, not a buffer being typed.
                    self.warn_once(&format!(
                        "{} does not parse: {err}",
                        r.visibility_path().display()
                    ));
                }
                let _ = install_visibility(kept.flatten().as_deref());
            }
        }
    }

    /// Hand the engine the Tide field catalogs hover, completion and
    /// highlighting read for a document of `root`: the ones the models
    /// generate for the root's configuration (#926), else, until they are
    /// generated or while its configuration does not resolve, and outside
    /// every root, the ones compiled into the engine, which are those of the
    /// bundled configuration. A catalog the engine already has is not
    /// installed again; another one bumps the generation, so analyses read
    /// it. A host that
    /// supplied its own catalogs keeps them
    /// ([`use_host_catalogs`](crate::use_host_catalogs)).
    fn install_field_catalog(&self, root: Option<usize>) {
        if crate::server::host_catalogs() {
            return;
        }
        let own = root
            .and_then(|i| self.roots.get(i))
            .and_then(|r| r.checks.try_borrow_mut().ok()?.field_catalog());
        self.use_field_catalog(root, own.unwrap_or_default());
    }

    /// Install `catalog`, which is `root`'s ([`install_field_catalog`](Self::install_field_catalog)).
    fn use_field_catalog(&self, root: Option<usize>, catalog: Arc<opentide_analysis::Catalog>) {
        // What an analysis reads changes when a root's own catalog does, not
        // when the catalog installed is another root's.
        match self.sightings.borrow_mut().saw(
            root,
            &catalog,
            self.installed_catalog.borrow().as_ref(),
        ) {
            Sighting::Same => {}
            Sighting::First => self.env_epoch.set(self.env_epoch.get() + 1),
            Sighting::Changed => self.touch(),
        }
        let mut installed = self.installed_catalog.borrow_mut();
        if let Some(known) = installed.as_ref() {
            if Arc::ptr_eq(known, &catalog) {
                self.hold_fields(root);
                return;
            }
            if known.fields == catalog.fields {
                *installed = Some(catalog);
                self.hold_fields(root);
                return;
            }
        }
        match opentide_analysis::install_catalog(&catalog) {
            Ok(()) => {
                // The catalogs carry no `visibility.toml` (it is installed
                // on its own), so installing them declared no dataset: the
                // root's declarations are installed again ([`activate`]).
                // Catalogs generated on a thread arrive whenever they are
                // ready, after the declarations were installed.
                self.active.set(None);
                installed.replace(catalog);
                self.hold_fields(root);
            }
            Err(err) => self.log_warning(&format!(
                "opentide-lsp: the generated field catalog does not install: {err}"
            )),
        }
    }

    /// Keep the fields installed now, which are `root`'s, in place of the ones
    /// it had.
    fn hold_fields(&self, root: Option<usize>) {
        let mut held = self.held_fields.borrow_mut();
        match opentide_highlight::installed_tide_fields() {
            Some(fields) => held.insert(root, fields),
            // The engine's own: nothing to keep built.
            None => held.remove(&root),
        };
    }

    /// The workspace the host supplied changed (`opentide/didChangeWorkspace`):
    /// every index holds it, and `visibility.toml` may be the supplied one, so
    /// each root's index is rebuilt and the declared datasets installed again.
    /// Open documents are analysed again and a client that pulls is asked to;
    /// a catalog the client got that changed is announced at the end of the
    /// batch.
    pub(crate) fn supplied_changed(&self) {
        for r in &self.roots {
            r.drop_index();
        }
        self.loose_index.borrow_mut().take();
        self.loose_catalog.dirty.set(true);
        self.reactivate();
        self.mark_all();
    }

    /// The installed catalogs or declared datasets are out of date.
    pub(crate) fn reactivate(&self) {
        self.active.set(None);
        self.touch();
    }

    /// The folders root `index`'s workspace reads that the fixed globs
    /// ([`initialized`](crate::handlers)) do not reach, as the editor spells
    /// them: an object folder `paths.toml` put outside `objects/`, and the
    /// configuration folder layered in from above the root. The workspace
    /// names its folders resolved (symbolic links, macOS's `/var`, a Windows
    /// short name), the root as the editor does: what is under the root is
    /// mapped back to the editor's spelling, and what is not the root's own is
    /// all that is left. The layered folder is the root's parent's, which
    /// needs no workspace to load: a configuration that does not resolve (it
    /// is being mended) does not drop the watch on it, and nor does the last
    /// folders `paths.toml` named, which are kept across it.
    fn extra_folders(&self, index: usize) -> ExtraFolders {
        let Some(root) = self.roots.get(index) else {
            return ExtraFolders::default();
        };
        let (scope, resolved_root) = root.checks.try_borrow().map_or_else(
            |_| (crate::checks::WatchScope::default(), root.path.clone()),
            |checks| (checks.watch_scope(), checks.resolve(&root.path)),
        );
        let own_objects = resolved_root.join("objects");
        let in_editor_spelling = |folder: PathBuf| match folder.strip_prefix(&resolved_root) {
            Ok(under) => root.path.join(under),
            Err(_) => folder,
        };
        let objects = scope
            .object_folders
            .into_iter()
            .filter(|folder| !folder.starts_with(&own_objects))
            .map(in_editor_spelling)
            .collect();
        // The workspace layers the folder above the root it resolved. Where
        // that is the editor's root's parent spelled otherwise (macOS's
        // `/var`, a Windows short name), the editor's spelling is kept; where
        // the root is named through a symbolic link or a mapped drive the
        // folder is another one, and stays as the workspace names it.
        let layered_resolved: Vec<PathBuf> = resolved_root
            .parent()
            .map(|parent| parent.join(".opentide").join("configurations"))
            .into_iter()
            .collect();
        let layered = match (root.path.parent(), resolved_root.parent()) {
            (Some(editor), Some(resolved))
                if root
                    .checks
                    .try_borrow()
                    .is_ok_and(|checks| checks.resolve(editor) == resolved) =>
            {
                vec![editor.join(".opentide").join("configurations")]
            }
            _ => layered_resolved.clone(),
        };
        let floors = [root.path.parent(), resolved_root.parent()]
            .into_iter()
            .flatten()
            // Not the top of a filesystem or of a drive.
            .filter(|floor| floor.parent().is_some())
            .map(Path::to_path_buf)
            .collect();
        ExtraFolders {
            objects,
            layered,
            layered_resolved,
            floors,
            own_configuration: resolved_root.join(".opentide").join("configurations"),
        }
    }

    fn watch_targets(&self) -> Vec<WatchTarget> {
        let mut targets = Vec::new();
        let all: Vec<ExtraFolders> = (0..self.roots.len())
            .map(|i| self.extra_folders(i))
            .collect();
        for folders in &all {
            let target = |folder: PathBuf, pattern| WatchTarget {
                folder,
                pattern,
                floors: folders.floors.clone(),
            };
            targets.extend(folders.objects.iter().cloned().map(|f| target(f, "**")));
            targets.extend(
                folders
                    .layered
                    .iter()
                    // Another root's own folder is a fixed glob's already.
                    .zip(&folders.layered_resolved)
                    .filter(|(_, resolved)| {
                        !all.iter()
                            .any(|other| other.own_configuration == **resolved)
                    })
                    .map(|(f, _)| target(f.clone(), "**/*.toml")),
            );
        }
        targets.sort();
        targets.dedup();
        targets
    }

    /// Ask the client to watch the folders the loaded workspaces read
    /// ([`watch_targets`](Self::watch_targets)), and to stop watching the
    /// ones they no longer read: asked again when `paths.toml` moves a folder
    /// or a layer comes or goes. Nothing is sent while they are the same.
    pub(crate) fn sync_watchers(&self) {
        use lsp_types::notification::Notification as _;
        if !self.caps.watch_files || !self.client_initialized.get() {
            return;
        }
        let targets = self.watch_targets();
        let mut watched = self.watched.borrow_mut();
        if watched.targets == targets {
            return;
        }
        if let Some(id) = watched.id.take() {
            self.send_request::<lsp_types::request::UnregisterCapability>(
                lsp_types::UnregistrationParams {
                    unregisterations: vec![lsp_types::Unregistration {
                        id,
                        method: lsp_types::notification::DidChangeWatchedFiles::METHOD.into(),
                    }],
                },
            );
        }
        watched.targets.clone_from(&targets);
        if targets.is_empty() {
            return;
        }
        watched.serial += 1;
        let id = format!("opentide-watch-folders-{}", watched.serial);
        watched.id = Some(id.clone());
        let watchers: Vec<lsp_types::FileSystemWatcher> = targets
            .iter()
            .filter_map(|target| self.watch_glob(target))
            .map(|glob_pattern| lsp_types::FileSystemWatcher {
                glob_pattern,
                kind: None,
            })
            .collect();
        if watchers.is_empty() {
            watched.id = None;
            return;
        }
        self.send_request::<lsp_types::request::RegisterCapability>(
            lsp_types::RegistrationParams {
                registrations: vec![lsp_types::Registration {
                    id,
                    method: lsp_types::notification::DidChangeWatchedFiles::METHOD.into(),
                    register_options: serde_json::to_value(
                        lsp_types::DidChangeWatchedFilesRegistrationOptions { watchers },
                    )
                    .ok(),
                }],
            },
        );
    }

    /// `target` as a watcher: a pattern under its folder, or, for a client
    /// that has no such pattern, a glob on the folder's whole path. `None`
    /// when the folder cannot be named by a glob and no folder above it may
    /// stand for it (see [`glob_path`]).
    fn watch_glob(&self, target: &WatchTarget) -> Option<lsp_types::GlobPattern> {
        let folder = target.folder.display().to_string();
        let uri = crate::uri::path_to_uri(&folder)
            .parse::<lsp_types::Uri>()
            .ok();
        if let Some(uri) = uri.filter(|_| self.caps.relative_watch_patterns) {
            return Some(lsp_types::GlobPattern::Relative(
                lsp_types::RelativePattern {
                    base_uri: lsp_types::OneOf::Right(uri),
                    pattern: target.pattern.to_string(),
                },
            ));
        }
        let Some((path, coarse)) = glob_path(&folder, &target.floors) else {
            self.log_warning(&format!(
                "opentide-lsp: {folder} has a brace in its name, which a glob cannot escape, \
                 and no folder above it that is the workspace's to watch: it is not watched"
            ));
            return None;
        };
        if coarse {
            self.log_warning(&format!(
                "opentide-lsp: {folder} has a brace in its name, which a glob cannot escape: \
                 the client is asked to watch {path} and everything under it"
            ));
        }
        let pattern = if coarse { "**" } else { target.pattern };
        Some(lsp_types::GlobPattern::String(format!("{path}/{pattern}")))
    }

    /// The roots whose workspace reads the folder `path` is in, for a
    /// folder [`sync_watchers`](Self::sync_watchers) asks about (not the
    /// root's own `objects/` and `.opentide/configurations/`, which the fixed
    /// globs name); `None` when no root does.
    pub(crate) fn scoped_roots(&self, path: &str) -> Option<Vec<(usize, ScopeKind)>> {
        let mut found = Vec::new();
        for (index, root) in self.roots.iter().enumerate() {
            let folders = self.extra_folders(index);
            let resolved = root.checks.try_borrow().map_or_else(
                |_| PathBuf::from(path),
                |checks| checks.resolve(Path::new(path)),
            );
            let inside = |folder: &PathBuf, holds: fn(&Path, &Path) -> bool| {
                holds(folder, Path::new(path))
                    || holds(folder, &resolved)
                    || root
                        .checks
                        .try_borrow()
                        .is_ok_and(|checks| holds(&checks.resolve(folder), &resolved))
            };
            // What is in a `.opentide/` there is told apart by its own name.
            let object = |folder: &Path, path: &Path| {
                path.strip_prefix(folder)
                    .is_ok_and(|under| !in_opentide(under))
            };
            let any = |folder: &Path, path: &Path| path.starts_with(folder);
            if folders.objects.iter().any(|folder| inside(folder, object)) {
                found.push((index, ScopeKind::Objects));
            } else if folders.layered.iter().any(|folder| inside(folder, any)) {
                found.push((index, ScopeKind::Configuration));
            }
        }
        (!found.is_empty()).then_some(found)
    }

    /// The root whose own `visibility.toml` is the file at `path`.
    pub(crate) fn visibility_root(&self, path: &str) -> Option<usize> {
        self.roots.iter().position(|root| {
            let own = root.visibility_path();
            Path::new(path) == own
                || root
                    .checks
                    .try_borrow()
                    .is_ok_and(|checks| checks.resolve(Path::new(path)) == checks.resolve(&own))
        })
    }

    /// Something an analysis reads changed.
    pub(crate) fn touch(&self) {
        self.generation.set(self.generation.get() + 1);
        self.env_epoch.set(self.env_epoch.get() + 1);
    }

    /// Everything a workspace pull's answer is read from: it is current for
    /// the same pair ([`generation`](Self::generation), then
    /// [`env_epoch`](Self::env_epoch)).
    pub(crate) fn state_key(&self) -> (u64, u64) {
        (self.generation.get(), self.env_epoch.get())
    }

    /// An object file changed (an edit of an open one, a file on disk): the
    /// analyses of the open documents and the workspace's findings are out
    /// of date, the analysis of every other object is not.
    pub(crate) fn touch_object(&self) {
        self.generation.set(self.generation.get() + 1);
    }

    /// An open Tide document changed: the index of its root is rebuilt on
    /// the next request.
    pub(crate) fn invalidate_index(&self, root: Option<usize>) {
        match root.and_then(|i| self.roots.get(i)) {
            Some(r) => r.drop_index(),
            None => {
                self.loose_index.borrow_mut().take();
                self.loose_catalog.dirty.set(true);
            }
        }
        self.touch_object();
    }

    /// What tells whether the client sent more ([`crate::protocol::Source::probe`]).
    pub(crate) fn set_input_probe(&mut self, probe: Option<crate::protocol::InputProbe>) {
        self.input_probe = probe;
    }

    /// An attempt at a workspace pull begins that may yield
    /// ([`should_yield`](Self::should_yield)); `first` is when its first
    /// attempt began, if one did, and what is returned is to be passed for
    /// the next. It may not yield when the client watches no files (nothing
    /// it finds is kept from one batch to the next, so an attempt that yields
    /// is lost), nor once its first attempt is [`YIELD_FOR`] old: the work
    /// between two checks of the input (a batch of objects, the lint and
    /// placing after them, the workspace's load) cannot be interrupted, and
    /// what an edit the checks across objects read throws away is done again
    /// by each attempt; the pull then runs to its end.
    pub(crate) fn begin_yieldable(&self, first: Option<Instant>) -> Option<Instant> {
        /// How long after its first attempt a workspace pull may still yield.
        const YIELD_FOR: Duration = Duration::from_secs(1);
        self.yielded.set(false);
        self.last_probe.set(None);
        self.may_yield.set(false);
        self.pull_began.set(None);
        // Read the clock only where the pull may yield: the browser's build
        // has no clock, and no probe.
        if self.input_probe.is_none() || !self.caps.watch_files {
            return first;
        }
        let now = Instant::now();
        let first = first.unwrap_or(now);
        let may_yield = now.duration_since(first) < YIELD_FOR;
        self.may_yield.set(may_yield);
        self.pull_began.set(may_yield.then_some(now));
        Some(first)
    }

    /// The workspace pull ended: whether it yielded.
    pub(crate) fn end_yieldable(&self) -> bool {
        self.pull_began.set(None);
        self.may_yield.set(false);
        let yielded = self.yielded.replace(false);
        if yielded {
            self.pull_yields.set(self.pull_yields.get() + 1);
        }
        yielded
    }

    /// Whether the workspace pull being answered stopped to let the messages
    /// behind it go first ([`should_yield`](Self::should_yield)).
    pub(crate) fn has_yielded(&self) -> bool {
        self.yielded.get()
    }

    /// Whether the workspace pull being answered should stop and let the
    /// messages the client sent meanwhile go first: a hover, the semantic
    /// tokens of a document just opened, a keystroke (#1767). The pull is
    /// carried to the end of the next batch, and goes on from what it kept
    /// (the findings of every object, each file's analysis).
    ///
    /// Only once the pull ran [`MIN_RUN`] in this attempt, and asking the
    /// input at most every [`PROBE_EVERY`]; an attempt that keeps yielding
    /// before it reports a file (an edit the checks across objects read makes
    /// each check every object again) is bounded by how long
    /// [`begin_yieldable`](Self::begin_yieldable) lets a pull yield. Never outside a pull that may yield
    /// ([`begin_yieldable`](Self::begin_yieldable)), nor where the source
    /// cannot tell (the browser's host, a host's own streams).
    pub(crate) fn should_yield(&self) -> bool {
        /// How long a pull runs before it may yield.
        const MIN_RUN: Duration = Duration::from_millis(20);
        /// How often it asks whether input is waiting.
        const PROBE_EVERY: Duration = Duration::from_millis(5);
        if self.yielded.get() {
            return true;
        }
        let (Some(probe), Some(began)) = (self.input_probe.as_ref(), self.pull_began.get()) else {
            return false;
        };
        if !self.may_yield.get() {
            return false;
        }
        let now = Instant::now();
        if now.duration_since(began) < MIN_RUN
            || self
                .last_probe
                .get()
                .is_some_and(|last| now.duration_since(last) < PROBE_EVERY)
        {
            return false;
        }
        self.last_probe.set(Some(now));
        let waiting = probe();
        self.yielded.set(waiting);
        waiting
    }

    /// Whether a workspace pull that has done nothing yet should stand aside
    /// for the messages the client already sent: asked once as the attempt
    /// begins, with none of [`should_yield`](Self::should_yield)'s waiting,
    /// since nothing is lost by stopping (#2502). A completion sent as the
    /// pull began was answered after all of it (about 25 ms at 5,000 rules).
    pub(crate) fn should_yield_at_start(&self) -> bool {
        if self.yielded.get() {
            return true;
        }
        let (Some(probe), true) = (self.input_probe.as_ref(), self.may_yield.get()) else {
            return false;
        };
        let waiting = probe();
        self.yielded.set(waiting);
        waiting
    }

    /// A new batch: without a file watcher the disk is read again, and an
    /// analysis is not reused across batches (a configuration file may have
    /// changed under it).
    pub(crate) fn begin_batch(&self) {
        self.batch.set(self.batch.get() + 1);
        self.forget_disk();
        if !self.caps.watch_files {
            self.cache.borrow_mut().clear();
            self.engine_cache.borrow_mut().clear();
            // No watcher reports a sync: the snapshots are read again.
            self.sysdig_cache.borrow_mut().clear();
        }
    }

    /// A number for a new text of a document ([`Document::serial`]).
    pub(crate) fn next_text(&self) -> u64 {
        self.text_serial.set(self.text_serial.get() + 1);
        self.text_serial.get()
    }

    /// A document was closed: its analyses are dropped.
    pub(crate) fn forget_analysis(&self, uri: &str) {
        self.cache.borrow_mut().remove(uri);
        self.engine_cache.borrow_mut().remove(uri);
    }

    /// Read the disk again from now on: what each root's
    /// [`Disk`](crate::checks::Disk) kept is dropped. At the start and the
    /// end of each batch, and before each notification, any of which may
    /// say the disk changed (a watcher's event, a configuration saved): the
    /// walks and reads in between see the disk as it was when the first of
    /// them read it.
    pub(crate) fn forget_disk(&self) {
        for root in &self.roots {
            root.checks.borrow().disk().forget();
        }
        for checks in self.loose_checks.borrow().values() {
            checks.disk().forget();
        }
    }

    /// The analysis of an open document, run once per document state and
    /// shared by publish, pull, semantic tokens, code actions, symbols,
    /// lenses and links.
    // unproved(pending #5284)
    pub(crate) fn analysis(&self, uri: &str) -> Option<Arc<AnalyzeResponse>> {
        let doc = self.docs.get(uri)?;
        let host = self.host(doc.root);
        let generation = self.generation.get();
        if let Some((at, response)) = self.cache.borrow().get(uri)
            && *at == generation
        {
            return Some(Arc::clone(response));
        }
        // The analysis of a Tide object reads no other object: its own
        // checks are `validate`'s (UC-2.6, #821), and what stays here is
        // the queries it carries. The editor's index is built on the first
        // request that reads it (a hover, a completion, the catalog), not
        // before the first diagnostics (#926).
        let _span = crate::timing::Span::new("analysis of an open document");
        let engine = self.engine_analysis(uri, doc, &host);
        // What reads the other documents is made again for each generation.
        let response = match doc.language {
            LanguageId::TideYaml => {
                let _span = crate::timing::Span::new("analysis: the object's findings");
                let mut response = AnalyzeResponse::clone(&engine);
                response.diagnostics = self.object_findings(uri, doc, &engine.diagnostics);
                Arc::new(response)
            }
            LanguageId::Config => {
                let mut response = AnalyzeResponse {
                    diagnostics: self.configuration_findings(uri, doc),
                    ..AnalyzeResponse::clone(&engine)
                };
                // The Falco in the strings of `sysdig.toml`'s `[[macros]]`
                // and `[[lists]]` (#3493, #3560).
                if crate::falco_config::is_falco_configuration(&uri_to_path(uri)) {
                    response.tokens = opentide_analysis::sysdig_falco::highlight_tokens(&doc.text);
                }
                Arc::new(response)
            }
            _ => {
                let diagnostics = self.query_findings(doc.root, &engine.diagnostics);
                if diagnostics == engine.diagnostics {
                    engine
                } else {
                    Arc::new(AnalyzeResponse {
                        diagnostics,
                        ..AnalyzeResponse::clone(&engine)
                    })
                }
            }
        };
        self.analyses.set(self.analyses.get() + 1);
        self.cache
            .borrow_mut()
            .insert(uri.to_string(), (generation, Arc::clone(&response)));
        Some(response)
    }

    /// The engine's analysis of an open document, run once per text, root
    /// and [`env_epoch`](Self::env_epoch) ([`engine_cache`](Self::engine_cache)):
    /// what changes it (a catalog, the declared datasets, the Elastic
    /// tenants) bumps the epoch, and an edit of another object does not.
    fn engine_analysis(
        &self,
        uri: &str,
        doc: &Document,
        host: &SessionHost<'_>,
    ) -> Arc<AnalyzeResponse> {
        let epoch = self.env_epoch.get();
        if let Some(kept) = self.engine_cache.borrow().get(uri)
            && kept.serial == doc.serial
            && kept.root == doc.root
            && kept.epoch == epoch
        {
            return Arc::clone(&kept.response);
        }
        let request = AnalyzeRequest {
            uri: uri_to_path(uri),
            language: doc.language,
            text: doc.text.clone(),
        };
        let response = {
            let _span = crate::timing::Span::new("analysis: the engine");
            Arc::new(analyze(host, request))
        };
        self.engine_analyses.set(self.engine_analyses.get() + 1);
        self.engine_cache.borrow_mut().insert(
            uri.to_string(),
            EngineAnalysis {
                serial: doc.serial,
                root: doc.root,
                epoch,
                response: Arc::clone(&response),
            },
        );
        response
    }

    /// The engine's `analysis` of a query that is in no object, each lint at the
    /// level the `lint.toml` of `root` gives its code.
    // unproved(pending #5284)
    pub(crate) fn query_findings(
        &self,
        root: Option<usize>,
        analysis: &[opentide_core::Diagnostic],
    ) -> Vec<opentide_core::Diagnostic> {
        // Errors alone have no level to look up: the workspace is not loaded
        // for them.
        let errors = |found: &opentide_core::Diagnostic| found.severity == Severity::Error;
        let root = root.filter(|_| !analysis.iter().all(errors));
        let levels = root
            .and_then(|at| self.roots.get(at))
            .and_then(|r| {
                let buffers = self.buffers(root);
                let mut checks = r.checks.borrow_mut();
                checks.workspace(&r.path, buffers)?;
                Some(checks.query_levels())
            })
            .unwrap_or_else(|| Levels::default().supplied(self.supplied.visibility.is_some()));
        at_levels(analysis, &levels, None)
    }

    /// What `validate` reports on an open Tide document, placed in its text:
    /// the root's workspace, with the open buffers (and what a host
    /// supplied) in place of their files, checked for every open Tide
    /// document of the root at once. A document outside every root, or
    /// outside the root's object folders, has none (`validate` checks no such
    /// file either). The engine's `analysis` of the document follows, a
    /// fault both find once ([`object_diagnostics`]).
    // unproved(pending #5284)
    fn object_findings(
        &self,
        uri: &str,
        doc: &Document,
        analysis: &[opentide_core::Diagnostic],
    ) -> Vec<opentide_core::Diagnostic> {
        let path = workspace_path(&uri_to_path(uri));
        let files: Vec<PathBuf> = {
            let mut files: Vec<PathBuf> = self
                .docs
                .iter()
                .filter(|(_, d)| d.root == doc.root && d.language == LanguageId::TideYaml)
                .map(|(u, _)| workspace_path(&uri_to_path(u)))
                .collect();
            files.sort();
            files
        };
        let buffers = self.buffers(doc.root);
        let (generation, epoch) = self.state_key();
        let run = |root: &Path, checks: &mut RootChecks| {
            let found = checks.findings(root, buffers, files, generation, epoch);
            let key = checks.resolve(&path);
            let levels = checks.levels(Some(std::slice::from_ref(&key)));
            Checked {
                found,
                key,
                failure: checks.failure.clone(),
                levels,
            }
        };
        let (checked, root) = match doc.root.and_then(|i| self.roots.get(i)) {
            Some(r) => {
                let checked = run(&r.path, &mut r.checks.borrow_mut());
                (checked, r.path.clone())
            }
            None => {
                // A document outside every root is checked in the workspace
                // its `objects/` folder names, as `validate` run there would.
                // One with no `objects/` around it is checked in a workspace
                // of its own ([`Self::standalone_findings`]).
                if let Some(root) = objects_root(&path) {
                    let mut loose = self.loose_checks.borrow_mut();
                    let checked = run(&root, loose.entry(root.clone()).or_default());
                    (checked, root)
                } else {
                    let Some(checked) = self.standalone_findings(uri, None) else {
                        return self.query_findings(None, analysis);
                    };
                    (checked, PathBuf::from(VIRTUAL_ROOT))
                }
            }
        };
        if let Some(failure) = &checked.failure {
            self.warn_once(&format!(
                "{}: the configuration does not resolve, so objects are not checked: {failure}",
                root.display()
            ));
            return self.query_findings(None, analysis);
        }
        checked.diagnostics(&doc.text, analysis)
    }

    /// What the engine finds in the open document `uri`, `doc`, before the levels
    /// of `lint.toml`.
    pub(crate) fn unleveled(&self, uri: &str, doc: &Document) -> Arc<AnalyzeResponse> {
        self.engine_analysis(uri, doc, &self.host(doc.root))
    }

    /// The levels of the lints on the object in the open document `uri`, and
    /// its file as they name it.
    // unproved(no-decision): one look-up of the workspace that checks the file
    pub(crate) fn levels_of(&self, uri: &str, doc: &Document) -> (Levels, PathBuf) {
        let path = workspace_path(&uri_to_path(uri));
        let of = |checks: &RootChecks| {
            let key = checks.resolve(&path);
            (checks.levels(Some(std::slice::from_ref(&key))), key)
        };
        if let Some(root) = doc.root.and_then(|at| self.roots.get(at)) {
            return of(&root.checks.borrow());
        }
        let loose = self.loose_checks.borrow();
        let checks = objects_root(&path).and_then(|root| loose.get(&root));
        checks.map_or_else(|| (Levels::default(), path.clone()), of)
    }

    /// `validate`'s findings for the Tide documents outside every root that
    /// no `objects/` folder holds (an unsaved buffer, a file opened on its
    /// own), and which of them are `uri`'s. Each is checked as a file of
    /// its family's folder in the virtual root, with what the host supplied
    /// ([`RootChecks::standalone_path`]), so a reference to an object
    /// neither holds is `invalid_ref`, as in any workspace. `text`, when
    /// given, is `uri`'s text (an `opentide/analyze` request's), in place of
    /// an open document's. `None` when `uri` names no family.
    // unproved(pending #5284)
    fn standalone_findings(&self, uri: &str, text: Option<&str>) -> Option<Checked> {
        let root = PathBuf::from(VIRTUAL_ROOT);
        let mut buffers = self.buffers(None);
        let mut standalone: BTreeMap<&str, &str> = self
            .docs
            .iter()
            .filter(|(u, d)| {
                d.root.is_none()
                    && d.language == LanguageId::TideYaml
                    && objects_root(&workspace_path(&uri_to_path(u))).is_none()
            })
            .map(|(u, d)| (u.as_str(), d.text.as_str()))
            .collect();
        if let Some(text) = text {
            standalone.insert(uri, text);
        }
        for u in standalone.keys() {
            buffers.files.remove(&workspace_path(&uri_to_path(u)));
        }
        let mut loose = self.loose_checks.borrow_mut();
        let checks = loose.entry(root.clone()).or_default();
        let placed: Vec<(&str, PathBuf, &str)> = standalone
            .into_iter()
            .filter_map(|(u, text)| {
                let path = checks.standalone_path(&root, &buffers, u, text)?;
                Some((u, path, text))
            })
            .collect();
        let this = placed.iter().find(|(u, _, _)| *u == uri)?.1.clone();
        let mut files: Vec<PathBuf> = Vec::new();
        for (_, path, text) in placed {
            files.push(checks.resolve(&path));
            buffers.files.insert(path, text.to_string());
        }
        // Not cached by generation: an `opentide/analyze` text changes
        // without one. These documents are few, and their workspace small.
        let found = match checks.workspace(&root, buffers) {
            Some(workspace) => Arc::new(validate_files(workspace, &files)),
            None => Findings::default(),
        };
        let key = checks.resolve(&this);
        Some(Checked {
            found,
            levels: checks.levels(Some(std::slice::from_ref(&key))),
            key,
            failure: checks.failure.clone(),
        })
    }

    /// `validate`'s findings on the Tide text of an `opentide/analyze`
    /// request for `uri`, placed in `text`, then the engine's `analysis` of
    /// it: an open document's, when the text is the document's; a text
    /// outside every root and `objects/` folder, checked on its own
    /// ([`Self::standalone_findings`]); none for another text of a workspace.
    // unproved(pending #5284)
    pub(crate) fn analyze_findings(
        &self,
        uri: &str,
        text: &str,
        analysis: &[opentide_core::Diagnostic],
    ) -> Vec<opentide_core::Diagnostic> {
        if let Some(doc) = self.docs.get(uri) {
            return if doc.language == LanguageId::TideYaml && doc.text == text {
                self.object_findings(uri, doc, analysis)
            } else {
                self.query_findings(doc.root, analysis)
            };
        }
        let path = workspace_path(&uri_to_path(uri));
        let root = self.root_for(&path.display().to_string());
        if root.is_some() || objects_root(&path).is_some() {
            return self.query_findings(root, analysis);
        }
        match self.standalone_findings(uri, Some(text)) {
            Some(checked) => checked.diagnostics(text, analysis),
            None => self.query_findings(None, analysis),
        }
    }

    /// What `validate` reports on every object of root `root`, or `None`
    /// when `may_stop` and the run stopped for the messages behind the pull
    /// ([`should_yield`](Self::should_yield)): it goes on from there later.
    fn findings_of_every_object(&self, root: usize, may_stop: bool) -> Option<Findings> {
        let r = self.roots.get(root)?;
        let (generation, epoch) = self.state_key();
        let buffers = self.buffers(Some(root));
        let _span = crate::timing::Span::new("workspace/diagnostic: findings of every object");
        let should_stop = || self.should_yield();
        let stop = may_stop.then_some(&should_stop as &dyn Fn() -> bool);
        r.checks
            .borrow_mut()
            .all_findings_until(&r.path, buffers, generation, epoch, stop)
    }

    /// What a workspace pull reports for each closed object file of `root`
    /// (the files the editor has not open): the workspace's findings and the
    /// engine's analysis, built into an entry by `build`. An entry is kept
    /// with its file, for the epoch and the stamp of the findings it was made
    /// from, and used again while both are the same: the pull repeats every
    /// two seconds, and an edit changes the findings of one file.
    ///
    /// `only` names one file (its [`path_key`]): the entry of that file alone,
    /// made as the pull of the whole workspace makes it (a document pull of a
    /// file the editor has not opened), and no deployment state shard's.
    ///
    /// `ready` is given the entries of each batch of files once they are
    /// made: a file's is then what the whole pull says of it.
    // unproved(pending #5284)
    pub(crate) fn closed_entries(
        &self,
        root: usize,
        open: &BTreeSet<String>,
        host: &dyn WorkspaceHost,
        build: &dyn Fn(&str, Vec<opentide_core::Diagnostic>) -> Option<ReportEntry>,
        only: Option<&str>,
        ready: &mut dyn FnMut(&[ReportEntry]),
    ) -> Vec<ReportEntry> {
        /// Files between two looks at the input: a few milliseconds' work.
        const BATCH: usize = 64;
        let Some(r) = self.roots.get(root) else {
            return Vec::new();
        };
        let (_, epoch) = self.state_key();
        let found = self.findings_of_every_object(root, only.is_none());
        let Some(found) = found else {
            // Stopped between two objects: the messages behind the pull go
            // first, and it goes on from what was checked.
            return Vec::new();
        };
        // A client that does not watch files is not told what changed on
        // disk: nothing is kept for it.
        // Nor is anything where a rule's levels follow its objective: a change
        // to one would leave the other's entry as it was.
        let keeps = self.caps.watch_files && !r.follows_objectives();
        let levels: std::cell::OnceCell<Levels> = std::cell::OnceCell::new();
        // Named once for the index and the analyses, when either needs them.
        let held: std::cell::OnceCell<Arc<Parses>> = std::cell::OnceCell::new();
        let parses = || {
            Arc::clone(held.get_or_init(|| {
                r.checks
                    .try_borrow()
                    .map(|checks| Arc::new(checks.parses_under(&r.path)))
                    .unwrap_or_default()
            }))
        };
        let disk = r.disk.borrow();
        let _span = crate::timing::Span::new("workspace/diagnostic: files");
        // The entries of the last complete pull, when nothing they read
        // changed since: no file is visited (#2502).
        let memo = (keeps && only.is_none())
            .then(|| self.closed_memo_entries(r, &disk, epoch, open))
            .flatten();
        let reused = memo.is_some();
        let mut entries = memo.unwrap_or_default();
        let files = if reused {
            None
        } else {
            Some(disk.index_pending(&parses))
        };
        let files: Vec<(&String, &DiskFile)> = files.into_iter().flatten().collect();
        let shared = std::cell::OnceCell::new();
        'files: for batch in files.chunks(BATCH) {
            if only.is_none() {
                self.analyse_closed(&disk, batch, epoch, open, &parses, &|| {
                    Arc::clone(shared.get_or_init(|| Arc::new(ClosedHost::of(host))))
                });
            }
            let made = entries.len();
            for (_, file) in batch {
                self.files_visited.set(self.files_visited.get() + 1);
                // A workspace pull may stop before any file, and go on later
                // from what is kept (the findings of every object, each file's
                // analysis); a document's own pull (`only`) never stops.
                if only.is_none() && self.should_yield() {
                    break 'files;
                }
                let Some(object) = file.entry() else {
                    continue;
                };
                let path = object.path.as_str();
                if open.contains(&path_key(path)) || only.is_some_and(|only| path_key(path) != only)
                {
                    continue;
                }
                let key = file.leads_to(path, r);
                let stamp = r
                    .checks
                    .try_borrow()
                    .map_or(0, |checks| checks.stamp_of(key));
                let kept = keeps.then(|| file.kept_entry(epoch, stamp)).flatten();
                if let Some(entry) = kept {
                    entries.push(entry);
                    continue;
                }
                let analysis = self.closed_analysis(root, path, &file.text, host);
                let levels = levels.get_or_init(|| r.object_levels());
                let diagnostics =
                    object_diagnostics(&file.text, found.get(key), &analysis, levels, Some(key));
                // A duplicate's finding points at the other file's lines: not kept.
                let stable = !diagnostics
                    .iter()
                    .any(|d| d.code == opentide_analysis::codes::DUPLICATE_ID);
                let Some(entry) = build(path, diagnostics) else {
                    continue;
                };
                if keeps && stable {
                    file.keep_entry(epoch, stamp, &entry);
                }
                entries.push(entry);
            }
            ready(entries.get(made..).unwrap_or_default());
        }
        if keeps && only.is_none() && !reused && !self.has_yielded() {
            Self::remember_closed(r, &disk, epoch, open, &entries);
        }
        drop(disk);
        if only.is_some() {
            return entries;
        }
        // The deployment state shards `validate` reports on (#1750): no
        // object file holds their findings, so each shard with some has an
        // entry of its own.
        for (path, diagnostics) in self.shard_findings(r, &found) {
            if open.contains(&path_key(&path)) {
                continue;
            }
            if let Some(entry) = build(&path, diagnostics) {
                entries.push(entry);
            }
        }
        entries
    }

    /// Makes and keeps the analysis of each closed file of `files` that has
    /// none for `epoch`, on every core and from the workspace's parse of it
    /// (`parses`): after a start, or a change of the configuration, most of
    /// what a workspace pull costs. None when the pull is to yield. A client
    /// that does not watch files has nothing kept for it: its files are
    /// analysed as the pull visits them.
    fn analyse_closed(
        &self,
        disk: &DiskObjects,
        files: &[(&String, &DiskFile)],
        epoch: u64,
        open: &BTreeSet<String>,
        parses: &dyn Fn() -> Arc<Parses>,
        host: &dyn Fn() -> Arc<ClosedHost>,
    ) {
        if !self.caps.watch_files {
            return;
        }
        let pending: Vec<&(&String, &DiskFile)> = files
            .iter()
            .filter(|(_, file)| {
                file.entry()
                    .is_some_and(|object| !open.contains(&path_key(&object.path)))
                    && file.cached_analysis(epoch).is_none()
            })
            .collect();
        if pending.is_empty() || self.should_yield() {
            return;
        }
        let host = host();
        let parses = parses();
        pending.par_iter().for_each(|(key, file)| {
            let document = file.parse_of(parses.get(*key), &disk.parsed_here);
            let found = tide_diagnostics(&*host, &file.text, document.map(Arc::as_ref));
            file.keep_analysis(epoch, Arc::new(found));
        });
        let analysed = u64::try_from(pending.len()).unwrap_or(u64::MAX);
        self.closed_analyses
            .set(self.closed_analyses.get().saturating_add(analysed));
    }

    /// Keep `entries`, a complete pull's closed files, with what they were
    /// made from ([`closed_memo_entries`](Self::closed_memo_entries)). Not
    /// ones with a duplicate, whose finding points at the other file's lines:
    /// a key in that file, open, moves them.
    fn remember_closed(
        r: &Root,
        disk: &DiskObjects,
        epoch: u64,
        open: &BTreeSet<String>,
        entries: &[ReportEntry],
    ) {
        let duplicate =
            lsp_types::NumberOrString::String(opentide_analysis::codes::DUPLICATE_ID.to_owned());
        let points_elsewhere = entries
            .iter()
            .flat_map(|entry| &entry.2)
            .any(|found| found.code.as_ref() == Some(&duplicate));
        *r.closed_memo.borrow_mut() = (!points_elsewhere).then(|| ClosedMemo {
            epoch,
            disk: disk.generation,
            open: open.clone(),
            revision: r
                .checks
                .try_borrow()
                .map_or((0, 0), |checks| checks.revision()),
            entries: entries.to_vec(),
        });
    }

    /// The entries of `r`'s last complete pull of the closed files, when what
    /// they were made from is as it was: the same environment (`epoch`), files
    /// on disk and open documents, and no findings changed since but those of
    /// open documents (a keystroke changes nobody else's, or their stamps
    /// would say so).
    fn closed_memo_entries(
        &self,
        r: &Root,
        disk: &DiskObjects,
        epoch: u64,
        open: &BTreeSet<String>,
    ) -> Option<Vec<ReportEntry>> {
        let memo = r.closed_memo.borrow();
        let memo = memo.as_ref()?;
        if memo.epoch != epoch || memo.disk != disk.generation || memo.open != *open {
            return None;
        }
        let checks = r.checks.try_borrow().ok()?;
        let changed = checks.changed_since(memo.revision)?;
        // The workspace names a file under the root's resolved folder
        // (`/private/var/…` for the editor's `/var/…` on macOS, the long name
        // for an 8.3 one such as `RUNNER~1` on Windows), the editor under the
        // root's own: compared under the editor's, as `open` is.
        let resolved = checks.resolve(&r.path);
        changed
            .iter()
            .all(|file| {
                let named = file
                    .strip_prefix(&resolved)
                    .map_or_else(|_| file.to_path_buf(), |relative| r.path.join(relative));
                open.contains(&path_key(&named.to_string_lossy()))
            })
            .then(|| memo.entries.clone())
    }

    /// The `deployment_state_*` findings of each shard of the root `r` that
    /// has some, in `found` (the root's findings of every object), placed
    /// in the shard's text: by the shard's path as the editor names it
    /// (under the root's own path), in the order of the paths.
    fn shard_findings(
        &self,
        r: &Root,
        found: &crate::checks::Findings,
    ) -> Vec<(String, Vec<opentide_core::Diagnostic>)> {
        let Ok(checks) = r.checks.try_borrow() else {
            return Vec::new();
        };
        let resolved = checks.resolve(&r.path);
        let states = resolved.join(".opentide").join("states");
        let mut shards: Vec<(String, Vec<opentide_core::Diagnostic>)> = found
            .iter()
            .filter(|(key, findings)| key.starts_with(&states) && !findings.is_empty())
            .map(|(key, findings)| {
                let path = key
                    .strip_prefix(&resolved)
                    .map_or_else(|_| key.clone(), |relative| r.path.join(relative));
                let text = checks.read_text(key).unwrap_or_default();
                let diagnostics = engine_diagnostics(&text, Some(findings));
                (path.display().to_string(), diagnostics)
            })
            .collect();
        shards.sort_by(|a, b| a.0.cmp(&b.0));
        shards
    }

    /// The `deployment_state_*` findings of the shard at `path` (a document
    /// pull for a shard the editor has open), `None` for a file that is not a
    /// shard of a root.
    pub(crate) fn shard_diagnostics(&self, path: &str) -> Option<Vec<opentide_core::Diagnostic>> {
        if !crate::checks::is_state_shard(&path.replace('\\', "/")) {
            return None;
        }
        let index = self.root_for(path)?;
        let r = self.roots.get(index)?;
        let (generation, epoch) = self.state_key();
        let found = {
            let buffers = self.buffers(Some(index));
            r.checks
                .borrow_mut()
                .all_findings(&r.path, buffers, generation, epoch)
        };
        let key = path_key(path);
        Some(
            self.shard_findings(r, &found)
                .into_iter()
                .find(|(shard, _)| path_key(shard) == key)
                .map(|(_, diagnostics)| diagnostics)
                .unwrap_or_default(),
        )
    }

    /// How many object files on disk the editor's index holds an entry
    /// for, over every root: none until a request reads the index.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub(crate) fn editor_indexed(&self) -> usize {
        self.roots
            .iter()
            .map(|r| {
                r.disk
                    .borrow()
                    .files
                    .values()
                    .filter(|file| file.indexed.get().is_some())
                    .count()
            })
            .sum()
    }

    /// How many object files on disk the editor's index parsed itself,
    /// over every root, rather than reading the workspace's parse (#926).
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub(crate) fn editor_parsed(&self) -> usize {
        self.roots
            .iter()
            .map(|r| r.disk.borrow().parsed_here.load(Ordering::Relaxed))
            .sum()
    }

    /// What the roots' workspaces read, parsed and resolved, summed.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub(crate) fn workspace_stats(&self) -> opentide_workspace::Stats {
        let mut sum = opentide_workspace::Stats::default();
        for r in &self.roots {
            if let Some(stats) = r.checks.borrow().stats() {
                sum.file_reads += stats.file_reads;
                sum.parses += stats.parses;
                sum.config_resolutions += stats.config_resolutions;
                sum.config_files_read += stats.config_files_read;
            }
        }
        sum
    }

    /// What each root's workspace has loaded, by root (the debug `__stats`).
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub(crate) fn workspace_stats_by_root(&self) -> Vec<opentide_workspace::Stats> {
        self.roots
            .iter()
            .map(|r| r.checks.borrow().stats().unwrap_or_default())
            .collect()
    }

    /// How many times the roots' objects were all checked, and how many
    /// times only the files that changed were, summed.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub(crate) fn validation_runs(&self) -> (u64, u64) {
        self.roots
            .iter()
            .map(|r| r.checks.borrow().validations)
            .fold((0, 0), |sum, (full, partial)| {
                (sum.0 + full, sum.1 + partial)
            })
    }

    /// How many times a run over every object stopped for the messages
    /// behind it, summed over the roots.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub(crate) fn validate_stops(&self) -> u64 {
        self.roots
            .iter()
            .map(|r| r.checks.borrow().validate_stops)
            .sum()
    }

    /// The files the editor and the host hold for a root's workspace: the
    /// open documents of the root, and every file a host with no filesystem
    /// supplied.
    // unproved(pending #5284)
    pub(crate) fn buffers(&self, root: Option<usize>) -> Buffers {
        let mut files: BTreeMap<PathBuf, String> = self
            .supplied
            .files
            .values()
            .filter(|(path, ..)| !path.starts_with("opentide-object:"))
            .map(|(path, text, ..)| (workspace_path(path), text.clone()))
            .collect();
        for (uri, d) in &self.docs {
            if d.root == root && matches!(d.language, LanguageId::TideYaml | LanguageId::Config) {
                files.insert(workspace_path(&uri_to_path(uri)), d.text.clone());
            }
        }
        // Objects the host knows by their metadata alone, unless a file
        // holds them: the workspace reads each as a file of its family.
        // Only a host can supply one: the index is not read for none.
        let supplies_stubs = self
            .supplied
            .files
            .values()
            .any(|(path, ..)| path.starts_with("opentide-object:"));
        let index = if supplies_stubs {
            self.host(root).indexed_objects().unwrap_or_default()
        } else {
            Arc::default()
        };
        let mut stubs: Vec<Stub> = index
            .iter()
            .filter(|o| o.path.starts_with("opentide-object:"))
            .map(|o| Stub {
                family: o.object_type.clone(),
                uuid: o.uuid.clone(),
                schema: o.schema.clone(),
                name: o.name.clone(),
            })
            .collect();
        stubs.sort_by(|a, b| a.uuid.cmp(&b.uuid));
        Buffers {
            files,
            stubs,
            visibility: self.supplied.visibility.is_some(),
        }
    }

    /// What opentide-schema's configuration checks report on an open
    /// configuration buffer, placed on its keys.
    fn configuration_findings(&self, uri: &str, doc: &Document) -> Vec<opentide_core::Diagnostic> {
        let path = uri_to_path(uri);
        let open: Vec<(String, String)> = self
            .docs
            .iter()
            .filter(|(u, d)| u.as_str() != uri && d.language == LanguageId::Config)
            .map(|(u, d)| (uri_to_path(u), d.text.clone()))
            .collect();
        let read = |file: &Path| -> Option<String> {
            let key = path_key(&file.display().to_string());
            opentide_workspace::read_bounded(file)
                .ok()
                .map(|bytes| String::from_utf8_lossy(&bytes).into_owned())
                .or_else(|| {
                    self.supplied
                        .files
                        .get(&key)
                        .map(|(_, text, ..)| text.clone())
                })
                .map(|text| opentide_core::strip_bom(&text).to_string())
        };
        let is_dir = |dir: &Path| -> bool {
            dir.is_dir() || {
                let prefix = format!("{}/", path_key(&dir.display().to_string()));
                self.supplied
                    .files
                    .keys()
                    .any(|key| key.starts_with(&prefix))
            }
        };
        // `drift.toml` is read by the host's drift policy check, which reports
        // a syntax error as `drift_policy_invalid`: the generic configuration
        // check would add a `config_parse` for the same fault.
        let mut issues = if crate::drift_config::reads_it(&path) {
            Vec::new()
        } else {
            configuration_issues(&path, &doc.text, &open, &read, &is_dir)
        };
        // The tenants' policies against their snapshots (#3453).
        if opentide_analysis::sysdig_setup::is_sysdig_configuration(&path) {
            issues.extend(opentide_analysis::sysdig_setup::issues(
                &doc.text,
                &self.sysdig_policies(doc.root),
            ));
        }
        let mut placed = place_configuration_issues(&doc.text, issues);
        // What `validate` reports on `exclusions.toml` against the rules.
        if crate::exclusions::is_exclusions_file(&path) {
            placed.extend(self.exclusion_file_findings(doc.root, &path, &doc.text));
        }
        // An organisation's Falco macros and lists, the `[[macros]]` and
        // `[[lists]]` of `sysdig.toml`, read by the workspace's parser,
        // against the tenants the same file configures (#3493, #3560).
        if crate::falco_config::is_falco_configuration(&path) {
            placed.extend(self.falco_findings(doc.root, &doc.text));
        }
        // An organisation's Splunk search macros, the `[[macros]]` of
        // `splunk.toml`, against the tenants the same file configures (#3554).
        if crate::splunk_config::is_splunk_configuration(&path) {
            placed.extend(crate::splunk_config::diagnostics(&doc.text));
        }
        // The drift policy, read by the host's check (`drift_policy_invalid`).
        if crate::drift_config::is_drift_configuration(&path) {
            placed.extend(crate::drift_config::diagnostics(&doc.text));
        }
        placed
    }

    /// The deepest root whose folder holds `path`, if one does: unlike
    /// [`root_for`](Self::root_for), no fallback to the first.
    pub(crate) fn owning_root(&self, path: &str) -> Option<usize> {
        let path = Path::new(path);
        self.roots
            .iter()
            .enumerate()
            .filter(|(_, r)| path.starts_with(&r.path))
            .max_by_key(|(_, r)| r.path.components().count())
            .map(|(i, _)| i)
    }

    /// The root whose own `.opentide/configurations/` holds the file at
    /// `path`: unlike [`root_for`](Self::root_for), none when no root does.
    pub(crate) fn own_configuration_root(&self, path: &str) -> Option<usize> {
        self.owning_root(path).filter(|&index| {
            Path::new(path).starts_with(
                self.roots[index]
                    .path
                    .join(".opentide")
                    .join("configurations"),
            )
        })
    }

    /// The root a file belongs to: the deepest workspace folder holding it,
    /// else a root found around it, else the first folder.
    pub(crate) fn root_for(&self, path: &str) -> Option<usize> {
        let path = Path::new(path);
        let best = self
            .roots
            .iter()
            .enumerate()
            .filter(|(_, r)| path.starts_with(&r.path))
            .max_by_key(|(_, r)| r.path.components().count())
            .map(|(i, _)| i);
        best.or(if self.roots.is_empty() { None } else { Some(0) })
    }

    /// The root whose folder holds `path`: [`Session::root_for`] answers the
    /// first root for a path under none of them, which an open document
    /// outside every folder is served under, and a file nobody opened is not.
    pub(crate) fn root_containing(&self, path: &str) -> Option<usize> {
        let index = self.root_for(path)?;
        let root = self.roots.get(index)?;
        Path::new(path).starts_with(&root.path).then_some(index)
    }

    /// Make sure a root exists for a document opened outside every
    /// workspace folder: its `.opentide/` or `objects/` ancestor
    /// ([`workspace_root`]).
    pub(crate) fn discover_root(&mut self, path: &str) {
        if self.add_found_root(path) {
            self.reassign_roots();
        }
    }

    /// Add the root found around a document outside every root, if there is
    /// one. Whether a root was added.
    fn add_found_root(&mut self, path: &str) -> bool {
        let inside = self
            .roots
            .iter()
            .any(|r| Path::new(path).starts_with(&r.path));
        if inside || !path.starts_with(['/', '\\']) && path.as_bytes().get(1) != Some(&b':') {
            return false;
        }
        match workspace_root(Path::new(path)) {
            Some(found) => {
                self.roots.push(Root::new(found));
                true
            }
            None => false,
        }
    }

    /// The workspace folders changed: each document's root is found again.
    pub(crate) fn set_folders(&mut self, folders: Vec<PathBuf>) {
        let mut roots: Vec<Root> = Vec::new();
        let mut old: Vec<(bool, Root)> = std::mem::take(&mut self.roots)
            .into_iter()
            .enumerate()
            .map(|(i, r)| (i < self.folders, r))
            .collect();
        for path in &folders {
            match old.iter().position(|(_, r)| &r.path == path) {
                Some(i) => roots.push(old.remove(i).1),
                None => roots.push(Root::new(path.clone())),
            }
        }
        self.folders = roots.len();
        // Roots found around documents stay while no folder holds them; a
        // folder that was removed goes.
        roots.extend(
            old.into_iter()
                .filter(|(folder, r)| !folder && !folders.iter().any(|f| r.path.starts_with(f)))
                .map(|(_, r)| r),
        );
        self.roots = roots;
        // The roots' places changed.
        self.held_fields.borrow_mut().clear();
        // A document of a folder that went is outside every folder now: its
        // root is found around it, as when it is opened there.
        let mut paths: Vec<String> = self.docs.keys().map(|uri| uri_to_path(uri)).collect();
        paths.sort();
        for path in paths {
            self.add_found_root(&path);
        }
        self.reassign_roots();
        // Each folder's workspace starts loading now, while the editor's
        // index is read; a host that supplies the files has them read with
        // the workspace instead.
        #[cfg(not(any(target_family = "wasm", fuzzing)))]
        if self.supplied.files.is_empty() {
            for r in &self.roots[..self.folders] {
                let mut checks = r.checks.borrow_mut();
                checks.unwatched = !self.caps.watch_files;
                checks.prefetch(&r.path);
            }
        }
    }

    fn reassign_roots(&mut self) {
        let assigned: Vec<(String, Option<usize>)> = self
            .docs
            .keys()
            .map(|uri| (uri.clone(), self.root_for(&uri_to_path(uri))))
            .collect();
        for (uri, root) in assigned {
            if let Some(doc) = self.docs.get_mut(&uri) {
                doc.root = root;
            }
        }
        for r in &self.roots {
            r.drop_index();
        }
        self.loose_index.borrow_mut().take();
        self.loose_catalog.dirty.set(true);
        self.reactivate();
        if !self.docs.is_empty() {
            self.mark_all();
        }
    }

    /// What the engine's analysis finds in the object file at `path` of
    /// `root`, which `text` is the text of: made once for each file text and
    /// [`env_epoch`](Self::env_epoch), then read from the file's entry (a
    /// workspace pull asks for every closed file every two seconds).
    pub(crate) fn closed_analysis(
        &self,
        root: usize,
        path: &str,
        text: &str,
        host: &dyn opentide_analysis::WorkspaceHost,
    ) -> Arc<Vec<opentide_core::Diagnostic>> {
        let epoch = self.env_epoch.get();
        let key = path_key(path);
        // A client that does not watch files is not told what changed on
        // disk (the configuration, the Elastic tenants an analysis reads):
        // nothing is kept for it.
        let keeps = self.caps.watch_files;
        let cached = self.roots.get(root).filter(|_| keeps).and_then(|r| {
            r.disk
                .borrow()
                .files
                .get(&key)
                .filter(|file| file.text == text)
                .and_then(|file| file.cached_analysis(epoch))
        });
        if let Some(found) = cached {
            return found;
        }
        self.closed_analyses.set(self.closed_analyses.get() + 1);
        let found = Arc::new(tide_diagnostics(host, text, None));
        if keeps
            && let Some(r) = self.roots.get(root)
            && let Some(file) = r.disk.borrow().files.get(&key).filter(|f| f.text == text)
        {
            file.keep_analysis(epoch, Arc::clone(&found));
        }
        found
    }

    /// The root holding an object file, by its path.
    pub(crate) fn object_root(&self, path: &str) -> Option<usize> {
        self.roots.iter().position(|r| r.holds_object(path))
    }

    /// The root whose `objects/` holds the folder at `path` ([`Root::holds_folder`]).
    pub(crate) fn folder_root(&self, path: &str) -> Option<usize> {
        self.roots.iter().position(|r| r.holds_folder(path))
    }

    /// The policies of each Sysdig tenant that has a snapshot under `root`
    /// (`opentide sync sysdig`), sorted by tenant; none without a root. A
    /// snapshot that cannot be read is left out, and logged once per epoch.
    pub(crate) fn sysdig_policies(&self, root: Option<usize>) -> Arc<[SysdigTenantPolicies]> {
        let epoch = self.env_epoch.get();
        let held = {
            let cache = self.sysdig_cache.borrow();
            cache
                .get(&root)
                .filter(|cached| cached.epoch == epoch)
                .map(|cached| Arc::clone(&cached.snapshots))
        };
        let snapshots = held.unwrap_or_else(|| self.read_sysdig_snapshots(root));
        if snapshots.is_empty() {
            return snapshots;
        }
        // The tenants' own lists (`[[tenants.setup.policies]]` of
        // `sysdig.toml`, as the editor has it), which a rule that names no
        // policies joins by type: read each call, renewed on a change only.
        let listed = self
            .sysdig_configuration(root)
            .map(|text| opentide_analysis::sysdig_setup::listed_policy_ids(&text));
        let mut cache = self.sysdig_cache.borrow_mut();
        if let Some(cached) = cache.get(&root)
            && cached.epoch == epoch
            && cached.listed == listed
        {
            return Arc::clone(&cached.merged);
        }
        let merged: Arc<[SysdigTenantPolicies]> = snapshots
            .iter()
            .map(|tenant| SysdigTenantPolicies {
                listed: listed.as_ref().map(|read| {
                    read.iter()
                        .find(|(name, _)| *name == tenant.tenant)
                        .map(|(_, ids)| ids.clone())
                        .unwrap_or_default()
                }),
                ..tenant.clone()
            })
            .collect();
        cache.insert(
            root,
            SysdigCached {
                epoch,
                snapshots,
                listed,
                merged: Arc::clone(&merged),
            },
        );
        merged
    }

    /// The policies of each Sysdig tenant that has a snapshot under `root`
    /// (`opentide sync sysdig`), sorted by tenant, read from disk; none
    /// without a root. A snapshot that cannot be read is left out, and
    /// logged once per epoch.
    fn read_sysdig_snapshots(&self, root: Option<usize>) -> Arc<[SysdigTenantPolicies]> {
        match root.and_then(|root| self.roots.get(root)) {
            None => Arc::from([]),
            Some(r) => {
                use opentide_workspace::catalogs::sysdig;
                let fs = opentide_workspace::OsFs;
                sysdig::tenants(&fs, &r.path)
                    .into_iter()
                    .filter_map(|tenant| match sysdig::policies(&fs, &r.path, &tenant) {
                        Ok(Some(policies)) => Some(SysdigTenantPolicies {
                            tenant,
                            policies: policies
                                .into_iter()
                                .map(|policy| SysdigPolicy {
                                    id: policy.id,
                                    name: policy.name,
                                    kind: policy.kind,
                                    enabled: policy.enabled,
                                    managed: policy.managed,
                                })
                                .collect(),
                            listed: None,
                        }),
                        Ok(None) => None,
                        Err(error) => {
                            self.log_warning(&format!(
                                "Sysdig snapshot of {tenant} not read: {error}"
                            ));
                            None
                        }
                    })
                    .collect()
            }
        }
    }

    /// `.opentide/configurations/platforms/sysdig.toml` of a root, from the
    /// editor when it is open, else from disk.
    fn sysdig_configuration(&self, root: Option<usize>) -> Option<String> {
        let r = self.roots.get(root?)?;
        let path = r
            .path
            .join(".opentide/configurations")
            .join(opentide_analysis::sysdig_setup::SYSDIG_CONFIGURATION)
            .display()
            .to_string();
        if let Some(doc) = self.open_at(&path_key(&path)) {
            return Some(doc.text.clone());
        }
        read_text(&path).ok()
    }

    /// `.opentide/configurations/platforms/elastic.toml` of a root, from the
    /// editor when it is open, else from disk: its tenants decide the stack
    /// Elastic queries are checked against.
    pub(crate) fn elastic_configuration(&self, root: Option<usize>) -> Option<(String, String)> {
        let r = self.roots.get(root?)?;
        let path = r
            .path
            .join(opentide_analysis::ELASTIC_CONFIGURATION)
            .display()
            .to_string();
        if let Some(doc) = self.open_at(&path_key(&path)) {
            return Some((path, doc.text.clone()));
        }
        read_text(&path).ok().map(|text| (path, text))
    }

    /// The report entries of the root's Falco files when the editor has not
    /// opened them, for a pull of the workspace (`only` `None`) or of one
    /// file (`only`, a [`path_key`]): the findings of the `[[macros]]` and
    /// `[[lists]]` of `platforms/sysdig.toml` as it is on disk, and
    /// `sysdig_falco_file_moved` for a `platforms/sysdig-falco.toml` that is
    /// still there (#3560), which is never read. None for a file that is not
    /// there, is open, or is not the one asked for.
    pub(crate) fn closed_falco_entries(
        &self,
        root: usize,
        open: &BTreeSet<String>,
        build: &dyn Fn(&str, Vec<opentide_core::Diagnostic>) -> Option<ReportEntry>,
        only: Option<&str>,
    ) -> Vec<ReportEntry> {
        let Some(r) = self.roots.get(root) else {
            return Vec::new();
        };
        let path_of = |relative: &str| r.path.join(relative).display().to_string();
        let wanted = |path: &str| {
            let key = path_key(path);
            !open.contains(&key) && only.is_none_or(|only| only == key)
        };
        let mut entries = Vec::new();
        let path = path_of(opentide_workspace::sysdig_falco::FILE);
        if wanted(&path)
            && let Ok(text) = read_text(&path)
        {
            let text = opentide_core::strip_bom(&text);
            entries.extend(build(&path, self.falco_findings(Some(root), text)));
        }
        let splunk = path_of(opentide_workspace::splunk_macros::FILE);
        if wanted(&splunk)
            && let Ok(text) = read_text(&splunk)
        {
            let text = opentide_core::strip_bom(&text);
            entries.extend(build(&splunk, crate::splunk_config::diagnostics(text)));
        }
        let moved = path_of(opentide_workspace::sysdig_falco::MOVED_FILE);
        if wanted(&moved) && Path::new(&moved).is_file() {
            entries.extend(build(&moved, crate::falco_config::moved_diagnostics()));
        }
        entries
    }

    /// The findings of the `[[macros]]` and `[[lists]]` of `sysdig.toml`'s
    /// `text`, in the root `root`: the parser's and the engine's, against the
    /// tenants the same text configures and their snapshots.
    pub(crate) fn falco_findings(
        &self,
        root: Option<usize>,
        text: &str,
    ) -> Vec<opentide_core::Diagnostic> {
        let snapshots = root
            .and_then(|root| self.roots.get(root))
            .and_then(|root| root.sysdig_tenants(|message| self.log_warning(message)));
        crate::falco_config::diagnostics(text, snapshots.as_deref())
    }

    /// The language of a document, or `None` for a document this server does
    /// not read. A TOML file under `.opentide/configurations/` is
    /// `opentide-config` whatever id the client reports; any other `.toml`
    /// (`Cargo.toml`) is not read, and `opentide-config` is only those files.
    pub(crate) fn language_for(&self, uri: &str, reported: Option<&str>) -> Option<LanguageId> {
        let path = uri_to_path(uri);
        if is_configuration_path(&path.replace('\\', "/")) {
            return Some(LanguageId::Config);
        }
        match reported.and_then(LanguageId::parse) {
            Some(LanguageId::Config) => return None,
            Some(id) => return Some(id),
            None => {}
        }
        if path.to_ascii_lowercase().ends_with(".toml") {
            return None;
        }
        Some(
            uri.rsplit_once('.')
                .and_then(|(_, ext)| LanguageId::from_extension(ext))
                .unwrap_or(LanguageId::TideYaml),
        )
    }

    /// Whether a document that [`language_for`](Self::language_for) calls Tide
    /// YAML is one. Editors send any YAML as `yaml` (CI workflows,
    /// `.pre-commit-config.yaml`): only an `opentide-yaml` id, a file under an
    /// `objects/` folder, or a document that names a Tide schema
    /// (`schema: rule::1.0` under `metadata`) is analysed. The last case keeps
    /// object folders that `paths.toml` moves elsewhere.
    pub(crate) fn reads_as_tide(&self, uri: &str, reported: Option<&str>, text: &str) -> bool {
        if matches!(reported, Some("opentide-yaml" | "tide" | "tide-yaml")) {
            return true;
        }
        let path = uri_to_path(uri).replace('\\', "/");
        if path.split('/').any(|segment| segment == "objects") {
            return true;
        }
        names_tide_schema(text)
    }

    /// The language an opened document is analysed in, or `None` for one this
    /// server does not read: [`language_for`](Self::language_for)'s, except
    /// that a YAML document that does not read as Tide
    /// ([`reads_as_tide`](Self::reads_as_tide)) and reads as Sigma
    /// ([`names_sigma`]) is Sigma, under the standard dialect (sigma-1.0). An
    /// editor id of `sigma`, or a `.sigma` file, is Sigma already, and a Tide
    /// object is never taken for one: it is read as Tide first.
    pub(crate) fn document_language(
        &self,
        uri: &str,
        reported: Option<&str>,
        text: &str,
    ) -> Option<LanguageId> {
        let language = self.language_for(uri, reported)?;
        if language != LanguageId::TideYaml || self.reads_as_tide(uri, reported, text) {
            return Some(language);
        }
        // Some other YAML (`.github/workflows/ci.yml`) is not read, unless it
        // is a Sigma document.
        names_sigma(text).then_some(LanguageId::Sigma)
    }

    /// The document's diagnostics changed: publish them with the batch.
    pub(crate) fn mark(&self, uri: &str) {
        self.pending.borrow_mut().insert(uri.to_string());
    }

    /// Every open document's diagnostics may have changed, through what the
    /// server reads beyond them (`visibility.toml`, configuration, a file on
    /// disk, a root): a client that pulls is told to pull again, and its
    /// semantic tokens, inlay hints and lenses to refresh.
    pub(crate) fn mark_all(&self) {
        self.everything.set(true);
    }

    /// Every open Tide document's diagnostics may have changed through an
    /// edit of another (an object they reference). A client
    /// that pulls already pulls them again: LSP has it do so after an edit
    /// when diagnostics have `interFileDependencies`.
    pub(crate) fn mark_open(&self) {
        self.open_documents.set(true);
    }

    /// A pull was answered, or refused, for a document that was not open: its
    /// `didOpen` is to ask the client to pull it again ([`Session::opened`]).
    pub(crate) fn pulled_unopened(&self, uri: &str) {
        self.pulled_unopened.borrow_mut().insert(uri.to_string());
    }

    /// A document was opened: when a pull was answered for it before, the
    /// client is asked to pull again, once.
    pub(crate) fn opened(&self, uri: &str) {
        self.retriggered.borrow_mut().remove(uri);
        if self.pulled_unopened.borrow_mut().remove(uri) {
            self.refresh_pulls.set(true);
        }
    }

    /// Whether a refused pull of `uri` is the first since it was last opened:
    /// the client is asked to retry once, which is the pull that overtook its
    /// `didOpen` being asked again after it.
    pub(crate) fn retrigger_once(&self, uri: &str) -> bool {
        self.retriggered.borrow_mut().insert(uri.to_string())
    }

    /// The open documents changed (one was opened or closed): the next
    /// lookup by path keys them again ([`open_at`](Self::open_at)).
    pub(crate) fn docs_changed(&self) {
        self.doc_paths.borrow_mut().take();
    }

    /// The open document at the path whose [`path_key`] is `key`. Of two
    /// URIs that spell one path, the first in order.
    pub(crate) fn open_at(&self, key: &str) -> Option<&Document> {
        let uri = {
            let mut paths = self.doc_paths.borrow_mut();
            let paths = paths.get_or_insert_with(|| {
                let mut uris: Vec<&String> = self.docs.keys().collect();
                uris.sort();
                let mut paths = HashMap::with_capacity(uris.len());
                for uri in uris {
                    paths
                        .entry(path_key(&uri_to_path(uri)))
                        .or_insert_with(|| uri.clone());
                }
                self.doc_path_keys
                    .set(self.doc_path_keys.get() + self.docs.len() as u64);
                paths
            });
            paths.get(key)?.clone()
        };
        self.docs.get(&uri)
    }

    /// The catalog state of a root (`None`: outside every root).
    fn catalog_state(&self, root: Option<usize>) -> Option<&CatalogState> {
        match root {
            Some(i) => self.roots.get(i).map(|r| &r.catalog),
            None => Some(&self.loose_catalog),
        }
    }

    /// The roots `opentide/catalog` reports: every root, or the documents
    /// outside them when there is none.
    pub(crate) fn catalog_roots(&self) -> Vec<Option<usize>> {
        if self.roots.is_empty() {
            vec![None]
        } else {
            (0..self.roots.len()).map(Some).collect()
        }
    }

    /// A root's index for `opentide/catalog`, remembered as what the client
    /// now knows.
    pub(crate) fn catalog_index(&self, root: Option<usize>) -> Arc<[IndexedObject]> {
        let (index, digest) = self.host(root).indexed();
        if let Some(state) = self.catalog_state(root) {
            state.dirty.set(false);
        }
        self.catalog_sent
            .borrow_mut()
            .digests
            .insert(self.catalog_key(root), digest);
        index
    }

    /// The client asked for every root's catalog: a root that appears is
    /// announced from now on, as one that goes is.
    pub(crate) fn catalog_every_root(&self) {
        self.catalog_sent.borrow_mut().every_root = true;
    }

    /// The `root` of `opentide/catalog` and `opentide/catalogChanged`: the
    /// root's URI, or `null` outside every root.
    pub(crate) fn catalog_root_uri(&self, root: Option<usize>) -> serde_json::Value {
        root.and_then(|i| self.roots.get(i))
            .map_or(serde_json::Value::Null, |r| {
                serde_json::Value::String(crate::uri::path_to_uri(&r.path.display().to_string()))
            })
    }

    /// The key of a root in [`CatalogSent`]: its URI, or `""` outside every
    /// root.
    fn catalog_key(&self, root: Option<usize>) -> String {
        match self.catalog_root_uri(root) {
            serde_json::Value::String(uri) => uri,
            _ => String::new(),
        }
    }

    /// `opentide/catalogChanged {root}` at the end of a batch (#198), once
    /// the client has asked for a catalog:
    ///
    /// - for each root it was told of whose catalog changed: a file saved,
    ///   created or deleted, or an open object's UUID, name or references
    ///   edited;
    /// - for each root it was told of that is gone (a workspace folder
    ///   removed, or the documents outside every root once a root is found);
    /// - for each root that appeared, once it has asked for every root (a
    ///   folder added, or a root found around a document opened outside
    ///   every folder). From then on that root is followed too.
    fn flush_catalog_changes(&self) {
        use crate::handlers::custom::{CatalogChanged, CatalogChangedParams};
        let mut sent = self.catalog_sent.borrow_mut();
        if sent.digests.is_empty() && !sent.every_root {
            return;
        }
        let roots: Vec<(Option<usize>, String)> = self
            .catalog_roots()
            .into_iter()
            .map(|root| (root, self.catalog_key(root)))
            .collect();
        let uri = |key: &str| match key {
            "" => serde_json::Value::Null,
            uri => serde_json::Value::String(uri.to_string()),
        };
        let mut changed: Vec<String> = Vec::new();
        let gone: Vec<String> = sent
            .digests
            .keys()
            .filter(|key| !roots.iter().any(|(_, k)| k == *key))
            .cloned()
            .collect();
        for key in gone {
            sent.digests.remove(&key);
            changed.push(key);
        }
        for (root, key) in roots {
            let Some(state) = self.catalog_state(root) else {
                continue;
            };
            let known = sent.digests.get(&key).copied();
            if known.is_none() && !sent.every_root {
                continue;
            }
            if !state.dirty.replace(false) && known.is_some() {
                continue;
            }
            let (_, digest) = self.host(root).indexed();
            // `host` may have read the disk and dropped the index again.
            state.dirty.set(false);
            if known != Some(digest) {
                sent.digests.insert(key.clone(), digest);
                changed.push(key);
            }
        }
        drop(sent);
        for key in changed {
            self.notify::<CatalogChanged>(CatalogChangedParams { root: uri(&key) });
        }
    }

    /// Publish what the batch changed, each document once. A client that
    /// pulls is asked to pull again instead, and one that can refresh its
    /// semantic tokens, inlay hints and lenses is asked to after a change
    /// that reaches beyond one document. A catalog that changed is announced
    /// first.
    pub(crate) fn flush_publishes(&mut self) {
        self.flush_catalog_changes();
        let everything = self.everything.replace(false);
        let tide_documents = self.open_documents.replace(false);
        let refresh_pulls = self.refresh_pulls.replace(false);
        let pending = std::mem::take(&mut *self.pending.borrow_mut());
        if self.caps.pull_diagnostics {
            if everything || refresh_pulls {
                self.send_request::<lsp_types::request::WorkspaceDiagnosticRefresh>(());
            }
        } else {
            let mut uris = pending;
            if everything {
                uris.extend(self.docs.keys().cloned());
            } else if tide_documents {
                // Only a Tide object reads the others, and `exclusions.toml`
                // what the rules are.
                uris.extend(
                    self.docs
                        .iter()
                        .filter(|(uri, doc)| {
                            doc.language == LanguageId::TideYaml
                                || crate::exclusions::is_exclusions_file(&uri_to_path(uri))
                        })
                        .map(|(uri, _)| uri.clone()),
                );
            }
            for uri in uris {
                let diagnostics = match self.docs.get(&uri) {
                    Some(_) => crate::handlers::diagnostics_for(self, &uri),
                    None => Vec::new(),
                };
                let version = self
                    .docs
                    .get(&uri)
                    .and_then(|doc| doc.version)
                    .filter(|_| self.caps.diagnostic_version);
                let Ok(uri) = uri.parse::<lsp_types::Uri>() else {
                    continue;
                };
                self.notify::<lsp_types::notification::PublishDiagnostics>(
                    lsp_types::PublishDiagnosticsParams {
                        uri,
                        diagnostics,
                        version,
                    },
                );
            }
        }
        if everything {
            if self.caps.semantic_tokens_refresh {
                self.send_request::<lsp_types::request::SemanticTokensRefresh>(());
            }
            if self.caps.inlay_hint_refresh {
                self.send_request::<lsp_types::request::InlayHintRefreshRequest>(());
            }
            if self.caps.code_lens_refresh {
                self.send_request::<lsp_types::request::CodeLensRefresh>(());
            }
        }
    }

    pub(crate) fn discard_publishes(&mut self) {
        self.everything.set(false);
        self.open_documents.set(false);
        self.refresh_pulls.set(false);
        self.pending.borrow_mut().clear();
    }

    pub(crate) fn take_outbox(&mut self) -> Vec<Message> {
        std::mem::take(&mut *self.outbox.borrow_mut())
    }

    pub(crate) fn notify<N: lsp_types::notification::Notification>(&self, params: N::Params) {
        self.outbox
            .borrow_mut()
            .push(Message::Notification(Notification::new(
                N::METHOD.to_string(),
                params,
            )));
    }

    /// Send the client a request; its answer is matched by id
    /// ([`response`](Self::response)).
    pub(crate) fn send_request<R: lsp_types::request::Request>(&self, params: R::Params) {
        let request =
            self.requests
                .borrow_mut()
                .outgoing
                .register(R::METHOD.to_string(), params, R::METHOD);
        self.outbox.borrow_mut().push(Message::Request(request));
    }

    /// The client answered a request the server sent. A failure is logged;
    /// nothing waits on an answer.
    pub(crate) fn response(&self, response: Response) {
        let method = self
            .requests
            .borrow_mut()
            .outgoing
            .complete(response.id.clone());
        match (method, response.response_result.err()) {
            (Some(method), Some(error)) => self.log_warning(&format!(
                "the client failed {method}: {} ({})",
                error.message, error.code
            )),
            (None, _) => eprintln!(
                "opentide-lsp: a response to a request the server did not send ({:?})",
                response.id
            ),
            _ => {}
        }
    }

    fn log(&self, typ: lsp_types::MessageType, message: &str) {
        if self.initialized {
            self.notify::<lsp_types::notification::LogMessage>(lsp_types::LogMessageParams {
                typ,
                message: message.to_string(),
            });
        } else {
            eprintln!("opentide-lsp: {message}");
        }
    }

    pub(crate) fn log_info(&self, message: &str) {
        self.log(lsp_types::MessageType::INFO, message);
    }

    pub(crate) fn log_warning(&self, message: &str) {
        self.log(lsp_types::MessageType::WARNING, message);
    }

    /// Whether a document of `len` bytes is refused: at or past the text
    /// bound (`opentide_core::text_bound`), which every lexer, parser and
    /// position kernel the server calls assumes (#2713). Tests lower
    /// [`text_limit`](Self::text_limit) to try the edge without 4 GiB.
    pub(crate) fn refuses_text(
        &self,
        len: usize,
    ) -> Option<opentide_core::text_bound::TextTooLarge> {
        let len = len as u64;
        #[cfg(test)]
        if self.text_limit.is_some_and(|limit| len >= limit) {
            return Some(opentide_core::text_bound::TextTooLarge { len });
        }
        opentide_core::text_bound::check_len(len).err()
    }

    /// Tell the user a document was refused (`window/showMessage`, an error:
    /// `didOpen` and `didChange` are notifications, with no response to
    /// carry one).
    pub(crate) fn refuse_text(
        &self,
        uri: &str,
        what: &str,
        error: opentide_core::text_bound::TextTooLarge,
    ) {
        let message = format!("opentide: {what} {uri}: {error}");
        self.log_warning(&message);
        if self.initialized {
            self.notify::<lsp_types::notification::ShowMessage>(lsp_types::ShowMessageParams {
                typ: lsp_types::MessageType::ERROR,
                message,
            });
        }
    }

    /// Tell the user once per session that a file of theirs is broken; the
    /// log has the rest.
    pub(crate) fn warn_once(&self, message: &str) {
        if !self.initialized || self.warned.replace(true) {
            return;
        }
        self.notify::<lsp_types::notification::ShowMessage>(lsp_types::ShowMessageParams {
            typ: lsp_types::MessageType::WARNING,
            message: format!("opentide: {message}"),
        });
    }

    /// Whether `uri` is the `visibility.toml` of a root.
    pub(crate) fn is_visibility(uri: &str) -> bool {
        uri_to_path(uri)
            .replace('\\', "/")
            .ends_with(VISIBILITY_CONFIGURATION)
    }
}

/// The turns this crate's unit tests take to install field catalogs and declared datasets
/// ([`Session::activate`]). The installation is the process's, for one session at a time, and
/// `cargo test` runs the tests as threads of one process: without a turn, a test's query is
/// checked against the declarations of another's session (#4340).
#[cfg(test)]
pub(crate) mod installation {
    use std::cell::Cell;
    use std::sync::{Mutex, MutexGuard, PoisonError};

    static TURN: Mutex<()> = Mutex::new(());

    thread_local! {
        static MINE: Cell<bool> = const { Cell::new(false) };
    }

    /// This thread's turn, until it drops.
    #[must_use = "dropping it at once ends the turn at once"]
    pub(crate) struct Turn {
        _held: MutexGuard<'static, ()>,
    }

    impl Drop for Turn {
        fn drop(&mut self) {
            MINE.set(false);
        }
    }

    /// Waits for the turn, even after a test that held it failed.
    pub(crate) fn turn() -> Turn {
        let held = TURN.lock().unwrap_or_else(PoisonError::into_inner);
        MINE.set(true);
        Turn { _held: held }
    }

    /// Whether this thread has the turn.
    pub(crate) fn is_mine() -> bool {
        MINE.get()
    }
}

#[cfg(test)]
mod tests {
    /// #3313: a lone `\r` ends the `metadata:` line, so its block is found.
    #[test]
    fn names_tide_schema_reads_lone_cr_lines() {
        assert!(super::names_tide_schema("metadata:\r  schema: rule::1.0\r"));
        assert!(super::names_tide_schema(
            "metadata:\r\n  schema: rule::1.0\r\n"
        ));
        assert!(!super::names_tide_schema("other:\r  schema: rule::1.0\r"));
    }

    use super::{
        Arc, CatalogSightings, DiskObjects, HashMap, Ordering, Root, Session, Sighting,
        VISIBILITY_CONFIGURATION, glob_path, path_key, root_key,
    };

    /// #3493 (c): a root reads its Sysdig snapshots once, and again after
    /// a change under `.opentide/catalogs/sysdig/` drops them.
    #[test]
    fn a_roots_sysdig_snapshots_are_read_once_until_dropped() {
        let dir = std::env::temp_dir().join(format!(
            "opentide-lsp-sysdig-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let tenant = dir.join(".opentide/catalogs/sysdig/eu3");
        std::fs::create_dir_all(&tenant).unwrap();
        let write = |name: &str, text: &str| std::fs::write(tenant.join(name), text).unwrap();
        write(
            "meta.json",
            r#"{"taken": "t", "tenant": "eu3", "url": "https://sysdig.invalid"}"#,
        );
        for name in ["policies.json", "rules.json", "lists.json"] {
            write(name, "[]");
        }
        write("macros.json", r#"[{"condition": "x", "name": "first"}]"#);
        let root = Root::new(dir.clone());
        let macros = |root: &Root| -> Vec<String> {
            root.sysdig_tenants(|message| panic!("{message}"))
                .map(|t| t["eu3"].macros.keys().cloned().collect())
                .unwrap_or_default()
        };
        assert_eq!(macros(&root), ["first"]);
        write("macros.json", r#"[{"condition": "x", "name": "second"}]"#);
        // Kept until a change is reported.
        assert_eq!(macros(&root), ["first"]);
        root.drop_sysdig();
        assert_eq!(macros(&root), ["second"]);
        std::fs::remove_dir_all(dir.join(".opentide")).unwrap();
        root.drop_sysdig();
        assert!(root.sysdig_tenants(|message| panic!("{message}")).is_none());
        // A snapshot that does not read is logged, once per read.
        std::fs::create_dir_all(&tenant).unwrap();
        write("meta.json", "{");
        root.drop_sysdig();
        let warned = std::cell::RefCell::new(Vec::new());
        let warn = |message: &str| warned.borrow_mut().push(message.to_owned());
        assert!(root.sysdig_tenants(warn).is_none());
        assert!(root.sysdig_tenants(warn).is_none());
        let warned = warned.into_inner();
        assert_eq!(warned.len(), 1, "{warned:?}");
        assert!(
            warned[0].starts_with("Sysdig snapshot of eu3 not read"),
            "{warned:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// #4072: before a root's workspace has loaded, the folders that name
    /// a signal's owner are the ones its configuration resolves to (a
    /// `paths.toml` that moved the objectives included), not every object the
    /// editor knows; outside every root there is no configuration to read.
    #[test]
    fn the_signal_scope_comes_from_the_configuration_before_the_workspace_loads() {
        use opentide_analysis::WorkspaceHost;
        let _turn = super::installation::turn();
        let dir = std::env::temp_dir().join(format!(
            "opentide-lsp-scope-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let configurations = dir.join(".opentide/configurations");
        std::fs::create_dir_all(&configurations).unwrap();
        std::fs::write(
            configurations.join("paths.toml"),
            "[paths.objects]\nobjective = \"detections/objectives/\"\n",
        )
        .unwrap();
        let mut session = Session::default();
        session.roots.push(Root::new(dir.clone()));
        let at = |path: &str| {
            let object = opentide_analysis::tide::index_object(
                &dir.join(path).display().to_string(),
                "name: n\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.1\n",
            )
            .unwrap();
            let host = session.host(Some(0));
            // Nothing has loaded the workspace: no folders known the old way.
            assert!(session.roots[0].checks.borrow().families.is_empty());
            let scope = host.signal_scope().expect("a scope before the load");
            scope.family_of(&object).map(str::to_owned)
        };
        assert_eq!(
            at("detections/objectives/a.yaml").as_deref(),
            Some("objective")
        );
        assert_eq!(at("objects/objectives/a.yaml"), None);
        assert_eq!(at("detections/objectives/nested/a.yaml"), None);
        // Outside every root there is no configuration: no scope, and the
        // library files objects under their schema's family.
        assert!(session.host(None).signal_scope().is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A temporary workspace root whose `paths.toml` the test writes, and a session on it.
    fn scoped_root(name: &str) -> (std::path::PathBuf, Session) {
        let dir = std::env::temp_dir().join(format!(
            "opentide-lsp-{name}-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join(".opentide/configurations")).unwrap();
        let mut session = Session::default();
        session.roots.push(Root::new(dir.clone()));
        (dir, session)
    }

    fn write_paths(dir: &std::path::Path, text: &str) {
        std::fs::write(dir.join(".opentide/configurations/paths.toml"), text).unwrap();
    }

    /// The folder `family` has in the scope the session gives a signal's owner, under `dir`.
    fn scoped_folder(session: &Session, dir: &std::path::Path, family: &str) -> Option<String> {
        use opentide_analysis::WorkspaceHost;
        let scope = session.host(Some(0)).signal_scope()?;
        let object = |folder: &str| {
            opentide_analysis::tide::index_object(
                &dir.join(folder).join("a.yaml").display().to_string(),
                &format!("name: n\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: {family}::1.1\n"),
            )
            .unwrap()
        };
        ["detections/objectives", "objects/objectives", "elsewhere"]
            .into_iter()
            .find(|folder| scope.family_of(&object(folder)).is_some())
            .map(str::to_owned)
    }

    /// #4072: the configuration is read once, not on every request, while the workspace has
    /// not loaded or its configuration does not resolve; a change to a configuration file
    /// reads it again.
    #[test]
    fn the_configuration_is_read_once_until_a_configuration_file_changes() {
        let _turn = super::installation::turn();
        let (dir, session) = scoped_root("scope-cache");
        write_paths(
            &dir,
            "[paths.objects]\nobjective = \"detections/objectives/\"\n",
        );
        assert_eq!(
            scoped_folder(&session, &dir, "objective").as_deref(),
            Some("detections/objectives")
        );
        // The file changes without a word (the next message forgets what the disk layer kept):
        // the answer is the one kept, not a new read.
        write_paths(&dir, "[paths.objects]\nobjective = \"elsewhere/\"\n");
        session.roots[0].checks.borrow().disk().forget();
        assert_eq!(
            scoped_folder(&session, &dir, "objective").as_deref(),
            Some("detections/objectives")
        );
        // A watcher's event for the file reads it again.
        let paths = dir.join(".opentide/configurations/paths.toml");
        session.roots[0]
            .checks
            .borrow_mut()
            .changed([paths.clone()]);
        assert_eq!(
            scoped_folder(&session, &dir, "objective").as_deref(),
            Some("elsewhere")
        );
        // A configuration that never resolves is kept as nothing, until it is mended.
        write_paths(&dir, "[paths.objects\n");
        session.roots[0]
            .checks
            .borrow_mut()
            .changed([paths.clone()]);
        assert_eq!(scoped_folder(&session, &dir, "objective"), None);
        write_paths(
            &dir,
            "[paths.objects]\nobjective = \"detections/objectives/\"\n",
        );
        session.roots[0].checks.borrow().disk().forget();
        assert_eq!(scoped_folder(&session, &dir, "objective"), None);
        session.roots[0].checks.borrow_mut().changed([paths]);
        assert_eq!(
            scoped_folder(&session, &dir, "objective").as_deref(),
            Some("detections/objectives")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// #4072: a configuration that breaks after the workspace loaded is counted as `validate`
    /// counts it (it stops there): no scope, every object under its schema's family, whatever
    /// the workspace read before.
    #[test]
    fn a_configuration_that_breaks_after_a_load_leaves_no_scope() {
        let _turn = super::installation::turn();
        let (dir, session) = scoped_root("scope-broken");
        write_paths(
            &dir,
            "[paths.objects]\nobjective = \"detections/objectives/\"\n",
        );
        let root = session.roots[0].checks.borrow().resolve(&dir);
        {
            let mut checks = session.roots[0].checks.borrow_mut();
            assert!(
                checks
                    .workspace(&root, crate::checks::Buffers::default())
                    .is_some()
            );
            assert!(!checks.object_families(&root).is_empty());
        }
        assert_eq!(
            scoped_folder(&session, &dir, "objective").as_deref(),
            Some("detections/objectives")
        );
        // The file breaks and the watcher says so: no scope, before the workspace has taken it...
        write_paths(&dir, "[paths.objects\n");
        let paths = dir.join(".opentide/configurations/paths.toml");
        session.roots[0]
            .checks
            .borrow_mut()
            .changed([paths.clone()]);
        assert_eq!(scoped_folder(&session, &dir, "objective"), None);
        // ...and after it refused the configuration.
        {
            let mut checks = session.roots[0].checks.borrow_mut();
            assert!(
                checks
                    .workspace(&root, crate::checks::Buffers::default())
                    .is_none()
            );
            assert!(checks.failure.is_some());
            assert!(checks.object_families(&root).is_empty());
            // The watchers keep the folders it read, while it is being mended.
            assert!(!checks.watch_scope().object_folders.is_empty());
        }
        assert_eq!(scoped_folder(&session, &dir, "objective"), None);
        // Mended, the scope comes back.
        write_paths(&dir, "[paths.objects]\nobjective = \"elsewhere/\"\n");
        session.roots[0].checks.borrow_mut().changed([paths]);
        assert_eq!(
            scoped_folder(&session, &dir, "objective").as_deref(),
            Some("elsewhere")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_folder_is_a_glob_that_matches_it_and_nothing_else() {
        let floors = [std::path::PathBuf::from("/w")];
        assert_eq!(
            glob_path("/w/det [prod]", &floors),
            Some(("/w/det [[]prod]".into(), false))
        );
        assert_eq!(
            glob_path("/w/a*b?c", &floors),
            Some(("/w/a[*]b[?]c".into(), false))
        );
        assert_eq!(
            glob_path("C:\\w\\x\\", &floors),
            Some(("C:/w/x".into(), false))
        );
        // A brace cannot be escaped: the folder above it, if that is the
        // workspace's to watch.
        assert_eq!(
            glob_path("/w/{team}/rules", &floors),
            Some(("/w".into(), true))
        );
        assert_eq!(glob_path("/w/a}", &floors), Some(("/w".into(), true)));
        // Never the filesystem root, or anything above the floors.
        assert_eq!(glob_path("/{team}/rules", &floors), None);
        assert_eq!(glob_path("/x/{team}/rules", &floors), None);
        assert_eq!(glob_path("C:\\{team}\\rules", &floors), None);
        assert_eq!(glob_path("/w/{team}", &[]), None);
    }

    #[test]
    fn switching_between_roots_is_not_a_catalog_that_changed() {
        let catalog = |text: &str| {
            Arc::new(opentide_analysis::Catalog {
                fields: Some(text.to_string()),
                ..opentide_analysis::Catalog::default()
            })
        };
        let (a, b) = (catalog("a"), catalog("b"));
        let mut seen = CatalogSightings::default();
        assert_eq!(seen.saw(Some(0), &a, None), Sighting::First);
        assert_eq!(seen.saw(Some(1), &b, None), Sighting::First);
        // Requests alternate between the roots: each installs its own
        // catalog, which is the one it had.
        for _ in 0..3 {
            assert_eq!(seen.saw(Some(0), &a, None), Sighting::Same);
            assert_eq!(seen.saw(Some(1), &b, None), Sighting::Same);
        }
        // The same text in another allocation is the same catalog.
        assert_eq!(seen.saw(Some(0), &catalog("a"), None), Sighting::Same);
        // A root's own catalog arriving, or being generated again, changes it
        // for that root alone.
        assert_eq!(seen.saw(Some(0), &catalog("a2"), None), Sighting::Changed);
        assert_eq!(seen.saw(Some(1), &b, None), Sighting::Same);
        // A document outside every root has its own.
        assert_eq!(seen.saw(None, &a, None), Sighting::First);
        assert_eq!(seen.saw(None, &a, None), Sighting::Same);
    }

    /// A root whose own catalog is the one the engine has installed already
    /// (what its analyses have read) changes none of them by arriving: its
    /// workspace's configuration says what the bundled one does about
    /// statuses and responders, which is most of them.
    #[test]
    fn a_catalog_the_engine_has_installed_is_not_one_that_arrives() {
        let catalog = |text: &str| {
            Arc::new(opentide_analysis::Catalog {
                fields: Some(text.to_string()),
                ..opentide_analysis::Catalog::default()
            })
        };
        let installed = catalog("a");
        let mut seen = CatalogSightings::default();
        assert_eq!(
            seen.saw(Some(0), &catalog("a"), Some(&installed)),
            Sighting::Same
        );
        // It was seen: a catalog that differs later is a change.
        assert_eq!(
            seen.saw(Some(0), &catalog("b"), Some(&installed)),
            Sighting::Changed
        );
        assert_eq!(
            seen.saw(Some(1), &catalog("b"), Some(&installed)),
            Sighting::First
        );
    }

    /// #914: reading a root's object files indexes none of them; the first
    /// request for the index indexes each, as `index_object` does, from the
    /// workspace's parse of the file where it has one of the same text
    /// (#926).
    #[test]
    fn object_files_are_indexed_when_the_index_is_read() {
        let root = std::env::temp_dir().join(format!("opentide-lsp-disk-{}", std::process::id()));
        // Joined one name at a time: the walk spells the path with the
        // platform's separator.
        let rules = root.join("objects").join("rules");
        std::fs::create_dir_all(&rules).unwrap();
        let rule = "name: R\nmetadata:\n  uuid: u-1\n  schema: rule::1.0\n";
        std::fs::write(rules.join("r.yaml"), rule).unwrap();
        std::fs::write(rules.join("not-an-object.yaml"), "- a\n").unwrap();
        let mut disk = DiskObjects::default();
        let changed = disk.refresh(&root, Vec::new(), &opentide_workspace::OsFs);
        assert_eq!(changed.len(), 2, "{changed:?}");
        assert!(disk.files.values().all(|file| file.indexed.get().is_none()));
        let path = rules.join("r.yaml").display().to_string();
        // The workspace parsed the rule: the index reads that parse, and
        // parses only the other file itself.
        let parses = || {
            Arc::new(HashMap::from([(
                path_key(&path),
                Arc::new(opentide_schema::node::load(rule).unwrap()),
            )]))
        };
        let indexed: Vec<_> = disk
            .index_pending(&parses)
            .values()
            .map(|file| file.entry().cloned())
            .collect();
        assert_eq!(disk.parsed_here.load(Ordering::Relaxed), 1);
        assert!(disk.files.values().all(|file| file.indexed.get().is_some()));
        let expected = opentide_analysis::index_object(&path, rule).unwrap();
        let found: Vec<_> = indexed.into_iter().flatten().collect();
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].uuid, expected.uuid);
        assert_eq!(found[0].path, expected.path);
        assert_eq!(found[0].refs, expected.refs);
        // Read again unchanged: nothing changed, the entries are kept.
        assert!(
            disk.refresh(&root, Vec::new(), &opentide_workspace::OsFs)
                .is_empty()
        );
        assert!(disk.files.values().all(|file| file.indexed.get().is_some()));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// #2266: a link to an object file and the file it names are two
    /// entries; an event for any one of them reads every entry that names
    /// the file again, and no other: the ones that did not name it keep what
    /// they were indexed as. A deleted file takes the links to it with it, a
    /// retargeted link names its new file.
    #[cfg(unix)]
    #[test]
    fn a_link_and_the_file_it_names_are_read_again_together() {
        let real = std::env::temp_dir().join(format!("opentide-lsp-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&real);
        std::fs::create_dir_all(&real).unwrap();
        // Reached through a symbolic link, as macOS reaches its temporary
        // folder (`/var` is `/private/var`): the files are keyed by the walk's
        // spelling, and a link's target is known resolved.
        let root =
            std::env::temp_dir().join(format!("opentide-lsp-links-via-{}", std::process::id()));
        let _ = std::fs::remove_file(&root);
        std::os::unix::fs::symlink(&real, &root).unwrap();
        let rules = root.join("objects").join("rules");
        let linked = root.join("objects").join("linked");
        std::fs::create_dir_all(&rules).unwrap();
        std::fs::create_dir_all(&linked).unwrap();
        let rule = |version: &str| {
            format!("name: R {version}\nmetadata:\n  uuid: u-1\n  schema: rule::1.0\n")
        };
        let (target, other) = (linked.join("target.yaml"), linked.join("other.yaml"));
        let (first, second) = (rules.join("first.yaml"), rules.join("second.yaml"));
        let alone = rules.join("alone.yaml");
        std::fs::write(&target, rule("0")).unwrap();
        std::fs::write(&other, rule("other")).unwrap();
        std::fs::write(&alone, rule("alone")).unwrap();
        std::os::unix::fs::symlink(&target, &first).unwrap();
        std::os::unix::fs::symlink(&target, &second).unwrap();
        let mut disk = DiskObjects::default();
        disk.refresh(&root, Vec::new(), &opentide_workspace::OsFs);
        let text = |disk: &DiskObjects, path: &std::path::Path| {
            disk.files
                .get(&path_key(&path.display().to_string()))
                .map(|file| file.text.clone())
        };
        let index_all = |disk: &DiskObjects| {
            disk.index_pending(&Arc::default);
        };
        let indexed = |disk: &DiskObjects, path: &std::path::Path| {
            disk.files[&path_key(&path.display().to_string())]
                .indexed
                .get()
                .is_some()
        };
        // Written through a link, a watcher reports any of the three names.
        for (version, reported) in [("1", &first), ("2", &second), ("3", &target)] {
            std::fs::write(&target, rule(version)).unwrap();
            index_all(&disk);
            disk.refresh_path(&reported.display().to_string());
            for path in [&target, &first, &second] {
                assert_eq!(text(&disk, path), Some(rule(version)), "{reported:?}");
                assert!(!indexed(&disk, path), "{path:?} was read again");
            }
            for path in [&other, &alone] {
                assert!(indexed(&disk, path), "{path:?} was not named");
            }
        }
        // A link pointed at another file: it, and the file it names now.
        std::fs::remove_file(&second).unwrap();
        std::os::unix::fs::symlink(&other, &second).unwrap();
        index_all(&disk);
        disk.refresh_path(&second.display().to_string());
        assert_eq!(text(&disk, &second), Some(rule("other")));
        assert!(!indexed(&disk, &other) && !indexed(&disk, &second));
        assert!(indexed(&disk, &target) && indexed(&disk, &first));
        // The file it names is written: the link follows it, not the old one.
        std::fs::write(&other, rule("again")).unwrap();
        index_all(&disk);
        disk.refresh_path(&other.display().to_string());
        assert_eq!(text(&disk, &second), Some(rule("again")));
        assert!(indexed(&disk, &target) && indexed(&disk, &first));
        // Deleted: the links to it are gone with it.
        std::fs::remove_file(&target).unwrap();
        disk.refresh_path(&target.display().to_string());
        assert_eq!(text(&disk, &target), None);
        assert_eq!(text(&disk, &first), None);
        assert_eq!(text(&disk, &second), Some(rule("again")));
        // What a full read finds is what the events left.
        let mut fresh = DiskObjects::default();
        fresh.refresh(&root, Vec::new(), &opentide_workspace::OsFs);
        let texts = |disk: &DiskObjects| -> Vec<(String, String)> {
            disk.files
                .iter()
                .map(|(key, file)| (key.clone(), file.text.clone()))
                .collect()
        };
        assert_eq!(texts(&disk), texts(&fresh));
        std::fs::remove_file(&root).unwrap();
        std::fs::remove_dir_all(&real).unwrap();
    }

    /// A `.yaml` link that leads to a folder is no dangling link: it is not
    /// read again with every event, while one that leads to nothing is.
    #[cfg(unix)]
    #[test]
    fn a_yaml_link_to_a_folder_is_not_dangling() {
        let root =
            std::env::temp_dir().join(format!("opentide-lsp-dangling-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let rules = root.join("objects").join("rules");
        std::fs::create_dir_all(rules.join("team")).unwrap();
        std::fs::write(rules.join("a.yaml"), "name: A\n").unwrap();
        std::os::unix::fs::symlink(rules.join("team"), rules.join("folder.yaml")).unwrap();
        std::os::unix::fs::symlink(rules.join("missing.yaml"), rules.join("gone.yaml")).unwrap();
        let mut disk = DiskObjects::default();
        disk.refresh(&root, Vec::new(), &opentide_workspace::OsFs);
        for link in ["folder.yaml", "gone.yaml"] {
            disk.refresh_path(&rules.join(link).display().to_string());
        }
        let dangling: Vec<&String> = disk.dangling.values().collect();
        assert_eq!(dangling, [&rules.join("gone.yaml").display().to_string()]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A root's field catalogs arrive whenever they are ready; installing them
    /// declares no dataset, so the declared ones are installed again after
    /// them: a query is checked against `visibility.toml` whether the catalogs
    /// arrived before the first check or between two.
    #[test]
    fn catalogs_that_arrive_late_keep_the_declared_datasets() {
        let _turn = super::installation::turn();
        let mut session = Session::default();
        session.supplied.visibility = Some(
            "[[logsources]]\nname = \"NTANetAnalytics\"\ndescription = \"x\"\nsystem = \"sentinel\"\n"
                .to_owned(),
        );
        let codes = |session: &Session| -> Vec<String> {
            let request = opentide_analysis::AnalyzeRequest {
                uri: "/q.kql".to_owned(),
                language: opentide_core::LanguageId::Kql,
                text: "NTAIpDetails | take 1".to_owned(),
            };
            super::analyze(&session.host(None), request)
                .diagnostics
                .into_iter()
                .map(|d| d.code)
                .collect()
        };
        assert_eq!(codes(&session), ["kql_table_not_declared"]);
        // As if they arrived only now, once the declarations were installed.
        session.installed_catalog.borrow_mut().take();
        assert_eq!(codes(&session), ["kql_table_not_declared"]);
    }

    /// An unknown table is a Hint while the workspace has no `visibility.toml`,
    /// and a Warning with one: a file of the root, an open buffer, or the text a
    /// host with no filesystem supplied.
    #[test]
    fn an_unknown_table_is_a_warning_once_the_workspace_says_what_it_holds() {
        use opentide_core::Severity;
        let _turn = super::installation::turn();
        const DECLARED: &str =
            "[[logsources]]\nname = \"Mine_CL\"\ndescription = \"x\"\nsystem = \"sentinel\"\n";
        let root =
            std::env::temp_dir().join(format!("opentide-lsp-unknown-table-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        let unknown = opentide_core::Diagnostic::warning(
            opentide_core::codes::KQL_UNKNOWN_TABLE,
            "unknown",
            opentide_core::Range::point(0, 0),
        );
        let levels = |session: &Session| {
            [Some(0), None]
                .map(|at| session.query_findings(at, std::slice::from_ref(&unknown))[0].severity)
        };
        let session = || {
            let mut session = Session::default();
            session.roots.push(Root::new(root.clone()));
            session
        };
        assert_eq!(levels(&session()), [Severity::Hint; 2]);
        let mut supplied = session();
        supplied.supplied.visibility = Some(DECLARED.to_owned());
        assert_eq!(levels(&supplied), [Severity::Warning; 2]);
        let file = root.join(".opentide/configurations/visibility.toml");
        std::fs::write(file, DECLARED).unwrap();
        assert_eq!(levels(&session()), [Severity::Warning, Severity::Hint]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// #4795: a session keeps built the fields of each root's own catalog, so
    /// roots that alternate parse neither again, and no other: not the one a
    /// root had before, whichever root installed the new one first, nor one
    /// kept by a root that went back to the engine's own, nor those of folders
    /// that went.
    #[test]
    fn a_session_holds_the_fields_of_each_roots_catalog_alone() {
        let _turn = super::installation::turn();
        let catalog = |version: &str| {
            Arc::new(opentide_analysis::Catalog {
                fields: Some(format!(
                    r#"{{"opentide": "{version}", "fields": [{{"schema": "rule", "path": "é😀", "name": "é😀"}}]}}"#
                )),
                visibility: None,
            })
        };
        let mut session = Session::default();
        let held =
            |session: &Session, root: usize| session.held_fields.borrow()[&Some(root)].clone();
        let install = |session: &Session, root: usize, version: &str| {
            session.use_field_catalog(Some(root), catalog(version));
            let installed = opentide_highlight::installed_tide_fields().expect("installed");
            assert!(held(session, root) == installed, "root {root}, {version}");
            installed
        };
        let first = install(&session, 0, "a");
        let second = install(&session, 1, "b");
        assert!(first != second);
        assert!(install(&session, 0, "a") == first, "not built again");
        // Both move to one catalog, the second when it is installed already.
        let third = install(&session, 0, "c");
        assert!(install(&session, 1, "c") == third);
        assert_eq!(session.held_fields.borrow().len(), 2);
        session.use_field_catalog(Some(0), Arc::default());
        assert!(opentide_highlight::installed_tide_fields().is_none());
        assert_eq!(
            session.held_fields.borrow().keys().collect::<Vec<_>>(),
            [&Some(1)]
        );
        session.set_folders(Vec::new());
        assert!(session.held_fields.borrow().is_empty());
        opentide_analysis::install_catalog(&opentide_analysis::Catalog::default())
            .expect("the bundled catalog");
    }

    #[test]
    fn a_root_is_the_same_root_with_or_without_a_trailing_separator() {
        assert_eq!(root_key("/w/"), "/w");
        assert_eq!(root_key("/w"), "/w");
        assert_eq!(root_key(r"C:\w\"), "c:/w");
        assert_eq!(root_key("/"), "/");
        assert_eq!(root_key("c:/"), "c:/");
        assert_eq!(root_key("C:"), "c:/");
        assert_eq!(root_key(r"c:\"), "c:/");
    }

    #[test]
    fn a_path_key_lowers_only_an_ascii_drive_letter() {
        assert_eq!(path_key("C:\\dét\\😀"), "c:/dét/😀");
        assert_eq!(path_key("É:/x"), "É:/x");
        assert_eq!(path_key("😀:/x"), "😀:/x");
        assert_eq!(path_key("/é"), "/é");
    }

    #[test]
    fn a_visibility_file_that_changed_on_disk_is_seen_once() {
        let base =
            std::env::temp_dir().join(format!("opentide-lsp-visibility-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let root = Root::new(base.clone());
        // The first ask only records what is there: nothing to compare with.
        assert!(!root.visibility_changed_on_disk());
        assert!(!root.visibility_changed_on_disk());
        let file = base.join(VISIBILITY_CONFIGURATION);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, "[datasets]\n").unwrap();
        assert!(root.visibility_changed_on_disk(), "the file appeared");
        assert!(!root.visibility_changed_on_disk(), "and is the same now");
        std::fs::write(&file, "[datasets]\n# edited\n").unwrap();
        assert!(root.visibility_changed_on_disk(), "the file changed");
        assert!(!root.visibility_changed_on_disk());
        std::fs::remove_file(&file).unwrap();
        assert!(root.visibility_changed_on_disk(), "the file went");
        let _ = std::fs::remove_dir_all(&base);
    }

    /// The tenants' listed policies (`[[tenants.setup.policies]]` of
    /// `sysdig.toml`) are read on each ask: the merged answer is the cached
    /// one while they read the same, and is merged again, in the same epoch,
    /// once they differ. The snapshots themselves are read once per epoch.
    #[test]
    fn a_changed_policy_listing_is_merged_again_and_an_unchanged_one_is_reused() {
        let dir = std::env::temp_dir().join(format!(
            "opentide-lsp-sysdig-listed-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let tenant = dir.join(".opentide/catalogs/sysdig/eu3");
        std::fs::create_dir_all(&tenant).unwrap();
        std::fs::write(
            tenant.join("meta.json"),
            r#"{"taken": "t", "tenant": "eu3", "url": "https://sysdig.invalid"}"#,
        )
        .unwrap();
        std::fs::write(
            tenant.join("policies.json"),
            r#"[{"enabled": true, "id": 101, "managed": false, "name": "Runtime", "type": "falco"}]"#,
        )
        .unwrap();
        let toml = dir
            .join(".opentide/configurations")
            .join(opentide_analysis::sysdig_setup::SYSDIG_CONFIGURATION);
        std::fs::create_dir_all(toml.parent().unwrap()).unwrap();
        let listing = |ids: &[i64]| {
            let mut text =
                "[[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://x\"\n".to_owned();
            for id in ids {
                text.push_str(&format!("[[tenants.setup.policies]]\nid = {id}\n"));
            }
            text
        };
        std::fs::write(&toml, listing(&[101])).unwrap();
        let mut session = Session::default();
        session.roots.push(Root::new(dir.clone()));
        let listed = |merged: &[super::SysdigTenantPolicies]| {
            merged
                .iter()
                .map(|tenant| (tenant.tenant.clone(), tenant.listed.clone()))
                .collect::<Vec<_>>()
        };
        let first = session.sysdig_policies(Some(0));
        assert_eq!(listed(&first), [("eu3".to_owned(), Some(vec![101]))]);
        let again = session.sysdig_policies(Some(0));
        assert!(
            Arc::ptr_eq(&first, &again),
            "the same listing is not merged again"
        );
        // Edited with no event, so in the same epoch.
        std::fs::write(&toml, listing(&[101, 102])).unwrap();
        let edited = session.sysdig_policies(Some(0));
        assert_eq!(listed(&edited), [("eu3".to_owned(), Some(vec![101, 102]))]);
        // A snapshot rewritten on disk is read in the next epoch, not before.
        std::fs::write(
            tenant.join("policies.json"),
            r#"[{"enabled": true, "id": 101, "managed": false, "name": "Renamed", "type": "falco"}]"#,
        )
        .unwrap();
        let names = |merged: &[super::SysdigTenantPolicies]| -> Vec<String> {
            merged
                .iter()
                .flat_map(|tenant| tenant.policies.iter().map(|policy| policy.name.clone()))
                .collect()
        };
        assert_eq!(names(&session.sysdig_policies(Some(0))), ["Runtime"]);
        session.touch();
        assert_eq!(names(&session.sysdig_policies(Some(0))), ["Renamed"]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The editor reports a `drift.toml` that does not parse once, as
    /// `drift_policy_invalid`, never beside a `config_parse`.
    #[test]
    fn a_drift_toml_that_does_not_parse_is_only_drift_policy_invalid() {
        use opentide_workspace::FileSystem;
        use opentide_workspace::validate::{DriftPolicyCheck, DriftPolicyFault};
        struct Reads;
        impl DriftPolicyCheck for Reads {
            fn check(
                &self,
                _: &dyn FileSystem,
                _: &[std::path::PathBuf],
                _: &[String],
            ) -> Vec<DriftPolicyFault> {
                Vec::new()
            }
            fn check_text(&self, _: &str, _: &[String]) -> Vec<DriftPolicyFault> {
                vec![DriftPolicyFault::new("is not valid TOML").at(10..11)]
            }
        }
        let session = Session::default();
        let text = "default = \n";
        let doc = super::Document {
            language: opentide_core::LanguageId::Config,
            text: text.to_owned(),
            version: Some(1),
            root: None,
            serial: 0,
        };
        let uri = "file:///w/.opentide/configurations/drift.toml";
        let found =
            crate::server::with_drift_check(&Reads, || session.configuration_findings(uri, &doc));
        let codes: Vec<&str> = found.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, ["drift_policy_invalid"], "{found:?}");
        // Another configuration file keeps its generic check.
        let other =
            session.configuration_findings("file:///w/.opentide/configurations/paths.toml", &doc);
        assert!(other.iter().any(|d| d.code == "config_parse"), "{other:?}");
    }

    /// A closed file's report is used again for the epoch and the findings it
    /// was made from, and for no others.
    #[test]
    fn a_files_kept_report_is_of_one_epoch_and_stamp() {
        let file = super::DiskFile {
            path: "/ws/objects/rules/r.yaml".into(),
            text: String::new(),
            indexed: super::OnceLock::new(),
            digest: super::OnceLock::new(),
            analysis: super::Mutex::new(None),
            reported: super::Mutex::new(None),
            resolved: super::OnceLock::new(),
            link: None,
        };
        let uri = "file:///ws/objects/rules/r.yaml".parse().unwrap();
        let entry: super::ReportEntry = Arc::new((uri, "1".into(), Vec::new()));
        assert!(file.kept_entry(1, 2).is_none());
        file.keep_entry(1, 2, &entry);
        assert!(Arc::ptr_eq(&file.kept_entry(1, 2).unwrap(), &entry));
        assert!(file.kept_entry(2, 2).is_none());
        assert!(file.kept_entry(1, 3).is_none());
    }
}
