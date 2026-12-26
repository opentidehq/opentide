//! The server's entry points: one client over stdio, a socket, or the
//! host's own streams. The protocol loop is `crate::protocol`, the state
//! `crate::session`, and the methods `crate::handlers`.

use crate::protocol::{self, Direct};
use crate::session::Session;
use opentide_workspace::lint::Levels;
use serde_json::{Value, json};
use std::io::{BufRead, Result, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{OnceLock, RwLock};

/// Serves one client on stdin and stdout until it exits; [`run_stdio_status`]
/// also says whether it shut the server down first.
pub fn run_stdio() -> Result<()> {
    run_stdio_status().map(|_| ())
}

/// [`run_stdio`], returning whether the client shut the server down before
/// it exited ([`serve_with_status`]): the process should exit with 0 if so
/// and 1 if not. Messages are read on a thread of their own, so the ones
/// that arrive while a request is handled are batched (#185 P1.4); wasip1,
/// which has no threads, reads them on this one.
pub fn run_stdio_status() -> Result<bool> {
    let stdout = std::io::stdout();
    let mut writer = stdout.lock();
    let mut session = Session::default();
    #[cfg(not(target_family = "wasm"))]
    warm_up();
    #[cfg(not(target_os = "wasi"))]
    let mut source = protocol::Threaded::spawn(|| std::io::stdin().lock())?;
    // wasip1 has no threads: stdin is read on this one, and a probe tells a
    // workspace pull when the client sent more (`crate::stdin`).
    #[cfg(target_os = "wasi")]
    let mut source = {
        let (stdin, probe) = crate::stdin::ProbedStdin::new();
        Direct::with_probe(stdin, probe)
    };
    protocol::run(&mut source, &mut writer, &mut session)
}

/// Accepts one client on the TCP address `addr` (`127.0.0.1:2087`) and
/// serves it until it exits.
#[cfg(not(target_os = "wasi"))]
pub fn run_listen(addr: &str) -> Result<()> {
    let listener = std::net::TcpListener::bind(addr)?;
    eprintln!("opentide-lsp listening on {addr}");
    let (stream, _) = listener.accept()?;
    let reader = stream.try_clone()?;
    #[cfg(not(target_family = "wasm"))]
    warm_up();
    let mut source = protocol::Threaded::spawn(move || std::io::BufReader::new(reader))?;
    let mut writer = stream;
    let mut session = Session::default();
    protocol::run(&mut source, &mut writer, &mut session).map(|_| ())
}

/// Parses, on a thread of its own, what the first check of a process reads
/// once and keeps: the editor's bundled vocabularies (all of them, on the
/// first Tide document), `validate`'s revision schemas and the bundled
/// vocabularies a rule's fields name (rules are what an editor opens most),
/// and the configuration files' schemas, while the server reads the
/// workspace. (`validate` parses a vocabulary on first use, only those its
/// objects name: warming all of them costs more than it saves.) A thread
/// that cannot start leaves them to be parsed on first use, as before.
#[cfg(not(target_family = "wasm"))]
fn warm_up() {
    let _ = std::thread::Builder::new()
        .name("opentide-lsp-warm-up".to_owned())
        .spawn(|| {
            opentide_analysis::tide::bundled_vocabs();
            opentide_workspace::validate::objects::warm_up("rule::1.1");
            // What the editor reads of the models in a configuration file.
            crate::models::configuration_schemas();
        });
    // The Tide field catalog, which every object's analysis reads, then the
    // KQL catalogs (the Azure Monitor tables, parsed from TOML on first use:
    // about a quarter of what a first diagnostic costs) on a thread of their
    // own, alongside the models above. A KQL query is what a rule opened
    // first most often carries.
    let _ = std::thread::Builder::new()
        .name("opentide-lsp-warm-up-kql".to_owned())
        .spawn(|| {
            let _ = opentide_highlight::tide_catalog_version();
            let _ = opentide_analysis::analyze_query(
                &opentide_analysis::QueryRequest::new(
                    opentide_core::LanguageId::Kql,
                    "SecurityEvent | take 1".to_owned(),
                )
                .with_platform(Some("sentinel")),
            );
        });
}

/// Fails: `--listen` needs sockets, which wasm32-wasip1 does not have.
#[cfg(target_os = "wasi")]
pub fn run_listen(_addr: &str) -> Result<()> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "--listen needs sockets, which wasip1 does not have",
    ))
}

/// Serve one client: read LSP frames from `reader` and write the replies to
/// `writer` until the client sends `exit` or the input ends. [`run_stdio`]
/// and [`run_listen`] are this on stdio and on a socket; a host with its own
/// streams calls it directly. [`serve_with_status`] also says whether the
/// client shut the server down first.
pub fn serve(reader: impl BufRead, writer: impl Write) -> Result<()> {
    serve_with_status(reader, writer).map(|_| ())
}

/// [`serve`], returning whether the session ended cleanly: `exit` (or the
/// end of input) after `shutdown`. LSP has the process exit with 0 then and
/// with 1 otherwise; the `opentide-lsp` binary does.
///
/// The session follows the LSP lifecycle: before `initialize`, a request is
/// answered `ServerNotInitialized` (-32002) and a notification is dropped;
/// after `shutdown`, a request is answered `InvalidRequest` (-32600) and
/// nothing is published; a second `initialize` is `InvalidRequest`. A frame
/// whose body is not a message is answered (-32700 or -32600, `id: null`)
/// and the session goes on, and so does a handler that panics: its request
/// is answered `InternalError` (-32603). Frames are read on the caller's
/// thread; those already buffered are handled as one batch.
pub fn serve_with_status(reader: impl BufRead, mut writer: impl Write) -> Result<bool> {
    let mut session = Session::default();
    let mut source = Direct::new(reader);
    protocol::run(&mut source, &mut writer, &mut session)
}

/// The language server driven one message at a time, for a host with no
/// stdio to give it: a browser worker hands [`MessageSession::handle`] each
/// JSON-RPC message its client posts and posts back what it returns. It is
/// the loop [`serve`] runs, one message to a batch: the same lifecycle, the
/// same answers to a body that is not a message, and the same publishes.
///
/// Such a host has no filesystem, so it supplies the workspace on
/// `initialize`, in `initializationOptions.workspace`:
///
/// - `documents`: `[{ "uri", "text" }]`, object files indexed as if they were
///   on disk, each in the root whose folder holds it (references resolve to
///   them; they are not checked), and a root's `visibility.toml`;
/// - `objects`: `[{ "uuid", "schema", "name"?, "uri"? }]`, objects the host
///   knows by their metadata alone, indexed with just those keys, so a
///   reference to one resolves and hover names it;
/// - `visibility`: the text of the workspace's `visibility.toml`.
///
/// A host with a filesystem may send it too: a root's own files win. When
/// the files change, the host sends `opentide/didChangeWorkspace` with what
/// changed (the same keys, plus `removed`: `[uri]`, and `visibility: null`
/// when the file is gone), and the server re-indexes and re-checks.
#[derive(Default)]
pub struct MessageSession {
    session: Session,
    driver: protocol::Driver,
    closed: bool,
}

impl MessageSession {
    /// A session before `initialize`, which is the first message it expects.
    pub fn new() -> Self {
        Self::default()
    }

    /// Handle one JSON-RPC message: its JSON text, without the
    /// `Content-Length` header. Returns what the server sends back, each
    /// message as JSON text and in order: the response to a request, the
    /// notifications it publishes (`textDocument/publishDiagnostics`,
    /// `window/logMessage`), and the requests it makes of the client
    /// (`client/registerCapability`, `workspace/diagnostic/refresh`). Text
    /// that is not a JSON-RPC message is answered with a parse error
    /// (-32700) or an invalid request (-32600). After `exit` the session is
    /// closed and handles nothing more.
    pub fn handle(&mut self, message: &str) -> Vec<String> {
        if self.closed {
            return Vec::new();
        }
        let mut out = Vec::new();
        let frame = protocol::frame_of(message);
        match self.driver.batch(&mut self.session, &mut out, vec![frame]) {
            Ok(Some(_)) => self.closed = true,
            Ok(None) => {}
            // Writing to a `Vec` does not fail.
            Err(err) => eprintln!("opentide-lsp: {err}"),
        }
        protocol::frame_bodies(&out)
    }

    /// Whether the client has sent `exit`.
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    /// Whether the client shut the server down before it sent `exit`: a
    /// clean end, as [`serve_with_status`] reports it.
    pub fn shut_down(&self) -> bool {
        self.driver.state == protocol::Lifecycle::ShuttingDown
    }
}

/// A path as a `file:` URI, typed.
pub(crate) fn path_to_uri_value(path: &Path) -> Option<lsp_types::Uri> {
    crate::uri::path_to_uri(&path.display().to_string())
        .parse()
        .ok()
}

/// The workspace root of a file: the one `opentide validate` finds from the
/// file's folder, if it is a root of its own (it holds `objects/` or
/// `.opentide/`): the nearest ancestor that is one, looking neither above the
/// git work tree that holds the file nor into the first
/// `GIT_CEILING_DIRECTORIES` entry above it (`opentide_workspace::root`), so
/// that the editor and the command line pick one root for one file. The
/// process's environment is read once, the first time it is asked.
/// `opentide-lsp analyze` and the server, for a document outside every
/// workspace folder, both use it.
pub fn workspace_root(file: &Path) -> Option<PathBuf> {
    static CEILINGS: OnceLock<Vec<PathBuf>> = OnceLock::new();
    let ceilings = CEILINGS.get_or_init(|| {
        // Only the variable: the rest of a run's options need a working
        // directory, which this does not.
        std::env::var_os(opentide_workspace::root::CEILING_VARIABLE)
            .map(|value| {
                opentide_workspace::root::ceiling_directories(&opentide_workspace::OsFs, &value)
            })
            .unwrap_or_default()
    });
    workspace_root_below(&opentide_workspace::OsFs, file, ceilings)
}

/// [`workspace_root`] for the given `ceilings`, on `fs`.
fn workspace_root_below(
    fs: &dyn opentide_workspace::FileSystem,
    file: &Path,
    ceilings: &[PathBuf],
) -> Option<PathBuf> {
    // A relative path is the working directory's: its ancestors end in `""`,
    // which resolves to nothing.
    let file = if file.is_absolute() {
        file.to_path_buf()
    } else {
        fs.resolve(Path::new(".")).join(file)
    };
    let found = opentide_workspace::root::find_workspace_root(fs, file.parent()?, ceilings);
    if !opentide_workspace::root::is_workspace_root(fs, &found) {
        return None;
    }
    // The ancestor as the file spells it: a client's folders are compared as
    // it names them, not as the search resolved them.
    file.ancestors()
        .skip(1)
        .find(|ancestor| fs.resolve(ancestor) == found)
        .map(Path::to_path_buf)
}

// ---------------------------------------------------------------------------
// Host info (#172).

static HOST: RwLock<Option<(String, String)>> = RwLock::new(None);

/// The host's check of `drift.toml`, process-wide.
static DRIFT_POLICY: RwLock<Option<&'static dyn opentide_workspace::validate::DriftPolicyCheck>> =
    RwLock::new(None);

/// The host's reader of a checkout's base revision, process-wide.
static READ_BASE: RwLock<Option<opentide_workspace::validate::ReadBase>> = RwLock::new(None);

/// Register the host's reader of the merge base with the default branch,
/// which an exclusion's longest lifetime is judged against as in `opentide
/// validate`; without one every entry is held to it by today's date, as a
/// warning. It reads a git repository, which is above this crate:
/// `opentide lsp start` and `opentide-lsp` register `opentide-compile`'s.
pub fn set_read_base(read: opentide_workspace::validate::ReadBase) {
    *READ_BASE.write().unwrap_or_else(|p| p.into_inner()) = Some(read);
}

/// The registered reader of the base revision.
pub(crate) fn read_base() -> Option<opentide_workspace::validate::ReadBase> {
    *READ_BASE.read().unwrap_or_else(|p| p.into_inner())
}

/// Register the host's check of the drift policy (`drift.toml`), which an open
/// buffer of that file is then held to as `opentide validate` holds the
/// file. The policy is read with path patterns that live above this crate,
/// so the host supplies them: `opentide lsp start` registers the connectors'.
pub fn set_drift_policy_check(check: &'static dyn opentide_workspace::validate::DriftPolicyCheck) {
    *DRIFT_POLICY.write().unwrap_or_else(|p| p.into_inner()) = Some(check);
}

/// Runs `body` with `check` registered, alone: tests of the process-wide check
/// take turns behind one lock, and the check is cleared afterwards, so that
/// no test sees another's.
#[cfg(test)]
pub(crate) fn with_drift_check<T>(
    check: &'static dyn opentide_workspace::validate::DriftPolicyCheck,
    body: impl FnOnce() -> T,
) -> T {
    let _turn = DRIFT_TURN.lock().unwrap_or_else(|p| p.into_inner());
    set_drift_policy_check(check);
    let result = body();
    *DRIFT_POLICY.write().unwrap_or_else(|p| p.into_inner()) = None;
    result
}

/// Runs `body` with no check registered, in its turn like [`with_drift_check`].
#[cfg(test)]
pub(crate) fn without_drift_check<T>(body: impl FnOnce() -> T) -> T {
    let _turn = DRIFT_TURN.lock().unwrap_or_else(|p| p.into_inner());
    *DRIFT_POLICY.write().unwrap_or_else(|p| p.into_inner()) = None;
    body()
}

/// The turns the tests of the process-wide check take.
#[cfg(test)]
static DRIFT_TURN: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// The registered check of the drift policy.
pub(crate) fn drift_policy_check()
-> Option<&'static dyn opentide_workspace::validate::DriftPolicyCheck> {
    *DRIFT_POLICY.read().unwrap_or_else(|p| p.into_inner())
}

/// Name the host that runs the server, process-wide: `opentide lsp start`
/// sets `("opentide", <its version>)`. Clients read it from
/// `capabilities.experimental.opentide.host` at `initialize`.
pub fn set_host_info(name: &str, version: &str) {
    *HOST.write().unwrap_or_else(|p| p.into_inner()) = Some((name.into(), version.into()));
}

/// What a client can learn about the server before it uses it, the same at
/// `initialize` (`capabilities.experimental.opentide`) and from
/// `opentide-lsp --version --json`. A key is added in a minor release and
/// never removed (docs/engine/EDITORS.md).
pub fn host_info() -> Value {
    let host = HOST.read().unwrap_or_else(|p| p.into_inner()).clone();
    // The models' catalog, generated in the server for each root (#926),
    // unless the host supplied its own.
    let catalog = if host_catalogs() { "host" } else { "models" };
    json!({
        "host": host.map(|(name, version)| json!({ "name": name, "version": version })),
        "engine": crate::VERSION,
        "catalog": catalog,
        // Native since UC-2.6 (#821): opentide-schema's checks, in every host.
        "configurationChecks": true,
        // opentide-schema's, generated in the server (#926).
        "configurationSchemas": true,
        // The supplied workspace follows `opentide/didChangeWorkspace`.
        "workspaceUpdates": true,
    })
}

/// What `opentide validate --file` reports on `file` of the workspace at
/// `root`, on disk, placed in `text` (the file's text, without a byte-order
/// mark): the object checks the server reports for an open document, then
/// the engine's `analysis` of the text, a fault both find once. A
/// configuration that does not resolve stops the checks: the analysis alone.
// unproved(pending #5284)
pub fn validate_file(
    root: &Path,
    file: &Path,
    text: &str,
    analysis: &[opentide_core::Diagnostic],
) -> Vec<opentide_core::Diagnostic> {
    let mut checks = crate::checks::RootChecks::default();
    let file = std::path::absolute(file).unwrap_or_else(|_| file.to_path_buf());
    let found = checks.findings(
        root,
        crate::checks::Buffers::default(),
        vec![file.clone()],
        0,
        0,
    );
    let file = checks.resolve(&file);
    let levels = checks.levels(Some(std::slice::from_ref(&file)));
    crate::checks::object_diagnostics(text, found.get(&file), analysis, &levels, Some(&file))
}

/// What `validate` reports on the Tide object `text` of `file`, a file no
/// workspace holds (no `objects/` or `.opentide/` above it), placed in
/// `text`: the object checked in a workspace of its own, as the server
/// checks a document outside every root, so a reference to an object it
/// does not hold is `invalid_ref`. The engine's `analysis` of the text
/// follows, as in [`validate_file`].
// unproved(pending #5284)
pub fn validate_standalone(
    file: &Path,
    text: &str,
    analysis: &[opentide_core::Diagnostic],
) -> Vec<opentide_core::Diagnostic> {
    let mut checks = crate::checks::RootChecks::default();
    let root = PathBuf::from(crate::session::VIRTUAL_ROOT);
    let mut buffers = crate::checks::Buffers::default();
    let Some(placed) = checks.standalone_path(&root, &buffers, &file.display().to_string(), text)
    else {
        return crate::checks::at_levels(analysis, &Levels::default(), None);
    };
    buffers.files.insert(placed.clone(), text.to_string());
    let found = checks.findings(&root, buffers, vec![placed.clone()], 0, 0);
    let file = checks.resolve(&placed);
    crate::checks::object_diagnostics(
        text,
        found.get(&file),
        analysis,
        &Levels::default(),
        Some(&file),
    )
}

/// The engine's `analysis` of a query that is in no object, each lint at the
/// level the `lint.toml` of the workspace at `root` gives its code, or the
/// catalogue's outside a workspace.
// unproved(pending #5284)
pub fn query_findings(
    root: Option<&Path>,
    analysis: &[opentide_core::Diagnostic],
) -> Vec<opentide_core::Diagnostic> {
    let mut checks = crate::checks::RootChecks::default();
    let levels = root
        .and_then(|root| checks.workspace(root, crate::checks::Buffers::default()))
        .map(Levels::of_configuration)
        .unwrap_or_default();
    crate::checks::at_levels(analysis, &levels, None)
}

/// What `opentide validate` reports on every object of the workspace at
/// `root`, on disk, by file: for a host that checks many files of one
/// workspace (the `opentide` package's `check_file`, `opentide tui`), one
/// load and one run.
pub struct ObjectFindings {
    checks: crate::checks::RootChecks,
    found: crate::checks::Findings,
    levels: Levels,
}

impl ObjectFindings {
    /// Load the workspace at `root` and validate it. A configuration that
    /// does not resolve gives no finding (`validate` stops there).
    // unproved(pending #5284)
    pub fn validate(root: &Path) -> Self {
        let mut checks = crate::checks::RootChecks::default();
        let found = checks.all_findings(root, crate::checks::Buffers::default(), 0, 0);
        // A host keeps this for as long as it checks files: what the load
        // read of the disk is not kept with it.
        let levels = checks.levels(None);
        checks.disk().forget();
        Self {
            checks,
            found,
            levels,
        }
    }

    /// The findings on `file`, placed in `text` (its text, without a
    /// byte-order mark), then the engine's `analysis` of it, a fault both
    /// find once.
    // unproved(pending #5284)
    pub fn for_file(
        &self,
        file: &Path,
        text: &str,
        analysis: &[opentide_core::Diagnostic],
    ) -> Vec<opentide_core::Diagnostic> {
        let file = std::path::absolute(file).unwrap_or_else(|_| file.to_path_buf());
        let resolved = self.checks.resolve(&file);
        // Where the path leads is asked again for the next file, not kept.
        self.checks.disk().forget();
        let found = self.found.get(&resolved);
        crate::checks::object_diagnostics(text, found, analysis, &self.levels, Some(&resolved))
    }
}

// ---------------------------------------------------------------------------
// Catalogs.

/// Set by a host that installed the catalogs itself
/// ([`opentide_analysis::set_default_catalog`]): the server then leaves them
/// alone instead of installing the ones it generates from the models.
static HOST_CATALOGS: AtomicBool = AtomicBool::new(false);

/// Keep the catalogs the host installed: the server does not install the
/// Tide field catalogs it generates from the models for each root (#926).
/// Process-wide.
pub fn use_host_catalogs() {
    HOST_CATALOGS.store(true, Ordering::SeqCst);
}

/// Whether a host supplied the catalogs ([`use_host_catalogs`]).
pub(crate) fn host_catalogs() -> bool {
    HOST_CATALOGS.load(Ordering::SeqCst)
}

// ---------------------------------------------------------------------------
// The workspace walk.

/// The workspace's object YAML: the files under `<root>/objects` and under
/// the folders `paths.toml` put outside it (`moved`), read through `fs` (the
/// root's [`Disk`](crate::checks::Disk), which the workspace then reads the
/// same listings and files from). Nothing else under the root is read (a root
/// of `/tmp` or a home directory once had every YAML file there indexed).
pub(crate) fn collect_objects(
    fs: &dyn opentide_workspace::FileSystem,
    root: &Path,
    moved: &[PathBuf],
) -> Walk {
    let mut walk = yaml_files_in(fs, &root.join("objects"));
    for folder in moved {
        let more = yaml_files_in(fs, folder);
        walk.files.extend(more.files);
        walk.dangling.extend(more.dangling);
    }
    walk
}

/// What [`yaml_files_in`] found: the object files, and the YAML symbolic links
/// that lead to no file (yet), which a file that appears may complete.
#[derive(Default)]
pub(crate) struct Walk {
    pub(crate) files: Vec<ObjectFile>,
    pub(crate) dangling: Vec<String>,
}

/// A YAML file [`yaml_files_in`] found: where it is, its text, and whether
/// the entry is a symbolic link (to a file: a link to a folder is not
/// entered).
pub(crate) struct ObjectFile {
    pub(crate) path: String,
    pub(crate) text: String,
    pub(crate) symlink: bool,
}

/// Every `.yaml` and `.yml` file under `dir`, with its text (byte-order mark
/// dropped). A symlinked directory is not entered, so a link back up the tree
/// cannot index a file twice or loop; a symlinked file is read. A file or
/// directory that cannot be read (not UTF-8, no permission) is left out. The
/// `opentide-lsp analyze` command and the server share this walk.
pub fn yaml_files(dir: &Path) -> Vec<(String, String)> {
    fn rec(dir: &Path, out: &mut Vec<(String, String)>) {
        for entry in opentide_workspace::fs::list(dir).unwrap_or_default() {
            let path = entry.path();
            if entry.is_dir() {
                rec(path, out);
            } else if (entry.is_file() || (entry.is_symlink() && path.is_file()))
                && matches!(
                    path.extension().and_then(|s| s.to_str()),
                    Some("yaml" | "yml")
                )
                && let Ok(text) = crate::session::read_text(path)
            {
                let text = opentide_core::strip_bom(&text).to_string();
                out.push((path.display().to_string(), text));
            }
        }
    }
    let mut out = Vec::new();
    rec(dir, &mut out);
    out
}

/// [`yaml_files`] through `fs`, as the server walks a root (the root's
/// [`Disk`](crate::checks::Disk)): the same files, but for an entry the
/// listing cannot read, which leaves out its folder's listing (the
/// workspace's discovery reads the same one).
pub(crate) fn yaml_files_in(fs: &dyn opentide_workspace::FileSystem, dir: &Path) -> Walk {
    use opentide_workspace::fs::EntryKind;
    fn rec(fs: &dyn opentide_workspace::FileSystem, dir: &Path, out: &mut Walk) {
        let Ok(mut entries) = fs.read_dir(dir) else {
            return;
        };
        entries.sort_by(|a, b| a.file_name.cmp(&b.file_name));
        for entry in entries {
            let path = dir.join(&entry.file_name);
            // An entry's kind is what it leads to: a link to a folder is a
            // folder, which is not entered; a link to a file is a file.
            match entry.kind {
                EntryKind::Dir if !entry.symlink => rec(fs, &path, out),
                EntryKind::File
                    if matches!(
                        path.extension().and_then(|s| s.to_str()),
                        Some("yaml" | "yml")
                    ) =>
                {
                    if let Ok(bytes) = fs.read(&path)
                        && let Ok(text) = String::from_utf8(bytes)
                    {
                        let text = opentide_core::strip_bom(&text).to_string();
                        out.files.push(ObjectFile {
                            path: path.display().to_string(),
                            text,
                            symlink: entry.symlink,
                        });
                    }
                }
                // A link to a file that is not there (yet).
                EntryKind::Other
                    if entry.symlink
                        && matches!(
                            path.extension().and_then(|s| s.to_str()),
                            Some("yaml" | "yml")
                        ) =>
                {
                    out.dangling.push(path.display().to_string());
                }
                _ => {}
            }
        }
    }
    let mut out = Walk::default();
    rec(fs, dir, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::LanguageId;
    use opentide_workspace::FileSystem as _;

    /// What the first check of a process reads once is parsed ahead of it.
    #[test]
    fn warming_up_generates_the_configuration_schemas() {
        warm_up();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(120);
        while !crate::models::configuration_schemas_built() {
            assert!(std::time::Instant::now() < deadline, "never generated");
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }

    /// A host keeps an [`ObjectFindings`] while the disk changes: where a link
    /// leads is read for each file it asks about.
    #[cfg(unix)]
    #[test]
    fn object_findings_follow_a_link_that_was_pointed_elsewhere() {
        let root = std::env::temp_dir().join(format!("opentide-found-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let rules = root.join("objects/rules");
        std::fs::create_dir_all(&rules).unwrap();
        // One rule's UUID is none.
        let rule =
            |uuid: &str| format!("name: r\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n");
        let bad = rule("not-a-uuid");
        let good = rule("00000000-0000-4000-8003-000000000001");
        std::fs::write(rules.join("bad.yaml"), &bad).unwrap();
        std::fs::write(rules.join("good.yaml"), &good).unwrap();
        let found = ObjectFindings::validate(&root);
        let codes = |file: &Path, text: &str| -> Vec<String> {
            let found = found.for_file(file, text, &[]);
            found.into_iter().map(|d| d.code).collect()
        };
        let (of_bad, of_good) = (
            codes(&rules.join("bad.yaml"), &bad),
            codes(&rules.join("good.yaml"), &good),
        );
        assert_ne!(of_bad, of_good);
        let link = root.join("link.yaml");
        std::os::unix::fs::symlink(rules.join("bad.yaml"), &link).unwrap();
        assert_eq!(codes(&link, &bad), of_bad);
        std::fs::remove_file(&link).unwrap();
        std::os::unix::fs::symlink(rules.join("good.yaml"), &link).unwrap();
        assert_eq!(codes(&link, &good), of_good);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// #2311: the editor finds the root the command line does: it does not go
    /// up into a `GIT_CEILING_DIRECTORIES` entry, nor above the git work tree
    /// that holds the file, and a file's own folder is searched first.
    #[test]
    fn the_workspace_root_of_a_file_stops_at_a_ceiling_and_at_the_git_root() {
        let fs = opentide_workspace::OsFs;
        // The search resolves the file's folder, and a ceiling from the
        // environment is resolved too: the test's are spelled resolved (macOS's
        // temporary folder is under a link, `/var` to `/private/var`).
        let base = fs
            .resolve(&std::env::temp_dir())
            .join(format!("opentide-lsp-root-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        // `outer` is a workspace; `outer/scratch` is a git work tree inside
        // it, with no workspace of its own; `outer/inner` is another workspace.
        let (outer, scratch, inner) = (
            base.join("outer"),
            base.join("outer/scratch"),
            base.join("outer/inner"),
        );
        for folder in [
            outer.join("objects"),
            scratch.join(".git"),
            scratch.join("sub"),
            inner.join("objects"),
            inner.join("sub"),
            base.join("plain/sub"),
        ] {
            std::fs::create_dir_all(folder).unwrap();
        }
        let find = |file: &Path, ceilings: &[PathBuf]| workspace_root_below(&fs, file, ceilings);
        let under_scratch = scratch.join("sub/rule.yaml");
        // Inside a git work tree with no workspace of its own: the search does
        // not go up past the work tree to `outer`, as `validate`'s does not.
        assert_eq!(find(&under_scratch, &[]), None);
        // A ceiling above the workspace, or one beside it, does not stop the
        // search for the workspace.
        let under_inner = inner.join("sub/rule.yaml");
        assert_eq!(find(&under_inner, &[]), Some(inner.clone()));
        assert_eq!(
            find(&under_inner, std::slice::from_ref(&base)),
            Some(inner.clone())
        );
        // A file in a folder with a workspace above, and a ceiling between.
        let plain = base.join("plain/sub/rule.yaml");
        std::fs::create_dir_all(base.join(".opentide")).unwrap();
        assert_eq!(find(&plain, &[]), Some(base.clone()));
        assert_eq!(find(&plain, std::slice::from_ref(&base)), None);
        assert_eq!(find(&plain, &[base.join("plain")]), None);
        assert_eq!(
            find(&under_inner, std::slice::from_ref(&scratch)),
            Some(inner.clone())
        );
        // The file as a link's folder spells it: the ancestor comes back as
        // the file names it, not resolved.
        #[cfg(unix)]
        {
            let linked = base.join("linked");
            std::os::unix::fs::symlink(&inner, &linked).unwrap();
            assert_eq!(find(&linked.join("sub/rule.yaml"), &[]), Some(linked));
        }
        // The folder of the file is searched first, the file itself is not.
        let objects_file = outer.join("objects/rule.yaml");
        assert_eq!(find(&objects_file, &[]), Some(outer.clone()));
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn language_for_ignores_unknown_ids_and_sql() {
        let session = Session::default();
        let lang = |uri: &str, reported: Option<&str>| session.language_for(uri, reported);
        assert_eq!(
            lang("file:///q.sql", Some("sql")),
            Some(LanguageId::TideYaml)
        );
        assert_eq!(
            lang("file:///q.kql", Some("not-a-language")),
            Some(LanguageId::Kql)
        );
        assert_eq!(lang("file:///q.yaml", Some("kusto")), Some(LanguageId::Kql));
        assert_eq!(lang("file:///q.spl", Some("SPL")), Some(LanguageId::Spl));
        assert_eq!(lang("file:///q.txt", None), Some(LanguageId::TideYaml));
        assert_eq!(lang("file:///q.yar", None), Some(LanguageId::Yara));
        assert_eq!(lang("file:///q.exabeam", None), Some(LanguageId::Exabeam));
        assert_eq!(lang("file:///q.datadog", None), Some(LanguageId::Datadog));
        assert_eq!(lang("file:///q.s1ql", None), Some(LanguageId::S1ql));
        assert_eq!(lang("file:///q.txt", Some("s1ql")), Some(LanguageId::S1ql));
        assert_eq!(
            lang("file:///q.txt", Some("datadog")),
            Some(LanguageId::Datadog)
        );
        assert_eq!(
            lang("file:///q.yara", Some("plaintext")),
            Some(LanguageId::Yara)
        );
        assert_eq!(lang("file:///q.yaral", None), Some(LanguageId::Yaral));
        assert_eq!(
            lang("file:///q.yl2", Some("plaintext")),
            Some(LanguageId::Yaral)
        );
    }

    /// sigma-1.0: `.sigma` and the id `sigma` are Sigma; a YAML document that
    /// does not read as Tide and reads as Sigma is too; a Tide object never is.
    #[test]
    fn a_sigma_document_is_sigma_and_a_tide_object_is_not() {
        let session = Session::default();
        let lang = |uri: &str, reported: Option<&str>| session.language_for(uri, reported);
        assert_eq!(lang("file:///q.sigma", None), Some(LanguageId::Sigma));
        assert_eq!(
            lang("file:///q.txt", Some("sigma")),
            Some(LanguageId::Sigma)
        );
        // `.yml` and `.yaml` are Tide's by suffix: the text decides.
        assert_eq!(lang("file:///q.yml", None), Some(LanguageId::TideYaml));
        let document = |uri: &str, reported: Option<&str>, text: &str| {
            session.document_language(uri, reported, text)
        };
        let rule = "title: t\nlogsource:\n  product: windows\ndetection:\n  selection:\n    A: 1\n  condition: selection\n";
        for (uri, reported) in [
            ("file:///q.yml", Some("yaml")),
            ("file:///q.yaml", None),
            ("file:///w/.github/rules/r.yml", Some("yaml")),
        ] {
            assert_eq!(
                document(uri, reported, rule),
                Some(LanguageId::Sigma),
                "{uri}"
            );
        }
        assert_eq!(
            document(
                "file:///q.yml",
                Some("yaml"),
                "correlation:\n  type: temporal\n"
            ),
            Some(LanguageId::Sigma)
        );
        assert_eq!(
            document(
                "file:///q.yml",
                Some("yaml"),
                "title: f\nfilter:\n  rules: any\n"
            ),
            Some(LanguageId::Sigma)
        );
        // Both halves of a rule are needed, in one document.
        for text in [
            "title: t\ndetection:\n  condition: a\n",
            "title: t\nlogsource:\n  product: windows\n",
            "detection:\n  condition: a\n---\nlogsource:\n  product: windows\n",
            "name: CI\non: push\njobs:\n  filter:\n    runs-on: x\n",
            "# correlation:\n  # filter:\nkey: 1\n",
        ] {
            assert_eq!(
                document("file:///q.yml", Some("yaml"), text),
                None,
                "{text}"
            );
        }
        // A Tide object is Tide's, by its schema, its `objects/` folder or its
        // id, whatever keys it carries.
        let tide = "metadata:\n  schema: rule::1.0\n".to_owned() + rule;
        assert_eq!(
            document("file:///w/q.yml", Some("yaml"), &tide),
            Some(LanguageId::TideYaml)
        );
        assert_eq!(
            document("file:///w/objects/rules/q.yaml", Some("yaml"), rule),
            Some(LanguageId::TideYaml)
        );
        assert_eq!(
            document("file:///w/q.yml", Some("opentide-yaml"), rule),
            Some(LanguageId::TideYaml)
        );
        // A raw file of another language is never Sigma.
        assert_eq!(
            document("file:///w/q.kql", Some("kql"), rule),
            Some(LanguageId::Kql)
        );
    }

    #[test]
    fn configuration_toml_is_opentide_config_and_other_toml_is_not_read() {
        let session = Session::default();
        let lang = |uri: &str, reported: Option<&str>| session.language_for(uri, reported);
        let sharing = "file:///w/.opentide/configurations/sharing.toml";
        assert_eq!(lang(sharing, Some("toml")), Some(LanguageId::Config));
        assert_eq!(lang(sharing, Some("kql")), Some(LanguageId::Config));
        assert_eq!(
            lang(
                "file:///w/.opentide/configurations/platforms/sentinel.toml",
                None
            ),
            Some(LanguageId::Config)
        );
        assert_eq!(lang("file:///w/Cargo.toml", Some("toml")), None);
        assert_eq!(lang("file:///w/pyproject.toml", None), None);
        // The id alone does not make a file a configuration file.
        assert_eq!(lang("file:///w/Cargo.toml", Some("opentide-config")), None);
    }

    #[test]
    fn the_hosts_reader_of_the_base_revision_is_the_one_registered() {
        use std::sync::atomic::{AtomicBool, Ordering};
        static ASKED: AtomicBool = AtomicBool::new(false);
        // Other tests of this process see no base for their roots.
        set_read_base(|root| {
            if root == Path::new("base-revision-test") {
                ASKED.store(true, Ordering::Relaxed);
            }
            None
        });
        let read = read_base().expect("the reader registered");
        assert!(read(Path::new("base-revision-test")).is_none());
        assert!(ASKED.load(Ordering::Relaxed));
    }

    #[test]
    fn host_info_names_the_engine_and_no_host_by_default() {
        let info = host_info();
        assert_eq!(info["engine"], crate::VERSION);
        assert_eq!(info["catalog"], "models");
    }

    /// A folder of YAML as the walk meets it: files, a byte-order mark, a file that is
    /// not UTF-8, a folder, links to a file, to a folder and to nothing, and a pipe.
    #[cfg(unix)]
    fn yaml_tree(name: &str) -> PathBuf {
        use std::os::unix::fs::symlink;
        let base = std::env::temp_dir().join(format!("opentide-lsp-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("sub")).unwrap();
        std::fs::write(base.join("a.yaml"), "k: 1\n").unwrap();
        std::fs::write(base.join("b.yml"), "\u{feff}k: 2\n").unwrap();
        std::fs::write(base.join("c.txt"), "k: 3\n").unwrap();
        std::fs::write(base.join("bad.yaml"), [0xff, 0xfe, b'\n']).unwrap();
        std::fs::write(base.join("sub/d.yaml"), "k: 4\n").unwrap();
        symlink(base.join("a.yaml"), base.join("link.yaml")).unwrap();
        symlink(base.join("sub"), base.join("dirlink")).unwrap();
        symlink(base.join("missing.yaml"), base.join("dangling.yaml")).unwrap();
        symlink(base.join("missing.txt"), base.join("dangling.txt")).unwrap();
        // A pipe is neither a file nor a folder; the tool may be missing.
        let _ = std::process::Command::new("mkfifo")
            .arg(base.join("pipe.yaml"))
            .status();
        base
    }

    #[cfg(unix)]
    #[test]
    fn yaml_files_reads_every_yaml_file_and_link_to_one_in_name_order() {
        let base = yaml_tree("yaml-files");
        let shown = |name: &str| base.join(name).display().to_string();
        // A link to a device reads as an empty text, and is no file.
        std::os::unix::fs::symlink("/dev/null", base.join("device.yaml")).unwrap();
        assert_eq!(
            yaml_files(&base),
            vec![
                (shown("a.yaml"), "k: 1\n".to_string()),
                (shown("b.yml"), "k: 2\n".to_string()),
                (shown("link.yaml"), "k: 1\n".to_string()),
                (shown("sub/d.yaml"), "k: 4\n".to_string()),
            ]
        );
        assert!(yaml_files(&base.join("missing")).is_empty());
        let _ = std::fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn the_workspace_walk_finds_the_same_files_and_the_links_to_nothing() {
        let base = yaml_tree("yaml-files-in");
        let shown = |name: &str| base.join(name).display().to_string();
        let walk = yaml_files_in(&opentide_workspace::OsFs, &base);
        let found: Vec<(String, String, bool)> = walk
            .files
            .iter()
            .map(|f| (f.path.clone(), f.text.clone(), f.symlink))
            .collect();
        assert_eq!(
            found,
            vec![
                (shown("a.yaml"), "k: 1\n".to_string(), false),
                (shown("b.yml"), "k: 2\n".to_string(), false),
                (shown("link.yaml"), "k: 1\n".to_string(), true),
                (shown("sub/d.yaml"), "k: 4\n".to_string(), false),
            ]
        );
        // Only a YAML link to no file is waited for: not `dangling.txt`, not the pipe.
        assert_eq!(walk.dangling, vec![shown("dangling.yaml")]);
        let _ = std::fs::remove_dir_all(&base);
    }
}
