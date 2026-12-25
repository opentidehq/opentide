//! The correctness check of the language server's incremental analysis
//! (#1777): after any sequence of edits, what a server that was told of each
//! change publishes is what a server that starts on the disk as it is now,
//! with the same documents open, publishes.
//!
//! A seeded generator builds a small workspace and applies random sequences
//! of editor and disk operations through the server's real message paths
//! (`didOpen`, `didChange`, `didClose`, `workspace/didChangeWatchedFiles`).
//! After every step it compares what the client sees from the kept server
//! with what the client of a fresh server sees. A push client sees the last
//! `publishDiagnostics` of each open document; a pull client holds what its
//! `textDocument/diagnostic` and `workspace/diagnostic` requests (with the
//! result ids it holds) report, as VS Code does. A failure prints the
//! sequence shrunk to the steps that still diverge.
//!
//! The servers are [`MessageSession`]s on the real disk, one message to a
//! batch, so a sequence costs milliseconds. The process-wide engine state
//! (declared datasets, catalogs) makes this a test binary of its own.
//!
//! The sequences are dealt out to [`PARTS`] tests: nextest runs each in a
//! process of its own, side by side, which the threads of one process cannot
//! do. The settings below are of the whole run, whatever part a seed is in.
//! A pull request runs the first [`FEW`] sequences of each part, in tests of
//! their own; a push to a base branch and the nightly run them all.
//!
//! - `OPENTIDE_DIFF_SEQUENCES`: how many sequences (200)
//! - `OPENTIDE_DIFF_SEED`: the first seed (1); `OPENTIDE_DIFF_ONLY` runs that
//!   one seed alone, as the failure message names it
//! - `OPENTIDE_DIFF_STEPS`: operations to a sequence (14)
//!
//! The generator leaves nothing out: every operation is made to every kind of
//! client, on any path, open or not.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a panic is a failed test")]

use opentide_lsp::MessageSession;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// What the file watcher reports about a path.
const CREATED: u8 = 1;
const CHANGED: u8 = 2;
const DELETED: u8 = 3;

const OBJECTIVE: &str = "00000000-0000-4000-8002-000000000001";

/// The paths the operations use, below `objects/`.
const PATHS: &[&str] = &[
    "rules/a.yaml",
    "rules/b.yaml",
    "rules/c.yaml",
    "rules/team/d.yaml",
    "linked/t.yaml",
];

// ---------------------------------------------------------------------------
// A small deterministic generator (no dependency: a seed reproduces).

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() >> 33).unwrap() % n.max(1)
    }
}

// ---------------------------------------------------------------------------
// What a rule file says.

/// A rule's text, as a few fields that matter to the checks.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Spec {
    /// Which of the UUIDs (`None`: the file has no UUID).
    uuid: Option<u8>,
    /// A top-level `uuid` too (`None`: none): the object is the one it names
    /// and `metadata.uuid` is what the duplicate-id check lists.
    top: Option<u8>,
    /// Which of the names, which the cross-rule checks compare.
    name: u8,
    /// The table the Sentinel query reads: 0 a known one, 1 an undeclared.
    table: u8,
    /// Platform blocks that compare names across rules: 0 none, 1 Graylog and
    /// Google SecOps, 2 Exabeam.
    blocks: u8,
    /// A counter: what a keystroke changes.
    typed: u32,
    /// The YAML does not load.
    broken: bool,
}

impl Spec {
    fn new(rng: &mut Rng) -> Self {
        Self {
            uuid: Some(u8::try_from(rng.below(4)).unwrap()),
            top: (rng.below(4) == 0).then(|| u8::try_from(rng.below(4)).unwrap()),
            name: u8::try_from(rng.below(3)).unwrap(),
            table: 0,
            blocks: u8::try_from(rng.below(3)).unwrap(),
            typed: 0,
            broken: false,
        }
    }

    fn text(&self) -> String {
        if self.broken {
            return "name: [\n".to_string();
        }
        let uuid = self
            .uuid
            .map(|n| format!("  uuid: 00000000-0000-4000-8003-{n:012}\n"))
            .unwrap_or_default();
        let top = self
            .top
            .map(|n| format!("uuid: 00000000-0000-4000-8003-{n:012}\n"))
            .unwrap_or_default();
        let table = ["SecurityEvent", "Contoso_Audit_CL"][usize::from(self.table)];
        let blocks = match self.blocks {
            1 => "  graylog:\n    enabled: true\n  google_secops:\n    enabled: true\n",
            2 => "  exabeam:\n    enabled: true\n",
            _ => "",
        };
        format!(
            "name: Rule {}\n{top}metadata:\n{uuid}  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  \
             modified: 2026-01-02\n  tlp: clear\ndescription: typed {}\nstatus: STAGING\n\
             detection_model: {OBJECTIVE}\nconfigurations:\n  sentinel:\n    enabled: true\n    \
             query: |\n      {table}\n      | where EventID == 4688\n{blocks}",
            self.name, self.typed
        )
    }

    /// One field changed: what an edit does.
    fn mutated(&self, rng: &mut Rng) -> Self {
        let mut next = self.clone();
        match rng.below(9) {
            8 => next.top = (rng.below(2) == 0).then(|| u8::try_from(rng.below(4)).unwrap()),
            0 | 1 => next.typed += 1,
            2 => next.name = u8::try_from(rng.below(3)).unwrap(),
            3 => next.uuid = Some(u8::try_from(rng.below(4)).unwrap()),
            4 => next.table = 1 - next.table,
            5 => next.blocks = u8::try_from(rng.below(3)).unwrap(),
            6 => next.broken = !next.broken,
            _ => next.uuid = None,
        }
        next
    }
}

/// A deployment state shard's text.
fn shard_text(kind: u8, uuid: u8) -> String {
    let id = format!("00000000-0000-4000-8003-{uuid:012}");
    match kind {
        // A platform that stores no external ids.
        0 => format!(
            r#"{{"schema":"deployment.state::1.0","object_uuid":"{id}","platforms":{{"sentinel":{{"prod":"12"}}}}}}"#
        ),
        // Not JSON.
        1 => "{".to_string(),
        // Another object's.
        _ => format!(
            r#"{{"schema":"deployment.state::1.0","object_uuid":"00000000-0000-4000-8003-{:012}","platforms":{{}}}}"#,
            (uuid + 1) % 4
        ),
    }
}

// ---------------------------------------------------------------------------
// Operations.

#[derive(Clone, Debug)]
enum Op {
    /// A keystroke or a field changed in a file: in the editor when it is
    /// open, else on disk.
    Edit {
        path: usize,
        seed: u64,
    },
    /// An open file saved: its buffer is written to disk.
    Save {
        path: usize,
    },
    Open {
        path: usize,
    },
    Close {
        path: usize,
    },
    /// A file written on disk (created or replaced).
    Create {
        path: usize,
        seed: u64,
    },
    Delete {
        path: usize,
    },
    Rename {
        from: usize,
        to: usize,
    },
    Copy {
        from: usize,
        to: usize,
    },
    /// A file replaced by a link to another.
    Link {
        path: usize,
        to: usize,
    },
    /// A link written through: its target changes, the watcher reports the
    /// target (`through`) or the link.
    WriteThrough {
        path: usize,
        seed: u64,
        report_target: bool,
    },
    Shard {
        uuid: u8,
        kind: u8,
        nested: bool,
    },
    DeleteShard {
        uuid: u8,
        nested: bool,
    },
    Visibility {
        declared: bool,
    },
}

impl Op {
    fn random(rng: &mut Rng) -> Self {
        let path = rng.below(PATHS.len());
        let other = rng.below(PATHS.len());
        let seed = rng.next();
        match rng.below(100) {
            0..=29 => Self::Edit { path, seed },
            30..=36 => Self::Save { path },
            37..=46 => Self::Open { path },
            47..=54 => Self::Close { path },
            55..=60 => Self::Create { path, seed },
            61..=65 => Self::Delete { path },
            66..=70 => Self::Rename {
                from: path,
                to: other,
            },
            71..=75 => Self::Copy {
                from: path,
                to: other,
            },
            76..=80 => Self::Link { path, to: other },
            81..=83 => Self::WriteThrough {
                path,
                seed,
                report_target: rng.below(2) == 0,
            },
            84..=90 => Self::Shard {
                uuid: u8::try_from(rng.below(4)).unwrap(),
                kind: u8::try_from(rng.below(3)).unwrap(),
                nested: rng.below(3) == 0,
            },
            91..=94 => Self::DeleteShard {
                uuid: u8::try_from(rng.below(4)).unwrap(),
                nested: rng.below(3) == 0,
            },
            _ => Self::Visibility {
                declared: rng.below(2) == 0,
            },
        }
    }
}

/// What a client holds of one document or file: its result id and findings.
type Held = BTreeMap<String, (String, Vec<Value>)>;

/// A client of one kind, and the server it talks to.
struct Client {
    session: MessageSession,
    pull: bool,
    watch: bool,
    next_id: u64,
    /// A push client's view: the last diagnostics published for each URI.
    published: BTreeMap<String, Vec<Value>>,
    /// A pull client's view: what the pulls reported for each URI.
    held: Held,
}

impl Client {
    fn start(root: &Path, pull: bool, watch: bool) -> Self {
        let mut client = Self {
            session: MessageSession::new(),
            pull,
            watch,
            next_id: 1,
            published: BTreeMap::new(),
            held: Held::new(),
        };
        let mut capabilities = json!({});
        if watch {
            capabilities["workspace"]["didChangeWatchedFiles"] =
                json!({ "dynamicRegistration": true, "relativePatternSupport": true });
        }
        if pull {
            capabilities["textDocument"]["diagnostic"] = json!({ "dynamicRegistration": false });
            capabilities["workspace"]["diagnostics"] = json!({ "refreshSupport": true });
        }
        client.request(
            "initialize",
            json!({ "processId": null, "rootUri": file_uri(root), "capabilities": capabilities }),
        );
        client.notify("initialized", json!({}));
        client
    }

    fn take(&mut self, messages: &[String]) -> Vec<Value> {
        let messages: Vec<Value> = messages
            .iter()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect();
        for message in &messages {
            if message["method"] == "textDocument/publishDiagnostics" {
                let uri = message["params"]["uri"].as_str().unwrap().to_string();
                let found = message["params"]["diagnostics"]
                    .as_array()
                    .cloned()
                    .unwrap_or_default();
                self.published.insert(uri, found);
            }
        }
        messages
    }

    fn notify(&mut self, method: &str, params: Value) {
        let out = self
            .session
            .handle(&json!({ "jsonrpc": "2.0", "method": method, "params": params }).to_string());
        self.take(&out);
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let out = self.session.handle(
            &json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }).to_string(),
        );
        let messages = self.take(&out);
        let response = messages
            .into_iter()
            .find(|m| m.get("id") == Some(&json!(id)) && m.get("method").is_none())
            .unwrap_or_else(|| panic!("{method}: no response"));
        // An error is an answer the comparison cannot use: it would be the
        // same on both servers.
        assert!(response.get("error").is_none(), "{method}: {response}");
        response
    }

    fn open(&mut self, path: &Path, text: &str, version: i64) {
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": file_uri(path), "languageId": "opentide-yaml",
                "version": version, "text": text } }),
        );
    }

    fn change(&mut self, path: &Path, text: &str, version: i64) {
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": file_uri(path), "version": version },
                "contentChanges": [{ "text": text }] }),
        );
    }

    fn close(&mut self, path: &Path) {
        self.notify(
            "textDocument/didClose",
            json!({ "textDocument": { "uri": file_uri(path) } }),
        );
        self.published.remove(&file_uri(path));
        self.held.remove(&file_uri(path));
    }

    fn watched(&mut self, changes: &[(PathBuf, u8)]) {
        if self.watch && !changes.is_empty() {
            let changes: Vec<Value> = changes
                .iter()
                .map(|(path, kind)| json!({ "uri": file_uri(path), "type": kind }))
                .collect();
            self.notify(
                "workspace/didChangeWatchedFiles",
                json!({ "changes": changes }),
            );
        }
    }

    /// A pull client asks for each open document and the workspace, and holds
    /// what they report.
    fn pull_all(&mut self, open: &[PathBuf]) {
        if !self.pull {
            return;
        }
        for path in open {
            let uri = file_uri(path);
            let previous = self.held.get(&uri).map(|(id, _)| id.clone());
            let report = self.request(
                "textDocument/diagnostic",
                json!({ "textDocument": { "uri": uri }, "previousResultId": previous }),
            );
            self.hold(&uri, &report["result"]);
        }
        let previous: Vec<Value> = self
            .held
            .iter()
            .map(|(uri, (id, _))| json!({ "uri": uri, "value": id }))
            .collect();
        let report = self.request(
            "workspace/diagnostic",
            json!({ "previousResultIds": previous }),
        );
        for item in report["result"]["items"]
            .as_array()
            .cloned()
            .unwrap_or_default()
        {
            let uri = item["uri"].as_str().unwrap().to_string();
            self.hold(&uri, &item);
        }
    }

    fn hold(&mut self, uri: &str, report: &Value) {
        if report["kind"].as_str() == Some("full") {
            let id = report["resultId"].as_str().unwrap_or_default().to_string();
            let items = report["items"].as_array().cloned().unwrap_or_default();
            self.held.insert(uri.to_string(), (id, items));
        }
    }

    /// What the client sees, by URI, without what is empty.
    fn view(&self) -> BTreeMap<String, Vec<Value>> {
        let source: BTreeMap<String, Vec<Value>> = if self.pull {
            self.held
                .iter()
                .map(|(uri, (_, items))| (uri.clone(), items.clone()))
                .collect()
        } else {
            self.published.clone()
        };
        source
            .into_iter()
            .filter(|(_, items)| !items.is_empty())
            .collect()
    }
}

fn file_uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

// ---------------------------------------------------------------------------
// The world a sequence runs in.

struct World {
    root: PathBuf,
    /// Open documents: the buffer's text and its version.
    open: BTreeMap<usize, (String, i64)>,
    /// What each real file says, by path, so an edit changes one field.
    specs: BTreeMap<usize, Spec>,
    kept: Client,
    pull: bool,
    watch: bool,
}

impl World {
    fn new(name: &str, seed: u64, pull: bool, watch: bool) -> Self {
        let root =
            std::env::temp_dir().join(format!("opentide-diff-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for folder in ["objects/rules/team", "objects/linked", "objects/objectives"] {
            std::fs::create_dir_all(root.join(folder)).unwrap();
        }
        std::fs::create_dir_all(root.join(".opentide/states/deployment/team")).unwrap();
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        let objective = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects/objective-1.0.yaml"),
        )
        .unwrap();
        std::fs::write(root.join("objects/objectives/o.yaml"), objective).unwrap();
        // Some files to begin with: the ones a seed picks.
        let mut rng = Rng::new(seed ^ 0xABCD);
        let mut specs = BTreeMap::new();
        for (index, path) in PATHS.iter().enumerate() {
            if rng.below(3) != 0 {
                let spec = Spec::new(&mut rng);
                std::fs::write(root.join("objects").join(path), spec.text()).unwrap();
                specs.insert(index, spec);
            }
        }
        let kept = Client::start(&root, pull, watch);
        Self {
            root,
            open: BTreeMap::new(),
            specs,
            kept,
            pull,
            watch,
        }
    }

    fn path(&self, index: usize) -> PathBuf {
        self.root.join("objects").join(PATHS[index])
    }

    fn is_link(&self, index: usize) -> bool {
        std::fs::symlink_metadata(self.path(index)).is_ok_and(|m| m.file_type().is_symlink())
    }

    fn exists(&self, index: usize) -> bool {
        self.path(index).is_file()
    }

    fn open_paths(&self) -> Vec<PathBuf> {
        self.open.keys().map(|i| self.path(*i)).collect()
    }

    fn write(&mut self, index: usize, spec: &Spec) -> PathBuf {
        let path = self.path(index);
        // A link is replaced by the file, not written through.
        let _ = std::fs::remove_file(&path);
        std::fs::write(&path, spec.text()).unwrap();
        self.specs.insert(index, spec.clone());
        path
    }

    fn shard_path(&self, uuid: u8, nested: bool) -> PathBuf {
        let folder = if nested { "team" } else { "" };
        self.root
            .join(".opentide/states/deployment")
            .join(folder)
            .join(format!("00000000-0000-4000-8003-{uuid:012}.json"))
    }

    /// Apply `op` to the disk and the kept server. Whether it did anything.
    fn apply(&mut self, op: &Op) -> bool {
        match *op {
            Op::Edit { path, seed } => self.apply_edit(path, seed),
            Op::Save { path } => {
                let Some((text, _)) = self.open.get(&path).cloned() else {
                    return false;
                };
                let p = self.path(path);
                if self.is_link(path) {
                    return false;
                }
                std::fs::write(&p, text).unwrap();
                self.kept.watched(&[(p, CHANGED)]);
                true
            }
            Op::Open { path } => {
                if self.open.contains_key(&path) || !self.exists(path) {
                    return false;
                }
                let p = self.path(path);
                let text = std::fs::read_to_string(&p).unwrap();
                self.open.insert(path, (text.clone(), 1));
                self.kept.open(&p, &text, 1);
                true
            }
            Op::Close { path } => {
                if self.open.remove(&path).is_none() {
                    return false;
                }
                let p = self.path(path);
                self.kept.close(&p);
                true
            }
            Op::Create { path, seed } => {
                let mut rng = Rng::new(seed);
                let existed = self.exists(path);
                let spec = Spec::new(&mut rng);
                let p = self.write(path, &spec);
                self.kept
                    .watched(&[(p, if existed { CHANGED } else { CREATED })]);
                true
            }
            Op::Delete { path } => {
                if !self.path(path).exists() && !self.is_link(path) {
                    return false;
                }
                let p = self.path(path);
                std::fs::remove_file(&p).unwrap();
                self.specs.remove(&path);
                self.kept.watched(&[(p, DELETED)]);
                true
            }
            Op::Rename { from, to } => self.apply_rename(from, to),
            Op::Copy { from, to } => self.apply_copy_file(from, to),
            Op::Link { path, to } => self.apply_link(path, to),
            Op::WriteThrough {
                path,
                seed,
                report_target,
            } => {
                if !self.is_link(path) || !self.exists(path) {
                    return false;
                }
                let link = self.path(path);
                let target = std::fs::canonicalize(&link).unwrap();
                let mut rng = Rng::new(seed);
                std::fs::write(&link, Spec::new(&mut rng).text()).unwrap();
                let reported = if report_target { target } else { link };
                self.kept.watched(&[(reported, CHANGED)]);
                true
            }
            Op::Shard { uuid, kind, nested } => self.apply_shard(uuid, kind, nested),
            Op::DeleteShard { uuid, nested } => {
                let p = self.shard_path(uuid, nested);
                if !p.exists() {
                    return false;
                }
                std::fs::remove_file(&p).unwrap();
                self.kept.watched(&[(p, DELETED)]);
                true
            }
            Op::Visibility { declared } => self.apply_visibility(declared),
        }
    }

    fn apply_edit(&mut self, path: usize, seed: u64) -> bool {
        let mut rng = Rng::new(seed);
        if let Some((_, version)) = self.open.get(&path).cloned() {
            let spec = self
                .specs
                .get(&path)
                .cloned()
                .unwrap_or_else(|| Spec::new(&mut rng));
            let next = spec.mutated(&mut rng);
            let text = next.text();
            self.specs.insert(path, next);
            self.open.insert(path, (text.clone(), version + 1));
            let p = self.path(path);
            self.kept.change(&p, &text, version + 1);
            return true;
        }
        if !self.exists(path) || self.is_link(path) {
            return false;
        }
        let next = self
            .specs
            .get(&path)
            .cloned()
            .unwrap_or_else(|| Spec::new(&mut rng))
            .mutated(&mut rng);
        let p = self.write(path, &next);
        self.kept.watched(&[(p, CHANGED)]);
        true
    }

    fn apply_rename(&mut self, from: usize, to: usize) -> bool {
        if from == to || !self.exists(from) {
            return false;
        }
        let (a, b) = (self.path(from), self.path(to));
        let existed = b.exists();
        std::fs::rename(&a, &b).unwrap();
        if let Some(spec) = self.specs.remove(&from) {
            self.specs.insert(to, spec);
        }
        self.kept
            .watched(&[(a, DELETED), (b, if existed { CHANGED } else { CREATED })]);
        true
    }

    fn apply_copy_file(&mut self, from: usize, to: usize) -> bool {
        if from == to || self.open.contains_key(&to) || !self.exists(from) || self.is_link(from) {
            return false;
        }
        let (a, b) = (self.path(from), self.path(to));
        let existed = b.exists();
        let _ = std::fs::remove_file(&b);
        std::fs::copy(&a, &b).unwrap();
        if let Some(spec) = self.specs.get(&from).cloned() {
            self.specs.insert(to, spec);
        }
        self.kept
            .watched(&[(b, if existed { CHANGED } else { CREATED })]);
        true
    }

    fn apply_link(&mut self, path: usize, to: usize) -> bool {
        if path == to || !self.exists(to) || self.is_link(to) {
            return false;
        }
        let (link, target) = (self.path(path), self.path(to));
        let existed = link.exists() || self.is_link(path);
        let _ = std::fs::remove_file(&link);
        std::os::unix::fs::symlink(&target, &link).unwrap();
        self.specs.remove(&path);
        self.kept
            .watched(&[(link, if existed { CHANGED } else { CREATED })]);
        true
    }

    fn apply_shard(&mut self, uuid: u8, kind: u8, nested: bool) -> bool {
        let p = self.shard_path(uuid, nested);
        let existed = p.exists();
        std::fs::write(&p, shard_text(kind, uuid)).unwrap();
        self.kept
            .watched(&[(p, if existed { CHANGED } else { CREATED })]);
        true
    }

    fn apply_visibility(&mut self, declared: bool) -> bool {
        let p = self.root.join(".opentide/configurations/visibility.toml");
        let existed = p.exists();
        let text = if declared {
            "[[logsources]]\nname = \"Contoso_Audit_CL\"\ndescription = \"Audit\"\nsystem = \"sentinel\"\n"
        } else {
            "[[logsources]]\nname = \"Other_CL\"\ndescription = \"Other\"\nsystem = \"sentinel\"\n"
        };
        std::fs::write(&p, text).unwrap();
        self.kept
            .watched(&[(p, if existed { CHANGED } else { CREATED })]);
        true
    }

    /// What a fresh server's client sees on the disk as it is now, with the
    /// documents that are open now.
    fn fresh_view(&self) -> BTreeMap<String, Vec<Value>> {
        let mut fresh = Client::start(&self.root, self.pull, self.watch);
        for (index, (text, version)) in &self.open {
            fresh.open(&self.path(*index), text, *version);
        }
        fresh.pull_all(&self.open_paths());
        fresh.view()
    }

    fn kept_view(&mut self) -> BTreeMap<String, Vec<Value>> {
        let open = self.open_paths();
        self.kept.pull_all(&open);
        self.kept.view()
    }
}

/// What differs between two views, by URI relative to `root`.
fn difference(
    root: &Path,
    kept: &BTreeMap<String, Vec<Value>>,
    fresh: &BTreeMap<String, Vec<Value>>,
) -> Option<String> {
    let prefix = format!("file://{}/", root.display());
    let short = |uri: &String| uri.strip_prefix(&prefix).unwrap_or(uri).to_string();
    let codes = |found: &Vec<Value>| -> String {
        found
            .iter()
            .map(|d| {
                format!(
                    "{}@{}",
                    d["code"].as_str().unwrap_or("?"),
                    d["range"]["start"]["line"]
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut out = String::new();
    for uri in kept
        .keys()
        .chain(fresh.keys())
        .collect::<std::collections::BTreeSet<_>>()
    {
        let (a, b) = (kept.get(uri), fresh.get(uri));
        if a != b {
            let _ = writeln!(
                out,
                "  {}\n    kept:  [{}]\n    fresh: [{}]",
                short(uri),
                a.map(codes).unwrap_or_default(),
                b.map(codes).unwrap_or_default()
            );
        }
    }
    (!out.is_empty()).then_some(out)
}

/// The first divergence of a sequence: the step it was after, and what
/// differs.
fn run(ops: &[Op], seed: u64, pull: bool, watch: bool) -> Option<(usize, String)> {
    let mut world = World::new(&format!("s{seed}"), seed, pull, watch);
    let mut found = None;
    for (step, op) in ops.iter().enumerate() {
        if !world.apply(op) {
            continue;
        }
        let kept = world.kept_view();
        let fresh = world.fresh_view();
        if let Some(difference) = difference(&world.root, &kept, &fresh) {
            found = Some((step, difference));
            break;
        }
    }
    let _ = std::fs::remove_dir_all(&world.root);
    found
}

/// `ops` with every step that can go removed while it still diverges.
fn shrink(mut ops: Vec<Op>, seed: u64, pull: bool, watch: bool) -> Vec<Op> {
    loop {
        let mut shrunk = false;
        let mut i = ops.len();
        while i > 0 {
            i -= 1;
            let mut fewer = ops.clone();
            fewer.remove(i);
            if run(&fewer, seed, pull, watch).is_some() {
                ops = fewer;
                shrunk = true;
            }
        }
        if !shrunk {
            return ops;
        }
    }
}

fn env(name: &str, default: u64) -> u64 {
    match std::env::var(name) {
        Ok(value) => value
            .parse()
            .unwrap_or_else(|_| panic!("{name}={value}: not a number")),
        Err(_) => default,
    }
}

/// The sequence of `seed`: its operations and the kind of client.
fn sequence(seed: u64, steps: usize) -> (Vec<Op>, bool, bool) {
    let mut rng = Rng::new(seed);
    let ops = (0..steps).map(|_| Op::random(&mut rng)).collect();
    // Every kind of client in turn. A push client that does not watch files
    // is left out: nothing tells the server of a change on disk, so it
    // republishes nothing until a message of the client's makes it look
    // (what a fresh server's first request does), and the comparison would
    // be of the client, not the server.
    let kind = seed % 3;
    (ops, kind != 0, kind != 2)
}

/// The server installs a workspace's declared datasets process-wide (#2360):
/// two tests of this binary run at once under `cargo test` (one process,
/// several threads), so each holds this lock and never sees the other's
/// datasets. nextest runs each test in a process of its own, where it is free.
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// The lock, even after a test that held it failed.
fn serial() -> std::sync::MutexGuard<'static, ()> {
    SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// How many tests share the sequences. No multiple of three, so each part has
/// every kind of client ([`sequence`]).
const PARTS: u64 = 8;

/// How many sequences of a part the test of its first ones runs: short enough
/// for a pull request (`scripts/ci/slow_tests.py`).
const FEW: usize = 6;

/// Two tests for each part, the sequences whose seed is the part modulo
/// [`PARTS`]: the first [`FEW`], and all of them.
macro_rules! parts {
    ($($few:ident, $name:ident = $part:literal),+ $(,)?) => {
        $(
            #[test]
            fn $few() {
                incremental_findings_equal_a_fresh_servers($part, FEW);
            }

            #[test]
            fn $name() {
                incremental_findings_equal_a_fresh_servers($part, usize::MAX);
            }
        )+

        /// Every seed is in a part that a test runs.
        #[test]
        fn the_parts_are_every_sequence() {
            let parts: Vec<u64> = vec![$($part),+];
            assert_eq!(parts, (0..PARTS).collect::<Vec<_>>());
        }
    };
}

parts! {
    a_few_findings_equal_a_fresh_servers_part_0, incremental_findings_equal_a_fresh_servers_part_0 = 0,
    a_few_findings_equal_a_fresh_servers_part_1, incremental_findings_equal_a_fresh_servers_part_1 = 1,
    a_few_findings_equal_a_fresh_servers_part_2, incremental_findings_equal_a_fresh_servers_part_2 = 2,
    a_few_findings_equal_a_fresh_servers_part_3, incremental_findings_equal_a_fresh_servers_part_3 = 3,
    a_few_findings_equal_a_fresh_servers_part_4, incremental_findings_equal_a_fresh_servers_part_4 = 4,
    a_few_findings_equal_a_fresh_servers_part_5, incremental_findings_equal_a_fresh_servers_part_5 = 5,
    a_few_findings_equal_a_fresh_servers_part_6, incremental_findings_equal_a_fresh_servers_part_6 = 6,
    a_few_findings_equal_a_fresh_servers_part_7, incremental_findings_equal_a_fresh_servers_part_7 = 7,
}

/// After any of the first `most` edit sequences of `part`, the findings of the
/// kept server are those of a fresh one.
fn incremental_findings_equal_a_fresh_servers(part: u64, most: usize) {
    let _serial = serial();
    let count = env("OPENTIDE_DIFF_SEQUENCES", 200);
    let first = env("OPENTIDE_DIFF_SEED", 1);
    let steps = usize::try_from(env("OPENTIDE_DIFF_STEPS", 14)).unwrap();
    let only = std::env::var("OPENTIDE_DIFF_ONLY")
        .ok()
        .and_then(|v| v.parse::<u64>().ok());
    let seeds: Vec<u64> = match only {
        Some(seed) => vec![seed],
        None => (first..first + count).collect(),
    };
    // A regression diverges in many sequences, and shrinking costs more than
    // a pass: print each failure as it is found, and stop after a few, those
    // of the other parts in this process counted (`cargo test`, the nightly).
    const MAX_FAILURES: usize = 5;
    static FAILURES: AtomicUsize = AtomicUsize::new(0);
    assert!(
        FAILURES.load(Ordering::Relaxed) < MAX_FAILURES,
        "not run: {MAX_FAILURES} sequences of the other parts diverge"
    );
    let mut failures = Vec::new();
    let own = seeds.into_iter().filter(|seed| seed % PARTS == part);
    for seed in own.take(most) {
        let (ops, pull, watch) = sequence(seed, steps);
        let Some((first_step, first)) = run(&ops, seed, pull, watch) else {
            continue;
        };
        let kind = format!(
            "{} client, {}",
            if pull { "pull" } else { "push" },
            if watch { "watching" } else { "not watching" }
        );
        // A divergence that does not happen again is a race (the workspace
        // loads on a thread of its own): it is reported as it was seen.
        let reproduces = (0..3).any(|_| run(&ops, seed, pull, watch).is_some());
        let shrunk = reproduces.then(|| shrink(ops.clone(), seed, pull, watch));
        let again = shrunk
            .as_ref()
            .and_then(|shrunk| run(shrunk, seed, pull, watch).map(|found| (shrunk.clone(), found)));
        let (ops, step, difference, note) = match again {
            Some((shrunk, (step, difference))) => (shrunk, step, difference, ""),
            None => (
                ops,
                first_step,
                first,
                ", NOT REPRODUCED on three reruns or once shrunk: a race",
            ),
        };
        let mut message = format!(
            "seed {seed} ({kind}): after step {step} of {} (OPENTIDE_DIFF_ONLY={seed} reruns it{note})\n",
            ops.len()
        );
        for (i, op) in ops.iter().enumerate() {
            let _ = writeln!(message, "  {i}: {op:?}");
        }
        message.push_str(&difference);
        eprintln!("{message}");
        failures.push(message);
        if FAILURES.fetch_add(1, Ordering::Relaxed) + 1 >= MAX_FAILURES {
            break;
        }
    }
    assert!(
        failures.is_empty(),
        "{} sequence(s) diverge (the first {MAX_FAILURES} are shown):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The comparison is not vacuous: a file that cannot be parsed shows its
/// error to every kind of client as an open document, and a closed rule shows
/// its findings to a client that pulls the workspace. Without this a server that answered
/// nothing at all would pass the test above.
#[test]
fn the_harness_sees_a_known_fault() {
    let _serial = serial();
    for seed in 0..3 {
        let (_, pull, watch) = sequence(seed, 0);
        let mut world = World::new("canary", seed, pull, watch);
        std::fs::write(world.path(0), "name: [\n").unwrap();
        // A closed file that is a rule whose platform is not enabled.
        let rule = Spec {
            uuid: Some(1),
            top: None,
            name: 0,
            table: 0,
            blocks: 0,
            typed: 0,
            broken: false,
        };
        std::fs::write(world.path(1), rule.text()).unwrap();
        // The disk changed after the first workspace pull: a watching client
        // is told.
        world
            .kept
            .watched(&[(world.path(0), 1), (world.path(1), 1)]);
        assert!(world.apply(&Op::Open { path: 0 }));
        let view = world.kept_view();
        let codes = |index: usize| -> Vec<String> {
            view.get(&file_uri(&world.path(index)))
                .map(|found| {
                    found
                        .iter()
                        .map(|d| d["code"].as_str().unwrap_or_default().to_string())
                        .collect()
                })
                .unwrap_or_default()
        };
        let kind = format!(
            "seed {seed}: pull {pull}, watch {watch}: {:?}",
            view.keys().collect::<Vec<_>>()
        );
        assert!(codes(0).contains(&"yaml_parse".to_string()), "open {kind}");
        if pull {
            assert!(
                codes(1).contains(&"platform_not_enabled".to_string()),
                "closed {kind}: {:?}",
                codes(1)
            );
        }
        assert_eq!(difference(&world.root, &view, &world.fresh_view()), None);
        let _ = std::fs::remove_dir_all(&world.root);
    }
}
