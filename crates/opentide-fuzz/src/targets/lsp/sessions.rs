//! Language server sessions as typed operation sequences (#2777).
//!
//! A session is drawn, not parsed: the bytes choose how the client starts
//! (a workspace on disk or none, capabilities with and without UTF-8
//! positions, push or pull diagnostics, watching files or not, a workspace
//! supplied in `initializationOptions`) and then a sequence of typed
//! operations: open, edit a drawn range, save, close, a file written, deleted
//! or renamed on disk, a spurious or real watched-files event,
//! `opentide/didChangeWorkspace`, `$/cancelRequest`, a rename, every request
//! the server advertises (the public `opentide/*` ones included) and pulled
//! diagnostics. Never the debug-only `opentide/__*` methods: the replay builds
//! without `cfg(fuzzing)`, where those handlers exist.
//!
//! Two targets run the same plan:
//!
//! - `session` hands the server every message at once through
//!   [`opentide_lsp::serve`], so the whole sequence is one batch: the
//!   coalesced publishing, the cancellations and the `ContentModified`
//!   answers of a client that types faster than the server answers. The disk
//!   changes of the sequence are all made before it starts.
//! - `message_session` hands it one message at a time through
//!   [`opentide_lsp::MessageSession::handle`], the entry the WASM host's
//!   `LanguageServer::handle` wraps, each disk change just before its
//!   message.
//!
//! The oracles, after the precedent of
//! `crates/opentide-lsp/tests/incremental_differential.rs`: what the client of
//! the server that was told every change sees equals what the client of a
//! fresh server sees, on the disk and with the documents as the sequence left
//! them; every range the server sends for an open document lies in its text
//! ([`oracles::ranges_valid`]); and no handler answers `-32603`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

use arbitrary::Unstructured;
use opentide_core::{ByteSpan, Range, span_to_range};
use opentide_lsp::MessageSession;
use serde_json::{Value, json};

use crate::oracles;

/// The files the operations use, each with the language id a client reports
/// for it. Under `objects/` a YAML file is a Tide object.
const FILES: &[(&str, &str)] = &[
    ("objects/rules/a.yaml", "opentide-yaml"),
    ("objects/rules/b.yaml", "opentide-yaml"),
    ("objects/rules/team/c.yaml", "opentide-yaml"),
    ("queries/q.kql", "kql"),
    ("queries/s.spl", "spl"),
    ("yara/r.yar", "yara"),
];

/// The most operations of a session: the server starts twice per input.
const MAX_OPS: u32 = 20;

/// The text an edit inserts.
const SNIPPETS: &[&str] = &[
    "",
    " ",
    "\n",
    "é",
    "😀",
    "| where ",
    "$a",
    "name: ",
    "uuid: 00000000-0000-4000-8003-000000000001\n",
    "\"",
    "[",
    "\r\n",
];

/// Findings not fixed yet, as the diagnostic codes whose ranges are not
/// checked, with the issue that tracks each. `known.toml` holds the inputs
/// that show them: those run [`strict`], where nothing is tolerated, and must
/// fail; every other run, the random ones and a fuzzer's, goes on past them to
/// look for the next. The fix removes its row here in the same change.
const KNOWN: &[(&str, u32)] = &[
    // The range of a parse error at the end of a text with no newline starts
    // one line past the text.
    ("yaml_parse", 2797),
];

thread_local! {
    static STRICT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether `KNOWN` findings fail the runs of this thread (the replay of a
/// `known.toml` input asks for it) or are looked past (every other run).
pub fn strict(on: bool) {
    STRICT.set(on);
}

fn tolerated(code: &str) -> bool {
    !STRICT.get() && KNOWN.iter().any(|(known, _)| *known == code)
}

/// The server's state is partly process-wide (a workspace's declared datasets,
/// the catalogs): two sessions of one test binary at once, as `cargo test`
/// runs them, would see each other's. nextest runs each test in a process of
/// its own, where the lock is free.
static SERIAL: Mutex<()> = Mutex::new(());

// ---------------------------------------------------------------------------
// The draw.

/// How the client starts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Init {
    /// Capabilities that offer UTF-8 positions (the server picks UTF-16).
    pub utf8: bool,
    /// A pull client (`textDocument/diagnostic`), not a push one.
    pub pull: bool,
    /// The client watches files.
    pub watch: bool,
    /// Documents of `initializationOptions.workspace.documents`, by number.
    pub supplied: BTreeMap<usize, String>,
}

impl Init {
    /// Draws how a client starts. An input of zero bytes is the plainest
    /// client: push, watching, no UTF-8, nothing supplied.
    pub fn draw(u: &mut Unstructured<'_>) -> arbitrary::Result<Self> {
        let utf8 = u.arbitrary::<bool>()?;
        let pull = u.arbitrary::<bool>()?;
        let watch = u.arbitrary::<bool>()?;
        let mut supplied = BTreeMap::new();
        for _ in 0..u.int_in_range(0..=2)? {
            let number = u.int_in_range(0..=2)?;
            supplied.insert(number, rule_text(u)?);
        }
        Ok(Self {
            utf8,
            pull,
            // A push client that watches nothing is told of nothing on disk:
            // it would compare the client, not the server (the differential
            // test leaves it out for the same reason).
            watch: watch || !pull,
            supplied,
        })
    }

    fn capabilities(&self) -> Value {
        let mut capabilities = json!({});
        if self.utf8 {
            capabilities["general"]["positionEncodings"] = json!(["utf-8", "utf-16"]);
        }
        if self.watch {
            capabilities["workspace"]["didChangeWatchedFiles"] =
                json!({ "dynamicRegistration": true, "relativePatternSupport": true });
        }
        if self.pull {
            capabilities["textDocument"]["diagnostic"] = json!({ "dynamicRegistration": false });
            capabilities["workspace"]["diagnostics"] = json!({ "refreshSupport": true });
        }
        capabilities
    }

    /// The `initialize` request, over `root` when there is a workspace and
    /// with the supplied documents (as files below `base`).
    pub fn initialize(&self, id: u64, root: Option<&Path>, base: &Path) -> Value {
        let mut params = json!({
            "processId": null,
            "capabilities": self.capabilities(),
        });
        if let Some(root) = root {
            params["rootUri"] = json!(file_uri(root));
        }
        if !self.supplied.is_empty() {
            params["initializationOptions"] = json!({
                "workspace": { "documents": supplied_documents(&self.supplied, base) },
            });
        }
        json!({ "jsonrpc": "2.0", "id": id, "method": "initialize", "params": params })
    }
}

/// `[{ uri, text }]` of the supplied documents.
fn supplied_documents(supplied: &BTreeMap<usize, String>, base: &Path) -> Value {
    Value::Array(
        supplied
            .iter()
            .map(|(number, text)| json!({ "uri": supplied_uri(base, *number), "text": text }))
            .collect(),
    )
}

fn supplied_uri(base: &Path, number: usize) -> String {
    file_uri(&base.join(format!("objects/rules/supplied-{number}.yaml")))
}

/// What the client does, one step.
#[derive(Clone, Debug)]
pub enum Op {
    /// A buffer opened: the file's text on disk, or `text` when it has none
    /// (an unsaved new file).
    Open {
        file: usize,
        text: String,
    },
    Close {
        file: usize,
    },
    /// An incremental edit of the open buffer: bytes `from..to` of the text
    /// (snapped to characters, as an editor's range is) become `text`; `full`
    /// sends the whole new text instead of the range.
    Edit {
        file: usize,
        from: u32,
        to: u32,
        text: String,
        full: bool,
    },
    Save {
        file: usize,
    },
    /// A file written on disk, and reported when the client watches.
    Write {
        file: usize,
        text: String,
    },
    Delete {
        file: usize,
    },
    /// A file renamed on disk: a deleted and a created event.
    Rename {
        from: usize,
        to: usize,
    },
    /// A watched-files event for a file that did not change, or reports the
    /// wrong kind.
    Spurious {
        file: usize,
        kind: u8,
    },
    /// `opentide/didChangeWorkspace`: a supplied document set, or removed.
    Workspace {
        number: usize,
        text: Option<String>,
    },
    /// `$/cancelRequest` of a request sent `back` requests ago (or of an id
    /// nothing was sent under).
    Cancel {
        back: u8,
    },
    /// `textDocument/rename` and `prepareRename` at a position.
    RenameSymbol {
        file: usize,
        at: u32,
        name: String,
    },
    /// A request the server advertises: the `kind`th of those that apply.
    Request {
        kind: u8,
        file: usize,
        at: u32,
    },
    /// Pulled diagnostics of one document, or of the workspace.
    Pull {
        file: Option<usize>,
    },
}

/// A rule's text: a few fields that matter to the checks (the shape of the
/// differential test's `Spec`), or arbitrary text.
fn rule_text(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    Ok(match u.int_in_range(0..=5)? {
        0..=3 => {
            let uuid = u.int_in_range(0..=3)?;
            let name = u.int_in_range(0..=2)?;
            let typed = u.int_in_range(0..=9)?;
            let table = ["SecurityEvent", "Contoso_Audit_CL", "| where"][u.int_in_range(0..=2)?];
            let blocks = [
                "",
                "  graylog:\n    enabled: true\n",
                "  exabeam:\n    enabled: true\n",
            ][u.int_in_range(0..=2)?];
            format!(
                "name: Rule {name}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{uuid:012}\n  \
                 schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
                 tlp: clear\ndescription: typed {typed}\nstatus: STAGING\n\
                 detection_model: 00000000-0000-4000-8002-000000000001\nconfigurations:\n  \
                 sentinel:\n    enabled: true\n    query: |\n      {table}\n      \
                 | where EventID == 4688\n{blocks}"
            )
        }
        4 => "name: [\n".to_string(),
        _ => String::new(),
    })
}

/// The text of a new file: for `file`'s language, or arbitrary.
fn file_text(u: &mut Unstructured<'_>, file: usize) -> arbitrary::Result<String> {
    Ok(match (FILES[file].1, u.int_in_range(0..=5)?) {
        (_, 5) => bounded_string(u)?,
        ("opentide-yaml", _) => rule_text(u)?,
        ("kql", _) => "SecurityEvent\n| where EventID == 4688\n| take 10\n".to_string(),
        ("spl", _) => "index=main sourcetype=WinEventLog | stats count by host\n".to_string(),
        _ => "rule r : tag {\n  strings:\n    $a = \"x\"\n  condition:\n    $a\n}\n".to_string(),
    })
}

/// An arbitrary string of at most 120 bytes.
fn bounded_string(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    let mut text = u.arbitrary::<String>()?;
    while text.len() > 120 {
        text.pop();
    }
    Ok(text)
}

impl Op {
    fn draw(u: &mut Unstructured<'_>) -> arbitrary::Result<Self> {
        let file = u.int_in_range(0..=FILES.len() - 1)?;
        Ok(match u.int_in_range(0..=99)? {
            0..=11 => Self::Open {
                file,
                text: file_text(u, file)?,
            },
            12..=17 => Self::Close { file },
            18..=41 => {
                let snippet = if u.arbitrary::<bool>()? {
                    SNIPPETS[u.int_in_range(0..=SNIPPETS.len() - 1)?].to_string()
                } else {
                    let mut text = bounded_string(u)?;
                    text.truncate(24.min(text.len()));
                    while !text.is_char_boundary(text.len()) {
                        text.pop();
                    }
                    text
                };
                Self::Edit {
                    file,
                    from: u.arbitrary()?,
                    to: u.arbitrary()?,
                    text: snippet,
                    full: u.int_in_range(0..=7)? == 0,
                }
            }
            42..=49 => Self::Save { file },
            50..=57 => Self::Write {
                file,
                text: file_text(u, file)?,
            },
            58..=62 => Self::Delete { file },
            63..=67 => Self::Rename {
                from: file,
                to: u.int_in_range(0..=FILES.len() - 1)?,
            },
            68..=71 => Self::Spurious {
                file,
                kind: u.int_in_range(1..=3)?,
            },
            72..=76 => Self::Workspace {
                number: u.int_in_range(0..=2)?,
                text: if u.arbitrary::<bool>()? {
                    Some(rule_text(u)?)
                } else {
                    None
                },
            },
            77..=79 => Self::Cancel {
                back: u.int_in_range(0..=5)?,
            },
            80..=83 => Self::RenameSymbol {
                file,
                at: u.arbitrary()?,
                name: ["renamed", "", "a b", "$new", "é"][u.int_in_range(0..=4)?].to_string(),
            },
            84..=95 => Self::Request {
                kind: u.arbitrary()?,
                file,
                at: u.arbitrary()?,
            },
            _ => Self::Pull {
                file: if u.arbitrary::<bool>()? {
                    Some(file)
                } else {
                    None
                },
            },
        })
    }
}

/// A whole session: how it starts, whether it has a workspace on disk, what is
/// on disk to begin with, and the operations.
#[derive(Clone, Debug)]
pub struct Plan {
    pub init: Init,
    /// A workspace folder on disk, or none (the documents are then opened
    /// outside every folder).
    pub workspace: bool,
    /// Per file: its text on disk at the start, or nothing.
    pub disk: Vec<Option<String>>,
    pub ops: Vec<Op>,
}

impl Plan {
    /// Draws a plan from `u`.
    pub fn draw(u: &mut Unstructured<'_>) -> arbitrary::Result<Self> {
        let init = Init::draw(u)?;
        let workspace = u.arbitrary::<bool>()?;
        let mut disk = Vec::new();
        for file in 0..FILES.len() {
            disk.push(if u.int_in_range(0..=2)? == 0 {
                None
            } else {
                Some(file_text(u, file)?)
            });
        }
        let mut ops = Vec::new();
        for _ in 0..u.int_in_range(0..=MAX_OPS)? {
            ops.push(Op::draw(u)?);
        }
        Ok(Self {
            init,
            workspace,
            disk,
            ops,
        })
    }
}

// ---------------------------------------------------------------------------
// The messages a plan makes, and the model of the client that sends them.

/// A change to the disk that goes with a message.
#[derive(Clone, Debug)]
enum Effect {
    Write(PathBuf, String),
    Remove(PathBuf),
    Rename(PathBuf, PathBuf),
}

impl Effect {
    fn apply(&self) {
        // A file the sequence deleted twice, or a folder that is a file: the
        // model of the disk is what the server is checked against, so these
        // are ignored the same way on every run.
        match self {
            Self::Write(path, text) => {
                if let Some(folder) = path.parent() {
                    let _ = std::fs::create_dir_all(folder);
                }
                let _ = std::fs::write(path, text);
            }
            Self::Remove(path) => {
                let _ = std::fs::remove_file(path);
            }
            Self::Rename(from, to) => {
                let _ = std::fs::rename(from, to);
            }
        }
    }
}

/// What a request was for, to read its answer.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    Other,
    /// `textDocument/diagnostic` of this document.
    Pull(String),
    WorkspacePull,
}

/// One message of the client.
struct Sent {
    message: Value,
    id: Option<u64>,
    kind: Kind,
    /// The disk changes made just before it.
    effects: Vec<Effect>,
    /// The open buffers as they are once it is handled, by URI.
    texts: BTreeMap<String, String>,
    /// A pull whose params carry what the client holds (a stepwise run only).
    previous: bool,
}

/// The client as the plan sees it.
struct Model {
    base: PathBuf,
    root: Option<PathBuf>,
    init: Init,
    supplied: BTreeMap<usize, String>,
    disk: Vec<Option<String>>,
    /// Open buffers: text and version.
    open: BTreeMap<usize, (String, i64)>,
    sent: Vec<Sent>,
    next_id: u64,
    ids: Vec<u64>,
    /// The capabilities of the server for this client, as the request kinds
    /// that apply.
    advertised: Vec<&'static str>,
}

impl Model {
    fn path(&self, file: usize) -> PathBuf {
        self.base.join(FILES[file].0)
    }

    fn uri(&self, file: usize) -> String {
        file_uri(&self.path(file))
    }

    fn texts(&self) -> BTreeMap<String, String> {
        self.open
            .iter()
            .map(|(file, (text, _))| (self.uri(*file), text.clone()))
            .collect()
    }

    fn notify(&mut self, method: &str, params: Value, effects: Vec<Effect>) {
        let texts = self.texts();
        self.sent.push(Sent {
            message: json!({ "jsonrpc": "2.0", "method": method, "params": params }),
            id: None,
            kind: Kind::Other,
            effects,
            texts,
            previous: false,
        });
    }

    fn request(&mut self, method: &str, params: Value, kind: Kind) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.ids.push(id);
        let texts = self.texts();
        let previous = matches!(kind, Kind::Pull(_) | Kind::WorkspacePull);
        self.sent.push(Sent {
            message: json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }),
            id: Some(id),
            kind,
            effects: Vec::new(),
            texts,
            previous,
        });
        id
    }

    /// A watched-files event, when the client watches.
    fn watched(&mut self, changes: &[(usize, u8)], effects: Vec<Effect>) {
        if self.init.watch && !changes.is_empty() {
            let changes: Vec<Value> = changes
                .iter()
                .map(|(file, kind)| json!({ "uri": self.uri(*file), "type": kind }))
                .collect();
            self.notify(
                "workspace/didChangeWatchedFiles",
                json!({ "changes": changes }),
                effects,
            );
        } else if !effects.is_empty() {
            // The disk changes with nothing to tell: it rides on a message
            // that carries no change (a notification the server ignores).
            self.notify("$/fuzz/ignored", json!({}), effects);
        }
    }

    fn apply(&mut self, op: &Op) {
        match op {
            Op::Open { file, text } => {
                let file = *file;
                if self.open.contains_key(&file) {
                    return;
                }
                let text = self.disk[file].clone().unwrap_or_else(|| text.clone());
                self.open.insert(file, (text.clone(), 1));
                self.open_notification(file, &text, 1);
            }
            Op::Close { file } => {
                if self.open.remove(file).is_some() {
                    let uri = self.uri(*file);
                    self.notify(
                        "textDocument/didClose",
                        json!({ "textDocument": { "uri": uri } }),
                        Vec::new(),
                    );
                }
            }
            Op::Edit {
                file,
                from,
                to,
                text,
                full,
            } => self.edit(*file, *from, *to, text, *full),
            Op::Save { .. } | Op::Write { .. } | Op::Delete { .. } | Op::Rename { .. } => {
                self.apply_disk(op);
            }
            Op::Spurious { file, kind } => self.watched(&[(*file, *kind)], Vec::new()),
            Op::Workspace { number, text } => self.supplied_change(*number, text.as_deref()),
            Op::Cancel { back } => {
                let id = self
                    .ids
                    .len()
                    .checked_sub(usize::from(*back) + 1)
                    .and_then(|index| self.ids.get(index).copied())
                    .unwrap_or(1_000_000 + u64::from(*back));
                self.notify("$/cancelRequest", json!({ "id": id }), Vec::new());
            }
            Op::RenameSymbol { file, at, name } => {
                let (uri, position) = self.position(*file, *at);
                let document = json!({ "uri": uri });
                self.request(
                    "textDocument/prepareRename",
                    json!({ "textDocument": document, "position": position }),
                    Kind::Other,
                );
                self.request(
                    "textDocument/rename",
                    json!({ "textDocument": document, "position": position, "newName": name }),
                    Kind::Other,
                );
            }
            Op::Request { kind, file, at } => self.advertised_request(*kind, *file, *at),
            Op::Pull { file } => match file {
                Some(file) => self.pull(*file),
                None => {
                    self.request(
                        "workspace/diagnostic",
                        json!({ "previousResultIds": [] }),
                        Kind::WorkspacePull,
                    );
                }
            },
        }
    }

    /// The operations that change the disk.
    fn apply_disk(&mut self, op: &Op) {
        match op {
            Op::Save { file } => {
                let Some((text, _)) = self.open.get(file).cloned() else {
                    return;
                };
                let created = self.disk[*file].is_none();
                self.disk[*file] = Some(text.clone());
                let uri = self.uri(*file);
                let effect = Effect::Write(self.path(*file), text);
                self.notify(
                    "textDocument/didSave",
                    json!({ "textDocument": { "uri": uri } }),
                    vec![effect.clone()],
                );
                // The write is applied with the save; the watcher reports it
                // after.
                self.watched(&[(*file, if created { 1 } else { 2 })], Vec::new());
            }
            Op::Write { file, text } => {
                let created = self.disk[*file].is_none();
                self.disk[*file] = Some(text.clone());
                let effect = Effect::Write(self.path(*file), text.clone());
                self.watched(&[(*file, if created { 1 } else { 2 })], vec![effect]);
            }
            Op::Delete { file } => {
                if self.disk[*file].take().is_some() {
                    let effect = Effect::Remove(self.path(*file));
                    self.watched(&[(*file, 3)], vec![effect]);
                }
            }
            Op::Rename { from, to } if from != to && self.disk[*from].is_some() => {
                let existed = self.disk[*to].is_some();
                self.disk[*to] = self.disk[*from].take();
                let effect = Effect::Rename(self.path(*from), self.path(*to));
                self.watched(
                    &[(*from, 3), (*to, if existed { 2 } else { 1 })],
                    vec![effect],
                );
            }
            _ => {}
        }
    }

    fn open_notification(&mut self, file: usize, text: &str, version: i64) {
        let uri = self.uri(file);
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": FILES[file].1,
                "version": version, "text": text } }),
            Vec::new(),
        );
    }

    fn edit(&mut self, file: usize, from: u32, to: u32, replacement: &str, full: bool) {
        let Some((text, version)) = self.open.get(&file).cloned() else {
            return;
        };
        let (a, b) = (
            snap(&text, from as usize % (text.len() + 1)),
            snap(&text, to as usize % (text.len() + 1)),
        );
        let (start, end) = (a.min(b), a.max(b));
        let range = span_to_range(&text, ByteSpan::new(start, end));
        let mut next = text.clone();
        next.replace_range(start..end, replacement);
        let change = if full {
            json!({ "text": next })
        } else {
            json!({ "range": lsp_range(range), "text": replacement })
        };
        self.open.insert(file, (next, version + 1));
        let uri = self.uri(file);
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri, "version": version + 1 },
                "contentChanges": [change] }),
            Vec::new(),
        );
    }

    fn supplied_change(&mut self, number: usize, text: Option<&str>) {
        let params = match text {
            Some(text) => {
                self.supplied.insert(number, text.to_string());
                json!({ "documents": [{ "uri": supplied_uri(&self.base, number), "text": text }] })
            }
            None => {
                self.supplied.remove(&number);
                json!({ "removed": [supplied_uri(&self.base, number)] })
            }
        };
        self.notify("opentide/didChangeWorkspace", params, Vec::new());
    }

    fn pull(&mut self, file: usize) {
        let uri = self.uri(file);
        self.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": uri } }),
            Kind::Pull(uri),
        );
    }

    /// A position at byte `at` of the document `file`: the open buffer's, else
    /// the disk's.
    fn position(&self, file: usize, at: u32) -> (String, Value) {
        let text = self.current_text(file);
        let offset = snap(&text, at as usize % (text.len() + 1));
        let range = span_to_range(&text, ByteSpan::new(offset, offset));
        (self.uri(file), lsp_position(range.start))
    }

    fn current_text(&self, file: usize) -> String {
        self.open
            .get(&file)
            .map(|(text, _)| text.clone())
            .or_else(|| self.disk[file].clone())
            .unwrap_or_default()
    }

    fn advertised_request(&mut self, kind: u8, file: usize, at: u32) {
        if self.advertised.is_empty() {
            return;
        }
        let method = self.advertised[usize::from(kind) % self.advertised.len()];
        let (uri, position) = self.position(file, at);
        let text = self.current_text(file);
        let document = json!({ "uri": uri });
        let whole = json!({
            "start": { "line": 0, "character": 0 },
            "end": lsp_position(span_to_range(&text, ByteSpan::new(text.len(), text.len())).end),
        });
        let queries = ["", "a", "Rule", "r"];
        let languages = ["kql", "spl", "yara", "opentide-yaml"];
        let params = match method {
            "textDocument/references" => json!({ "textDocument": document, "position": position,
                "context": { "includeDeclaration": true } }),
            "textDocument/documentSymbol"
            | "textDocument/semanticTokens/full"
            | "textDocument/foldingRange"
            | "textDocument/documentLink"
            | "textDocument/codeLens" => json!({ "textDocument": document }),
            "workspace/symbol" => json!({ "query": queries[usize::from(kind) % 4] }),
            "textDocument/codeAction" => json!({ "textDocument": document, "range": whole,
                "context": { "diagnostics": [] } }),
            "textDocument/formatting" => json!({ "textDocument": document,
                "options": { "tabSize": 2, "insertSpaces": true } }),
            "textDocument/selectionRange" => json!({ "textDocument": document,
                "positions": [position] }),
            "textDocument/inlayHint" => json!({ "textDocument": document, "range": whole }),
            "opentide/analyze" | "opentide/highlight" => json!({ "text": text,
                "language": languages[usize::from(kind) % 4] }),
            "opentide/compiledKql" | "opentide/compiledSpl" => json!({ "query": text }),
            "opentide/fs/read" => json!({ "path": self.path(file).display().to_string() }),
            "opentide/catalog" => json!({}),
            // hover, completion, signature help, definition, highlight
            _ => json!({ "textDocument": document, "position": position }),
        };
        self.request(method, params, Kind::Other);
    }
}

/// The nearest character boundary at or before `offset`.
fn snap(text: &str, mut offset: usize) -> usize {
    offset = offset.min(text.len());
    while !text.is_char_boundary(offset) {
        offset -= 1;
    }
    offset
}

fn lsp_position(position: opentide_core::Position) -> Value {
    json!({ "line": position.line, "character": position.character })
}

fn lsp_range(range: Range) -> Value {
    json!({ "start": lsp_position(range.start), "end": lsp_position(range.end) })
}

fn file_uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

/// Every request the server advertises for a client like `init`, as the
/// method the plan sends for it, and the public `opentide/*` ones. Asked of a
/// server of its own, once per input: what is advertised depends on the
/// client's capabilities.
fn advertised(init: &Init) -> Vec<&'static str> {
    const BY_CAPABILITY: &[(&str, &str)] = &[
        ("hoverProvider", "textDocument/hover"),
        ("completionProvider", "textDocument/completion"),
        ("signatureHelpProvider", "textDocument/signatureHelp"),
        ("definitionProvider", "textDocument/definition"),
        ("referencesProvider", "textDocument/references"),
        ("documentSymbolProvider", "textDocument/documentSymbol"),
        ("workspaceSymbolProvider", "workspace/symbol"),
        ("semanticTokensProvider", "textDocument/semanticTokens/full"),
        ("codeActionProvider", "textDocument/codeAction"),
        ("foldingRangeProvider", "textDocument/foldingRange"),
        ("documentFormattingProvider", "textDocument/formatting"),
        (
            "documentHighlightProvider",
            "textDocument/documentHighlight",
        ),
        ("selectionRangeProvider", "textDocument/selectionRange"),
        ("inlayHintProvider", "textDocument/inlayHint"),
        ("documentLinkProvider", "textDocument/documentLink"),
        ("codeLensProvider", "textDocument/codeLens"),
    ];
    const PUBLIC: &[&str] = &[
        "opentide/analyze",
        "opentide/highlight",
        "opentide/compiledKql",
        "opentide/compiledSpl",
        "opentide/fs/read",
        "opentide/catalog",
    ];
    let mut session = MessageSession::new();
    let reply = session.handle(&init.initialize(1, None, Path::new("/")).to_string());
    let capabilities = reply
        .iter()
        .filter_map(|text| serde_json::from_str::<Value>(text).ok())
        .find(|message| message["id"] == json!(1))
        .map(|message| message["result"]["capabilities"].clone())
        .unwrap_or_default();
    let mut methods: Vec<&'static str> = BY_CAPABILITY
        .iter()
        .filter(|(key, _)| {
            capabilities
                .get(key)
                .is_some_and(|v| !v.is_null() && *v != false)
        })
        .map(|(_, method)| *method)
        .collect();
    methods.extend(PUBLIC);
    methods
}

/// The messages of `plan` over `base`, the model left at the end, and the
/// final pulls: `initialize` to `exit`.
fn build(plan: &Plan, base: &Path) -> Model {
    let root = plan.workspace.then(|| base.to_path_buf());
    let mut model = Model {
        base: base.to_path_buf(),
        root: root.clone(),
        init: plan.init.clone(),
        supplied: plan.init.supplied.clone(),
        disk: plan.disk.clone(),
        open: BTreeMap::new(),
        sent: Vec::new(),
        next_id: 1,
        ids: Vec::new(),
        advertised: advertised(&plan.init),
    };
    let initialize = plan.init.initialize(0, root.as_deref(), base);
    model.sent.push(Sent {
        message: initialize,
        id: Some(0),
        kind: Kind::Other,
        effects: Vec::new(),
        texts: BTreeMap::new(),
        previous: false,
    });
    model.notify("initialized", json!({}), Vec::new());
    for op in &plan.ops {
        model.apply(op);
    }
    model
}

/// The pulls a pull client ends with, and the end of the session.
fn finish(model: &mut Model) {
    if model.init.pull {
        let files: Vec<usize> = model.open.keys().copied().collect();
        for file in files {
            model.pull(file);
        }
        model.request(
            "workspace/diagnostic",
            json!({ "previousResultIds": [] }),
            Kind::WorkspacePull,
        );
    }
    let id = model.next_id;
    model.next_id += 1;
    model.sent.push(Sent {
        message: json!({ "jsonrpc": "2.0", "id": id, "method": "shutdown" }),
        id: Some(id),
        kind: Kind::Other,
        effects: Vec::new(),
        texts: model.texts(),
        previous: false,
    });
    model.notify("exit", Value::Null, Vec::new());
    if let Some(last) = model.sent.last_mut() {
        last.message = json!({ "jsonrpc": "2.0", "method": "exit" });
    }
}

/// What the disk holds at the start of a plan.
fn prepare(base: &Path, plan: &Plan) {
    for folder in [
        "objects/rules/team",
        "objects/objectives",
        ".opentide/configurations",
        ".opentide/states/deployment",
        "queries",
        "yara",
    ] {
        let _ = std::fs::create_dir_all(base.join(folder));
    }
    let objective =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects/objective-1.0.yaml");
    if let Ok(text) = std::fs::read_to_string(objective) {
        let _ = std::fs::write(base.join("objects/objectives/o.yaml"), text);
    }
    for (file, text) in plan.disk.iter().enumerate() {
        if let Some(text) = text {
            Effect::Write(base.join(FILES[file].0), text.clone()).apply();
        }
    }
}

// ---------------------------------------------------------------------------
// What the client sees.

/// What a pull client holds of a document: its result id and findings.
type Held = BTreeMap<String, (String, Vec<Value>)>;

/// The client's side of a run: what the server told it.
#[derive(Default)]
struct Seen {
    published: BTreeMap<String, Vec<Value>>,
    held: Held,
    /// The URIs the last workspace pull reported.
    reported: BTreeSet<String>,
}

impl Seen {
    fn hold(&mut self, uri: &str, report: &Value) {
        if report["kind"].as_str() == Some("full") {
            let id = report["resultId"].as_str().unwrap_or_default().to_string();
            let items = report["items"].as_array().cloned().unwrap_or_default();
            self.held.insert(uri.to_string(), (id, items));
        }
    }

    /// What the client shows: by URI, without what is empty. With no workspace
    /// folder only the open documents count: the root a server derives from a
    /// document stays after the document is closed, and a fresh server has
    /// none to show files of.
    fn view(
        &self,
        pull: bool,
        open: &BTreeSet<String>,
        workspace: bool,
    ) -> BTreeMap<String, Vec<Value>> {
        let source: BTreeMap<String, Vec<Value>> = if pull {
            self.held
                .iter()
                .filter(|(uri, _)| {
                    open.contains(*uri) || (workspace && self.reported.contains(*uri))
                })
                .map(|(uri, (_, items))| (uri.clone(), items.clone()))
                .collect()
        } else {
            self.published
                .iter()
                .filter(|(uri, _)| open.contains(*uri))
                .map(|(uri, items)| (uri.clone(), items.clone()))
                .collect()
        };
        source
            .into_iter()
            .filter(|(_, items)| !items.is_empty())
            .collect()
    }
}

/// Every `(uri, range)` in a server's answer. A range belongs to the document
/// of the nearest enclosing `uri` (or `targetUri`), else to `uri`.
fn ranges(value: &Value, uri: &str, found: &mut Vec<(String, Range)>) {
    match value {
        Value::Object(map) => {
            if let Some(code) = map.get("code").and_then(Value::as_str)
                && tolerated(code)
            {
                return;
            }
            let uri = map
                .get("uri")
                .or_else(|| map.get("targetUri"))
                .and_then(Value::as_str)
                .unwrap_or(uri)
                .to_string();
            for (key, item) in map {
                match key.as_str() {
                    "range"
                    | "selectionRange"
                    | "targetRange"
                    | "targetSelectionRange"
                    | "originSelectionRange" => {
                        if let Ok(range) = serde_json::from_value::<Range>(item.clone()) {
                            found.push((uri.clone(), range));
                        }
                        // A selection range's parent is a range too.
                        if key == "range" || key == "selectionRange" {
                            ranges(item, &uri, found);
                        }
                    }
                    // `{ uri: [edits] }`: the keys are documents.
                    "changes" => {
                        if let Some(by_uri) = item.as_object() {
                            for (key, edits) in by_uri {
                                ranges(edits, key, found);
                            }
                        }
                    }
                    _ => ranges(item, &uri, found),
                }
            }
        }
        Value::Array(items) => {
            for item in items {
                ranges(item, uri, found);
            }
        }
        _ => {}
    }
}

/// Every range in `value` that lies in an open document is a range of its
/// `texts`. A failure names what `what` was, and the document's text.
fn check_ranges(what: &str, value: &Value, uri: &str, texts: &BTreeMap<String, String>) {
    let mut found = Vec::new();
    ranges(value, uri, &mut found);
    for (uri, range) in found {
        if let Some(text) = texts.get(&uri) {
            let checked = std::panic::catch_unwind(|| oracles::ranges_valid(text, &[range]));
            if let Err(payload) = checked {
                let reason = payload
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| payload.downcast_ref::<&str>().copied())
                    .unwrap_or("a panic with no message");
                panic!("{what}: {reason}\n  document {uri}: {text:?}\n  answer: {value}");
            }
        }
    }
}

/// The messages a server wrote.
fn parse(output: &[u8]) -> Vec<Value> {
    let mut found = Vec::new();
    let mut rest = output;
    while let Some(split) = rest.windows(4).position(|window| window == b"\r\n\r\n") {
        let header = String::from_utf8_lossy(&rest[..split]);
        let length = header
            .lines()
            .find_map(|line| line.strip_prefix("Content-Length: "))
            .and_then(|value| value.trim().parse::<usize>().ok());
        let Some(length) = length else { break };
        let body = &rest[split + 4..];
        let Some(body) = body.get(..length) else {
            break;
        };
        if let Ok(value) = serde_json::from_slice::<Value>(body) {
            found.push(value);
        }
        rest = &rest[split + 4 + length..];
    }
    found
}

/// A run of the kept server: what its client saw.
struct Run {
    seen: Seen,
}

impl Run {
    /// Reads what the server wrote for `sent` (the message it answers, when it
    /// is a request) against `texts`, the open buffers it was written for.
    fn absorb(
        &mut self,
        messages: &[Value],
        answers: &BTreeMap<u64, &Sent>,
        publish_texts: &BTreeMap<String, String>,
        strict: bool,
        final_texts: &BTreeMap<String, String>,
    ) {
        for message in messages {
            assert!(
                message["error"]["code"] != json!(-32603),
                "a handler failed: {message}"
            );
            if message["method"] == "textDocument/publishDiagnostics" {
                let uri = message["params"]["uri"].as_str().unwrap_or_default();
                check_ranges(
                    "publishDiagnostics",
                    &message["params"]["diagnostics"],
                    uri,
                    publish_texts,
                );
                let found = message["params"]["diagnostics"]
                    .as_array()
                    .cloned()
                    .unwrap_or_default();
                self.seen.published.insert(uri.to_string(), found);
                continue;
            }
            let Some(sent) = message["id"]
                .as_u64()
                .filter(|_| message.get("method").is_none())
                .and_then(|id| answers.get(&id))
            else {
                continue;
            };
            // A batch answers a request after later edits of its document;
            // a stepwise run, at once. Only what both agree on is checked.
            let mut texts = sent.texts.clone();
            if !strict {
                texts.retain(|uri, text| final_texts.get(uri) == Some(text));
            }
            let uri = match &sent.kind {
                Kind::Pull(uri) => uri.as_str(),
                _ => sent.message["params"]["textDocument"]["uri"]
                    .as_str()
                    .unwrap_or_default(),
            };
            if message.get("error").is_none() {
                check_ranges(
                    sent.message["method"].as_str().unwrap_or("a response"),
                    &message["result"],
                    uri,
                    &texts,
                );
            }
            match &sent.kind {
                Kind::Pull(uri) => self.seen.hold(&uri.clone(), &message["result"]),
                Kind::WorkspacePull => {
                    self.seen.reported.clear();
                    for item in message["result"]["items"]
                        .as_array()
                        .cloned()
                        .unwrap_or_default()
                    {
                        let uri = item["uri"].as_str().unwrap_or_default().to_string();
                        self.seen.hold(&uri, &item);
                        self.seen.reported.insert(uri);
                    }
                }
                Kind::Other => {}
            }
        }
    }
}

/// The messages' answers by id.
fn by_id(sent: &[Sent]) -> BTreeMap<u64, &Sent> {
    sent.iter()
        .filter_map(|sent| sent.id.map(|id| (id, sent)))
        .collect()
}

/// Every message at once, as one frame stream through [`opentide_lsp::serve`]:
/// all the disk changes are made first.
fn run_batch(model: &Model) -> Run {
    let mut input = Vec::new();
    for sent in &model.sent {
        for effect in &sent.effects {
            effect.apply();
        }
        let body = sent.message.to_string();
        input.extend(format!("Content-Length: {}\r\n\r\n", body.len()).as_bytes());
        input.extend(body.as_bytes());
    }
    let mut output = Vec::new();
    let _ = opentide_lsp::serve(std::io::Cursor::new(input), &mut output);
    let messages = parse(&output);
    let mut run = Run {
        seen: Seen::default(),
    };
    let texts = model.texts();
    run.absorb(&messages, &by_id(&model.sent), &texts, false, &texts);
    run
}

/// One message at a time through [`MessageSession::handle`], each disk change
/// just before its message. A pull carries the result id the client holds.
fn run_stepwise(model: &Model) -> Run {
    let mut session = MessageSession::new();
    let mut run = Run {
        seen: Seen::default(),
    };
    let final_texts = model.texts();
    for sent in &model.sent {
        for effect in &sent.effects {
            effect.apply();
        }
        let mut message = sent.message.clone();
        if sent.previous {
            match &sent.kind {
                Kind::Pull(uri) => {
                    message["params"]["previousResultId"] = run
                        .seen
                        .held
                        .get(uri)
                        .map_or(Value::Null, |(id, _)| json!(id));
                }
                Kind::WorkspacePull => {
                    message["params"]["previousResultIds"] = Value::Array(
                        run.seen
                            .held
                            .iter()
                            .map(|(uri, (id, _))| json!({ "uri": uri, "value": id }))
                            .collect(),
                    );
                }
                Kind::Other => {}
            }
        }
        if message["method"] == "textDocument/didClose" {
            let uri = message["params"]["textDocument"]["uri"]
                .as_str()
                .unwrap_or_default();
            run.seen.held.remove(uri);
            run.seen.published.remove(uri);
        }
        let out: Vec<Value> = session
            .handle(&message.to_string())
            .iter()
            .filter_map(|text| serde_json::from_str(text).ok())
            .collect();
        let one = BTreeMap::from_iter(sent.id.map(|id| (id, sent)));
        run.absorb(&out, &one, &sent.texts, true, &final_texts);
    }
    run
}

/// What a fresh server's client sees on the disk as it is, with the documents
/// open as the plan left them. Asked until two asks agree: the field catalogs
/// are generated on a thread of the server's own, and an analysis made before
/// they arrive differs from one made after (#2164; the differential test waits
/// on a debug-only request, which the fuzz build does not have).
fn fresh_view(model: &Model, open: &BTreeSet<String>) -> BTreeMap<String, Vec<Value>> {
    let ask = || {
        let mut fresh = Model {
            base: model.base.clone(),
            root: model.root.clone(),
            init: Init {
                supplied: model.supplied.clone(),
                ..model.init.clone()
            },
            supplied: model.supplied.clone(),
            disk: model.disk.clone(),
            open: BTreeMap::new(),
            sent: Vec::new(),
            next_id: 1,
            ids: Vec::new(),
            advertised: Vec::new(),
        };
        let initialize = fresh.init.initialize(0, fresh.root.as_deref(), &fresh.base);
        fresh.sent.push(Sent {
            message: initialize,
            id: Some(0),
            kind: Kind::Other,
            effects: Vec::new(),
            texts: BTreeMap::new(),
            previous: false,
        });
        fresh.notify("initialized", json!({}), Vec::new());
        for (file, (text, version)) in &model.open {
            fresh.open.insert(*file, (text.clone(), *version));
            fresh.open_notification(*file, text, *version);
        }
        finish(&mut fresh);
        run_stepwise(&fresh)
            .seen
            .view(model.init.pull, open, model.root.is_some())
    };
    let mut view = ask();
    for _ in 0..4 {
        let again = ask();
        if again == view {
            break;
        }
        std::thread::sleep(Duration::from_millis(30));
        view = again;
    }
    view
}

/// What differs between two views, for a failure message.
fn difference(
    kept: &BTreeMap<String, Vec<Value>>,
    fresh: &BTreeMap<String, Vec<Value>>,
    base: &Path,
) -> Option<String> {
    let prefix = format!("file://{}/", base.display());
    let codes = |found: Option<&Vec<Value>>| -> String {
        found
            .map(|found| {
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
            })
            .unwrap_or_default()
    };
    let mut out = String::new();
    for uri in kept.keys().chain(fresh.keys()).collect::<BTreeSet<_>>() {
        let (a, b) = (kept.get(uri), fresh.get(uri));
        if a != b {
            out.push_str(&format!(
                "  {}\n    kept:  [{}]\n    fresh: [{}]\n",
                uri.strip_prefix(&prefix).unwrap_or(uri),
                codes(a),
                codes(b)
            ));
        }
    }
    (!out.is_empty()).then_some(out)
}

/// The two runs a session makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// One batch through `serve`.
    Batch,
    /// One message at a time through `MessageSession::handle`.
    Stepwise,
}

/// Runs the session `bytes` draw in `mode`, checking the oracles.
///
/// # Panics
/// When a handler answers `-32603`, a range is not the document's, or the
/// kept server's client sees what a fresh server's does not.
pub fn session(u: &mut Unstructured<'_>, mode: Mode) -> arbitrary::Result<()> {
    let plan = Plan::draw(u)?;
    check(&plan, mode);
    Ok(())
}

/// How many times a disagreement is run again before it is reported.
const ATTEMPTS: usize = 3;

/// Runs `plan` and panics when the server that was told every change
/// disagrees with a fresh one. The first server of a process can analyse a
/// document before the generated field catalogs of the Tide schemas arrive
/// (#2164: the differential test waits on a debug-only request, which a fuzz
/// build does not have), and a fresh one after: a plan that disagrees is run
/// again, whole and on a new disk, and reported when it disagrees every time.
/// A stale cache disagrees on every run of the plan; a race, once.
fn check(plan: &Plan, mode: Mode) {
    let mut found = None;
    for attempt in 0..ATTEMPTS {
        if attempt > 0 {
            std::thread::sleep(Duration::from_millis(100));
        }
        found = attempt_of(plan, mode);
        if found.is_none() {
            return;
        }
    }
    if let Some(difference) = found {
        panic!(
            "{mode:?}: the server that was told every change disagrees with a fresh one on the \
             same files, {ATTEMPTS} times of {ATTEMPTS}:\n{difference}plan: {plan:#?}"
        );
    }
}

/// One run of `plan` on a disk of its own: what differs between the client of
/// the server that was told every change and the client of a fresh server.
fn attempt_of(plan: &Plan, mode: Mode) -> Option<String> {
    let _serial = SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let scratch = tempfile::tempdir().ok()?;
    let base = scratch.path().join("ws");
    prepare(&base, plan);
    let mut model = build(plan, &base);
    finish(&mut model);
    let run = match mode {
        Mode::Batch => run_batch(&model),
        Mode::Stepwise => run_stepwise(&model),
    };
    let open: BTreeSet<String> = model.texts().into_keys().collect();
    let kept = run.seen.view(plan.init.pull, &open, plan.workspace);
    let fresh = fresh_view(&model, &open);
    difference(&kept, &fresh, &base)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plan_of(bytes: &[u8]) -> Plan {
        Plan::draw(&mut Unstructured::new(bytes)).expect("a plan")
    }

    #[test]
    fn no_bytes_draw_the_plainest_client_and_no_operation() {
        let plan = plan_of(b"");
        assert_eq!(
            plan.init,
            Init {
                watch: true,
                ..Init::default()
            }
        );
        assert!(!plan.workspace);
        assert!(plan.ops.is_empty());
    }

    #[test]
    fn a_push_client_always_watches() {
        for byte in 0..=255u8 {
            let init = Init::draw(&mut Unstructured::new(&[0, 0, byte, 0])).expect("an init");
            assert!(init.watch || init.pull);
        }
    }

    #[test]
    fn the_snap_lands_on_a_character() {
        assert_eq!(snap("a😀b", 2), 1);
        assert_eq!(snap("a😀b", 99), 6);
        assert_eq!(snap("", 3), 0);
    }

    #[test]
    fn frames_parse_back() {
        let mut bytes = Vec::new();
        for body in [r#"{"a":1}"#, r#"{"b":2}"#] {
            bytes.extend(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes());
        }
        assert_eq!(parse(&bytes), vec![json!({"a": 1}), json!({"b": 2})]);
    }

    #[test]
    fn the_ranges_of_an_answer_are_found_under_their_documents() {
        let answer = json!({ "changes": { "file:///a": [{ "range": {
            "start": {"line": 0, "character": 0}, "end": {"line": 9, "character": 0}}}]}});
        let texts = BTreeMap::from([("file:///a".to_string(), "x\n".to_string())]);
        let caught =
            std::panic::catch_unwind(|| check_ranges("test", &answer, "file:///b", &texts));
        assert!(caught.is_err(), "a range past the text is the oracle's");
        // A document that is not open is not checked.
        check_ranges("test", &answer, "file:///b", &BTreeMap::new());
    }

    /// The name of an operation's kind.
    fn kind(op: &Op) -> &'static str {
        match op {
            Op::Open { .. } => "open",
            Op::Close { .. } => "close",
            Op::Edit { .. } => "edit",
            Op::Save { .. } => "save",
            Op::Write { .. } => "write",
            Op::Delete { .. } => "delete",
            Op::Rename { .. } => "rename",
            Op::Spurious { .. } => "spurious",
            Op::Workspace { .. } => "workspace",
            Op::Cancel { .. } => "cancel",
            Op::RenameSymbol { .. } => "rename-symbol",
            Op::Request { .. } => "request",
            Op::Pull { .. } => "pull",
        }
    }

    const KINDS: usize = 13;

    #[test]
    fn the_seeds_of_the_two_targets_draw_every_kind_of_operation_and_client() {
        for target in ["session", "message_session"] {
            let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("seeds")
                .join(target);
            let mut kinds = BTreeSet::new();
            let mut clients = BTreeSet::new();
            for entry in std::fs::read_dir(&dir).expect("the seeds") {
                let path = entry.expect("an entry").path();
                let bytes = std::fs::read(&path).expect("a seed");
                let plan = plan_of(&bytes);
                kinds.extend(plan.ops.iter().map(kind));
                clients.insert((
                    plan.init.pull,
                    plan.workspace,
                    plan.init.utf8,
                    !plan.init.supplied.is_empty(),
                ));
                if std::env::var_os("FUZZ_DESCRIBE").is_some() {
                    eprintln!(
                        "DESCRIBE {} {} {} {} {} {}",
                        path.display(),
                        plan.init.pull,
                        plan.workspace,
                        plan.init.utf8,
                        !plan.init.supplied.is_empty(),
                        plan.ops.iter().map(kind).collect::<Vec<_>>().join(",")
                    );
                }
            }
            assert_eq!(kinds.len(), KINDS, "{target}: {kinds:?}");
            for pull in [false, true] {
                for workspace in [false, true] {
                    assert!(
                        clients.iter().any(|c| c.0 == pull && c.1 == workspace),
                        "{target}: no seed with pull {pull} and workspace {workspace}"
                    );
                }
            }
            assert!(clients.iter().any(|c| c.2), "{target}: no UTF-8 client");
            assert!(
                clients.iter().any(|c| c.3),
                "{target}: no supplied workspace"
            );
        }
    }

    #[test]
    fn two_views_that_differ_are_told_apart() {
        let base = Path::new("/ws");
        let finding = json!({ "code": "yaml_parse", "range": { "start": { "line": 3 } } });
        let kept = BTreeMap::from([("file:///ws/a.yaml".to_string(), vec![finding])]);
        let fresh = BTreeMap::new();
        let text = difference(&kept, &fresh, base).expect("a difference");
        assert!(
            text.contains("a.yaml") && text.contains("yaml_parse@3"),
            "{text}"
        );
        assert_eq!(difference(&kept, &kept, base), None);
    }
}
