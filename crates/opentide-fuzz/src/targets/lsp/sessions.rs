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
//! The checks, after the precedent of
//! `crates/opentide-lsp/tests/incremental_differential.rs`: what the client of
//! the server that was told every change sees equals what the client of a
//! fresh server sees, on the disk and with the documents as the sequence left
//! them; every range the server sends for an open document lies in its text
//! ([`oracles::ranges_valid`]); and no handler answers `-32603`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Duration;

use arbitrary::Unstructured;
use opentide_core::{ByteSpan, Range, span_to_range};
use opentide_lsp::MessageSession;
use serde_json::{Value, json};

use crate::generate::config::Config;
use crate::generate::{Draw, exclusions, objects, render};
use crate::{known, oracles};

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

/// The shared exclusions, from the workspace.
const SHARED: &str = ".opentide/configurations/exclusions.toml";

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
    /// Capabilities that offer UTF-8 positions. The server always picks UTF-16
    /// (`positionEncoding`), and the plan sends UTF-16 positions, so this
    /// exercises the negotiation, not a second encoding.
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
        /// What kind of edit: 0 a plain one; 6 a version that is not newer
        /// (ignored); 7 an end column past the end of its line (clamped to
        /// the line's end); 8 two changes in one notification; 9 an empty
        /// range at the end of the text; 10 an empty range whose column is
        /// inside a surrogate pair (rounded up to after the pair); 11 an end
        /// line past the end of the document (the end of the text).
        shape: u8,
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
    /// What an editor asks about exclusions (#5470): the first file opened,
    /// if it is not, then a hover on its `exclusions`, a completion of a
    /// condition's `field`, the lenses, the queries with the exclusions in
    /// them and, when there is one, `exclusions.toml` opened and closed.
    Exclusions {
        /// The platform `opentide/compiledExclusions` is asked about.
        platform: &'static str,
        /// The tenant asked for, if one.
        tenant: Option<String>,
    },
}

/// Sysdig blocks that name the policies of `generate::sysdig`'s snapshots
/// (ids 101 to 105, tenants `eu3`, `us2` and `lab`): a policy of the tenants,
/// one nothing holds, a source another policy type holds, a list written
/// across lines.
const SYSDIG_BLOCKS: [&str; 4] = [
    "  sysdig:\n    enabled: true\n    schema: platform::sysdig::1.1\n    policies: [101, 999]\n",
    "  sysdig:\n    enabled: true\n    schema: platform::sysdig::1.1\n    tenants: [eu3]\n    \
     policies:\n      - 102  # Policy 2\n      - 103\n      - \n",
    "  sysdig:\n    enabled: true\n    schema: platform::sysdig::1.1\n    source: awscloudtrail\n    \
     policies: [101, 104]\n",
    "  sysdig:\n    enabled: true\n    schema: platform::sysdig::1.1\n    policies: [\n",
];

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
                SYSDIG_BLOCKS[0],
                SYSDIG_BLOCKS[1],
                SYSDIG_BLOCKS[2],
                SYSDIG_BLOCKS[3],
            ][u.int_in_range(0..=6)?];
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

/// At most 24 bytes of `text`, cut on a character (`String::truncate` panics
/// inside one).
fn short_snippet(mut text: String) -> String {
    let end = text.floor_char_boundary(24);
    text.truncate(end);
    text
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
                    short_snippet(bounded_string(u)?)
                };
                Self::Edit {
                    file,
                    from: u.arbitrary()?,
                    to: u.arbitrary()?,
                    text: snippet,
                    full: u.int_in_range(0..=7)? == 0,
                    shape: match u.int_in_range(0..=29)? {
                        draw @ 24..=29 => draw - 18,
                        _ => 0,
                    },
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
    /// The Sysdig tenants' snapshots on disk (`generate::sysdig`): path from
    /// the workspace and text. The server reads them for the policies and the
    /// names a Sysdig rule's block names.
    pub sysdig: Vec<(String, String)>,
    /// The configuration files of a rule with exclusions, `exclusions.toml`
    /// among them: path from the workspace and text.
    pub exclusions: Vec<(String, String)>,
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
        let sysdig = if u.int_in_range(0..=2)? == 0 {
            crate::generate::sysdig::snapshot(&mut crate::generate::Draw::new(u)).0
        } else {
            Vec::new()
        };
        let mut plan = Self {
            init,
            workspace,
            disk,
            sysdig,
            exclusions: Vec::new(),
            ops,
        };
        // After every other choice, so that an input saved before this one reads as it did
        // (#5470). No bytes left is `0`: none.
        if u.int_in_range(0..=2)? == 2 {
            plan.exclude(&mut Draw::new(u));
        }
        Ok(plan)
    }
}

impl Plan {
    /// Makes the first file a rule with exclusions, its own and shared ones,
    /// over the configuration they name, and asks about them first and last.
    fn exclude(&mut self, draw: &mut Draw<'_, '_>) {
        let mut rule = objects::rule(draw, true);
        let mut config = Config::default();
        exclusions::add(draw, &mut [&mut rule], &mut config);
        if let Some(first) = self.disk.first_mut() {
            *first = Some(render::yaml(draw, &rule));
        }
        let tenants = exclusions::tenants_of(&config);
        self.exclusions = config
            .files
            .into_iter()
            .map(|file| {
                let path = format!(".opentide/configurations/{}", file.path);
                (path, file.text)
            })
            .collect();
        let platform = draw.pick_ref(exclusions::DIALECTS).platform;
        let tenant = draw.flip().then(|| {
            tenants
                .get(platform)
                .and_then(|names| names.first())
                .map_or_else(|| "nobody".to_owned(), Clone::clone)
        });
        let ask = Op::Exclusions { platform, tenant };
        self.ops.insert(0, ask.clone());
        self.ops.push(ask);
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
    /// An answer both servers must give alike: the key names the method and the
    /// document.
    Compare(String),
    /// `opentide/fs/read` of a document: the answer is the text the client
    /// holds.
    Text(String),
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
    /// The text of `exclusions.toml`, when the plan has one.
    shared: Option<String>,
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
            // that carries no change: `$/fuzz/ignored`, a notification no server
            // knows (a `$/` method is optional in LSP, and ignored).
            self.notify("$/fuzz/ignored", json!({}), effects);
        }
    }

    /// The requests of [`Op::Exclusions`].
    fn ask_exclusions(&mut self, platform: &str, tenant: Option<&str>) {
        if !self.open.contains_key(&0) {
            let text = self.disk[0].clone().unwrap_or_default();
            self.apply(&Op::Open { file: 0, text });
        }
        let text = self.current_text(0);
        let uri = self.uri(0);
        let document = json!({ "uri": uri });
        // Past the `after`th byte of the first `needle`, when the text has it.
        for (method, needle, after) in [
            ("textDocument/hover", "exclusions:", 1),
            ("textDocument/completion", "field: ", 7),
        ] {
            if let Some(found) = text.find(needle) {
                let at = u32::try_from(found + after).unwrap_or(0);
                let (_, position) = self.position(0, at);
                let params = json!({ "textDocument": document, "position": position });
                self.request(method, params, Kind::Other);
            }
        }
        self.request(
            "textDocument/codeLens",
            json!({ "textDocument": document }),
            Kind::Other,
        );
        let mut params = json!({ "uri": uri, "platform": platform });
        if let Some(tenant) = tenant {
            params["tenant"] = json!(tenant);
        }
        self.request("opentide/compiledExclusions", params, Kind::Other);
        self.request(
            "opentide/compiledKql",
            json!({ "query": "", "uri": uri, "tenant": tenant.unwrap_or_default() }),
            Kind::Other,
        );
        if let Some(shared) = self.shared.clone() {
            let uri = file_uri(&self.base.join(SHARED));
            self.notify(
                "textDocument/didOpen",
                json!({ "textDocument": { "uri": uri, "languageId": "toml",
                    "version": 1, "text": shared } }),
                Vec::new(),
            );
            let document = json!({ "uri": uri });
            self.request(
                "textDocument/codeLens",
                json!({ "textDocument": document }),
                Kind::Other,
            );
            self.notify(
                "textDocument/didClose",
                json!({ "textDocument": document }),
                Vec::new(),
            );
        }
    }

    fn apply(&mut self, op: &Op) {
        match op {
            Op::Exclusions { platform, tenant } => {
                self.ask_exclusions(platform, tenant.as_deref());
            }
            Op::Open { file, text } => {
                let file = *file;
                if let Some((open, version)) = self.open.get(&file).cloned() {
                    // A second `didOpen` of an open buffer, with the text it
                    // already holds: the server goes on with that text.
                    self.open_notification(file, &open, version);
                    return;
                }
                let text = self.disk[file].clone().unwrap_or_else(|| text.clone());
                self.open.insert(file, (text.clone(), 1));
                self.open_notification(file, &text, 1);
            }
            Op::Close { file } => {
                // Sent when the buffer is not open too: the server ignores it.
                self.open.remove(file);
                let uri = self.uri(*file);
                self.notify(
                    "textDocument/didClose",
                    json!({ "textDocument": { "uri": uri } }),
                    Vec::new(),
                );
            }
            Op::Edit {
                file,
                from,
                to,
                text,
                full,
                shape,
            } => self.edit(*file, *from, *to, text, *full, *shape),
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

    fn edit(&mut self, file: usize, from: u32, to: u32, replacement: &str, full: bool, shape: u8) {
        let uri = self.uri(file);
        let Some((text, version)) = self.open.get(&file).cloned() else {
            // An edit of a buffer that is not open: the server ignores it.
            self.notify(
                "textDocument/didChange",
                json!({ "textDocument": { "uri": uri, "version": 2 },
                    "contentChanges": [{ "text": replacement }] }),
                Vec::new(),
            );
            return;
        };
        let (a, b) = (
            snap(&text, from as usize % (text.len() + 1)),
            snap(&text, to as usize % (text.len() + 1)),
        );
        let (mut start, mut end) = (a.min(b), a.max(b));
        if shape == 9 {
            (start, end) = (text.len(), text.len());
        }
        let mut sent_range = span_to_range(&text, ByteSpan::new(start, end));
        let mut applied_end = end;
        if shape == 7 {
            // The end column is past the end of its line: the line's end.
            let (line_start, line_end) = oracles::lsp_line_ranges(&text)
                .into_iter()
                .find(|&(start, last)| start <= end && end <= last)
                .unwrap_or((end, end));
            let width: usize = text
                .get(line_start..line_end)
                .unwrap_or_default()
                .chars()
                .map(char::len_utf16)
                .sum();
            sent_range.end.character = u32::try_from(width + 5).unwrap_or(u32::MAX);
            applied_end = line_end;
        }
        if shape == 10
            && let Some((at, ch)) = text.char_indices().find(|(_, ch)| ch.len_utf16() == 2)
        {
            // Inside the surrogate pair of the first astral character.
            let position = span_to_range(&text, ByteSpan::new(at, at)).start;
            let inside = position.character + 1;
            sent_range.start = opentide_core::Position::new(position.line, inside);
            sent_range.end = sent_range.start;
            start = model_offset(&text, position.line, inside);
            applied_end = start;
            debug_assert_eq!(start, at + ch.len_utf8());
        }
        if shape == 11 {
            // An end line past the last: the end of the text.
            let lines = u32::try_from(crate::oracles::lsp_lines(&text).len()).unwrap_or(u32::MAX);
            sent_range.end = opentide_core::Position::new(lines.saturating_add(3), 0);
            applied_end = text.len();
            start = start.min(applied_end);
        }
        let mut next = text.clone();
        next.replace_range(start..applied_end, replacement);
        let mut changes = vec![if full {
            json!({ "text": next })
        } else {
            json!({ "range": lsp_range(sent_range), "text": replacement })
        }];
        if shape == 8 {
            // A second change in the same notification, to the text the
            // first made: the replacement again, at the end.
            let end_range = span_to_range(&next, ByteSpan::new(next.len(), next.len()));
            changes.push(json!({ "range": lsp_range(end_range), "text": replacement }));
            next.push_str(replacement);
        }
        if shape == 6 {
            // A version that is not newer: the server ignores the change.
            self.notify(
                "textDocument/didChange",
                json!({ "textDocument": { "uri": uri, "version": version },
                    "contentChanges": changes }),
                Vec::new(),
            );
            return;
        }
        self.open.insert(file, (next, version + 1));
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri, "version": version + 1 },
                "contentChanges": changes }),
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

/// The byte offset of the LSP position `(line, character)`, as the protocol
/// reads it and the server's `position_to_offset` is proved to: the first
/// character at or after `character` UTF-16 units into the line, or the
/// line's end (its `\n`), or the end of the text for a line past it. A column
/// inside a surrogate pair is the offset after the pair.
fn model_offset(text: &str, line: u32, character: u32) -> usize {
    // Lines as LSP 3.17 ends them: `\n`, `\r\n` or a lone `\r`; a column past a
    // line's content is its end.
    let Some(&(start, end)) = oracles::lsp_line_ranges(text).get(line as usize) else {
        return text.len();
    };
    let mut col = 0u32;
    for (index, ch) in text.get(start..end).unwrap_or_default().char_indices() {
        if col >= character {
            return start + index;
        }
        col += u32::try_from(ch.len_utf16()).unwrap_or(2);
    }
    end
}

/// The nearest character boundary at or before `offset`.
fn snap(text: &str, mut offset: usize) -> usize {
    offset = offset.min(text.len());
    while !text.is_char_boundary(offset) {
        offset -= 1;
    }
    // Between a `\r` and its `\n` is no position (LSP 3.17): it reads as the
    // `\r`'s, so the model starts the edit there.
    let bytes = text.as_bytes();
    if offset > 0 && bytes.get(offset - 1) == Some(&b'\r') && bytes.get(offset) == Some(&b'\n') {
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

/// A path's `file:` URI as an editor writes it (`file:///C:/ws/a.yaml` on
/// Windows, where `file://C:\ws\a.yaml` names a host `c`, not a file), by the
/// server's own conversion so both read one spelling. On Linux an absolute
/// path with no byte needing an escape is `file://` and the path.
fn file_uri(path: &Path) -> String {
    opentide_lsp::uri::path_to_uri(&path.display().to_string())
}

/// Every request the server advertises for a client like `init`, as the
/// method the plan sends for it, and the public `opentide/*` ones. Asked of a
/// server of its own, once per input: what is advertised depends on the
/// client's capabilities.
fn advertised(init: &Init) -> Vec<&'static str> {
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
    let mut methods = offered(&capabilities);
    methods.extend(PUBLIC);
    methods
}

/// The requests of the capabilities `capabilities` switches on, in the
/// server's order: a provider that is absent, `null` or `false` is off.
fn offered(capabilities: &Value) -> Vec<&'static str> {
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
    BY_CAPABILITY
        .iter()
        .filter(|(key, _)| {
            capabilities
                .get(key)
                .is_some_and(|v| !v.is_null() && *v != false)
        })
        .map(|(_, method)| *method)
        .collect()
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
        shared: plan
            .exclusions
            .iter()
            .find(|(path, _)| path == SHARED)
            .map(|(_, text)| text.clone()),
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
    let files: Vec<usize> = model.open.keys().copied().collect();
    for method in [
        "textDocument/documentSymbol",
        "textDocument/semanticTokens/full",
        "textDocument/formatting",
    ] {
        if !model.advertised.contains(&method) {
            continue;
        }
        for file in &files {
            let uri = model.uri(*file);
            let params = if method == "textDocument/formatting" {
                json!({ "textDocument": { "uri": uri },
                    "options": { "tabSize": 2, "insertSpaces": true } })
            } else {
                json!({ "textDocument": { "uri": uri } })
            };
            model.request(method, params, Kind::Compare(format!("{method} {uri}")));
        }
    }
    // The text the server holds for each open document is the text the client
    // holds: `opentide/fs/read` answers with the open buffer.
    for file in &files {
        let expected = model.current_text(*file);
        let path = model.path(*file).display().to_string();
        model.request(
            "opentide/fs/read",
            json!({ "path": path }),
            Kind::Text(expected),
        );
    }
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
    for (path, text) in plan.sysdig.iter().chain(&plan.exclusions) {
        Effect::Write(base.join(path), text.clone()).apply();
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
    /// The answers of the requests both servers must answer alike.
    answers: BTreeMap<String, Value>,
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

/// A range of a server's answer: its document, and the code of the
/// diagnostic it belongs to, when it is one.
type Found = (String, Range, Option<String>);

/// Every range in a server's answer. A range belongs to the document of the
/// nearest enclosing `uri` (or `targetUri`), else to `uri`.
fn ranges(value: &Value, uri: &str, code: Option<&str>, found: &mut Vec<Found>) {
    match value {
        Value::Object(map) => {
            let code = map.get("code").and_then(Value::as_str).or(code);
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
                            found.push((uri.clone(), range, code.map(str::to_owned)));
                        }
                        // A selection range's parent is a range too.
                        if key == "range" || key == "selectionRange" {
                            ranges(item, &uri, code, found);
                        }
                    }
                    // `{ uri: [edits] }`: the keys are documents.
                    "changes" => {
                        if let Some(by_uri) = item.as_object() {
                            for (key, edits) in by_uri {
                                ranges(edits, key, code, found);
                            }
                        }
                    }
                    _ => ranges(item, &uri, code, found),
                }
            }
        }
        Value::Array(items) => {
            for item in items {
                ranges(item, uri, code, found);
            }
        }
        _ => {}
    }
}

/// Every range in `value` that lies in an open document is a range of its
/// `texts`. A failure names what `what` was, and the document's text.
fn check_ranges(what: &str, value: &Value, uri: &str, texts: &BTreeMap<String, String>) {
    let mut found = Vec::new();
    ranges(value, uri, None, &mut found);
    for (uri, range, code) in found {
        if let Some(text) = texts.get(&uri) {
            let checked = std::panic::catch_unwind(|| oracles::ranges_valid(text, &[range]));
            if let Err(payload) = checked {
                let reason = payload
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| payload.downcast_ref::<&str>().copied())
                    .unwrap_or("a panic with no message");
                // A class `known.toml` names (the code of the diagnostic) is
                // looked past in a random run.
                known::fail(
                    code.as_deref().unwrap_or("ranges_valid"),
                    &format!("{what}: {reason}\n  document {uri}: {text:?}\n  answer: {value}"),
                );
                return;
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
            if message["id"] == json!(0) && message["result"]["capabilities"].is_object() {
                // A client that offers UTF-8 positions is answered UTF-16
                // (`positionEncoding`): the plan sends UTF-16 columns.
                let chosen = message["result"]["capabilities"]["positionEncoding"]
                    .as_str()
                    .unwrap_or("utf-16");
                assert_eq!(
                    chosen, "utf-16",
                    "the server chose another encoding: {message}"
                );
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
                Kind::Text(expected) => {
                    if message.get("error").is_none() {
                        assert_eq!(
                            message["result"]["text"].as_str(),
                            Some(expected.as_str()),
                            "the server holds another text than the client sent it, for {}",
                            sent.message["params"]["path"]
                        );
                    }
                }
                Kind::Compare(key) => {
                    if message.get("error").is_none() {
                        self.seen
                            .answers
                            .insert(key.clone(), message["result"].clone());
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
    run_stepwise_with(model, None)
}

/// [`run_stepwise`], with the notifications of the method `skip` names left
/// out: a server that was never told of a change, for the test that the
/// comparison sees one.
fn run_stepwise_with(model: &Model, skip: Option<&str>) -> Run {
    let mut session = MessageSession::new();
    let mut run = Run {
        seen: Seen::default(),
    };
    let final_texts = model.texts();
    for sent in &model.sent {
        for effect in &sent.effects {
            effect.apply();
        }
        if skip.is_some_and(|method| sent.message["method"] == method) {
            continue;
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
                Kind::Other | Kind::Compare(_) | Kind::Text(_) => {}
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

/// How a fresh server's client starts: as the kept one did, with the documents
/// supplied as the plan left them.
fn fresh_init(model: &Model) -> Init {
    Init {
        supplied: model.supplied.clone(),
        ..model.init.clone()
    }
}

/// What a fresh server's client sees on the disk as it is, with the documents
/// open as the plan left them: its view of the diagnostics and its answers to
/// the requests both servers must answer alike.
fn fresh_view(model: &Model, open: &BTreeSet<String>) -> Views {
    let mut fresh = Model {
        base: model.base.clone(),
        root: model.root.clone(),
        init: fresh_init(model),
        supplied: model.supplied.clone(),
        disk: model.disk.clone(),
        open: BTreeMap::new(),
        sent: Vec::new(),
        next_id: 1,
        ids: Vec::new(),
        advertised: model.advertised.clone(),
        shared: model.shared.clone(),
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
    let run = run_stepwise(&fresh);
    (
        run.seen.view(model.init.pull, open, model.root.is_some()),
        run.seen.answers,
    )
}

/// What a client shows of the diagnostics, by URI, and the answers to the
/// requests both servers must answer alike, by method and document.
type Views = (BTreeMap<String, Vec<Value>>, BTreeMap<String, Value>);

/// What two servers' clients differ in.
#[derive(Debug)]
struct Difference {
    /// For the failure message.
    text: String,
    /// The diagnostic codes one view has more of than the other.
    codes: BTreeSet<String>,
    /// The codes the kept server's view has more of than the fresh one.
    kept_extra: BTreeSet<String>,
    /// An answer differs, or one server has an answer the other has not.
    answers: bool,
}

/// The codes a view has more of than another, with their counts.
fn surplus(a: &BTreeMap<String, Vec<Value>>, b: &BTreeMap<String, Vec<Value>>) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for uri in a.keys().chain(b.keys()) {
        let count = |view: &BTreeMap<String, Vec<Value>>, code: &str| {
            view.get(uri).map_or(0, |items| {
                items
                    .iter()
                    .filter(|d| d["code"].as_str() == Some(code))
                    .count()
            })
        };
        let codes: BTreeSet<&str> = [a, b]
            .iter()
            .filter_map(|view| view.get(uri))
            .flatten()
            .filter_map(|d| d["code"].as_str())
            .collect();
        for code in codes {
            if count(a, code) != count(b, code) {
                found.insert(code.to_string());
            }
        }
        // A finding with no code (or a file with findings against none) is
        // not a known class.
        if a.get(uri).is_some() != b.get(uri).is_some() && codes_missing(a, b, uri) {
            found.insert(String::new());
        }
    }
    found
}

/// The codes `a` has more of than `b`.
fn more_in(a: &BTreeMap<String, Vec<Value>>, b: &BTreeMap<String, Vec<Value>>) -> BTreeSet<String> {
    let count = |view: &BTreeMap<String, Vec<Value>>, uri: &String, code: &str| {
        view.get(uri).map_or(0, |items| {
            items
                .iter()
                .filter(|d| d["code"].as_str() == Some(code))
                .count()
        })
    };
    a.iter()
        .flat_map(|(uri, items)| {
            items
                .iter()
                .filter_map(|d| d["code"].as_str())
                .filter(|code| count(a, uri, code) > count(b, uri, code))
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Whether a file one view lacks has a finding with no code.
fn codes_missing(
    a: &BTreeMap<String, Vec<Value>>,
    b: &BTreeMap<String, Vec<Value>>,
    uri: &str,
) -> bool {
    [a, b]
        .iter()
        .filter_map(|view| view.get(uri))
        .flatten()
        .any(|d| d["code"].as_str().is_none())
}

/// What differs between two clients' views, for a failure message.
fn difference(kept: &Views, fresh: &Views, base: &Path) -> Option<Difference> {
    let prefix = format!("{}/", file_uri(base));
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
    for uri in kept.0.keys().chain(fresh.0.keys()).collect::<BTreeSet<_>>() {
        let (a, b) = (kept.0.get(uri), fresh.0.get(uri));
        if a != b {
            out.push_str(&format!(
                "  {}\n    kept:  [{}]\n    fresh: [{}]\n",
                uri.strip_prefix(&prefix).unwrap_or(uri),
                codes(a),
                codes(b)
            ));
        }
    }
    let mut answers = false;
    for key in kept.1.keys().chain(fresh.1.keys()).collect::<BTreeSet<_>>() {
        let (a, b) = (kept.1.get(key), fresh.1.get(key));
        if a != b {
            answers = true;
            let show = |value: Option<&Value>| {
                value.map_or("no answer".to_string(), |value| {
                    value.to_string().chars().take(300).collect()
                })
            };
            out.push_str(&format!(
                "  {}\n    kept:  {}\n    fresh: {}\n",
                key.replace(&prefix, ""),
                show(a),
                show(b)
            ));
        }
    }
    (!out.is_empty()).then(|| Difference {
        text: out,
        codes: surplus(&kept.0, &fresh.0),
        kept_extra: more_in(&kept.0, &fresh.0),
        answers,
    })
}

/// The two runs a session makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// One batch through `serve`.
    Batch,
    /// One message at a time through `MessageSession::handle`.
    Stepwise,
}

/// Runs the session `bytes` draw in `mode`, checking what the module says it checks.
///
/// # Panics
/// When a handler answers `-32603`, a range is not the document's, or the
/// kept server's client sees what a fresh server's does not.
pub fn session(u: &mut Unstructured<'_>, mode: Mode) -> arbitrary::Result<()> {
    let plan = Plan::draw(u)?;
    check(&plan, mode);
    Ok(())
}

/// The codes of the findings that need the generated field catalogs of the
/// Tide schemas (the ones a document gets once they have arrived).
const CATALOG_CODES: &[&str] = &["schema_validation", "platform_not_enabled"];

/// How many times a disagreement is run again for the catalogs, in all.
static RERUNS: AtomicU64 = AtomicU64::new(0);

/// Whether the process has had a session with catalog-dependent findings in
/// which both servers agreed: from then on the catalogs have arrived, and a
/// disagreement is the server's.
static CALM: AtomicBool = AtomicBool::new(false);

/// The most a plan is run again while the process is not calm.
const WARM_UP_RERUNS: u64 = 3;

/// How long the run before rerun `round` (1-based) waits: longer each time.
fn warm_up_wait(round: u64) -> Duration {
    Duration::from_millis(200 * round)
}

/// Whether a disagreement may be the first servers of the process analysing
/// before the field catalogs arrive: only the catalog-dependent codes differ,
/// no answer does, and no session of the process has agreed yet.
// remove with #2814
fn catalogs_still_arriving(difference: &Difference) -> bool {
    !difference.answers
        && !difference.codes.is_empty()
        && difference
            .codes
            .iter()
            .all(|code| CATALOG_CODES.contains(&code.as_str()))
        && !CALM.load(Ordering::Relaxed)
}

/// Whether a session of this process had a catalog-dependent finding: only
/// then does an agreement show that the catalogs have arrived.
static SAW_CATALOG: AtomicBool = AtomicBool::new(false);

/// Runs `plan` and panics when the server that was told every change
/// disagrees with a fresh one.
///
/// The first servers of a process can analyse before the generated field
/// catalogs arrive (#2814): until a session that had catalog findings has
/// agreed, a disagreement in those codes alone is run again (up to
/// [`WARM_UP_RERUNS`] times, waiting longer each time), whole and on a new
/// disk. Every rerun is printed and counted ([`RERUNS`]). Nothing else is run
/// again, and a disagreement that survives its rerun is reported.
/// `OPENTIDE_FUZZ_NO_RERUN` switches it off, to see the race.
fn check(plan: &Plan, mode: Mode) {
    let off = std::env::var_os("OPENTIDE_FUZZ_NO_RERUN").is_some();
    let mut found = attempt_of(plan, mode, None);
    for round in 1..=WARM_UP_RERUNS {
        if !should_rerun(off, found.as_ref()) {
            break;
        }
        let n = next_rerun();
        eprintln!(
            "{mode:?}: rerun {n} (#2814): {:?} differ before any session of the process agreed",
            found.as_ref().map(|difference| &difference.codes)
        );
        std::thread::sleep(warm_up_wait(round));
        found = attempt_of(plan, mode, None);
    }
    match found {
        None => {
            if SAW_CATALOG.swap(false, Ordering::Relaxed) {
                CALM.store(true, Ordering::Relaxed);
            }
        }
        Some(difference) => {
            // A class `known.toml` names is looked past in a random run: the
            // one code only the kept server's view has (`kept_has:<code>`),
            // else the one code that differs, else `kept_vs_fresh`.
            let code = class_of(&difference);
            let code = code.as_str();
            known::fail(
                code,
                &format!(
                    "{mode:?} [{code}]: the server that was told every change disagrees with a \
                     fresh one on the same files:\n{}plan: {plan:#?}",
                    difference.text
                ),
            );
        }
    }
}

/// Whether a disagreement is run again: not when reruns are off, and only for
/// one the catalogs may account for.
fn should_rerun(off: bool, found: Option<&Difference>) -> bool {
    !off && found.is_some_and(catalogs_still_arriving)
}

/// Counts a rerun, in all: the number of this one.
fn next_rerun() -> u64 {
    RERUNS.fetch_add(1, Ordering::Relaxed) + 1
}

/// The class of a disagreement, as `known.toml` names it: the one code only the
/// kept server's view has (`kept_has:<code>`), else the one code that differs,
/// else `kept_vs_fresh`.
fn class_of(difference: &Difference) -> String {
    let extra: Vec<&String> = difference.kept_extra.iter().collect();
    let differing: Vec<&String> = difference.codes.iter().collect();
    match (extra.as_slice(), differing.as_slice()) {
        ([code], _) => format!("kept_has:{code}"),
        (_, [code]) if !code.is_empty() => (*code).clone(),
        _ => "kept_vs_fresh".to_string(),
    }
}

/// One run of `plan` on a disk of its own: what differs between the client of
/// the server that was told every change and the client of a fresh server.
/// With `skip`, a stepwise server is not told of the notifications of that method.
fn attempt_of(plan: &Plan, mode: Mode, skip: Option<&str>) -> Option<Difference> {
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
        Mode::Stepwise => run_stepwise_with(&model, skip),
    };
    let open: BTreeSet<String> = model.texts().into_keys().collect();
    let kept = (
        run.seen.view(plan.init.pull, &open, plan.workspace),
        run.seen.answers,
    );
    if kept.0.values().flatten().any(|d| {
        d["code"]
            .as_str()
            .is_some_and(|code| CATALOG_CODES.contains(&code))
    }) {
        SAW_CATALOG.store(true, Ordering::Relaxed);
    }
    let fresh = fresh_view(&model, &open);
    difference(&kept, &fresh, &base)
}

#[cfg(test)]
mod tests {
    use std::panic::AssertUnwindSafe;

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
        assert!(
            caught.is_err(),
            "a range past the text fails the range check"
        );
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
            Op::Exclusions { .. } => "exclusions",
        }
    }

    const KINDS: usize = 14;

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

    /// The seeds named for exclusions (#5470) draw the questions about them,
    /// in a workspace that has the rule, an `exclusions.toml` over it and a
    /// platform on, for a push client and a pull one.
    #[test]
    fn the_exclusion_seeds_ask_about_a_rule_with_shared_entries() {
        for target in ["session", "message_session"] {
            for (name, pull) in [("push", false), ("pull", true)] {
                let path = Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("seeds")
                    .join(target)
                    .join(format!("exclusions-workspace-{name}"));
                let plan = plan_of(&std::fs::read(path).expect("a seed"));
                assert_eq!((plan.workspace, plan.init.pull), (true, pull), "{name}");
                assert!(matches!(plan.ops.first(), Some(Op::Exclusions { .. })));
                let written = |end: &str| plan.exclusions.iter().any(|(path, _)| path == end);
                assert!(written(SHARED), "{:?}", plan.exclusions);
                assert!(
                    plan.exclusions
                        .iter()
                        .any(|(path, _)| path.contains("/platforms/"))
                );
                let rule = plan.disk[0].as_deref().expect("the rule");
                assert!(rule.contains("exclusions"), "{rule}");
            }
        }
    }

    fn views(code: &str) -> Views {
        let finding = json!({ "code": code, "range": { "start": { "line": 3 } } });
        (
            BTreeMap::from([("file:///ws/a.yaml".to_string(), vec![finding])]),
            BTreeMap::new(),
        )
    }

    #[test]
    fn two_views_that_differ_are_told_apart() {
        let base = Path::new("/ws");
        let kept = views("yaml_parse");
        let fresh = (BTreeMap::new(), BTreeMap::new());
        let found = difference(&kept, &fresh, base).expect("a difference");
        assert!(
            found.text.contains("a.yaml") && found.text.contains("yaml_parse@3"),
            "{}",
            found.text
        );
        assert_eq!(found.codes, BTreeSet::from(["yaml_parse".to_string()]));
        assert!(difference(&kept, &kept, base).is_none());
    }

    #[test]
    fn a_different_answer_is_a_difference_and_not_a_catalog_one() {
        let base = Path::new("/ws");
        let mut kept = views("schema_validation");
        kept.1.insert("k".to_string(), json!([1]));
        let fresh = (
            kept.0.clone(),
            BTreeMap::from([("k".to_string(), json!([2]))]),
        );
        let found = difference(&kept, &fresh, base).expect("a difference");
        assert!(found.answers && found.codes.is_empty());
        assert!(!catalogs_still_arriving(&found));
    }

    #[test]
    fn only_catalog_codes_before_a_session_agreed_may_be_the_catalogs() {
        let base = Path::new("/ws");
        let empty = (BTreeMap::new(), BTreeMap::new());
        CALM.store(false, Ordering::Relaxed);
        let catalog = difference(&views("schema_validation"), &empty, base).expect("a difference");
        assert!(catalogs_still_arriving(&catalog));
        let other = difference(&views("duplicate_id"), &empty, base).expect("a difference");
        assert!(!catalogs_still_arriving(&other));
        CALM.store(true, Ordering::Relaxed);
        assert!(!catalogs_still_arriving(&catalog));
        CALM.store(false, Ordering::Relaxed);
    }

    #[test]
    fn a_column_inside_a_surrogate_pair_is_after_the_pair() {
        // `a😀b`: the emoji is columns 1 and 2.
        assert_eq!(model_offset("a😀b", 0, 0), 0);
        assert_eq!(model_offset("a😀b", 0, 1), 1);
        assert_eq!(model_offset("a😀b", 0, 2), 5);
        assert_eq!(model_offset("a😀b", 0, 3), 5);
        // Past the line's end: its end. Past the last line: the end of the text.
        assert_eq!(model_offset("ab\ncd", 0, 9), 2);
        assert_eq!(model_offset("ab\ncd", 1, 1), 4);
        assert_eq!(model_offset("ab\ncd", 7, 0), 5);
        // A lone `\r` ends a line, a `\r\n` is one break, a column past a line
        // is the end of its content.
        assert_eq!(model_offset("a\rb\r\nc", 1, 0), 2);
        assert_eq!(model_offset("a\rb\r\nc", 1, 9), 3);
        assert_eq!(model_offset("a\rb\r\nc", 2, 0), 5);
        assert_eq!(snap("ab\r\ncd", 3), 2);
        assert_eq!(snap("ab\r\ncd", 4), 4);
    }

    /// The comparison is not vacuous: a server that is never told of an edit
    /// holds the old text, and what it computes from it differs from a fresh server's.
    #[test]
    fn a_server_never_told_of_an_edit_is_caught() {
        let rule = rule_text(&mut Unstructured::new(&[0, 1, 0, 0, 0, 0])).expect("a rule");
        let plan = Plan {
            init: Init {
                watch: true,
                ..Init::default()
            },
            workspace: true,
            disk: vec![Some(rule), None, None, None, None, None],
            sysdig: Vec::new(),
            exclusions: Vec::new(),
            ops: vec![
                Op::Open {
                    file: 0,
                    text: String::new(),
                },
                // A `[` at the start: the YAML no longer loads.
                Op::Edit {
                    file: 0,
                    from: 0,
                    to: 0,
                    text: "[".to_string(),
                    full: false,
                    shape: 0,
                },
            ],
        };
        // The server's own text is compared with the client's first.
        let caught = std::panic::catch_unwind(|| {
            attempt_of(&plan, Mode::Stepwise, Some("textDocument/didChange"))
        });
        let payload = caught.expect_err("a server that missed the edit is caught");
        let message = payload
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(
            message.contains("another text than the client sent"),
            "{message}"
        );
        assert!(attempt_of(&plan, Mode::Stepwise, None).is_none());
    }
    /// A string of the input is at most 120 bytes of it.
    #[test]
    fn a_bounded_string_is_the_input_cut_to_120_bytes() {
        let long = bounded_string(&mut Unstructured::new(&[b'a'; 400])).expect("a string");
        assert_eq!(long, "a".repeat(120));
        // Cut on a character: 60 two-byte characters fit, a 61st does not.
        let wide = "é".repeat(100);
        let cut = bounded_string(&mut Unstructured::new(wide.as_bytes())).expect("a string");
        assert!(
            cut.len() <= 120 && cut.len().is_multiple_of(2) && cut.starts_with('é'),
            "{}",
            cut.len()
        );
    }

    /// Operations drawn from a long run of bytes, by xorshift: the same every run.
    fn drawn_bytes() -> Vec<u8> {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        (0..400_000)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                u8::try_from((state >> 24) & 0xff).unwrap_or(0)
            })
            .collect()
    }

    fn drawn_ops() -> Vec<Op> {
        let bytes = drawn_bytes();
        let mut u = Unstructured::new(&bytes);
        let mut ops = Vec::new();
        while u.len() > 64 && ops.len() < 6000 {
            ops.push(Op::draw(&mut u).expect("an operation"));
        }
        ops
    }

    /// An edit sends the whole text one time in eight, and is of shape 0 or of
    /// one of the kinds 6 to 11 (`24..=29` of 30 draws, less 18).
    #[test]
    fn an_edit_is_a_range_mostly_and_has_one_of_the_shapes() {
        let (mut edits, mut full) = (0usize, 0usize);
        let mut shapes = BTreeSet::new();
        for op in drawn_ops() {
            if let Op::Edit {
                full: whole, shape, ..
            } = op
            {
                edits += 1;
                full += usize::from(whole);
                shapes.insert(shape);
            }
        }
        assert!(edits > 500, "{edits} edits");
        assert!(
            full > 0 && full * 4 < edits,
            "{full} whole texts in {edits} edits"
        );
        assert_eq!(shapes, BTreeSet::from([0, 6, 7, 8, 9, 10, 11]));
    }

    /// A model with `text` open as the file 0, for the edits of `edits`.
    fn model_after(text: &str, ops: Vec<Op>) -> Model {
        let mut disk = vec![None; FILES.len()];
        disk[0] = Some(text.to_string());
        let plan = Plan {
            init: Init::default(),
            workspace: false,
            disk,
            sysdig: Vec::new(),
            exclusions: Vec::new(),
            ops,
        };
        build(&plan, Path::new("/ws"))
    }

    fn edit(from: u32, to: u32, text: &str, shape: u8) -> Op {
        Op::Edit {
            file: 0,
            from,
            to,
            text: text.to_string(),
            full: false,
            shape,
        }
    }

    fn open_text(model: &Model) -> String {
        model.open[&0].0.clone()
    }

    /// The edit of kind 9 is an empty range at the end of the text, wherever the
    /// range drawn was; the others take the range.
    #[test]
    fn an_edit_of_shape_9_is_an_empty_range_at_the_end() {
        let open = || Op::Open {
            file: 0,
            text: String::new(),
        };
        let model = model_after("abcdef", vec![open(), edit(0, 3, "X", 9)]);
        assert_eq!(open_text(&model), "abcdefX");
        let model = model_after("abcdef", vec![open(), edit(0, 3, "Y", 0)]);
        assert_eq!(open_text(&model), "Ydef");
        let model = model_after(
            "abcdef",
            vec![open(), edit(0, 3, "X", 9), edit(0, 3, "Y", 0)],
        );
        assert_eq!(open_text(&model), "YdefX");
    }

    /// A pulled or answered range is checked against the text of the request
    /// when the run is stepwise, and in a batch only when the text is the one
    /// the session ended with.
    #[test]
    fn a_batch_checks_only_the_texts_that_did_not_change() {
        let uri = "file:///ws/a.kql";
        let past = json!({ "id": 7, "result": [{ "range": {
            "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 8 } } }] });
        let sent = Sent {
            message: json!({ "id": 7, "method": "textDocument/hover",
                "params": { "textDocument": { "uri": uri } } }),
            id: Some(7),
            kind: Kind::Other,
            effects: Vec::new(),
            texts: BTreeMap::from([(uri.to_string(), "ab".to_string())]),
            previous: false,
        };
        let answers = BTreeMap::from([(7, &sent)]);
        let finally = BTreeMap::from([(uri.to_string(), "abcdefghij".to_string())]);
        let run = |strict: bool| {
            std::panic::catch_unwind(AssertUnwindSafe(|| {
                let mut run = Run {
                    seen: Seen::default(),
                };
                run.absorb(
                    std::slice::from_ref(&past),
                    &answers,
                    &BTreeMap::new(),
                    strict,
                    &finally,
                );
            }))
        };
        // A batch answered after later edits: the text is not the final one.
        assert!(
            run(false).is_ok(),
            "a batch is not held to a text that changed"
        );
        // A stepwise run answers at once: the range is not in "ab".
        assert!(
            run(true).is_err(),
            "a stepwise run is held to the text it sent"
        );
    }

    /// The server advertises what a client can ask: the requests of its
    /// capabilities, and the public ones.
    #[test]
    fn the_advertised_requests_are_the_capabilities_and_the_public_methods() {
        let methods = advertised(&Init::default());
        for method in [
            "textDocument/hover",
            "textDocument/completion",
            "textDocument/definition",
            "textDocument/references",
            "textDocument/documentSymbol",
            "textDocument/semanticTokens/full",
            "textDocument/formatting",
            "opentide/analyze",
            "opentide/highlight",
            "opentide/compiledKql",
            "opentide/compiledSpl",
            "opentide/fs/read",
            "opentide/catalog",
        ] {
            assert!(methods.contains(&method), "{method} not in {methods:?}");
        }
        assert!(methods.len() >= 13, "{methods:?}");
        assert!(
            methods.iter().all(|m| m.contains('/')),
            "a method that is no LSP method: {methods:?}"
        );
    }

    /// A disk change is made: a file written (with its folders), removed, renamed.
    #[test]
    fn an_effect_changes_the_disk() {
        let scratch = tempfile::tempdir().expect("a scratch folder");
        let (a, b) = (
            scratch.path().join("x/y/a.txt"),
            scratch.path().join("b.txt"),
        );
        Effect::Write(a.clone(), "one".to_string()).apply();
        assert_eq!(std::fs::read_to_string(&a).expect("written"), "one");
        Effect::Write(a.clone(), "two".to_string()).apply();
        assert_eq!(std::fs::read_to_string(&a).expect("rewritten"), "two");
        Effect::Rename(a.clone(), b.clone()).apply();
        assert!(!a.exists());
        assert_eq!(std::fs::read_to_string(&b).expect("renamed"), "two");
        Effect::Remove(b.clone()).apply();
        assert!(!b.exists());
        // Removed twice, or a rename of nothing: ignored, never a panic.
        Effect::Remove(b.clone()).apply();
        Effect::Rename(a, b).apply();
    }

    /// Each request the plan asks takes the params of its method.
    #[test]
    fn each_advertised_request_is_sent_with_the_params_of_its_method() {
        let mut model = model_after("rule a { condition: true }", Vec::new());
        let sent_for = |model: &mut Model, method: &'static str, kind: u8| -> Value {
            model.advertised = vec![method];
            let before = model.sent.len();
            model.advertised_request(kind, 0, 3);
            assert_eq!(model.sent.len(), before + 1, "{method} sent nothing");
            let sent = model.sent.last().expect("a message");
            assert_eq!(sent.message["method"], method);
            sent.message["params"].clone()
        };
        let has = |params: &Value, keys: &[&str]| {
            let mut found: Vec<&str> = params
                .as_object()
                .expect("params")
                .keys()
                .map(String::as_str)
                .collect();
            found.sort_unstable();
            let mut want = keys.to_vec();
            want.sort_unstable();
            assert_eq!(found, want, "{params}");
        };
        let td = "textDocument";
        has(
            &sent_for(&mut model, "textDocument/hover", 0),
            &[td, "position"],
        );
        has(
            &sent_for(&mut model, "textDocument/references", 0),
            &[td, "position", "context"],
        );
        has(
            &sent_for(&mut model, "textDocument/documentSymbol", 0),
            &[td],
        );
        has(&sent_for(&mut model, "textDocument/codeLens", 0), &[td]);
        has(&sent_for(&mut model, "workspace/symbol", 2), &["query"]);
        has(
            &sent_for(&mut model, "textDocument/codeAction", 0),
            &[td, "range", "context"],
        );
        has(
            &sent_for(&mut model, "textDocument/formatting", 0),
            &[td, "options"],
        );
        has(
            &sent_for(&mut model, "textDocument/selectionRange", 0),
            &[td, "positions"],
        );
        has(
            &sent_for(&mut model, "textDocument/inlayHint", 0),
            &[td, "range"],
        );
        has(&sent_for(&mut model, "opentide/compiledKql", 0), &["query"]);
        has(&sent_for(&mut model, "opentide/fs/read", 0), &["path"]);
        has(&sent_for(&mut model, "opentide/catalog", 0), &[]);
        // `opentide/analyze` and `highlight` carry the text and a language of the
        // four, the `kind`th.
        for (method, kind, language) in [
            ("opentide/analyze", 0, "kql"),
            ("opentide/analyze", 1, "spl"),
            ("opentide/highlight", 2, "yara"),
            ("opentide/highlight", 3, "opentide-yaml"),
        ] {
            let params = sent_for(&mut model, method, kind);
            has(&params, &["language", "text"]);
            assert_eq!(params["language"], language);
            assert_eq!(params["text"], "rule a { condition: true }");
        }
    }

    /// The run before a rerun waits longer each round.
    #[test]
    fn a_rerun_waits_longer_each_round() {
        assert_eq!(warm_up_wait(1), Duration::from_millis(200));
        assert_eq!(warm_up_wait(2), Duration::from_millis(400));
        assert_eq!(warm_up_wait(3), Duration::from_millis(600));
    }
    /// The ids of the files an operation names are those of a file.
    #[test]
    fn an_operation_names_a_file_that_exists() {
        for op in drawn_ops() {
            match op {
                Op::Open { file, .. }
                | Op::Close { file }
                | Op::Edit { file, .. }
                | Op::Save { file }
                | Op::Write { file, .. }
                | Op::Delete { file }
                | Op::Spurious { file, .. }
                | Op::RenameSymbol { file, .. }
                | Op::Request { file, .. } => assert!(file < FILES.len()),
                Op::Rename { from, to } => assert!(from < FILES.len() && to < FILES.len()),
                Op::Pull { file } => assert!(file.is_none_or(|f| f < FILES.len())),
                Op::Workspace { number, .. } => assert!(number <= 2),
                Op::Cancel { back } => assert!(back <= 5),
                Op::Exclusions { .. } => panic!("Op::draw draws none"),
            }
        }
        // The last file is reached as a rename's target.
        assert!(
            drawn_ops()
                .iter()
                .any(|op| matches!(op, Op::Rename { to, .. } if *to == FILES.len() - 1))
        );
    }

    /// An edit of kind 10 puts its empty range inside the first surrogate pair,
    /// which is rounded up to after the pair; the others do not.
    #[test]
    fn an_edit_of_shape_10_lands_after_the_first_surrogate_pair() {
        let open = || Op::Open {
            file: 0,
            text: String::new(),
        };
        let model = model_after("a😀b😀c", vec![open(), edit(0, 0, "X", 10)]);
        assert_eq!(open_text(&model), "a😀Xb😀c");
        let model = model_after("a😀b😀c", vec![open(), edit(0, 0, "X", 0)]);
        assert_eq!(open_text(&model), "Xa😀b😀c");
        // Without a surrogate pair there is nothing to land in: the range is the drawn one.
        let model = model_after("abc", vec![open(), edit(1, 2, "X", 10)]);
        assert_eq!(open_text(&model), "aXc");
    }

    /// A fresh server starts with the documents the plan left supplied.
    #[test]
    fn a_fresh_client_is_supplied_what_the_plan_left() {
        let mut model = model_after("", Vec::new());
        model.init.supplied.insert(0, "old".to_string());
        model.supplied = BTreeMap::from([(1, "new".to_string())]);
        let init = fresh_init(&model);
        assert_eq!(init.supplied, BTreeMap::from([(1, "new".to_string())]));
        assert_eq!((init.utf8, init.pull, init.watch), (false, false, false));
    }

    fn difference_of(codes: &[&str], extra: &[&str], answers: bool) -> Difference {
        Difference {
            text: String::new(),
            codes: codes.iter().map(|c| (*c).to_string()).collect(),
            kept_extra: extra.iter().map(|c| (*c).to_string()).collect(),
            answers,
        }
    }

    /// A disagreement is run again only when the catalogs may be the cause and
    /// reruns are not switched off.
    #[test]
    fn only_a_catalog_disagreement_is_run_again() {
        CALM.store(false, Ordering::Relaxed);
        let catalog = difference_of(&["schema_validation"], &[], false);
        let other = difference_of(&["duplicate_id"], &[], false);
        assert!(should_rerun(false, Some(&catalog)));
        assert!(!should_rerun(true, Some(&catalog)));
        assert!(!should_rerun(false, Some(&other)));
        assert!(!should_rerun(false, None));
    }

    /// Each rerun has the next number.
    #[test]
    fn the_reruns_are_numbered_in_order() {
        RERUNS.store(0, Ordering::Relaxed);
        assert_eq!(next_rerun(), 1);
        assert_eq!(next_rerun(), 2);
        assert_eq!(next_rerun(), 3);
    }

    /// The class a disagreement is looked up under in `known.toml`.
    #[test]
    fn a_disagreement_is_classed_by_its_one_code() {
        assert_eq!(
            class_of(&difference_of(&["a"], &["b"], false)),
            "kept_has:b"
        );
        assert_eq!(
            class_of(&difference_of(&["a", "z"], &["b"], false)),
            "kept_has:b"
        );
        assert_eq!(class_of(&difference_of(&["a"], &[], false)), "a");
        assert_eq!(class_of(&difference_of(&[""], &[], false)), "kept_vs_fresh");
        assert_eq!(
            class_of(&difference_of(&["a", "z"], &[], false)),
            "kept_vs_fresh"
        );
        assert_eq!(class_of(&difference_of(&["a"], &["b", "c"], false)), "a");
        assert_eq!(class_of(&difference_of(&[], &[], true)), "kept_vs_fresh");
    }
    /// A snippet is at most 24 bytes, cut on a character, whatever the text.
    #[test]
    fn a_snippet_is_cut_to_24_bytes_on_a_character() {
        assert_eq!(short_snippet("abc".to_string()), "abc");
        assert_eq!(short_snippet(String::new()), "");
        assert_eq!(short_snippet("a".repeat(40)), "a".repeat(24));
        // Byte 24 is inside a two-byte character: it is dropped, not cut.
        let odd = format!("a{}", "é".repeat(20));
        assert_eq!(short_snippet(odd), format!("a{}", "é".repeat(11)));
        let even = "é".repeat(20);
        assert_eq!(short_snippet(even), "é".repeat(12));
    }

    /// The range of an edit is the drawn one, taken modulo the text and snapped,
    /// and each edit is the next version.
    #[test]
    fn an_edit_takes_its_range_modulo_the_text_and_bumps_the_version() {
        let open = || Op::Open {
            file: 0,
            text: String::new(),
        };
        // 7 % 7 = 0 and 9 % 7 = 2 over six bytes.
        let model = model_after("abcdef", vec![open(), edit(7, 9, "X", 0)]);
        assert_eq!(open_text(&model), "Xcdef");
        assert_eq!(model.open[&0].1, 2);
        let model = model_after(
            "abcdef",
            vec![open(), edit(0, 1, "X", 0), edit(0, 1, "Y", 0)],
        );
        assert_eq!(open_text(&model), "Ybcdef");
        assert_eq!(model.open[&0].1, 3);
        let sent = model.sent.last().expect("a message");
        assert_eq!(sent.message["params"]["textDocument"]["version"], 3);
    }

    /// The end column of kind 7 is five past its line's width, and the edit
    /// replaces to the end of that line.
    #[test]
    fn an_edit_of_shape_7_ends_past_its_line_and_replaces_to_its_end() {
        let open = || Op::Open {
            file: 0,
            text: String::new(),
        };
        let model = model_after("ab\ncde\nf", vec![open(), edit(4, 4, "X", 7)]);
        assert_eq!(open_text(&model), "ab\ncX\nf");
        let sent = model.sent.last().expect("a message");
        let range = &sent.message["params"]["contentChanges"][0]["range"];
        assert_eq!(range["end"], json!({ "line": 1, "character": 8 }));
        assert_eq!(range["start"], json!({ "line": 1, "character": 1 }));
    }
    /// The server answers a client that offers UTF-8 positions with UTF-16, and
    /// only the `initialize` answer (id 0) is held to it.
    #[test]
    fn only_the_initialize_answer_is_held_to_utf16() {
        let answer = |id: u64, encoding: &str| json!({ "id": id, "result": { "capabilities": { "positionEncoding": encoding } } });
        let absorbed = |message: Value| {
            std::panic::catch_unwind(AssertUnwindSafe(|| {
                let mut run = Run {
                    seen: Seen::default(),
                };
                run.absorb(
                    &[message],
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    true,
                    &BTreeMap::new(),
                );
            }))
        };
        assert!(absorbed(answer(0, "utf-16")).is_ok());
        assert!(
            absorbed(answer(0, "utf-8")).is_err(),
            "another encoding is refused"
        );
        assert!(
            absorbed(answer(7, "utf-8")).is_ok(),
            "only the initialize answer counts"
        );
        assert!(absorbed(json!({ "id": 0, "result": {} })).is_ok());
    }

    /// A pulled report of a document is held by the client: its result id and
    /// findings, when the report is a full one.
    #[test]
    fn a_pull_answer_is_held_under_its_document() {
        let uri = "file:///ws/a.kql";
        let sent = Sent {
            message: json!({ "id": 3, "method": "textDocument/diagnostic",
                "params": { "textDocument": { "uri": uri } } }),
            id: Some(3),
            kind: Kind::Pull(uri.to_string()),
            effects: Vec::new(),
            texts: BTreeMap::new(),
            previous: true,
        };
        let answers = BTreeMap::from([(3, &sent)]);
        let mut run = Run {
            seen: Seen::default(),
        };
        let report = json!({ "kind": "full", "resultId": "r1", "items": [{ "code": "c" }] });
        run.absorb(
            &[json!({ "id": 3, "result": report })],
            &answers,
            &BTreeMap::new(),
            true,
            &BTreeMap::new(),
        );
        assert_eq!(
            run.seen.held.get(uri),
            Some(&("r1".to_string(), vec![json!({ "code": "c" })]))
        );
    }

    /// What a default client is offered: the requests of the server's
    /// capabilities that are on, in order, then the public ones.
    #[test]
    fn a_default_client_is_offered_these_requests() {
        assert_eq!(
            advertised(&Init::default()),
            [
                "textDocument/hover",
                "textDocument/completion",
                "textDocument/signatureHelp",
                "textDocument/definition",
                "textDocument/references",
                "textDocument/documentSymbol",
                "workspace/symbol",
                "textDocument/semanticTokens/full",
                "textDocument/codeAction",
                "textDocument/foldingRange",
                "textDocument/formatting",
                "textDocument/documentHighlight",
                "textDocument/selectionRange",
                "textDocument/inlayHint",
                "textDocument/documentLink",
                "textDocument/codeLens",
                "opentide/analyze",
                "opentide/highlight",
                "opentide/compiledKql",
                "opentide/compiledSpl",
                "opentide/fs/read",
                "opentide/catalog",
            ]
        );
    }

    /// A session that agrees with a fresh server is not run again.
    #[test]
    fn a_session_that_agrees_is_not_rerun() {
        RERUNS.store(0, Ordering::Relaxed);
        let plan = Plan {
            init: Init {
                watch: true,
                ..Init::default()
            },
            workspace: false,
            disk: vec![None; FILES.len()],
            sysdig: Vec::new(),
            exclusions: Vec::new(),
            ops: Vec::new(),
        };
        check(&plan, Mode::Stepwise);
        assert_eq!(RERUNS.load(Ordering::Relaxed), 0);
    }

    /// The supplied documents are `{ uri, text }` in number order, under the
    /// objects folder of the workspace.
    #[test]
    fn a_windows_path_is_a_file_uri_with_a_drive_and_forward_slashes() {
        // As `Path::join` spells a path on Windows: mixed separators.
        assert_eq!(
            file_uri(Path::new(r"C:\Users\r\ws\objects/rules/a.yaml")),
            "file:///C:/Users/r/ws/objects/rules/a.yaml"
        );
    }

    #[test]
    fn the_supplied_documents_are_listed_by_number_under_the_workspace() {
        let supplied = BTreeMap::from([(2, "two".to_string()), (0, "zero".to_string())]);
        assert_eq!(
            supplied_documents(&supplied, Path::new("/ws")),
            json!([
                { "uri": "file:///ws/objects/rules/supplied-0.yaml", "text": "zero" },
                { "uri": "file:///ws/objects/rules/supplied-2.yaml", "text": "two" },
            ])
        );
        assert_eq!(
            supplied_uri(Path::new("/w"), 7),
            "file:///w/objects/rules/supplied-7.yaml"
        );
        assert_eq!(
            supplied_documents(&BTreeMap::new(), Path::new("/ws")),
            json!([])
        );
    }

    /// Every byte the same, so the draw does not depend on the order the bytes
    /// are read in.
    fn same(byte: u8) -> Vec<u8> {
        vec![byte; 8]
    }

    /// A rule is drawn as a Tide rule for 0 to 3, as broken YAML for 4 and as
    /// nothing for 5.
    #[test]
    fn a_rule_is_drawn_as_a_rule_broken_yaml_or_nothing() {
        for byte in 0..=3 {
            let text = rule_text(&mut Unstructured::new(&same(byte))).expect("a rule");
            assert!(text.starts_with("name: Rule "), "{byte}: {text}");
            assert!(text.contains("sentinel:"), "{byte}: {text}");
        }
        assert_eq!(
            rule_text(&mut Unstructured::new(&same(4))).expect("a rule"),
            "name: [\n"
        );
        assert_eq!(
            rule_text(&mut Unstructured::new(&same(5))).expect("a rule"),
            ""
        );
    }

    /// A new file's text follows its language; the sixth draw is arbitrary
    /// text for any of them.
    #[test]
    fn a_new_file_has_the_text_of_its_language() {
        let kql = "SecurityEvent\n| where EventID == 4688\n| take 10\n";
        let spl = "index=main sourcetype=WinEventLog | stats count by host\n";
        let yara = "rule r : tag {\n  strings:\n    $a = \"x\"\n  condition:\n    $a\n}\n";
        for byte in 0..=4 {
            let text = |file| file_text(&mut Unstructured::new(&same(byte)), file).expect("text");
            assert_eq!(text(3), kql);
            assert_eq!(text(4), spl);
            assert_eq!(text(5), yara);
            for file in 0..=2 {
                let rule = text(file);
                if byte == 4 {
                    assert_eq!(rule, "name: [\n");
                } else {
                    assert!(rule.starts_with("name: Rule "), "{file} {byte}: {rule}");
                }
            }
        }
        for file in 0..FILES.len() {
            let text = file_text(&mut Unstructured::new(&same(5)), file).expect("text");
            assert!(text.len() <= 120);
            assert!(
                ![kql, spl, yara].contains(&text.as_str()) && !text.starts_with("name: Rule "),
                "{file}: {text:?}"
            );
        }
    }

    /// The end of a session asks what the advertised requests answer, for each
    /// open document, then reads the buffers back and shuts down.
    #[test]
    fn a_session_ends_with_its_comparisons_its_reads_and_the_shutdown() {
        let mut model = model_after(
            "abc",
            vec![Op::Open {
                file: 0,
                text: String::new(),
            }],
        );
        let before = model.sent.len();
        finish(&mut model);
        let sent = &model.sent[before..];
        let methods: Vec<&str> = sent
            .iter()
            .map(|sent| sent.message["method"].as_str().expect("a method"))
            .collect();
        assert_eq!(
            methods,
            [
                "textDocument/documentSymbol",
                "textDocument/semanticTokens/full",
                "textDocument/formatting",
                "opentide/fs/read",
                "shutdown",
                "exit",
            ]
        );
        let uri = model.uri(0);
        for (index, expected) in [
            json!({ "textDocument": { "uri": uri } }),
            json!({ "textDocument": { "uri": uri } }),
            json!({ "textDocument": { "uri": uri },
                "options": { "tabSize": 2, "insertSpaces": true } }),
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(&sent[index].message["params"], expected);
        }
        // The shutdown is the last id taken, and the next one is after it.
        let shutdown = sent[4].id.expect("an id");
        assert_eq!(shutdown, 5);
        assert_eq!(model.next_id, shutdown + 1);
        assert_eq!(
            sent[5].message,
            json!({ "jsonrpc": "2.0", "method": "exit" })
        );
    }

    /// What the disk holds at the start: the folders, and the files of the plan.
    #[test]
    fn the_disk_is_prepared_with_the_folders_and_the_files_of_the_plan() {
        let scratch = tempfile::tempdir().expect("a directory");
        let base = scratch.path().join("ws");
        let mut disk = vec![None; FILES.len()];
        disk[0] = Some("name: x\n".to_string());
        disk[3] = Some("T\n".to_string());
        let plan = Plan {
            init: Init::default(),
            workspace: false,
            disk,
            sysdig: Vec::new(),
            exclusions: Vec::new(),
            ops: Vec::new(),
        };
        prepare(&base, &plan);
        for folder in [
            "objects/rules/team",
            "objects/objectives",
            ".opentide/configurations",
            ".opentide/states/deployment",
            "queries",
            "yara",
        ] {
            assert!(base.join(folder).is_dir(), "{folder}");
        }
        assert_eq!(
            std::fs::read_to_string(base.join("objects/rules/a.yaml")).expect("a"),
            "name: x\n"
        );
        assert_eq!(
            std::fs::read_to_string(base.join("queries/q.kql")).expect("q"),
            "T\n"
        );
        assert!(!base.join("objects/rules/b.yaml").exists());
    }

    fn range_json() -> Value {
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 1 } })
    }

    /// How many ranges `ranges` finds in an answer.
    fn found_in(value: &Value) -> usize {
        let mut found = Vec::new();
        ranges(value, "file:///d", None, &mut found);
        found.len()
    }

    /// A range, and a selection range, hold a range of their own (a selection
    /// range's parent); the other range keys do not.
    #[test]
    fn only_a_range_and_a_selection_range_are_searched_for_ranges_below_them() {
        let mut nested = range_json();
        nested["parent"] = json!({ "range": range_json() });
        assert_eq!(found_in(&json!({ "range": nested.clone() })), 2);
        assert_eq!(found_in(&json!({ "selectionRange": nested.clone() })), 2);
        assert_eq!(found_in(&json!({ "targetRange": nested.clone() })), 1);
        assert_eq!(
            found_in(&json!({ "targetSelectionRange": nested.clone() })),
            1
        );
        assert_eq!(found_in(&json!({ "originSelectionRange": nested })), 1);
    }

    /// A pull client's held answer for a document is dropped when the document
    /// closes.
    #[test]
    fn a_closed_document_is_no_longer_held_by_a_stepwise_client() {
        let _serial = SERIAL
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let held = |ops: Vec<Op>| {
            let scratch = tempfile::tempdir().expect("a directory");
            let base = scratch.path().join("ws");
            let mut disk = vec![None; FILES.len()];
            disk[0] = Some("name: x\n".to_string());
            let plan = Plan {
                init: Init {
                    pull: true,
                    ..Init::default()
                },
                workspace: false,
                disk,
                sysdig: Vec::new(),
                exclusions: Vec::new(),
                ops,
            };
            prepare(&base, &plan);
            let model = build(&plan, &base);
            let run = run_stepwise(&model);
            (model.uri(0), run.seen.held)
        };
        let open = || Op::Open {
            file: 0,
            text: String::new(),
        };
        let pull = || Op::Pull { file: Some(0) };
        let (uri, kept) = held(vec![open(), pull()]);
        assert!(kept.contains_key(&uri), "an open document is held");
        let (uri, closed) = held(vec![open(), pull(), Op::Close { file: 0 }]);
        assert!(!closed.contains_key(&uri), "a closed one is not");
    }

    fn view_of(entries: &[(&str, Value)]) -> BTreeMap<String, Vec<Value>> {
        entries
            .iter()
            .map(|(uri, item)| ((*uri).to_string(), vec![item.clone()]))
            .collect()
    }

    /// A finding with no code against a file the other view lacks is a
    /// difference of no known class (the empty code); one both views have is not.
    #[test]
    fn a_finding_with_no_code_against_a_missing_file_is_the_empty_class() {
        let coded = json!({ "code": "c" });
        let plain = json!({ "message": "m" });
        let none = BTreeMap::new();
        assert_eq!(
            surplus(&view_of(&[("a", plain.clone())]), &none),
            BTreeSet::from([String::new()])
        );
        assert_eq!(
            surplus(&none, &view_of(&[("a", plain.clone())])),
            BTreeSet::from([String::new()])
        );
        assert_eq!(
            surplus(&view_of(&[("a", coded.clone())]), &none),
            BTreeSet::from(["c".to_string()])
        );
        let same = view_of(&[("a", plain)]);
        assert_eq!(surplus(&same, &same), BTreeSet::new());
    }

    /// The codes one view has more of than the other, with their counts.
    #[test]
    fn the_codes_a_view_has_more_of_are_named() {
        let x = || json!({ "code": "x" });
        let y = || json!({ "code": "y" });
        let a = BTreeMap::from([("u".to_string(), vec![x(), x(), y()])]);
        let b = BTreeMap::from([("u".to_string(), vec![x(), y()])]);
        assert_eq!(more_in(&a, &b), BTreeSet::from(["x".to_string()]));
        assert_eq!(more_in(&b, &a), BTreeSet::new());
        assert_eq!(more_in(&a, &a), BTreeSet::new());
        assert_eq!(
            more_in(&b, &BTreeMap::new()),
            BTreeSet::from(["x".to_string(), "y".to_string()])
        );
    }

    /// A session that agrees, after one that saw catalog findings, makes the
    /// process calm: the catalogs have arrived.
    #[test]
    fn an_agreeing_session_after_catalog_findings_calms_the_process() {
        let plan = Plan {
            init: Init {
                watch: true,
                ..Init::default()
            },
            workspace: false,
            disk: vec![None; FILES.len()],
            sysdig: Vec::new(),
            exclusions: Vec::new(),
            ops: Vec::new(),
        };
        for mode in [Mode::Batch, Mode::Stepwise] {
            CALM.store(false, Ordering::Relaxed);
            SAW_CATALOG.store(false, Ordering::Relaxed);
            check(&plan, mode);
            assert!(
                !CALM.load(Ordering::Relaxed),
                "{mode:?}: nothing to learn from"
            );
            SAW_CATALOG.store(true, Ordering::Relaxed);
            check(&plan, mode);
            assert!(CALM.load(Ordering::Relaxed), "{mode:?}");
            assert!(!SAW_CATALOG.load(Ordering::Relaxed), "{mode:?}");
        }
        CALM.store(false, Ordering::Relaxed);
    }

    /// `session` draws a plan from the input and checks it.
    #[test]
    fn a_session_is_checked_after_it_is_drawn() {
        for mode in [Mode::Batch, Mode::Stepwise] {
            CALM.store(false, Ordering::Relaxed);
            SAW_CATALOG.store(true, Ordering::Relaxed);
            session(&mut Unstructured::new(b""), mode).expect("a session");
            assert!(CALM.load(Ordering::Relaxed), "{mode:?}");
            assert!(!SAW_CATALOG.load(Ordering::Relaxed), "{mode:?}");
        }
        CALM.store(false, Ordering::Relaxed);
    }

    /// `initializationOptions` is sent when documents are supplied, and only then.
    #[test]
    fn initialization_options_carry_the_supplied_documents_and_only_them() {
        let base = Path::new("/b");
        let plain = Init::default().initialize(3, None, base);
        assert_eq!(plain["id"], 3);
        assert_eq!(plain["method"], "initialize");
        assert!(plain["params"].get("initializationOptions").is_none());
        assert!(plain["params"].get("rootUri").is_none());
        let init = Init {
            supplied: BTreeMap::from([(1, "one".to_string())]),
            ..Init::default()
        };
        let sent = init.initialize(0, Some(Path::new("/root")), base);
        assert_eq!(
            sent["params"]["initializationOptions"],
            json!({ "workspace": { "documents": [
                { "uri": "file:///b/objects/rules/supplied-1.yaml", "text": "one" }
            ] } })
        );
        assert_eq!(sent["params"]["rootUri"], "file:///root");
    }

    /// The model's texts are its open buffers, by the URI of their file.
    #[test]
    fn the_texts_of_a_model_are_its_open_buffers_by_uri() {
        let open = Op::Open {
            file: 0,
            text: String::new(),
        };
        let model = model_after("abc", vec![open]);
        assert_eq!(
            model.texts(),
            BTreeMap::from([(
                "file:///ws/objects/rules/a.yaml".to_string(),
                "abc".to_string()
            )])
        );
        assert!(model_after("abc", Vec::new()).texts().is_empty());
    }

    /// About a third of the files of a plan are not on disk at the start.
    #[test]
    fn a_plan_leaves_about_a_third_of_its_files_off_disk() {
        let bytes = drawn_bytes();
        let mut u = Unstructured::new(&bytes);
        let (mut absent, mut total) = (0usize, 0usize);
        while u.len() > 4000 && total < 6000 {
            let plan = Plan::draw(&mut u).expect("a plan");
            absent += plan.disk.iter().filter(|d| d.is_none()).count();
            total += plan.disk.len();
        }
        assert!(total > 600, "{total} files");
        assert!(
            absent * 5 > total && absent * 5 < total * 2,
            "{absent} of {total} absent"
        );
    }

    /// A model of a client that `watch`es or not, with file 0 on disk.
    fn model_watching(watch: bool, ops: Vec<Op>) -> Model {
        let mut disk = vec![None; FILES.len()];
        disk[0] = Some("abc".to_string());
        let plan = Plan {
            init: Init {
                watch,
                ..Init::default()
            },
            workspace: false,
            disk,
            sysdig: Vec::new(),
            exclusions: Vec::new(),
            ops,
        };
        build(&plan, Path::new("/ws"))
    }

    /// The messages a model has made after `initialize` and `initialized`.
    fn made(model: &Model) -> Vec<&Sent> {
        model.sent.iter().skip(2).collect()
    }

    /// Each request has the next id, from 1.
    #[test]
    fn each_request_has_the_next_id() {
        let model = model_watching(
            true,
            vec![
                Op::Pull { file: Some(0) },
                Op::Pull { file: None },
                Op::Pull { file: Some(0) },
            ],
        );
        let ids: Vec<Option<u64>> = made(&model).iter().map(|sent| sent.id).collect();
        assert_eq!(ids, [Some(1), Some(2), Some(3)]);
        assert_eq!(model.ids, [1, 2, 3]);
        assert_eq!(model.next_id, 4);
    }

    /// A client that watches is told of a change; one that does not is told
    /// nothing, and a change to the disk rides on an ignored notification.
    #[test]
    fn a_watched_change_is_reported_only_to_a_client_that_watches() {
        let spurious = || Op::Spurious { file: 0, kind: 2 };
        let model = model_watching(true, vec![spurious()]);
        let sent = made(&model);
        assert_eq!(sent.len(), 1);
        assert_eq!(sent[0].message["method"], "workspace/didChangeWatchedFiles");
        assert_eq!(
            sent[0].message["params"]["changes"],
            json!([{ "uri": "file:///ws/objects/rules/a.yaml", "type": 2 }])
        );
        // No watching, no effects: nothing is sent.
        assert!(made(&model_watching(false, vec![spurious()])).is_empty());
        // No watching, a change on disk: it rides on a message that tells nothing.
        let model = model_watching(
            false,
            vec![Op::Write {
                file: 0,
                text: "new".to_string(),
            }],
        );
        let sent = made(&model);
        assert_eq!(sent.len(), 1);
        assert_eq!(sent[0].message["method"], "$/fuzz/ignored");
        assert_eq!(sent[0].effects.len(), 1);
        // Watching: the change is reported and carries its effect.
        let model = model_watching(
            true,
            vec![Op::Write {
                file: 0,
                text: "new".to_string(),
            }],
        );
        let sent = made(&model);
        assert_eq!(sent[0].message["method"], "workspace/didChangeWatchedFiles");
        assert_eq!(sent[0].effects.len(), 1);
    }

    /// Nothing to report and nothing to apply sends nothing, watching or not.
    #[test]
    fn nothing_to_tell_sends_nothing() {
        for watch in [true, false] {
            let mut model = model_watching(watch, Vec::new());
            model.watched(&[], Vec::new());
            assert!(made(&model).is_empty(), "watch {watch}");
        }
        // Changes with no effects, watched or not.
        let mut model = model_watching(false, Vec::new());
        model.watched(&[(0, 2)], Vec::new());
        assert!(made(&model).is_empty());
        // Effects with no changes, watching: the ignored notification.
        let mut model = model_watching(true, Vec::new());
        model.watched(&[], vec![Effect::Remove(PathBuf::from("/x"))]);
        assert_eq!(made(&model)[0].message["method"], "$/fuzz/ignored");
    }

    /// A cancellation names the request sent `back` requests ago, else an id
    /// nothing was sent under.
    #[test]
    fn a_cancellation_names_the_request_sent_back_requests_ago() {
        let pulls = || {
            vec![
                Op::Pull { file: None },
                Op::Pull { file: None },
                Op::Pull { file: None },
            ]
        };
        let id_for = |back: u8| {
            let mut ops = pulls();
            ops.push(Op::Cancel { back });
            let model = model_watching(true, ops);
            made(&model).last().expect("a cancel").message["params"]["id"].clone()
        };
        assert_eq!(id_for(0), 3);
        assert_eq!(id_for(1), 2);
        assert_eq!(id_for(2), 1);
        assert_eq!(id_for(3), 1_000_003);
        assert_eq!(id_for(5), 1_000_005);
    }

    /// A save of an open buffer writes its text to disk and is reported twice:
    /// `didSave`, then the watcher (a create when the file was not on disk).
    #[test]
    fn a_save_writes_the_buffer_and_is_reported_as_a_change_or_a_creation() {
        let open = |file| Op::Open {
            file,
            text: "new".to_string(),
        };
        let model = model_watching(
            true,
            vec![open(0), edit(0, 3, "XY", 0), Op::Save { file: 0 }],
        );
        let sent = made(&model);
        assert_eq!(sent.len(), 4);
        assert_eq!(sent[2].message["method"], "textDocument/didSave");
        assert_eq!(sent[2].effects.len(), 1);
        assert!(matches!(&sent[2].effects[0], Effect::Write(path, text)
            if path == Path::new("/ws/objects/rules/a.yaml") && text == "XY"));
        assert_eq!(model.disk[0].as_deref(), Some("XY"));
        assert_eq!(sent[3].message["method"], "workspace/didChangeWatchedFiles");
        assert_eq!(sent[3].message["params"]["changes"][0]["type"], 2);
        // File 1 is not on disk: the save creates it.
        let model = model_watching(true, vec![open(1), Op::Save { file: 1 }]);
        let sent = made(&model);
        assert_eq!(model.disk[1].as_deref(), Some("new"));
        assert_eq!(sent[2].message["params"]["changes"][0]["type"], 1);
        // A save of a buffer that is not open does nothing.
        assert!(made(&model_watching(true, vec![Op::Save { file: 0 }])).is_empty());
    }

    /// A model watching, with files 0 and 1 on disk as `disk` says.
    fn model_with_disk(first: Option<&str>, second: Option<&str>, ops: Vec<Op>) -> Model {
        let mut disk = vec![None; FILES.len()];
        disk[0] = first.map(str::to_string);
        disk[1] = second.map(str::to_string);
        let plan = Plan {
            init: Init {
                watch: true,
                ..Init::default()
            },
            workspace: false,
            disk,
            sysdig: Vec::new(),
            exclusions: Vec::new(),
            ops,
        };
        build(&plan, Path::new("/ws"))
    }

    /// A delete of a file on disk removes it and is reported; one of a file that
    /// is not there is not.
    #[test]
    fn a_delete_is_reported_only_for_a_file_on_disk() {
        let model = model_with_disk(Some("abc"), None, vec![Op::Delete { file: 0 }]);
        let sent = made(&model);
        assert_eq!(sent.len(), 1);
        assert_eq!(model.disk[0], None);
        assert_eq!(sent[0].message["params"]["changes"][0]["type"], 3);
        assert!(matches!(&sent[0].effects[..], [Effect::Remove(path)]
            if path == Path::new("/ws/objects/rules/a.yaml")));
        let model = model_with_disk(None, None, vec![Op::Delete { file: 0 }]);
        assert!(made(&model).is_empty());
    }

    /// A rename moves the text, and reports a delete and a create, or a change
    /// when the target existed; it does nothing to itself or for a source that is
    /// not on disk.
    #[test]
    fn a_rename_moves_a_file_that_exists_to_another() {
        let rename = |from, to| vec![Op::Rename { from, to }];
        let model = model_with_disk(Some("abc"), None, rename(0, 1));
        let sent = made(&model);
        assert_eq!(sent.len(), 1);
        assert_eq!(
            (model.disk[0].as_deref(), model.disk[1].as_deref()),
            (None, Some("abc"))
        );
        let changes = &sent[0].message["params"]["changes"];
        assert_eq!(changes[0]["type"], 3);
        assert_eq!(changes[1]["type"], 1);
        assert!(
            changes[0]["uri"]
                .as_str()
                .is_some_and(|uri| uri.ends_with("a.yaml"))
        );
        assert!(
            changes[1]["uri"]
                .as_str()
                .is_some_and(|uri| uri.ends_with("b.yaml"))
        );
        assert!(matches!(&sent[0].effects[..], [Effect::Rename(from, to)]
            if from == Path::new("/ws/objects/rules/a.yaml")
                && to == Path::new("/ws/objects/rules/b.yaml")));
        // Over a file that exists: a change.
        let model = model_with_disk(Some("abc"), Some("old"), rename(0, 1));
        assert_eq!(made(&model)[0].message["params"]["changes"][1]["type"], 2);
        assert_eq!(model.disk[1].as_deref(), Some("abc"));
        // Onto itself: nothing happens, the file stays.
        let model = model_with_disk(Some("abc"), None, rename(0, 0));
        assert!(made(&model).is_empty());
        assert_eq!(model.disk[0].as_deref(), Some("abc"));
        // A source that is not on disk: nothing.
        let model = model_with_disk(None, Some("old"), rename(0, 1));
        assert!(made(&model).is_empty());
        assert_eq!(model.disk[1].as_deref(), Some("old"));
    }

    /// A supplied document is set or removed, and told to the server.
    #[test]
    fn a_workspace_change_sets_or_removes_a_supplied_document() {
        let mut model = model_watching(
            true,
            vec![Op::Workspace {
                number: 1,
                text: Some("t".to_string()),
            }],
        );
        assert_eq!(model.supplied, BTreeMap::from([(1, "t".to_string())]));
        let sent = made(&model);
        assert_eq!(sent[0].message["method"], "opentide/didChangeWorkspace");
        assert_eq!(
            sent[0].message["params"],
            json!({ "documents": [
                { "uri": "file:///ws/objects/rules/supplied-1.yaml", "text": "t" }
            ] })
        );
        model.apply(&Op::Workspace {
            number: 1,
            text: None,
        });
        assert!(model.supplied.is_empty());
        assert_eq!(
            model.sent.last().expect("a message").message["params"],
            json!({ "removed": ["file:///ws/objects/rules/supplied-1.yaml"] })
        );
    }

    /// A position is the byte `at` taken modulo the text's length plus one, as a line and
    /// column of the document, with the document's URI.
    #[test]
    fn a_position_is_at_modulo_the_text_and_has_the_documents_uri() {
        let model = model_after("abcdef", Vec::new());
        let at = |at: u32| model.position(0, at);
        let uri = "file:///ws/objects/rules/a.yaml".to_string();
        assert_eq!(at(9), (uri.clone(), json!({ "line": 0, "character": 2 })));
        assert_eq!(at(6), (uri.clone(), json!({ "line": 0, "character": 6 })));
        assert_eq!(at(7), (uri.clone(), json!({ "line": 0, "character": 0 })));
        assert_eq!(at(0), (uri, json!({ "line": 0, "character": 0 })));
    }

    fn finding(code: &str) -> Vec<Value> {
        vec![json!({ "code": code })]
    }

    /// A pull client shows the open documents, and the files the last
    /// workspace pull reported only when it has a workspace; nothing empty.
    #[test]
    fn a_pull_client_shows_its_open_documents_and_the_files_it_was_told_of() {
        let mut seen = Seen::default();
        for (uri, items) in [
            ("file:///ws/open", finding("a")),
            ("file:///ws/reported", finding("b")),
            ("file:///ws/neither", finding("c")),
            ("file:///ws/empty", Vec::new()),
        ] {
            seen.held.insert(uri.to_string(), ("r".to_string(), items));
        }
        seen.published
            .insert("file:///ws/open".to_string(), finding("pushed"));
        seen.reported.insert("file:///ws/reported".to_string());
        seen.reported.insert("file:///ws/empty".to_string());
        let open = BTreeSet::from([
            "file:///ws/open".to_string(),
            "file:///ws/empty".to_string(),
        ]);
        assert_eq!(
            seen.view(true, &open, true),
            BTreeMap::from([
                ("file:///ws/open".to_string(), finding("a")),
                ("file:///ws/reported".to_string(), finding("b")),
            ])
        );
        assert_eq!(
            seen.view(true, &open, false),
            BTreeMap::from([("file:///ws/open".to_string(), finding("a"))])
        );
    }

    /// A push client shows what was published for its open documents only.
    #[test]
    fn a_push_client_shows_what_was_published_for_its_open_documents() {
        let mut seen = Seen::default();
        for (uri, items) in [
            ("file:///ws/open", finding("a")),
            ("file:///ws/closed", finding("b")),
            ("file:///ws/clean", Vec::new()),
        ] {
            seen.published.insert(uri.to_string(), items);
        }
        seen.held.insert(
            "file:///ws/open".to_string(),
            ("r".to_string(), finding("held")),
        );
        let open = BTreeSet::from([
            "file:///ws/open".to_string(),
            "file:///ws/clean".to_string(),
        ]);
        for workspace in [true, false] {
            assert_eq!(
                seen.view(false, &open, workspace),
                BTreeMap::from([("file:///ws/open".to_string(), finding("a"))])
            );
        }
    }

    /// Only a full report is held; a report that says nothing changed keeps
    /// what the client had.
    #[test]
    fn only_a_full_report_replaces_what_is_held() {
        let mut seen = Seen::default();
        seen.hold(
            "file:///ws/a",
            &json!({ "kind": "full", "resultId": "r1", "items": [{ "code": "c" }] }),
        );
        seen.hold(
            "file:///ws/a",
            &json!({ "kind": "unchanged", "resultId": "r2" }),
        );
        assert_eq!(
            seen.held,
            BTreeMap::from([("file:///ws/a".to_string(), ("r1".to_string(), finding("c")))])
        );
        seen.hold("file:///ws/b", &json!({ "kind": "full" }));
        assert_eq!(
            seen.held.get("file:///ws/b"),
            Some(&(String::new(), Vec::new()))
        );
    }

    fn sent_with(id: Option<u64>, method: &str) -> Sent {
        Sent {
            message: json!({ "method": method }),
            id,
            kind: Kind::Other,
            effects: Vec::new(),
            texts: BTreeMap::new(),
            previous: false,
        }
    }

    #[test]
    fn the_messages_are_found_by_their_ids_and_a_notification_has_none() {
        let sent = [
            sent_with(Some(5), "five"),
            sent_with(None, "note"),
            sent_with(Some(7), "seven"),
        ];
        let found = by_id(&sent);
        assert_eq!(found.keys().copied().collect::<Vec<_>>(), [5, 7]);
        assert_eq!(found[&5].message["method"], "five");
        assert_eq!(found[&7].message["method"], "seven");
    }

    /// A pull answer is checked against the document it was asked for, even
    /// when the message names none.
    #[test]
    fn a_pull_answer_is_checked_against_the_document_it_pulled() {
        let uri = "file:///ws/a.kql";
        let sent = Sent {
            message: json!({ "id": 3, "method": "textDocument/diagnostic", "params": {} }),
            id: Some(3),
            kind: Kind::Pull(uri.to_string()),
            effects: Vec::new(),
            texts: BTreeMap::from([(uri.to_string(), "x\n".to_string())]),
            previous: true,
        };
        let answers = BTreeMap::from([(3, &sent)]);
        let report = json!({ "kind": "full", "resultId": "r", "items": [{ "range": {
            "start": { "line": 0, "character": 0 }, "end": { "line": 9, "character": 0 } } }] });
        let caught = std::panic::catch_unwind(AssertUnwindSafe(|| {
            let mut run = Run {
                seen: Seen::default(),
            };
            run.absorb(
                &[json!({ "id": 3, "result": report })],
                &answers,
                &BTreeMap::new(),
                true,
                &BTreeMap::new(),
            );
        }));
        assert!(caught.is_err(), "a range past the pulled text is reported");
    }

    /// A provider that is `false` or `null` is off, as one that is absent.
    #[test]
    fn a_provider_that_is_off_is_not_offered() {
        let capabilities = json!({
            "hoverProvider": true,
            "completionProvider": { "resolveProvider": true },
            "definitionProvider": false,
            "referencesProvider": null,
            "codeLensProvider": { "resolveProvider": false },
        });
        assert_eq!(
            offered(&capabilities),
            [
                "textDocument/hover",
                "textDocument/completion",
                "textDocument/codeLens"
            ]
        );
        assert!(offered(&json!({})).is_empty());
    }
}
