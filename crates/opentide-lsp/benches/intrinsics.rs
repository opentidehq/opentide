//! What each message an editor sends costs the language server itself, with no
//! pipe, client or process start around it.
//!
//!     cargo xtask corpus generate --seed 20261107 --out /tmp/ws ...
//!     cargo bench -p opentide-lsp --bench intrinsics -- /tmp/ws
//!
//! The server runs in this process ([`MessageSession`]) over a workspace on
//! disk, with one rule open, for a client that watches files and pulls
//! diagnostics, as VS Code's does. A round is one keystroke (a range edit) and
//! every request an editor sends after it, each message timed on its own. The
//! rounds differ in where the keystroke lands ([`Edit`]): in a query, where
//! only the edited rule is checked again, or in the rule's name, which other
//! objects read.
//!
//! With `--count EDIT MESSAGE` the rounds warm the server up, then one round
//! runs with that message alone inside `counted`, for callgrind's
//! `--toggle-collect='*intrinsics::counted*'`: instructions do not depend on
//! the machine's load, where time does.

#![expect(
    clippy::expect_used,
    clippy::print_stdout,
    reason = "a benchmark: what it cannot do ends it, and its table goes to stdout"
)]

use opentide_lsp::MessageSession;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// Where a round's keystroke lands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Edit {
    /// Nowhere: the requests of an editor that is only read.
    None,
    /// A space at the end of the query's last line.
    Query,
    /// A letter at the end of the rule's `name:`.
    Name,
}

impl Edit {
    const ALL: [Self; 3] = [Self::None, Self::Query, Self::Name];

    fn name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Query => "query",
            Self::Name => "name",
        }
    }
}

/// Runs `f`, kept a function of its own for the instruction counter.
#[inline(never)]
fn counted<T>(f: impl FnOnce() -> T) -> T {
    let value = f();
    std::hint::black_box(value)
}

/// The rule the editor has open, and the server it is open in.
struct Editor {
    session: MessageSession,
    uri: String,
    /// The line and UTF-16 column each edit types at: they move with it.
    query: (usize, usize),
    name: (usize, usize),
    version: u64,
    next_id: u64,
    /// The result ids of the last workspace pull, as a client sends them back.
    previous: BTreeMap<String, String>,
    replied: usize,
}

fn end_of(text: &str, found: impl Fn(&str) -> bool) -> (usize, usize) {
    text.lines()
        .enumerate()
        .find(|(_, line)| found(line))
        .map(|(row, line)| (row, line.encode_utf16().count()))
        .expect("the open rule has the line the edit types in")
}

fn file_uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

impl Editor {
    fn open(root: &Path, file: &Path) -> Self {
        let text = std::fs::read_to_string(file).expect("read the rule");
        let query = text
            .lines()
            .position(|line| line.trim_start().starts_with("query:"))
            .expect("the open rule has a query");
        let query = (
            query + 1,
            text.lines()
                .nth(query + 1)
                .map_or(0, |l| l.encode_utf16().count()),
        );
        let mut editor = Self {
            session: MessageSession::new(),
            uri: file_uri(file),
            query,
            name: end_of(&text, |line| line.starts_with("name:")),
            version: 1,
            next_id: 1,
            previous: BTreeMap::new(),
            replied: 0,
        };
        let root = file_uri(root);
        editor.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": root,
                "workspaceFolders": [{ "uri": root, "name": "bench" }],
                "capabilities": {
                    "workspace": {
                        "didChangeWatchedFiles": { "dynamicRegistration": true },
                        "diagnostics": { "refreshSupport": true },
                    },
                    "textDocument": {
                        "diagnostic": { "dynamicRegistration": true },
                        "completion": {
                            "completionItem": { "resolveSupport": { "properties": ["documentation", "detail"] } },
                            "completionList": { "itemDefaults": ["editRange", "data"] },
                        },
                    },
                },
            }),
        );
        editor.notify("initialized", json!({}));
        let document = json!({
            "uri": editor.uri, "languageId": "opentide-yaml", "version": 1, "text": text,
        });
        editor.notify("textDocument/didOpen", json!({ "textDocument": document }));
        editor
    }

    fn send(&mut self, message: &Value) -> Vec<String> {
        self.session.handle(&message.to_string())
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.next_id += 1;
        let id = self.next_id;
        let replies =
            self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        replies
            .iter()
            .map(|reply| serde_json::from_str::<Value>(reply).expect("a reply is JSON"))
            .find(|reply| reply["id"] == id && reply.get("method").is_none())
            .map(|mut reply| reply["result"].take())
            .expect("a request is answered")
    }

    /// The messages of one round, in the order an editor sends them.
    fn round(&mut self, edit: Edit) -> Vec<(&'static str, String)> {
        let document = json!({ "uri": self.uri });
        let mut messages = Vec::new();
        let mut push = |method: &'static str, mut params: Value| {
            if params.get("textDocument").is_none()
                && method != "workspace/diagnostic"
                && method != "workspace/symbol"
            {
                params["textDocument"] = document.clone();
            }
            messages.push((method, params));
        };
        let at = match edit {
            Edit::None => None,
            Edit::Query => Some((&mut self.query, " ")),
            Edit::Name => Some((&mut self.name, "x")),
        };
        if let Some((at, typed)) = at {
            let position = json!({ "line": at.0, "character": at.1 });
            at.1 += typed.len();
            self.version += 1;
            push(
                "textDocument/didChange",
                json!({
                    "textDocument": { "uri": self.uri, "version": self.version },
                    "contentChanges": [{ "range": { "start": position, "end": position }, "text": typed }],
                }),
            );
        }
        let position = json!({ "line": self.query.0, "character": self.query.1 });
        let whole = json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 9999, "character": 0 } });
        push("textDocument/completion", json!({ "position": position }));
        push(
            "textDocument/hover",
            json!({ "position": { "line": self.query.0, "character": 8 } }),
        );
        push(
            "textDocument/signatureHelp",
            json!({ "position": position }),
        );
        push("textDocument/diagnostic", json!({}));
        push("textDocument/semanticTokens/full", json!({}));
        push("textDocument/documentSymbol", json!({}));
        push("textDocument/foldingRange", json!({}));
        push("textDocument/documentLink", json!({}));
        push("textDocument/codeLens", json!({}));
        push("textDocument/inlayHint", json!({ "range": whole }));
        push(
            "textDocument/codeAction",
            json!({ "range": whole, "context": { "diagnostics": [] } }),
        );
        push("workspace/symbol", json!({ "query": "rule" }));
        let previous: Vec<Value> = self
            .previous
            .iter()
            .map(|(uri, value)| json!({ "uri": uri, "value": value }))
            .collect();
        push(
            "workspace/diagnostic",
            json!({ "previousResultIds": previous }),
        );
        messages
            .into_iter()
            .map(|(method, params)| {
                let mut message = json!({ "jsonrpc": "2.0", "method": method, "params": params });
                if method != "textDocument/didChange" {
                    self.next_id += 1;
                    message["id"] = json!(self.next_id);
                }
                (method, message.to_string())
            })
            .collect()
    }

    /// Runs one round: how long each message took, `counting` alone under the
    /// instruction counter.
    fn run(&mut self, edit: Edit, counting: Option<&str>) -> Vec<(&'static str, Duration)> {
        let mut times = Vec::new();
        for (method, message) in self.round(edit) {
            let start = Instant::now();
            let replies = if counting == Some(method) {
                counted(|| self.session.handle(&message))
            } else {
                self.session.handle(&message)
            };
            times.push((method, start.elapsed()));
            self.replied += replies.iter().map(String::len).sum::<usize>();
            for reply in &replies {
                let reply: Value = serde_json::from_str(reply).expect("a reply is JSON");
                assert!(reply.get("error").is_none(), "{method}: {reply}");
                if method == "workspace/diagnostic" {
                    self.keep_result_ids(&reply);
                }
            }
        }
        times
    }

    fn keep_result_ids(&mut self, reply: &Value) {
        for item in reply["result"]["items"].as_array().into_iter().flatten() {
            if let (Some(uri), Some(id)) = (item["uri"].as_str(), item["resultId"].as_str()) {
                self.previous.insert(uri.to_owned(), id.to_owned());
            }
        }
    }
}

/// The first Sentinel or Defender rule under `root`: its KQL is what the
/// round's completion and hover land in.
fn a_kql_rule(root: &Path) -> PathBuf {
    let mut rules: Vec<PathBuf> = std::fs::read_dir(root.join("objects").join("rules"))
        .expect("the workspace has objects/rules")
        .filter_map(|entry| Some(entry.ok()?.path()))
        .collect();
    rules.sort();
    rules
        .into_iter()
        .find(|rule| {
            std::fs::read_to_string(rule)
                .is_ok_and(|text| text.contains("\n  sentinel:") && text.contains("query: |"))
        })
        .expect("the workspace has a Sentinel rule")
}

fn median(times: &mut [Duration]) -> Duration {
    times.sort_unstable();
    times[times.len() / 2]
}

fn main() {
    let args: Vec<String> = std::env::args()
        .skip(1)
        .filter(|arg| arg != "--bench")
        .collect();
    let Some(root) = args.first().map(PathBuf::from) else {
        println!("usage: intrinsics WORKSPACE [--count EDIT MESSAGE | ROUNDS]");
        return;
    };
    let root = root.canonicalize().expect("the workspace exists");
    let rule = a_kql_rule(&root);
    let start = Instant::now();
    let mut editor = Editor::open(&root, &rule);
    editor.run(Edit::None, None);
    println!(
        "{}: opened, first round {:.0?}",
        rule.display(),
        start.elapsed()
    );
    for _ in 0..2 {
        for edit in Edit::ALL {
            editor.run(edit, None);
        }
    }
    if args.get(1).is_some_and(|arg| arg == "--count") {
        let wanted = args.get(2).map_or("", String::as_str);
        let edit = Edit::ALL
            .into_iter()
            .find(|edit| edit.name() == wanted)
            .expect("--count none|query|name MESSAGE");
        editor.run(edit, args.get(3).map(String::as_str));
        return;
    }
    let rounds = args.get(1).and_then(|n| n.parse().ok()).unwrap_or(30);
    let mut table: BTreeMap<&str, [Vec<Duration>; 3]> = BTreeMap::new();
    for (column, edit) in Edit::ALL.into_iter().enumerate() {
        for _ in 0..rounds {
            for (method, time) in editor.run(edit, None) {
                table.entry(method).or_default()[column].push(time);
            }
        }
    }
    println!(
        "{:<36}{:>12}{:>12}{:>12}",
        "median, µs", "none", "query", "name"
    );
    for (method, columns) in &mut table {
        print!("{method:<36}");
        for times in columns {
            if times.is_empty() {
                print!("{:>12}", "-");
            } else {
                print!("{:>12.1}", median(times).as_secs_f64() * 1e6);
            }
        }
        println!();
    }
    println!("{} bytes of replies", editor.replied);
}
