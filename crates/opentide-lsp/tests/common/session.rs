//! A client of the language server in this process, over [`MessageSession`]:
//! what a kept server and one that starts on the same disk answer it is what
//! the `linked_*` and `unwatched_*` tests compare. `common/mod.rs`'s `Lsp`
//! speaks to a child process instead, and `incremental_differential.rs` has a
//! client of its own, which does more.

#![allow(dead_code, reason = "each test binary uses part of the helpers")]
#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::collections::BTreeMap;
use std::path::Path;

use opentide_lsp::MessageSession;
use serde_json::{Value, json};

use crate::common::file_uri;

/// What the client says it can do, of what decides how it hears of a change.
#[derive(Clone, Copy)]
pub struct Capabilities {
    /// It asks for diagnostics; without this, the server publishes them.
    pub pull: bool,
    /// It watches files for the server; without this, the server reads the
    /// disk again.
    pub watch: bool,
}

impl Capabilities {
    pub const PULL: Self = Self {
        pull: true,
        watch: false,
    };
    pub const PULL_AND_WATCH: Self = Self {
        pull: true,
        watch: true,
    };

    fn json(self) -> Value {
        let mut capabilities = json!({ "workspace": {} });
        if self.pull {
            capabilities["textDocument"]["diagnostic"] = json!({ "dynamicRegistration": false });
            capabilities["workspace"]["diagnostics"] = json!({ "refreshSupport": true });
        }
        if self.watch {
            capabilities["workspace"]["didChangeWatchedFiles"] =
                json!({ "dynamicRegistration": true });
        }
        capabilities
    }
}

/// A session of one client on one workspace.
pub struct Client {
    session: MessageSession,
    next_id: u64,
    /// The last diagnostics published for each document, by URI, as
    /// [`Self::pull`] gives them: the view of a client that does not pull.
    pub published: BTreeMap<String, Vec<String>>,
}

impl Client {
    /// A session initialized on `root`, its field catalogs loaded.
    pub fn start(root: &Path, capabilities: Capabilities) -> Self {
        let mut client = Self {
            session: MessageSession::new(),
            next_id: 1,
            published: BTreeMap::new(),
        };
        client.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": file_uri(root),
                "capabilities": capabilities.json(),
            }),
        );
        client.notify("initialized", json!({}));
        // The field catalogs are generated on a thread of their own, and an
        // analysis made before they arrive differs from one made after
        // (#2164): the debug build answers this once they have.
        client.request("opentide/__catalogs", json!({}));
        client
    }

    /// Sends `message`: every message the server answers it with.
    pub fn send(&mut self, message: &Value) -> Vec<Value> {
        let replies: Vec<Value> = self
            .session
            .handle(&message.to_string())
            .iter()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect();
        for reply in &replies {
            if reply["method"] == "textDocument/publishDiagnostics" {
                self.published.insert(
                    reply["params"]["uri"].as_str().unwrap().to_owned(),
                    shown(&reply["params"]["diagnostics"]),
                );
            }
        }
        replies
    }

    pub fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }

    /// The result of the request.
    pub fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let replies =
            self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        let reply = replies
            .into_iter()
            .find(|m| m["id"] == id && m.get("method").is_none())
            .unwrap_or_else(|| panic!("{method}: no answer"));
        reply["result"].clone()
    }

    /// Opens `path` in the editor, which holds `text`.
    pub fn open(&mut self, path: &Path, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": {
                "uri": file_uri(path), "languageId": "opentide-yaml", "version": 1, "text": text
            } }),
        );
    }

    /// [`Self::open`], with what the disk holds of it.
    pub fn open_file(&mut self, path: &Path) {
        let text = std::fs::read_to_string(path).unwrap();
        self.open(path, &text);
    }

    /// What the document's pull reports: each diagnostic's code and message.
    pub fn pull(&mut self, path: &Path) -> Vec<String> {
        let report = self.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": file_uri(path) } }),
        );
        shown(&report["items"])
    }

    /// What the workspace pull reports for each file, by file name: each
    /// diagnostic's code and message.
    pub fn workspace(&mut self) -> BTreeMap<String, Vec<String>> {
        self.workspace_items()
            .iter()
            .map(|item| (file_name(item), shown(&item["items"])))
            .collect()
    }

    /// The codes the workspace pull reports for each file, by file name.
    pub fn workspace_codes(&mut self) -> BTreeMap<String, Vec<String>> {
        self.workspace_items()
            .iter()
            .map(|item| {
                let found = item["items"].as_array().unwrap().iter();
                let codes = found.filter_map(|d| d["code"].as_str().map(str::to_owned));
                (file_name(item), codes.collect())
            })
            .collect()
    }

    /// The diagnostics the workspace pull reports for the file at `uri`,
    /// which it must name.
    pub fn workspace_diagnostics(&mut self, uri: &str) -> Vec<Value> {
        let items = self.workspace_items();
        let item = items
            .iter()
            .find(|item| item["uri"] == uri)
            .unwrap_or_else(|| panic!("no report for {uri}: {items:?}"));
        item["items"].as_array().unwrap().clone()
    }

    fn workspace_items(&mut self) -> Vec<Value> {
        let report = self.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["items"].as_array().unwrap().clone()
    }
}

/// Each diagnostic's code and message.
fn shown(diagnostics: &Value) -> Vec<String> {
    diagnostics
        .as_array()
        .unwrap()
        .iter()
        .map(|d| format!("{} {}", d["code"], d["message"]))
        .collect()
}

/// The name of the file a workspace report is of.
fn file_name(item: &Value) -> String {
    let uri = item["uri"].as_str().unwrap();
    uri.rsplit('/').next().unwrap().to_owned()
}
