//! A file created on disk under an open buffer of the same path: the workspace
//! reads the path through the buffer, so the kept server's workspace-wide
//! answers (a duplicate uuid) stay those of a server started on the final
//! disk and buffers, while the buffer is open and after it closes (#2856).

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Scratch, file_uri, repo_root};
use opentide_lsp::MessageSession;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;

struct Client {
    session: MessageSession,
    next_id: u64,
}

impl Client {
    fn start(root: &Path) -> Self {
        let mut client = Self {
            session: MessageSession::new(),
            next_id: 1,
        };
        client.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": file_uri(root),
                "capabilities": {
                    "textDocument": { "diagnostic": { "dynamicRegistration": false } },
                    "workspace": {
                        "diagnostics": { "refreshSupport": true },
                        "didChangeWatchedFiles": { "dynamicRegistration": true }
                    },
                },
            }),
        );
        client.notify("initialized", json!({}));
        client
    }

    fn send(&mut self, message: &Value) -> Vec<Value> {
        self.session
            .handle(&message.to_string())
            .iter()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect()
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }))
            .into_iter()
            .find(|m| m["id"] == id && m.get("method").is_none())
            .unwrap_or_else(|| panic!("{method}: no answer"))["result"]
            .clone()
    }

    fn open(&mut self, uri: &str, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
        );
    }

    fn close(&mut self, uri: &str) {
        self.notify(
            "textDocument/didClose",
            json!({ "textDocument": { "uri": uri } }),
        );
    }

    fn created(&mut self, uri: &str) {
        self.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": uri, "type": 1 }] }),
        );
    }

    /// The codes a workspace pull reports for each file, by file name.
    fn codes(&mut self) -> BTreeMap<String, Vec<String>> {
        let report = self.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| {
                let uri = item["uri"].as_str().unwrap();
                let mut codes: Vec<String> = item["items"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter_map(|d| d["code"].as_str().map(str::to_owned))
                    .collect();
                codes.sort();
                (uri.rsplit('/').next().unwrap().to_owned(), codes)
            })
            .collect()
    }
}

fn rule() -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
}

#[test]
fn a_file_created_under_an_open_buffer_changes_no_workspace_answer_while_open_or_after_closing() {
    for round in 0..5 {
        let scratch = Scratch::new(&format!("created-open-{round}"));
        let root = &scratch.0;
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let (q, p) = (
            root.join("objects/rules/q.yaml"),
            root.join("objects/rules/p.yaml"),
        );
        // `q` is on disk; the buffer for `p` (not on disk) repeats its uuid.
        std::fs::write(&q, rule()).unwrap();
        let other = rule().replace(
            "00000000-0000-4000-8003-000000000001",
            "00000000-0000-4000-8003-0000000000aa",
        );
        let buffer = rule();
        let uri = file_uri(&p);

        let mut kept = Client::start(root);
        kept.open(&uri, &buffer);
        let before = kept.codes();
        // Created on disk with another uuid, and reported; the buffer stays.
        std::fs::write(&p, &other).unwrap();
        kept.created(&uri);
        let open_kept = kept.codes();
        let mut fresh = Client::start(root);
        fresh.open(&uri, &buffer);
        let open_fresh = fresh.codes();
        assert_eq!(
            open_kept, open_fresh,
            "round {round}: open (before: {before:?})"
        );
        // The buffer's uuid repeats `q`'s: the answer the test is about.
        assert!(
            open_kept["q.yaml"]
                .iter()
                .any(|code| code == "duplicate_id"),
            "round {round}: {open_kept:?}"
        );

        // Closed: the disk is the object.
        kept.close(&uri);
        let closed_kept = kept.codes();
        let closed_fresh = Client::start(root).codes();
        assert_eq!(closed_kept, closed_fresh, "round {round}: closed");
        // The disk's `p` is its own object now, and the duplicate is gone.
        assert!(
            closed_kept.contains_key("p.yaml")
                && !closed_kept["q.yaml"]
                    .iter()
                    .any(|code| code == "duplicate_id"),
            "round {round}: {closed_kept:?}"
        );
    }
}
