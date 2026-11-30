//! A client that pulls diagnostics and watches no files (#2314): the server
//! is told nothing when `visibility.toml` changes on disk, so each batch
//! reads it again, and the findings that depend on the declared datasets
//! follow it.
//!
//! The declared datasets are process-wide, so this is its own test binary
//! with one test: no other test runs beside it.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Scratch, file_uri, repo_root};
use opentide_lsp::MessageSession;
use serde_json::{Value, json};
use std::path::Path;

/// A session of a client that pulls and watches nothing.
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
                    "workspace": { "diagnostics": { "refreshSupport": true } },
                },
            }),
        );
        client.notify("initialized", json!({}));
        // The field catalogs are generated on a thread of their own, and an
        // analysis made before they arrive differs from one made after
        // (#2164): the debug build answers this once they have.
        client.request("opentide/__catalogs", json!({}));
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
        let replies =
            self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        let reply = replies
            .into_iter()
            .find(|m| m["id"] == id && m.get("method").is_none())
            .unwrap_or_else(|| panic!("{method}: no answer"));
        reply["result"].clone()
    }

    /// The codes a workspace pull reports for the file at `uri`.
    fn workspace_codes(&mut self, uri: &str) -> Vec<String> {
        let report = self.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        let item = report["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["uri"] == uri)
            .unwrap_or_else(|| panic!("no report for {uri}: {report}"));
        item["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|d| d["code"].as_str().map(str::to_owned))
            .collect()
    }
}

/// The rule of the fixtures reads `SecurityEvent`.
fn rule() -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
}

#[test]
fn a_visibility_toml_written_while_the_server_runs_declares_its_tables_with_no_watcher() {
    let scratch = Scratch::new("unwatched-visibility");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    let file = root.join("objects/rules/c.yaml");
    std::fs::write(&file, rule()).unwrap();
    let uri = file_uri(&file);

    let mut client = Client::start(root);
    // Nothing is declared: every table may be read.
    let before = client.workspace_codes(&uri);
    assert!(
        !before.contains(&"kql_table_not_declared".to_owned()),
        "{before:?}"
    );

    // `Other_CL` alone is declared from now on, and nothing says so.
    std::fs::write(
        root.join(".opentide/configurations/visibility.toml"),
        "[[logsources]]\nname = \"Other_CL\"\ndescription = \"Other\"\nsystem = \"sentinel\"\n",
    )
    .unwrap();
    let after = client.workspace_codes(&uri);
    assert!(
        after.contains(&"kql_table_not_declared".to_owned()),
        "{after:?}"
    );

    // Deleted again, it declares nothing.
    std::fs::remove_file(root.join(".opentide/configurations/visibility.toml")).unwrap();
    let removed = client.workspace_codes(&uri);
    assert!(
        !removed.contains(&"kql_table_not_declared".to_owned()),
        "{removed:?}"
    );
}
