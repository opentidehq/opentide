//! A client that pulls diagnostics and watches no files (#2316): each batch
//! reads the disk again, and a file that stops being a symbolic link to
//! another object file is a file of its own, though its text is what the link
//! read: what the server reports is what one that starts on the same disk
//! reports.

#![cfg(unix)]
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

    /// The codes a workspace pull reports for each file, by file name.
    fn workspace_codes(&mut self) -> BTreeMap<String, Vec<String>> {
        let report = self.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| {
                let uri = item["uri"].as_str().unwrap();
                let codes = item["items"].as_array().unwrap().iter();
                (
                    uri.rsplit('/').next().unwrap().to_owned(),
                    codes
                        .filter_map(|d| d["code"].as_str().map(str::to_owned))
                        .collect(),
                )
            })
            .collect()
    }
}

fn rule() -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
}

/// `rules/c.yaml` is a link to `rules/a.yaml`, then a file with a's text (two
/// files with one UUID), then a link again: each time the text of the file
/// is what it was, and what the server reports is what a fresh one does.
#[test]
fn a_link_that_becomes_a_file_with_its_targets_text_and_back_is_read_again_with_no_watcher() {
    let scratch = Scratch::new("unwatched-link");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, c) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/c.yaml"),
    );
    std::fs::write(&a, rule()).unwrap();
    std::os::unix::fs::symlink(&a, &c).unwrap();

    let mut kept = Client::start(root);
    assert_eq!(
        kept.workspace_codes(),
        Client::start(root).workspace_codes()
    );

    std::fs::remove_file(&c).unwrap();
    std::fs::write(&c, rule()).unwrap();
    let file = kept.workspace_codes();
    assert!(
        file["c.yaml"].contains(&"duplicate_id".to_owned()),
        "{file:?}"
    );
    assert_eq!(file, Client::start(root).workspace_codes());

    std::fs::remove_file(&c).unwrap();
    std::os::unix::fs::symlink(&a, &c).unwrap();
    assert_eq!(
        kept.workspace_codes(),
        Client::start(root).workspace_codes()
    );
}
