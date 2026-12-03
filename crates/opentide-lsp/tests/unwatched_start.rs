//! A client that pulls diagnostics and watches no files (#2320): the
//! workspace loads on a thread of its own when the server starts, and nothing
//! tells such a client of what changes on disk after the load read it.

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

/// The load runs on a thread of its own, and the disk changes after it read
/// and before the first pull: the pull is what a server that starts on the
/// disk as it is reports.
#[test]
fn a_change_made_after_the_load_and_before_the_first_pull_is_seen_with_no_watcher() {
    let scratch = Scratch::new("unwatched-start");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, b) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/b.yaml"),
    );
    std::fs::write(&a, rule()).unwrap();
    std::fs::write(&b, "name: broken\n").unwrap();
    let mut kept = Client::start(root);
    // The load of two files is done long before this; nothing was pulled yet.
    std::thread::sleep(std::time::Duration::from_millis(500));
    std::fs::write(&b, rule()).unwrap();
    std::fs::remove_file(&a).unwrap();
    assert_eq!(
        kept.workspace_codes(),
        Client::start(root).workspace_codes()
    );
}

/// A file below a family's folder (`nested_object_file`) made after the load
/// listed the folders, with no watcher to say so: the first pull reports it,
/// as a server that starts on the disk as it is does (#2565).
#[test]
fn a_nested_file_made_after_the_load_is_seen_with_no_watcher() {
    let scratch = Scratch::new("unwatched-start-nested");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules/team")).unwrap();
    std::fs::write(root.join("objects/rules/a.yaml"), rule()).unwrap();
    let mut kept = Client::start(root);
    std::thread::sleep(std::time::Duration::from_millis(500));
    std::fs::write(root.join("objects/rules/team/d.yaml"), rule()).unwrap();
    let codes = kept.workspace_codes();
    assert_eq!(codes, Client::start(root).workspace_codes());
    assert!(
        codes
            .get("d.yaml")
            .is_some_and(|codes| codes.iter().any(|code| code == "nested_object_file")),
        "{codes:?}"
    );
}

/// An object file that became a symbolic link to another after the load read
/// it, its text the same: the first pull reports what a server that starts
/// on the disk as it is does (#2565).
#[cfg(unix)]
#[test]
fn a_file_that_became_a_link_after_the_load_is_seen_with_no_watcher() {
    let scratch = Scratch::new("unwatched-start-link");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, b) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/b.yaml"),
    );
    std::fs::write(&a, rule()).unwrap();
    std::fs::write(&b, rule()).unwrap();
    let mut kept = Client::start(root);
    std::thread::sleep(std::time::Duration::from_millis(500));
    std::fs::remove_file(&b).unwrap();
    std::os::unix::fs::symlink(&a, &b).unwrap();
    assert_eq!(
        kept.workspace_codes(),
        Client::start(root).workspace_codes()
    );
}
