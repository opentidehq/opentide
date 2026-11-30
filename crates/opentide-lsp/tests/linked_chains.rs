//! Symbolic links to symbolic links, and to files that are not there (#2318),
//! under a client that watches files: what the server was told of is what a
//! server that starts on the same disk reports for each file.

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
use std::path::Path;

/// A session of a client that pulls.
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
        let capabilities = json!({
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": {
                "diagnostics": { "refreshSupport": true },
                "didChangeWatchedFiles": { "dynamicRegistration": true },
            },
        });
        client.request(
            "initialize",
            json!({ "processId": null, "rootUri": file_uri(root), "capabilities": capabilities }),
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

    /// What the workspace pull reports for each file, by file name: each
    /// diagnostic's code and message.
    fn workspace(&mut self) -> std::collections::BTreeMap<String, Vec<String>> {
        let report = self.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| {
                let uri = item["uri"].as_str().unwrap();
                let found = item["items"].as_array().unwrap().iter();
                (
                    uri.rsplit('/').next().unwrap().to_owned(),
                    found
                        .map(|d| format!("{} {}", d["code"], d["message"]))
                        .collect(),
                )
            })
            .collect()
    }
}

/// The fixture rule, as rule `n`: its own UUID and name.
fn rule(n: u32) -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
        .replace(
            "00000000-0000-4000-8003-000000000001",
            &format!("00000000-0000-4000-8003-{n:012}"),
        )
        .replace("name: ", &format!("name: Rule {n} "))
}

/// Tell the server of what happened to `path`: 1 created, 2 changed, 3 deleted.
fn watched(client: &mut Client, path: &Path, kind: u32) {
    client.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(path), "type": kind }] }),
    );
}

/// `rules/b.yaml` is a link to `linked/t.yaml`, a file; then `t.yaml` is a
/// link to `rules/team/d.yaml`, so `b.yaml` is a link to a link.
#[test]
fn a_link_to_a_link_that_is_pointed_elsewhere_follows_it() {
    let scratch = Scratch::new("link-chain");
    let root = &scratch.0;
    for folder in ["objects/rules/team", "objects/linked"] {
        std::fs::create_dir_all(root.join(folder)).unwrap();
    }
    let (b, t, d) = (
        root.join("objects/rules/b.yaml"),
        root.join("objects/linked/t.yaml"),
        root.join("objects/rules/team/d.yaml"),
    );
    std::fs::write(&t, rule(2)).unwrap();
    std::fs::write(&d, rule(3)).unwrap();
    std::os::unix::fs::symlink(&t, &b).unwrap();

    let mut kept = Client::start(root);
    assert_eq!(kept.workspace(), Client::start(root).workspace());
    std::fs::remove_file(&t).unwrap();
    std::os::unix::fs::symlink(&d, &t).unwrap();
    watched(&mut kept, &t, 2);
    let found = kept.workspace();
    assert_eq!(found, Client::start(root).workspace());
    assert!(
        found["b.yaml"]
            .iter()
            .any(|d| d.contains("nested_object_file")),
        "the chain leads to the nested file: {found:?}"
    );
}

/// `linked/t.yaml` is a link to `rules/team/d.yaml`, which is deleted and
/// written again: the link is no file while `d.yaml` is gone, and is one
/// again with it.
#[test]
fn a_link_whose_target_is_deleted_and_comes_back_is_read_again() {
    let scratch = Scratch::new("link-dangling");
    let root = &scratch.0;
    for folder in ["objects/rules/team", "objects/linked"] {
        std::fs::create_dir_all(root.join(folder)).unwrap();
    }
    let (t, d) = (
        root.join("objects/linked/t.yaml"),
        root.join("objects/rules/team/d.yaml"),
    );
    std::fs::write(&d, rule(3)).unwrap();
    std::os::unix::fs::symlink(&d, &t).unwrap();

    let mut kept = Client::start(root);
    assert_eq!(kept.workspace(), Client::start(root).workspace());
    std::fs::remove_file(&d).unwrap();
    watched(&mut kept, &d, 3);
    assert_eq!(kept.workspace(), Client::start(root).workspace());
    std::fs::write(&d, rule(3)).unwrap();
    watched(&mut kept, &d, 1);
    let found = kept.workspace();
    assert_eq!(found, Client::start(root).workspace());
    assert!(
        found["t.yaml"]
            .iter()
            .any(|d| d.contains("nested_object_file")),
        "{found:?}"
    );
}
