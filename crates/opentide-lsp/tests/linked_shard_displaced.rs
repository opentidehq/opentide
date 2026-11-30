//! A rule open in the editor whose file a link to it displaces in the index
//! (#2315): the deployment state shard's finding is on the open rule, as
//! `validate --file` files it, whether the server kept the findings of every
//! object or checks the open file alone.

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

    fn open(&mut self, path: &Path, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": {
                "uri": file_uri(path), "languageId": "opentide-yaml", "version": 1, "text": text
            } }),
        );
    }

    /// What the document's pull reports: each diagnostic's code and message.
    fn pull(&mut self, path: &Path) -> Vec<String> {
        let report = self.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": file_uri(path) } }),
        );
        report["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|d| format!("{} {}", d["code"], d["message"]))
            .collect()
    }

    /// What the workspace pull reports for each file, by file name: each
    /// diagnostic's code and message.
    #[allow(dead_code)]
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

/// The fixture rule, as rule `n`: its own UUID.
fn rule(n: u32) -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
        .replace(
            "00000000-0000-4000-8003-000000000001",
            &format!("00000000-0000-4000-8003-{n:012}"),
        )
}

/// `a.yaml` has a shard that names another object; `b.yaml` becomes a link to
/// `a.yaml`, so the index has the rule of a's UUID at `b.yaml`. With `a.yaml`
/// open, its pull has the shard's finding, kept or fresh.
#[test]
fn an_open_rule_has_its_shard_finding_when_a_link_to_it_stands_for_the_rule() {
    let scratch = Scratch::new("shard-displaced");
    let root = &scratch.0;
    for folder in ["objects/rules", ".opentide/states/deployment"] {
        std::fs::create_dir_all(root.join(folder)).unwrap();
    }
    let (a, b) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/b.yaml"),
    );
    std::fs::write(&a, rule(1)).unwrap();
    std::fs::write(&b, rule(2)).unwrap();
    std::fs::write(
        root.join(".opentide/states/deployment/00000000-0000-4000-8003-000000000001.json"),
        r#"{"schema":"deployment.state::1.0","object_uuid":"00000000-0000-4000-8003-000000000002","platforms":{}}"#,
    )
    .unwrap();

    let has = |found: &[String]| {
        found
            .iter()
            .any(|d| d.starts_with("\"deployment_state_uuid_mismatch\""))
    };
    let mut kept = Client::start(root);
    kept.workspace();
    std::fs::remove_file(&b).unwrap();
    std::os::unix::fs::symlink(&a, &b).unwrap();
    kept.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&b), "type": 2 }] }),
    );
    kept.open(&a, &rule(1));
    let found = kept.pull(&a);
    let mut fresh = Client::start(root);
    fresh.open(&a, &rule(1));
    let expected = fresh.pull(&a);
    assert!(has(&expected), "{expected:?}");
    assert!(has(&found), "{found:?}");
}
