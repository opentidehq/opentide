//! Two rule files with one UUID (#2317): `b.yaml` is the first, and `c.yaml`
//! displaces it. The Exabeam name check is the UUID's, filed on its first
//! file, so the document pull of `b.yaml` reports it whether the server kept
//! the findings of every object (a workspace pull made them) or checks the
//! open file alone, as a server that starts on the same files does.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Scratch, file_uri};
use opentide_lsp::MessageSession;
use serde_json::{Value, json};
use std::path::Path;

/// A session of a client that pulls.
struct Client {
    session: MessageSession,
    next_id: u64,
}

impl Client {
    fn start(root: &Path, watch: bool) -> Self {
        let mut client = Self {
            session: MessageSession::new(),
            next_id: 1,
        };
        let mut capabilities = json!({
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": { "diagnostics": { "refreshSupport": true } },
        });
        if watch {
            capabilities["workspace"]["didChangeWatchedFiles"] =
                json!({ "dynamicRegistration": true });
        }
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

    fn open(&mut self, path: &Path) {
        let text = std::fs::read_to_string(path).unwrap();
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

    /// What the workspace pull reports for each file, by file name.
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

/// A rule with `uuid`, an enabled Exabeam block, and `name` for its name.
fn rule(uuid: u32, name: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{uuid:012}\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
         description: d\nstatus: STAGING\nconfigurations:\n  exabeam:\n    enabled: true\n"
    )
}

fn codes(found: &[String]) -> Vec<&str> {
    found.iter().map(|d| d.split(' ').next().unwrap()).collect()
}

/// `a.yaml` and `b.yaml` have one Exabeam name; `c.yaml` takes `b.yaml`'s
/// UUID, which `c.yaml` displaces. Opened, `b.yaml` has the duplicate, for a
/// client that watches files and for one that does not.
#[test]
fn a_displaced_rule_file_has_the_exabeam_duplicate_in_a_kept_server() {
    for watch in [false, true] {
        let scratch = Scratch::new(&format!("exabeam-displaced-{watch}"));
        let root = &scratch.0;
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let rules = root.join("objects/rules");
        let (a, b, c) = (
            rules.join("a.yaml"),
            rules.join("b.yaml"),
            rules.join("c.yaml"),
        );
        std::fs::write(&a, rule(1, "Same")).unwrap();
        std::fs::write(&b, rule(2, "Same")).unwrap();
        let mut kept = Client::start(root, watch);
        kept.workspace();
        // `c.yaml` comes with `b.yaml`'s UUID.
        std::fs::write(&c, rule(2, "Other")).unwrap();
        if watch {
            kept.notify(
                "workspace/didChangeWatchedFiles",
                json!({ "changes": [{ "uri": file_uri(&c), "type": 1 }] }),
            );
        }
        kept.workspace();
        kept.open(&b);
        let found = kept.pull(&b);

        let mut fresh = Client::start(root, watch);
        fresh.open(&b);
        let expected = fresh.pull(&b);
        assert_eq!(found, expected, "watch {watch}");
        assert!(
            codes(&found).contains(&"\"exabeam_name_duplicate\""),
            "watch {watch}: {found:?}"
        );
    }
}
