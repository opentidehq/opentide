//! Graylog fields a workspace declares in `visibility.toml` (#4143): a rule's
//! Graylog query loses its `graylog_schema_field` finding when the file on
//! disk declares the field, from the first batch and as the file changes
//! (the client pulls and watches nothing).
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

    /// The `(code, message)` a workspace pull reports for the file at `uri`.
    fn workspace_findings(&mut self, uri: &str) -> Vec<(String, String)> {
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
            .filter_map(|d| {
                Some((
                    d["code"].as_str()?.to_owned(),
                    d["message"].as_str()?.to_owned(),
                ))
            })
            .collect()
    }
}

/// A rule whose Graylog query reads `soruce_ip`, one edit from the Graylog
/// Schema's `source_ip`.
fn rule() -> String {
    std::fs::read_to_string(repo_root().join("tests/fixtures/graylog/block-graylog.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
        .replace(
            "query: 'EventID:1 AND image_lc:/.*\\\\mshta\\.exe/'",
            "query: 'soruce_ip:10.0.0.1'",
        )
}

fn declaring(system: &str) -> String {
    format!(
        "[[logsources]]\nname = \"Firewall\"\ndescription = \"d\"\nsystem = \"{system}\"\n\n\
         [logsources.columns]\nsoruce_ip = {{ type = \"keyword\" }}\n"
    )
}

#[test]
fn a_declared_graylog_field_in_visibility_toml_silences_its_near_miss_warning() {
    let scratch = Scratch::new("graylog-declared-fields");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    let visibility = root.join(".opentide/configurations/visibility.toml");
    let file = root.join("objects/rules/g.yaml");
    let text = rule();
    assert!(text.contains("query: 'soruce_ip:10.0.0.1'"), "{text}");
    std::fs::write(&file, &text).unwrap();
    // Declared on disk before the server loads the workspace.
    std::fs::write(&visibility, declaring("graylog")).unwrap();
    let uri = file_uri(&file);
    let near_miss = |findings: &[(String, String)]| {
        findings
            .iter()
            .filter(|(code, _)| code == "graylog_schema_field")
            .map(|(_, message)| message.clone())
            .collect::<Vec<_>>()
    };

    let mut client = Client::start(root);
    let declared = client.workspace_findings(&uri);
    assert_eq!(near_miss(&declared), Vec::<String>::new(), "{declared:?}");

    // The declaration goes (or is of another platform's log source): the
    // query is read again.
    for undeclared in [String::new(), declaring("sentinel")] {
        std::fs::write(&visibility, &undeclared).unwrap();
        let after = client.workspace_findings(&uri);
        assert_eq!(
            near_miss(&after),
            [
                "`soruce_ip` is not a field of the Graylog Schema; did you mean `source_ip`? A field the schema lacks matches nothing unless the messages hold it"
            ],
            "{undeclared:?}: {after:?}"
        );
        std::fs::write(&visibility, declaring("graylog")).unwrap();
        let again = client.workspace_findings(&uri);
        assert_eq!(near_miss(&again), Vec::<String>::new(), "{again:?}");
    }
}
