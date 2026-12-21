//! Graylog fields declared in `visibility.toml` by a host with no
//! filesystem (`opentide/didChangeWorkspace`, #4143): an open rule's Graylog
//! query loses its `graylog_schema_field` finding when the declaration
//! arrives, gets it back when the declaration goes, and hover documents the
//! declared field.
//!
//! Declared datasets are process-wide, so this is its own test binary with
//! one test: no other test runs beside it.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_lsp::MessageSession;
use serde_json::{Value, json};

const URI: &str = "untitled:graylog.yaml";
const RULE: &str = "\
name: Graylog fields
metadata:
  uuid: 00000000-0000-4000-8003-000000004143
  schema: rule::1.0
configurations:
  graylog:
    status: STAGING
    query: 'soruce_ip:10.0.0.1'
";

fn send(session: &mut MessageSession, message: Value) -> Vec<Value> {
    session
        .handle(&message.to_string())
        .iter()
        .map(|text| serde_json::from_str(text).unwrap())
        .collect()
}

/// The codes of the diagnostics the batch of `replies` publishes.
fn codes(replies: &[Value]) -> Vec<String> {
    let published = replies
        .iter()
        .find(|m| m["method"] == "textDocument/publishDiagnostics")
        .expect("the rule is checked again");
    published["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|d| d["code"].as_str().map(str::to_string))
        .collect()
}

fn change(session: &mut MessageSession, visibility: Value) -> Vec<String> {
    codes(&send(
        session,
        json!({ "jsonrpc": "2.0", "method": "opentide/didChangeWorkspace",
            "params": { "visibility": visibility } }),
    ))
}

#[test]
fn a_changed_visibility_toml_declares_graylog_fields_in_an_open_rule() {
    let mut session = MessageSession::new();
    let initialize = json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": { "processId": null, "rootUri": null, "capabilities": {},
            "initializationOptions": { "workspace": {} } },
    });
    assert_eq!(session.handle(&initialize.to_string()).len(), 1);
    let open = json!({
        "jsonrpc": "2.0", "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": URI, "languageId": "yaml", "version": 1, "text": RULE } },
    });
    let first = codes(&send(&mut session, open));
    assert!(
        first.contains(&"graylog_schema_field".to_string()),
        "{first:?}"
    );

    let declaring = |system: &str| {
        format!(
            "[[logsources]]\nname = \"Firewall\"\ndescription = \"d\"\nsystem = \"{system}\"\n\n\
             [logsources.columns]\nsoruce_ip = {{ type = \"keyword\", description = \"The sender\" }}\n"
        )
    };
    let declared = change(&mut session, json!(declaring("graylog")));
    assert!(
        !declared.contains(&"graylog_schema_field".to_string()),
        "{declared:?}"
    );

    // Hover on the declared field names its source.
    let hover = send(
        &mut session,
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/hover",
            "params": { "textDocument": { "uri": URI },
                "position": { "line": 7, "character": 14 } } }),
    );
    let hover = hover.iter().find(|m| m["id"] == 2).expect("a hover reply");
    assert_eq!(
        hover["result"]["contents"]["value"],
        "**`soruce_ip`** `keyword` (declared in visibility.toml, log source `Firewall`)\n\nThe sender",
        "{hover}"
    );

    // Another platform's log source declares nothing for Graylog.
    let other = change(&mut session, json!(declaring("sentinel")));
    assert!(
        other.contains(&"graylog_schema_field".to_string()),
        "{other:?}"
    );
    let declared = change(&mut session, json!(declaring("graylog")));
    assert!(!declared.contains(&"graylog_schema_field".to_string()));
    let removed = change(&mut session, Value::Null);
    assert!(
        removed.contains(&"graylog_schema_field".to_string()),
        "{removed:?}"
    );
}
