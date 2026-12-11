//! `sysdig.toml`'s tenant policies against the tenants' snapshots (#3453),
//! over stdio, as an inline `policies = [...]` and as
//! `[[tenants.setup.policies]]` tables: the four findings at their entries,
//! hover over an id, and completion by name or id inserting
//! `{ id = N, name = "…" }`, or the id and a `name` line in a table. The
//! snapshots are synthetic.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Lsp, Scratch, file_uri};
use serde_json::{Value, json};

const SETUP: &str = r#"[[tenants]]
name = "eu3"
[tenants.setup]
url = "https://app.eu3.sysdig.com"
api_token = "$SYSDIG_SECURE_API_TOKEN"
policies = [{ id = 101, name = "Old name" }, { id = 103 }, { id = 201 }, { id = 999 }, { id = 102, name = "Quiet", description = "never compared" }]
"#;

/// The same tenant, a table for each policy.
const TABLES: &str = r#"[[tenants]]
name = "eu3"
[tenants.setup]
url = "https://app.eu3.sysdig.com"
api_token = "$SYSDIG_SECURE_API_TOKEN"

[[tenants.setup.policies]]
id = 101
name = "Old name"

[[tenants.setup.policies]]
id = 103

[[tenants.setup.policies]]
id = 999

[[tenants.setup.policies]]
id = 201
description = "listed under another type than a syscall rule joins: no finding"
"#;

const CODES: [&str; 5] = [
    "sysdig_policy_missing",
    "sysdig_policy_type_mismatch",
    "sysdig_policy_managed",
    "sysdig_policy_disabled",
    "sysdig_policy_renamed",
];

fn workspace() -> (Scratch, std::path::PathBuf) {
    let scratch = Scratch::new("sysdig-setup");
    let root = scratch.0.clone();
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let platforms = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(platforms.join("sysdig.toml"), SETUP).unwrap();
    let folder = root.join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(
        folder.join("meta.json"),
        r#"{"taken": "2026-12-10T00:00:00Z", "tenant": "eu3", "url": "https://app.eu3.sysdig.com"}"#,
    )
    .unwrap();
    std::fs::write(
        folder.join("policies.json"),
        r#"[
  {"enabled": true, "id": 101, "managed": false, "name": "Runtime", "type": "falco"},
  {"enabled": false, "id": 102, "managed": false, "name": "Quiet", "type": "falco"},
  {"enabled": true, "id": 103, "managed": true, "name": "Sysdig Runtime", "type": "falco"},
  {"enabled": true, "id": 104, "managed": false, "name": "Spare", "type": "falco"},
  {"enabled": true, "id": 201, "managed": false, "name": "Cloud", "type": "awscloudtrail"}
]
"#,
    )
    .unwrap();
    (scratch, root)
}

fn start(root: &std::path::Path) -> Lsp {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({
            "capabilities": { "textDocument": { "diagnostic": { "dynamicRegistration": false } } },
            "rootUri": file_uri(root)
        }),
    );
    lsp.notify("initialized", json!({}));
    lsp
}

fn open(lsp: &mut Lsp, uri: &str, text: &str) {
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": text } }),
    );
}

/// The snapshot findings, as (code, severity, first character of the range).
fn findings(lsp: &mut Lsp, uri: &str) -> Vec<(String, u64, u64)> {
    let reply = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    reply["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{reply}"))
        .iter()
        .filter(|d| d["code"].as_str().is_some_and(|code| CODES.contains(&code)))
        .map(|d| {
            (
                d["code"].as_str().unwrap().to_owned(),
                d["severity"].as_u64().unwrap(),
                d["range"]["start"]["character"].as_u64().unwrap(),
            )
        })
        .collect()
}

fn column(line: &str, needle: &str) -> u64 {
    u64::try_from(line.find(needle).expect("needle on the line")).unwrap()
}

#[test]
fn a_tenants_policies_are_checked_completed_and_shown_against_its_snapshot() {
    let (_scratch, root) = workspace();
    let path = root.join(".opentide/configurations/platforms/sysdig.toml");
    let uri = file_uri(&path);
    let mut lsp = start(&root);
    open(&mut lsp, &uri, SETUP);

    // Each finding sits at its entry's `id`, or the `name` it is about.
    let line = SETUP.lines().nth(5).unwrap();
    let (error, warning) = (1, 2);
    let mut found = findings(&mut lsp, &uri);
    found.sort();
    let mut expected = vec![
        (
            "sysdig_policy_renamed".to_owned(),
            warning,
            column(line, "name = \"Old name\""),
        ),
        (
            "sysdig_policy_managed".to_owned(),
            error,
            column(line, "id = 103"),
        ),
        (
            "sysdig_policy_missing".to_owned(),
            warning,
            column(line, "id = 999"),
        ),
        (
            "sysdig_policy_disabled".to_owned(),
            warning,
            column(line, "id = 102"),
        ),
    ];
    expected.sort();
    assert_eq!(found, expected);

    // Hover over 103's id.
    let at = column(line, "id = 103") + 6;
    let reply = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 5, "character": at } }),
    );
    let shown = reply["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    assert_eq!(
        shown, "**Sysdig Runtime** · `falco` · 103\n\n`eu3`: enabled, Sysdig-managed",
        "{reply}"
    );

    // Completion after the last entry: the custom falco policy not listed.
    let typed = SETUP.replace(
        "{ id = 102, name = \"Quiet\" }]",
        "{ id = 102, name = \"Quiet\" }, ]",
    );
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": typed }] }),
    );
    let typed_line = typed.lines().nth(5).unwrap();
    let character = u64::try_from(typed_line.len() - 1).unwrap();
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 5, "character": character } }),
    );
    let items: Vec<Value> = match &reply["result"] {
        Value::Array(items) => items.clone(),
        other => other["items"].as_array().cloned().unwrap_or_default(),
    };
    let labels: Vec<&str> = items
        .iter()
        .filter_map(|item| item["label"].as_str())
        .collect();
    assert_eq!(labels, ["Spare · falco · 104"], "{reply}");
    let inserted = items[0]["textEdit"]["newText"]
        .as_str()
        .or_else(|| items[0]["insertText"].as_str())
        .unwrap_or_default();
    assert_eq!(inserted, "{ id = 104, name = \"Spare\" }", "{reply}");
}

/// Without a snapshot the file keeps its other checks and gets none of these.
#[test]
fn a_tenant_without_a_snapshot_is_not_checked() {
    let (_scratch, root) = workspace();
    std::fs::remove_dir_all(root.join(".opentide/catalogs")).unwrap();
    let uri = file_uri(&root.join(".opentide/configurations/platforms/sysdig.toml"));
    let mut lsp = start(&root);
    open(&mut lsp, &uri, SETUP);
    assert!(findings(&mut lsp, &uri).is_empty());
}

/// Another platform's file is not read as Sysdig's, though it has the shape.
#[test]
fn another_platforms_file_gets_no_sysdig_hover() {
    let (_scratch, root) = workspace();
    let other = root.join(".opentide/configurations/platforms/elastic.toml");
    std::fs::write(&other, SETUP).unwrap();
    let uri = file_uri(&other);
    let mut lsp = start(&root);
    open(&mut lsp, &uri, SETUP);
    let line = SETUP.lines().nth(5).unwrap();
    let at = column(line, "id = 103") + 6;
    let reply = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 5, "character": at } }),
    );
    let shown = reply["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(!shown.contains("Sysdig Runtime"), "{reply}");
    assert!(findings(&mut lsp, &uri).is_empty());
}

/// The array of tables is read as the inline array is: findings at each
/// table's `id` and `name`, hover over an id, and completion on `id = `
/// offering the tenant's custom policies by name or id, inserting the id
/// and, for a table with no `name`, a `name` line.
#[test]
fn a_tenants_policy_tables_are_checked_completed_and_shown_against_its_snapshot() {
    let (_scratch, root) = workspace();
    let path = root.join(".opentide/configurations/platforms/sysdig.toml");
    std::fs::write(&path, TABLES).unwrap();
    let uri = file_uri(&path);
    let mut lsp = start(&root);
    open(&mut lsp, &uri, TABLES);
    let lines: Vec<&str> = TABLES.lines().collect();
    let row = |needle: &str| lines.iter().position(|line| *line == needle).unwrap();
    let range_of = |lsp: &mut Lsp| -> Vec<(String, u64, u64)> {
        let reply = lsp.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": uri } }),
        );
        let mut found: Vec<(String, u64, u64)> = reply["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{reply}"))
            .iter()
            .filter(|d| d["code"].as_str().is_some_and(|code| CODES.contains(&code)))
            .map(|d| {
                (
                    d["code"].as_str().unwrap().to_owned(),
                    d["severity"].as_u64().unwrap(),
                    d["range"]["start"]["line"].as_u64().unwrap(),
                )
            })
            .collect();
        found.sort();
        found
    };
    let (error, warning) = (1, 2);
    let mut expected = vec![
        (
            "sysdig_policy_renamed".to_owned(),
            warning,
            u64::try_from(row("name = \"Old name\"")).unwrap(),
        ),
        (
            "sysdig_policy_managed".to_owned(),
            error,
            u64::try_from(row("id = 103")).unwrap(),
        ),
        (
            "sysdig_policy_missing".to_owned(),
            warning,
            u64::try_from(row("id = 999")).unwrap(),
        ),
    ];
    expected.sort();
    assert_eq!(range_of(&mut lsp), expected);

    let reply = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": row("id = 103"), "character": 6 } }),
    );
    assert_eq!(
        reply["result"]["contents"]["value"]
            .as_str()
            .unwrap_or_default(),
        "**Sysdig Runtime** · `falco` · 103\n\n`eu3`: enabled, Sysdig-managed",
        "{reply}"
    );

    // A new table whose `id` is being typed: every custom policy not listed,
    // of any type, found by name or id.
    let typed = format!("{TABLES}\n[[tenants.setup.policies]]\nid = ");
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": typed }] }),
    );
    let last = u64::try_from(typed.lines().count() - 1).unwrap();
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": last, "character": 5 } }),
    );
    let items: Vec<Value> = match &reply["result"] {
        Value::Array(items) => items.clone(),
        other => other["items"].as_array().cloned().unwrap_or_default(),
    };
    let labels: Vec<&str> = items
        .iter()
        .filter_map(|item| item["label"].as_str())
        .collect();
    assert_eq!(
        labels,
        ["Quiet · falco · 102", "Spare · falco · 104"],
        "{reply}"
    );
    let inserted = items[0]["textEdit"]["newText"]
        .as_str()
        .or_else(|| items[0]["insertText"].as_str())
        .unwrap_or_default();
    assert_eq!(inserted, "102\nname = \"Quiet\"", "{reply}");
    assert_eq!(items[0]["filterText"], "Quiet 102", "{reply}");
}
