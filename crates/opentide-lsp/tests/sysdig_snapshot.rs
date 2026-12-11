//! A Sysdig block's names resolve against the tenant snapshots
//! `opentide sync sysdig` commits (#3493 (c), sysdig-1.1 1.7). The server
//! reads a root's snapshots once, and again when a watcher reports a file
//! under `.opentide/catalogs/sysdig/` or, for a client that watches
//! nothing, with each batch.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::*;
use serde_json::json;
use std::path::Path;

/// The converted Falco rule, its condition reduced to one bare macro,
/// `tenant_spawn`, which no Falco default defines.
fn rule() -> String {
    let text =
        std::fs::read_to_string(repo_root().join(
            "crates/testdata/workspaces/falco/objects/rules/terminal-shell-in-container.yaml",
        ))
        .unwrap();
    let start = text.find("    condition: >\n").unwrap();
    let end = text.find("    output: >-\n").unwrap();
    format!(
        "{}    condition: tenant_spawn and proc.tty != 0\n{}",
        &text[..start],
        &text[end..]
    )
}

/// A snapshot of tenant `eu3` whose macros are `macros`.
fn snapshot(root: &Path, macros: &[&str]) {
    let tenant = root.join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&tenant).unwrap();
    let write = |name: &str, text: &str| std::fs::write(tenant.join(name), text).unwrap();
    write(
        "meta.json",
        r#"{"taken": "t", "tenant": "eu3", "url": "https://sysdig.invalid"}"#,
    );
    for name in ["policies.json", "rules.json", "lists.json"] {
        write(name, "[]");
    }
    let macros: Vec<_> = macros
        .iter()
        .map(|name| json!({ "condition": "evt.type = execve", "name": name }))
        .collect();
    write("macros.json", &serde_json::Value::from(macros).to_string());
}

/// The severity of each `falco_unknown_macro` finding published for `uri`.
fn unknown_macro(lsp: &mut Lsp, uri: &str) -> Vec<u64> {
    published_for(lsp, uri)
        .iter()
        .filter(|d| d["code"] == "falco_unknown_macro")
        .map(|d| d["severity"].as_u64().unwrap())
        .collect()
}

const ERROR: u64 = 1;

fn change(lsp: &mut Lsp, uri: &str, version: i64, text: &str) {
    lsp.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": version },
            "contentChanges": [{ "text": text }]
        }),
    );
}

#[test]
fn a_watched_snapshot_change_reaches_the_open_rule() {
    let scratch = Scratch::new("sysdig-snapshot-watched");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    snapshot(root, &["tenant_spawn"]);
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({
            "capabilities": { "workspace": { "didChangeWatchedFiles": { "dynamicRegistration": true } } },
            "rootUri": file_uri(root)
        }),
    );
    lsp.notify("initialized", json!({}));
    let register = lsp.read();
    assert_eq!(
        register["method"], "client/registerCapability",
        "{register}"
    );
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let uri = file_uri(&root.join("objects/rules/terminal-shell-in-container.yaml"));
    let text = rule();
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
    // The tenant's snapshot defines the macro.
    assert_eq!(unknown_macro(&mut lsp, &uri), Vec::<u64>::new());

    // A sync drops it: the watcher's event makes it an error, with no edit.
    snapshot(root, &[]);
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{
            "uri": file_uri(&root.join(".opentide/catalogs/sysdig/eu3/macros.json")),
            "type": 2
        }] }),
    );
    assert_eq!(unknown_macro(&mut lsp, &uri), [ERROR]);
}

#[test]
fn without_a_watcher_each_batch_reads_the_snapshots_again() {
    let scratch = Scratch::new("sysdig-snapshot-unwatched");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    snapshot(root, &[]);
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    lsp.notify("initialized", json!({}));
    let uri = file_uri(&root.join("objects/rules/terminal-shell-in-container.yaml"));
    let text = rule();
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
    assert_eq!(unknown_macro(&mut lsp, &uri), [ERROR]);

    // Nothing reports the sync; the next batch reads the snapshot again.
    snapshot(root, &["tenant_spawn"]);
    change(&mut lsp, &uri, 2, &format!("{text}# edited\n"));
    assert_eq!(unknown_macro(&mut lsp, &uri), Vec::<u64>::new());
}
