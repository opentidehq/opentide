//! A Sysdig rule's bare names resolve against the workspace's `falco::1.0`
//! definitions (falco-1.0 Resolution, #3493): the server reads a root's
//! definitions from disk once, and again when a watcher reports an object
//! file or, for a client that watches nothing, with each batch.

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

/// The converted Falco rule, deployed to tenant `us2`, its condition reduced
/// to one bare macro, `ws_macro`, which only a workspace definition defines.
fn rule() -> String {
    let text =
        std::fs::read_to_string(repo_root().join(
            "crates/testdata/workspaces/falco/objects/rules/terminal-shell-in-container.yaml",
        ))
        .unwrap();
    let start = text.find("    condition: >\n").unwrap();
    let end = text.find("    output: >-\n").unwrap();
    format!(
        "{}    tenants: [us2]\n    condition: ws_macro and proc.tty != 0\n{}",
        &text[..start],
        &text[end..]
    )
}

/// The definition of `ws_macro`, deploying to `tenants`, written to disk.
fn define(root: &Path, tenants: &str) -> std::path::PathBuf {
    let folder = root.join("objects/falco-definitions");
    std::fs::create_dir_all(&folder).unwrap();
    let path = folder.join("ws-macro.yaml");
    std::fs::write(
        &path,
        format!(
            "name: A definition\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000172\n  schema: falco::1.0\n  version: 1\n  created: '2026-12-11'\n  modified: '2026-12-11'\n  tlp: clear\n  author: Detection Engineering\ndescription: Why.\nfalco:\n  macro: ws_macro\n  condition: evt.type = execve\nconfigurations:\n  sysdig:\n    enabled: true\n    status: PRODUCTION\n    tenants: [{tenants}]\n"
        ),
    )
    .unwrap();
    path
}

/// The codes about `ws_macro` published for `uri`.
fn resolution_codes(lsp: &mut Lsp, uri: &str) -> Vec<String> {
    codes_of(&published_for(lsp, uri))
        .into_iter()
        .filter(|code| code == "sysdig_falco_not_deployed" || code == "falco_unknown_macro")
        .collect()
}

fn open(lsp: &mut Lsp, uri: &str, text: &str) {
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
}

#[test]
fn a_saved_definition_reaches_the_open_rule() {
    let scratch = Scratch::new("falco-definitions-watched");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let definition = define(root, "eu3");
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
    open(&mut lsp, &uri, &rule());
    // The definition deploys to eu3, the rule to us2.
    assert_eq!(
        resolution_codes(&mut lsp, &uri),
        ["sysdig_falco_not_deployed"]
    );

    // It is saved with us2: the watcher's event clears the finding.
    define(root, "eu3, us2");
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&definition), "type": 2 }] }),
    );
    assert_eq!(resolution_codes(&mut lsp, &uri), Vec::<String>::new());

    // It is deleted: the file is no definition any more, but was one.
    std::fs::remove_file(&definition).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&definition), "type": 3 }] }),
    );
    assert_eq!(resolution_codes(&mut lsp, &uri), ["falco_unknown_macro"]);
}

#[test]
fn without_a_watcher_each_batch_reads_the_definitions_again() {
    let scratch = Scratch::new("falco-definitions-unwatched");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    define(root, "us2");
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    lsp.notify("initialized", json!({}));
    let uri = file_uri(&root.join("objects/rules/terminal-shell-in-container.yaml"));
    let text = rule();
    open(&mut lsp, &uri, &text);
    assert_eq!(resolution_codes(&mut lsp, &uri), Vec::<String>::new());

    // The definition leaves us2; nothing reports it, the next batch reads it.
    define(root, "eu3");
    lsp.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": format!("{text}# edited\n") }]
        }),
    );
    assert_eq!(
        resolution_codes(&mut lsp, &uri),
        ["sysdig_falco_not_deployed"]
    );
}
