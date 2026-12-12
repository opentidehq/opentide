//! A Sysdig rule's bare names resolve against the workspace's
//! `platforms/sysdig-falco.toml` (sysdig-1.1 1.13, #3493): the server reads a
//! root's definitions from disk once, and again when a watcher reports a
//! configuration file or, for a client that watches nothing, with each batch.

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

/// The entry of `ws_macro` for `tenants`, written to `sysdig-falco.toml`
/// beside a `sysdig.toml` that configures `eu3` and `us2`.
fn define(root: &Path, tenants: &str) -> std::path::PathBuf {
    let folder = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(
        folder.join("sysdig.toml"),
        "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"us2\"\n",
    )
    .unwrap();
    let path = folder.join("sysdig-falco.toml");
    std::fs::write(
        &path,
        format!(
            "[[macros]]\nname = \"ws_macro\"\ntenants = [{tenants}]\ncondition = \"evt.type = execve\"\n"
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
    let definition = define(root, "\"eu3\"");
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
    define(root, "\"eu3\", \"us2\"");
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&definition), "type": 2 }] }),
    );
    assert_eq!(resolution_codes(&mut lsp, &uri), Vec::<String>::new());

    // The file is deleted: no entries are left.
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
    define(root, "\"us2\"");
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
    define(root, "\"eu3\"");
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

/// What hover says of `ws_hook` in the rule: the file's append on the
/// snapshot's base. The state file decides whether a snapshot append is the
/// file's already (sysdig-falco 1.0, Deployment state).
#[test]
fn a_falco_state_file_change_reaches_the_hover() {
    let scratch = Scratch::new("falco-definitions-state");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let platforms = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sysdig.toml"),
        "enabled = true\n[[tenants]]\nname = \"eu3\"\n",
    )
    .unwrap();
    std::fs::write(
        platforms.join("sysdig-falco.toml"),
        "[[macros]]\nname = \"ws_hook\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"or mine\"\n",
    )
    .unwrap();
    let snapshot = root.join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&snapshot).unwrap();
    std::fs::write(
        snapshot.join("meta.json"),
        r#"{"taken": "2026-12-10T00:00:00Z", "tenant": "eu3", "url": "https://sysdig.invalid"}"#,
    )
    .unwrap();
    for file in ["policies.json", "rules.json", "lists.json"] {
        std::fs::write(snapshot.join(file), "[]").unwrap();
    }
    std::fs::write(
        snapshot.join("macros.json"),
        r#"[{"name": "ws_hook", "condition": "never_true or a or b", "ids": [1, 2, 3], "appends": [2, 3], "managed": [], "entries": [{"id": 1, "condition": "never_true"}, {"id": 2, "condition": "or a"}, {"id": 3, "condition": "or b"}]}]"#,
    )
    .unwrap();
    let state = root.join(".opentide/states/sysdig-falco/eu3.json");
    std::fs::create_dir_all(state.parent().unwrap()).unwrap();
    let record = |ids: &[u64]| {
        let entries: Vec<String> = ids
            .iter()
            .map(|id| {
                format!(r#"{{"append": true, "id": "{id}", "kind": "macro", "name": "ws_hook"}}"#)
            })
            .collect();
        std::fs::write(
            &state,
            format!(
                r#"{{"entries": [{}], "schema": "sysdig.falco.state::1.0", "tenant": "eu3"}}"#,
                entries.join(", ")
            ),
        )
        .unwrap();
    };
    record(&[]);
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
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let uri = file_uri(&root.join("objects/rules/terminal-shell-in-container.yaml"));
    let text = rule()
        .replace("ws_macro", "ws_hook")
        .replace("[us2]", "[eu3]");
    open(&mut lsp, &uri, &text);
    let line = text
        .lines()
        .position(|l| l.contains("ws_hook and"))
        .unwrap();
    let character = text.lines().nth(line).unwrap().find("ws_hook").unwrap() + 2;
    let hover = |lsp: &mut Lsp| -> String {
        let reply = lsp.request(
            "textDocument/hover",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character }
            }),
        );
        reply["result"]["contents"]["value"]
            .as_str()
            .unwrap_or("")
            .to_owned()
    };
    // Nothing recorded: the snapshot's two appends, then the file's.
    let before = hover(&mut lsp);
    assert!(before.contains("never_true or a or b or mine"), "{before}");
    // Deploy recorded the append 3: it is the file's, not counted twice.
    record(&[3]);
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&state), "type": 2 }] }),
    );
    let after = hover(&mut lsp);
    assert!(after.contains("never_true or a or mine"), "{after}");
    assert!(!after.contains("or b"), "{after}");
}
