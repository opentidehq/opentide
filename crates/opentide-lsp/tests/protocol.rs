//! The protocol host over stdio (#185 P1–P3): capabilities, batches,
//! cancellation, the analysis cache, refresh requests, workspace roots,
//! watched files, richer diagnostics, code actions, logs and the editor
//! features built on the Tide index.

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
use serde_json::{Value, json};

const RULE: &str = "crates/testdata/objects/rules/rule-1.0.yaml";
const OBJECTIVE: &str = "crates/testdata/objects/objective-1.0.yaml";
const THREAT: &str = "crates/testdata/objects/threat-1.0.yaml";

fn fixture(path: &str) -> String {
    std::fs::read_to_string(repo_root().join(path)).unwrap()
}

/// A workspace with the rule and, if asked, the objective it references.
fn workspace(name: &str, with_objective: bool) -> Scratch {
    let scratch = Scratch::new(name);
    let objects = scratch.0.join("objects");
    std::fs::create_dir_all(objects.join("rules")).unwrap();
    std::fs::create_dir_all(objects.join("objectives")).unwrap();
    std::fs::write(objects.join("rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    if with_objective {
        std::fs::write(
            objects.join("objectives/objective-1.0.yaml"),
            fixture(OBJECTIVE),
        )
        .unwrap();
    }
    scratch
}

fn start(params: Value) -> (Lsp, Value) {
    let mut lsp = Lsp::spawn();
    let init = lsp.request("initialize", params);
    lsp.notify("initialized", json!({}));
    (lsp, init["result"].clone())
}

fn open(lsp: &mut Lsp, uri: &str, language: &str, text: &str) {
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": language, "version": 1, "text": text } }),
    );
}

fn stats(lsp: &mut Lsp) -> u64 {
    lsp.request("opentide/__stats", Value::Null)["result"]["analyses"]
        .as_u64()
        .unwrap()
}

/// Messages until (and with) the response to `id`.
fn until_response(lsp: &mut Lsp, id: i64) -> Vec<Value> {
    let mut seen = Vec::new();
    loop {
        let message = lsp.read_any();
        let done = message["id"] == id && message.get("method").is_none();
        seen.push(message);
        if done {
            return seen;
        }
    }
}

fn send(lsp: &mut Lsp, id: i64, method: &str, params: Value) {
    lsp.write(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
}

/// Queue a batch: the batch that takes this request ends exactly `frames`
/// frames after it (`opentide/__hold`, debug builds). The server waits for
/// them however long the test takes to write them, and leaves what comes
/// after them to the next batch, so no timing window holds it (#2010).
fn hold(lsp: &mut Lsp, id: i64, frames: u64) {
    send(lsp, id, "opentide/__hold", json!({ "frames": frames }));
}

fn watch() -> Value {
    json!({ "workspace": { "didChangeWatchedFiles": { "dynamicRegistration": true } } })
}

#[test]
fn capabilities_say_what_the_server_does_and_who_hosts_it() {
    let (_lsp, init) = start(json!({ "capabilities": {} }));
    let caps = &init["capabilities"];
    assert_eq!(caps["positionEncoding"], "utf-16");
    assert!(caps.get("diagnosticProvider").is_none(), "{caps}");
    assert!(caps.get("workspace").is_none(), "{caps}");
    let kinds = caps["codeActionProvider"]["codeActionKinds"]
        .as_array()
        .unwrap();
    assert!(kinds.contains(&json!("source.fixAll.opentide")), "{caps}");
    assert!(caps["documentLinkProvider"].is_object());
    assert!(caps["codeLensProvider"].is_object());
    // #172: the binary alone has no host; it checks configuration natively
    // (UC-2.6), and generates the field catalogs and configuration schemas
    // from the models (#926).
    let opentide = &caps["experimental"]["opentide"];
    assert!(opentide["host"].is_null(), "{opentide}");
    assert_eq!(opentide["catalog"], "models");
    assert_eq!(opentide["configurationChecks"], true);
    assert_eq!(opentide["configurationSchemas"], true);
    assert_eq!(opentide["engine"], init["serverInfo"]["version"]);

    let (_lsp, init) =
        start(json!({ "capabilities": { "workspace": { "workspaceFolders": true } } }));
    assert_eq!(
        init["capabilities"]["workspace"]["workspaceFolders"]["supported"],
        true
    );
}

/// `--version --json` prints what `initialize` reports, without a session.
#[test]
fn version_json_matches_initialize() {
    let out = std::process::Command::new(bin())
        .args(["--version", "--json"])
        .output()
        .unwrap();
    assert!(out.status.success());
    let info: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(info["host"].is_null(), "{info}");
    assert_eq!(info["catalog"], "models");
    assert_eq!(info["engine"], env!("CARGO_PKG_VERSION"));
}

#[test]
fn params_of_the_wrong_shape_are_invalid_params() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let reply = lsp.request("textDocument/hover", json!([1, 2]));
    assert_eq!(reply["error"]["code"], -32602, "{reply}");
    let reply = lsp.request("textDocument/hover", json!({ "textDocument": {} }));
    assert_eq!(reply["error"]["code"], -32602, "{reply}");
    assert!(lsp.request("shutdown", Value::Null)["error"].is_null());
}

/// P1.3: one analysis per document state, shared by every request. The
/// client watches files, so an analysis outlives its batch.
#[test]
fn one_analysis_serves_every_request_on_a_document_state() {
    let scratch = workspace("one-analysis", true);
    let uri = file_uri(&scratch.0.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(&scratch.0) }));
    open(&mut lsp, &uri, "opentide-yaml", &fixture(RULE));
    published_for(&mut lsp, &uri);
    let after_open = stats(&mut lsp);
    let document = json!({ "textDocument": { "uri": uri } });
    let range =
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 99, "character": 0 } });
    lsp.request("textDocument/semanticTokens/full", document.clone());
    lsp.request(
        "textDocument/codeAction",
        json!({ "textDocument": { "uri": uri }, "range": range, "context": { "diagnostics": [] } }),
    );
    lsp.request("textDocument/documentSymbol", document.clone());
    lsp.request(
        "textDocument/inlayHint",
        json!({ "textDocument": { "uri": uri }, "range": range }),
    );
    lsp.request("textDocument/documentLink", document.clone());
    lsp.request("textDocument/codeLens", document);
    assert_eq!(stats(&mut lsp), after_open);
    // An edit is a new state: one more analysis.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri }, "contentChanges": [{ "text": fixture(RULE) }] }),
    );
    published_for(&mut lsp, &uri);
    assert_eq!(stats(&mut lsp), after_open + 1);
}

/// P1.4: what arrives while a request is handled is one batch. Twenty
/// queued edits are analysed and published once.
#[test]
fn queued_edits_are_analysed_and_published_once() {
    let (mut lsp, _) = start(json!({ "capabilities": watch() }));
    let uri = "file:///tmp/batch.kql";
    open(&mut lsp, uri, "kql", "SecurityEvent | take 1");
    published_for(&mut lsp, uri);
    let before = stats(&mut lsp);
    hold(&mut lsp, 900, 21);
    for n in 0..20 {
        lsp.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri }, "contentChanges": [{ "text": format!("SecurityEvent | take {n}") }] }),
        );
    }
    send(&mut lsp, 901, "opentide/__stats", Value::Null);
    let seen = until_response(&mut lsp, 901);
    let publishes = seen
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .count();
    let analyses = seen.last().unwrap()["result"]["analyses"].as_u64().unwrap();
    // The stats request is in the batch too: it ran before the publish.
    assert_eq!(analyses, before, "{seen:#?}");
    assert_eq!(stats(&mut lsp), before + 1);
    assert!(publishes <= 1, "{seen:#?}");
}

/// P1.4: a request the batch cancels is `RequestCanceled`; one about a
/// document the batch edits after it is `ContentModified`.
#[test]
fn cancelled_and_outdated_requests_are_answered_so() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/cancel.kql";
    open(&mut lsp, uri, "kql", "SecurityEvent | take 1");
    published_for(&mut lsp, uri);
    hold(&mut lsp, 800, 5);
    send(
        &mut lsp,
        801,
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 0, "character": 2 } }),
    );
    lsp.notify("$/cancelRequest", json!({ "id": 801 }));
    send(
        &mut lsp,
        802,
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri }, "contentChanges": [{ "text": "SecurityEvent | take 2" }] }),
    );
    send(
        &mut lsp,
        803,
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let seen = until_response(&mut lsp, 803);
    let reply = |id: i64| seen.iter().find(|m| m["id"] == id).unwrap().clone();
    assert_eq!(reply(801)["error"]["code"], -32800, "{seen:#?}");
    assert_eq!(reply(802)["error"]["code"], -32801, "{seen:#?}");
    assert!(reply(803)["result"]["data"].is_array(), "{seen:#?}");
}

/// P1.6: a change beyond one document asks the client to refresh what it
/// shows, when it can.
#[test]
fn a_visibility_edit_asks_the_client_to_refresh() {
    let scratch = Scratch::new("refresh");
    let capabilities = json!({ "workspace": {
        "semanticTokens": { "refreshSupport": true },
        "inlayHint": { "refreshSupport": true },
        "codeLens": { "refreshSupport": true }
    } });
    let (mut lsp, _) =
        start(json!({ "capabilities": capabilities, "rootUri": file_uri(&scratch.0) }));
    let visibility = file_uri(&scratch.0.join(".opentide/configurations/visibility.toml"));
    open(&mut lsp, &visibility, "toml", "");
    send(&mut lsp, 700, "shutdown", Value::Null);
    let seen = until_response(&mut lsp, 700);
    let methods: Vec<&str> = seen.iter().filter_map(|m| m["method"].as_str()).collect();
    for refresh in [
        "workspace/semanticTokens/refresh",
        "workspace/inlayHint/refresh",
        "workspace/codeLens/refresh",
    ] {
        assert!(methods.contains(&refresh), "{methods:?}");
    }

    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(&scratch.0) }));
    open(&mut lsp, &visibility, "toml", "");
    send(&mut lsp, 700, "shutdown", Value::Null);
    let seen = until_response(&mut lsp, 700);
    assert!(
        !seen.iter().any(|m| m["method"]
            .as_str()
            .is_some_and(|m| m.ends_with("/refresh"))),
        "{seen:#?}"
    );
}

fn codes_for(lsp: &mut Lsp, uri: &str, text: &str) -> Vec<String> {
    open(lsp, uri, "opentide-yaml", text);
    codes_of(&published_for(lsp, uri))
}

/// P2.1: a client that sends only `workspaceFolders` gets each folder's
/// index, and folders do not see each other's objects.
#[test]
fn workspace_folders_each_have_their_own_index() {
    let with = workspace("folder-with", true);
    let without = workspace("folder-without", false);
    let folder = |s: &Scratch, name: &str| json!({ "uri": file_uri(&s.0), "name": name });
    let (mut lsp, _) = start(json!({
        "capabilities": { "workspace": { "workspaceFolders": true } },
        "workspaceFolders": [folder(&with, "with"), folder(&without, "without")]
    }));
    let rule = fixture(RULE);
    let in_with = file_uri(&with.0.join("objects/rules/rule-1.0.yaml"));
    let in_without = file_uri(&without.0.join("objects/rules/rule-1.0.yaml"));
    let codes = codes_for(&mut lsp, &in_with, &rule);
    assert!(!codes.contains(&"invalid_ref".to_string()), "{codes:?}");
    // The same rule in the other folder: no objective there, and the first
    // folder's copy is not a duplicate.
    let codes = codes_for(&mut lsp, &in_without, &rule);
    assert!(codes.contains(&"invalid_ref".to_string()), "{codes:?}");
    assert!(!codes.contains(&"duplicate_id".to_string()), "{codes:?}");

    // A folder added later is a root too.
    let (mut lsp, _) = start(json!({
        "capabilities": { "workspace": { "workspaceFolders": true } },
        "workspaceFolders": [folder(&without, "without")]
    }));
    lsp.notify(
        "workspace/didChangeWorkspaceFolders",
        json!({ "event": { "added": [folder(&with, "with")], "removed": [] } }),
    );
    let codes = codes_for(&mut lsp, &in_with, &rule);
    assert!(!codes.contains(&"invalid_ref".to_string()), "{codes:?}");
}

/// P2.2: the server watches what the analysis reads, and a referenced
/// objective deleted on disk is an `invalid_ref` without an edit.
#[test]
fn files_changed_on_disk_reach_the_open_documents() {
    let scratch = workspace("watched", true);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": watch(), "rootUri": file_uri(root) }),
    );
    lsp.notify("initialized", json!({}));
    let register = lsp.read();
    assert_eq!(
        register["method"], "client/registerCapability",
        "{register}"
    );
    let globs: Vec<&str> = register["params"]["registrations"][0]["registerOptions"]["watchers"]
        .as_array()
        .unwrap()
        .iter()
        .map(|w| w["globPattern"].as_str().unwrap())
        .collect();
    assert_eq!(
        globs,
        [
            "**/objects",
            "**/objects/**",
            "**/.opentide/configurations/**/*.toml",
            "**/.opentide/states/deployment/**",
            "**/.opentide/states",
            "**/.opentide/states/deployment",
            "**/.opentide/states/sysdig-falco/**",
            "**/.opentide/states/sysdig-falco",
            "**/.opentide/catalogs/sysdig/**",
            "**/.opentide/catalogs",
            "**/.opentide/catalogs/sysdig",
        ]
    );
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let codes = codes_for(&mut lsp, &rule_uri, &fixture(RULE));
    assert!(!codes.contains(&"invalid_ref".to_string()), "{codes:?}");

    let objective = root.join("objects/objectives/objective-1.0.yaml");
    std::fs::remove_file(&objective).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&objective), "type": 3 }] }),
    );
    let codes = codes_of(&published_for(&mut lsp, &rule_uri));
    assert!(codes.contains(&"invalid_ref".to_string()), "{codes:?}");

    // A configuration file changed on disk re-checks it too.
    let changed = root.join(".opentide/configurations/platforms/sentinel.toml");
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&changed), "type": 2 }] }),
    );
    published_for(&mut lsp, &rule_uri);
}

fn loading(lsp: &mut Lsp) -> (u64, u64) {
    let stats = lsp.request("opentide/__stats", Value::Null)["result"]["workspace"].clone();
    (
        stats["parses"].as_u64().unwrap(),
        stats["configResolutions"].as_u64().unwrap(),
    )
}

/// UC-2.6: the root's workspace is loaded once; an edit, a file a watcher
/// reports and a configuration file reach it through its invalidation API,
/// each re-reading only what it names, and the findings follow.
#[test]
fn edits_and_watched_files_invalidate_only_what_they_name() {
    let scratch = workspace("invalidation", true);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let rule = fixture(RULE);
    let codes = codes_for(&mut lsp, &rule_uri, &rule);
    assert!(!codes.contains(&"vocab_unknown".to_string()), "{codes:?}");
    // The two object files, read once; the configuration resolved once.
    assert_eq!(loading(&mut lsp), (2, 1));

    // An edit re-reads that buffer alone, and validate reports on it.
    let edited = rule.replacen("tlp: clear", "tlp: clearr", 1);
    assert_ne!(edited, rule);
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": rule_uri, "version": 2 },
                "contentChanges": [{ "text": edited }] }),
    );
    let diagnostics = published_for(&mut lsp, &rule_uri);
    let tlp = diagnostics
        .iter()
        .find(|d| d["code"] == "vocab_unknown")
        .unwrap_or_else(|| panic!("{diagnostics:#?}"));
    assert_eq!(tlp["data"]["field_path"], json!(["metadata", "tlp"]));
    assert_eq!(tlp["data"]["suggestion"], "clear", "{tlp}");
    assert_eq!(loading(&mut lsp), (3, 1));

    // The objective changes on disk: that file alone is read again.
    let objective = root.join("objects/objectives/objective-1.0.yaml");
    let text = std::fs::read_to_string(&objective).unwrap();
    std::fs::write(&objective, format!("{text}\n")).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&objective), "type": 2 }] }),
    );
    published_for(&mut lsp, &rule_uri);
    assert_eq!(loading(&mut lsp), (4, 1));

    // A configuration file: resolved again, no object re-read.
    let platforms = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel.toml"),
        "[platform]\nenabled = true\n",
    )
    .unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&platforms.join("sentinel.toml")), "type": 1 }] }),
    );
    published_for(&mut lsp, &rule_uri);
    assert_eq!(loading(&mut lsp), (4, 2));
}

fn editor_indexed(lsp: &mut Lsp) -> u64 {
    lsp.request("opentide/__stats", Value::Null)["result"]["editorIndexed"]
        .as_u64()
        .unwrap()
}

/// #914: the first diagnostics of a Tide object that cannot read the other
/// objects (no Elastic block) do not wait for the editor's index of the
/// root: it is built on the first request that reads it, every file then,
/// from the parse the workspace made of each for `validate` (#926): no file
/// is parsed a second time.
#[test]
fn the_first_diagnostics_do_not_build_the_editor_index() {
    let scratch = workspace("lazy-index", true);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let rule = fixture(RULE);
    assert!(!rule.contains("elastic"));
    let codes = codes_for(&mut lsp, &rule_uri, &rule);
    // validate checked it against the objective on disk.
    assert!(!codes.contains(&"invalid_ref".to_string()), "{codes:?}");
    assert_eq!(editor_indexed(&mut lsp), 0);

    let symbols = lsp.request("workspace/symbol", json!({ "query": "Credential" }));
    let names: Vec<&str> = symbols["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|s| s["name"].as_str())
        .collect();
    assert_eq!(names, ["Credential Access Objective"], "{symbols}");
    assert_eq!(editor_indexed(&mut lsp), 2);
    let parsed = lsp.request("opentide/__stats", Value::Null)["result"]["editorParsed"].clone();
    assert_eq!(parsed, 0, "the index read the workspace's parses");
}

/// #821 (UC-2.6): an Elastic rule's advisories are not the editor's. The
/// language server publishes `validate`'s findings, and the Elastic block's
/// advisories are `opentide lint`'s, so a technique the rule inherits
/// through `detection_model` that is not Enterprise ATT&CK
/// (`technique_not_enterprise`, which lint reports:
/// `lint_reports_every_elastic_block_advisory`) is not published, and the
/// editor's index is not read for the first diagnostics.
#[test]
fn an_elastic_rule_publishes_no_advisory_of_its_own() {
    let scratch = workspace("lazy-index-elastic", false);
    let root = &scratch.0;
    let objective = fixture(OBJECTIVE).replacen(
        "  threats:\n",
        "  mitre_attack:\n    - T1626\n  threats:\n",
        1,
    );
    assert_ne!(objective, fixture(OBJECTIVE));
    std::fs::write(
        root.join("objects/objectives/objective-1.0.yaml"),
        objective,
    )
    .unwrap();
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let rule = format!(
        "{}  elastic:\n    type: query\n    query: x\n",
        fixture(RULE)
    );
    open(&mut lsp, &rule_uri, "opentide-yaml", &rule);
    let diagnostics = published_for(&mut lsp, &rule_uri);
    assert!(
        !diagnostics
            .iter()
            .any(|d| d["code"] == "technique_not_enterprise"),
        "{diagnostics:#?}"
    );
    assert_eq!(editor_indexed(&mut lsp), 0);
}

/// #1982: the editor publishes `validate`'s schema finding on an Elastic
/// lookback too long to deploy, placed at the value; the largest one the
/// bound allows is not flagged.
#[test]
fn an_elastic_lookback_past_the_deployable_bound_is_flagged_in_the_editor() {
    let scratch = workspace("elastic-duration-bound", false);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let rule = |lookback: &str| {
        format!(
            "{}  elastic:\n    status: STAGING\n    type: query\n    query: 'process.name: \"é\"'\n    \
             scheduling:\n      interval: 5m\n      lookback: {lookback}\n",
            fixture(RULE)
        )
    };
    let bounded = |diagnostics: &[Value]| {
        diagnostics
            .iter()
            .filter(|d| {
                d["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("longer than a rule can be deployed"))
            })
            .count()
    };
    let huge = "9".repeat(40) + "s";
    open(&mut lsp, &rule_uri, "opentide-yaml", &rule(&huge));
    let diagnostics = published_for(&mut lsp, &rule_uri);
    assert_eq!(bounded(&diagnostics), 1, "{diagnostics:#?}");

    let scratch = workspace("elastic-duration-at-bound", false);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    open(
        &mut lsp,
        &rule_uri,
        "opentide-yaml",
        &rule("9223372036854775807s"),
    );
    let diagnostics = published_for(&mut lsp, &rule_uri);
    assert_eq!(bounded(&diagnostics), 0, "{diagnostics:#?}");
}

/// #821 (UC-2.6): no object of the root is indexed by the editor for an
/// Elastic rule's first diagnostics, now that the platform-block advisories
/// that looked up the objects it inherits from are `lint`'s alone. The index
/// is still built, every file at once, on the first request that reads it.
#[test]
fn an_elastic_rule_indexes_nothing_of_the_root_for_its_diagnostics() {
    let scratch = workspace("scoped-index-elastic", true);
    let root = &scratch.0;
    let threats = root.join("objects/threats");
    std::fs::create_dir_all(&threats).unwrap();
    let threat = fixture(THREAT).replacen("    - T1059\n", "    - T1626\n", 1);
    assert_ne!(threat, fixture(THREAT));
    std::fs::write(threats.join("threat-1.0.yaml"), threat).unwrap();
    // Objects that name neither the objective nor its threat.
    for i in 0..4 {
        let other = fixture(THREAT)
            .replacen(
                "00000000-0000-4000-8001-000000000001",
                &format!("00000000-0000-4000-8001-00000000010{i}"),
                1,
            )
            .replacen("Simulated Actor", &format!("Other Actor {i}"), 1);
        std::fs::write(threats.join(format!("other-{i}.yaml")), other).unwrap();
    }
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let rule = format!(
        "{}  elastic:\n    type: query\n    query: x\n",
        fixture(RULE)
    );
    open(&mut lsp, &rule_uri, "opentide-yaml", &rule);
    published_for(&mut lsp, &rule_uri);
    assert_eq!(editor_indexed(&mut lsp), 0);

    // A request that reads the whole index indexes every object.
    let symbols = lsp.request("workspace/symbol", json!({ "query": "Other Actor" }));
    assert_eq!(symbols["result"].as_array().unwrap().len(), 4, "{symbols}");
    assert_eq!(editor_indexed(&mut lsp), 7);
}

/// #914: the root's workspace starts loading when the folder is known,
/// before a document is opened; a buffer opened meanwhile is what
/// `validate` checks, whether it holds what the disk does or not.
#[test]
fn a_buffer_opened_while_the_workspace_loads_is_checked() {
    let scratch = workspace("prefetch", true);
    let root = &scratch.0;
    let path = root.join("objects/rules/rule-1.0.yaml");
    let rule = fixture(RULE);
    let broken = rule.replacen("tlp: clear", "tlp: clearr", 1);
    assert_ne!(broken, rule);
    // On disk the rule is broken; the editor's buffer is not.
    std::fs::write(&path, &broken).unwrap();
    let rule_uri = file_uri(&path);
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let codes = codes_for(&mut lsp, &rule_uri, &rule);
    assert!(!codes.contains(&"vocab_unknown".to_string()), "{codes:?}");
    // Loaded once, and the buffer parsed again for what it changed.
    assert_eq!(loading(&mut lsp), (3, 1));

    // The other way round: the disk is fine, the buffer is not.
    std::fs::write(&path, &rule).unwrap();
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let codes = codes_for(&mut lsp, &rule_uri, &broken);
    assert!(codes.contains(&"vocab_unknown".to_string()), "{codes:?}");
}

/// P2.3: a code's documentation, a `Deprecated` tag and the other file of a
/// `duplicate_id`, each for a client that reads it.
#[test]
fn diagnostics_carry_what_the_client_reads() {
    let scratch = workspace("rich", false);
    let root = &scratch.0;
    // A second file with the rule's UUID.
    std::fs::write(root.join("objects/rules/copy.yaml"), fixture(RULE)).unwrap();
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    // `deprecated_field` is validate's, and no bundled field is deprecated
    // (opentide#745): a deprecated KQL function exercises the tag.
    let legacy = "SecurityEvent | summarize argmax(TimeGenerated, Account)\n";
    let legacy_uri = file_uri(&root.join("queries/legacy.kql"));
    let rich = json!({ "textDocument": { "publishDiagnostics": {
        "codeDescriptionSupport": true,
        "tagSupport": { "valueSet": [1, 2] },
        "relatedInformation": true
    } } });
    let (mut lsp, _) = start(json!({ "capabilities": rich, "rootUri": file_uri(root) }));
    open(&mut lsp, &rule_uri, "opentide-yaml", &fixture(RULE));
    let diagnostics = published_for(&mut lsp, &rule_uri);
    let duplicate = diagnostics
        .iter()
        .find(|d| d["code"] == "duplicate_id")
        .unwrap_or_else(|| panic!("{diagnostics:#?}"));
    assert_eq!(
        duplicate["codeDescription"]["href"],
        "https://opentide.org/docs/cli/diagnostics/#duplicate_id"
    );
    let related = duplicate["relatedInformation"].as_array().unwrap();
    assert_eq!(related.len(), 1, "{duplicate}");
    assert!(
        related[0]["location"]["uri"]
            .as_str()
            .unwrap()
            .ends_with("objects/rules/copy.yaml"),
        "{duplicate}"
    );
    open(&mut lsp, &legacy_uri, "kql", legacy);
    let diagnostics = published_for(&mut lsp, &legacy_uri);
    let deprecated = diagnostics
        .iter()
        .find(|d| d["code"] == "kql_deprecated_function")
        .unwrap_or_else(|| panic!("{diagnostics:#?}"));
    assert_eq!(deprecated["tags"], json!([2]));
    // A lint has a page of its own.
    assert_eq!(
        deprecated["codeDescription"]["href"],
        "https://opentide.org/docs/cli/lint-rules/kql_deprecated_function/"
    );

    // A client that says nothing gets none of them.
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    open(&mut lsp, &rule_uri, "opentide-yaml", &fixture(RULE));
    for d in published_for(&mut lsp, &rule_uri) {
        for key in ["codeDescription", "relatedInformation", "tags"] {
            assert!(d.get(key).is_none(), "{d}");
        }
    }
}

/// A file that claims the duplicated UUID is named among the related
/// information even when it is indexed under another identifier (a
/// top-level `uuid` of its own).
#[test]
fn a_duplicate_claimed_under_another_identifier_is_related() {
    let scratch = workspace("related-claimed", false);
    let root = &scratch.0;
    let copy = fixture(RULE).replacen(
        "name: Sentinel KQL Rule\n",
        "name: Sentinel KQL Rule\nuuid: 00000000-0000-4000-8003-0000000000ff\n",
        1,
    );
    assert_ne!(copy, fixture(RULE));
    std::fs::write(root.join("objects/rules/copy.yaml"), copy).unwrap();
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let rich = json!({ "textDocument": { "publishDiagnostics": { "relatedInformation": true } } });
    let (mut lsp, _) = start(json!({ "capabilities": rich, "rootUri": file_uri(root) }));
    open(&mut lsp, &rule_uri, "opentide-yaml", &fixture(RULE));
    let diagnostics = published_for(&mut lsp, &rule_uri);
    let duplicate = diagnostics
        .iter()
        .find(|d| d["code"] == "duplicate_id")
        .unwrap_or_else(|| panic!("{diagnostics:#?}"));
    let related = duplicate["relatedInformation"]
        .as_array()
        .unwrap_or_else(|| panic!("{duplicate}"));
    assert_eq!(related.len(), 1, "{duplicate}");
    assert!(
        related[0]["location"]["uri"]
            .as_str()
            .unwrap()
            .ends_with("objects/rules/copy.yaml"),
        "{duplicate}"
    );
}

const TYPOS: &str = "SecurityEvent | wher EventID == 4688 | projct Account";

/// P2.4, P3.4: quick fixes name their diagnostic and are preferred;
/// `source.fixAll.opentide` applies every suggestion, and only when asked.
#[test]
fn code_actions_follow_the_context() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/typos.kql";
    open(&mut lsp, uri, "kql", TYPOS);
    let diagnostics = published_for(&mut lsp, uri);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:#?}");
    let whole =
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 60 } });
    let actions = |lsp: &mut Lsp, context: Value| {
        lsp.request(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri }, "range": whole, "context": context }),
        )["result"]
            .as_array()
            .unwrap()
            .clone()
    };

    // The client names one diagnostic: one fix, for it.
    let found = actions(&mut lsp, json!({ "diagnostics": [diagnostics[0]] }));
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0]["title"], "Apply suggestion: where");
    let edit = &found[0]["edit"]["changes"][uri][0];
    assert_eq!(edit["range"]["start"]["character"], 16, "{edit}");
    assert_eq!(edit["range"]["end"]["character"], 20, "{edit}");
    // The diagnostic itself still covers the stage (plan §3 invariant 3).
    assert!(
        diagnostics[0]["range"]["end"]["character"]
            .as_u64()
            .unwrap()
            > 20
    );
    assert_eq!(found[0]["isPreferred"], true);
    assert_eq!(found[0]["diagnostics"][0], diagnostics[0]);

    // No `only`: quick fixes, no source action.
    let found = actions(&mut lsp, json!({ "diagnostics": [] }));
    assert!(found.iter().all(|a| a["kind"] == "quickfix"), "{found:#?}");
    assert_eq!(found.len(), 2);

    // `source.fixAll`: one edit with both suggestions.
    let found = actions(
        &mut lsp,
        json!({ "diagnostics": [], "only": ["source.fixAll"] }),
    );
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0]["kind"], "source.fixAll.opentide");
    let edits = found[0]["edit"]["changes"][uri].as_array().unwrap();
    let texts: Vec<&str> = edits
        .iter()
        .map(|e| e["newText"].as_str().unwrap())
        .collect();
    assert_eq!(texts, ["where", "project"]);
    // Each replaces the operator's word, not its stage: the arguments stay (#887).
    let ranges: Vec<(u64, u64)> = edits
        .iter()
        .map(|e| {
            (
                e["range"]["start"]["character"].as_u64().unwrap(),
                e["range"]["end"]["character"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(ranges, [(16, 20), (39, 45)], "{edits:#?}");

    let found = actions(&mut lsp, json!({ "diagnostics": [], "only": ["quickfix"] }));
    assert!(found.iter().all(|a| a["kind"] == "quickfix"), "{found:#?}");
}

/// #2925: the embedded `not` quick fix writes `not`'s `n` as `\u006E`, on
/// `not` alone, so the value reads as the same text. It wrote the whole value
/// quoted over `not` (`message: can"cannot run" run`).
#[test]
fn the_embedded_not_quick_fix_replaces_the_value() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/embedded-not.kuery";
    let text = r"message: a\:b cannot run and x:1";
    open(&mut lsp, uri, "plaintext", text);
    let diagnostics = published_for(&mut lsp, uri);
    let finding = diagnostics
        .iter()
        .find(|d| d["code"] == "kuery_parse_error")
        .unwrap_or_else(|| panic!("{diagnostics:#?}"))
        .clone();
    let found = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": finding["range"],
            "context": { "diagnostics": [finding] },
        }),
    )["result"]
        .as_array()
        .unwrap()
        .clone();
    assert_eq!(found.len(), 1, "{found:#?}");
    let edit = &found[0]["edit"]["changes"][uri][0];
    let at =
        |key: &str| usize::try_from(edit["range"][key]["character"].as_u64().unwrap()).unwrap();
    let fixed = format!(
        "{}{}{}",
        &text[..at("start")],
        edit["newText"].as_str().unwrap(),
        &text[at("end")..]
    );
    assert_eq!(fixed, r"message: a\:b can\u006Eot run and x:1", "{edit}");
}

/// A Microsoft Defender rule whose block names a column its query does not
/// return, and whose query ends without a `project` (#1885).
const DEFENDER_RULE: &str = "name: Defender rule
configurations:
  microsoft_defender:
    query: |
      DeviceProcessEvents
      | where FileName =~ 'powershell.exe' // encoded
    entities:
      hosts:
        - device_id: DevicId
      accounts:
        - upn: AccountUpn
";

/// #1885: the Defender block's columns against its query's output, with a
/// quick fix for each: the column it most likely means, and the `| project`
/// appended after the query's last operator, on its line.
#[test]
fn defender_output_findings_have_quick_fixes() {
    let scratch = workspace("defender_output", false);
    let uri = file_uri(&scratch.0.join("objects/rules/defender.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(&scratch.0) }));
    open(&mut lsp, &uri, "opentide-yaml", DEFENDER_RULE);
    let diagnostics = published_for(&mut lsp, &uri);
    let find = |code: &str| {
        diagnostics
            .iter()
            .find(|d| d["code"] == code)
            .unwrap_or_else(|| panic!("{code}: {diagnostics:#?}"))
            .clone()
    };
    let column = find("microsoft_defender_column_not_in_output");
    assert_eq!(column["severity"], 1, "{column}");
    assert_eq!(
        column["range"]["start"],
        json!({ "line": 8, "character": 21 })
    );
    assert_eq!(
        column["range"]["end"],
        json!({ "line": 8, "character": 28 })
    );
    let unprojected = find("microsoft_defender_unprojected_output");
    // A note: it never fails `lint --strict`.
    assert_eq!(unprojected["severity"], 4, "{unprojected}");
    assert_eq!(
        unprojected["range"]["start"],
        json!({ "line": 5, "character": 8 })
    );
    assert_eq!(
        unprojected["range"]["end"],
        json!({ "line": 5, "character": 42 })
    );

    let actions = |lsp: &mut Lsp, diagnostic: &Value| {
        lsp.request(
            "textDocument/codeAction",
            json!({
                "textDocument": { "uri": uri },
                "range": diagnostic["range"],
                "context": { "diagnostics": [diagnostic] }
            }),
        )["result"]
            .as_array()
            .unwrap()
            .clone()
    };
    let found = actions(&mut lsp, &column);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0]["title"], "Apply suggestion: DeviceId");
    let edit = &found[0]["edit"]["changes"][&uri][0];
    assert_eq!(edit["range"], column["range"]);
    assert_eq!(edit["newText"], "DeviceId");

    let found = actions(&mut lsp, &unprojected);
    // A lint's finding can be allowed too; the error above is `validate`'s.
    assert_eq!(found.len(), 2, "{found:#?}");
    assert_eq!(
        found[1]["title"],
        "Allow microsoft_defender_unprojected_output with a comment"
    );
    let project = "| project Timestamp, DeviceId, ReportId, AccountUpn";
    assert_eq!(found[0]["title"], format!("Append {project}"));
    let edit = &found[0]["edit"]["changes"][&uri][0];
    // An insertion after the operator, before the line's comment.
    assert_eq!(edit["range"]["start"], unprojected["range"]["end"]);
    assert_eq!(edit["range"]["end"], unprojected["range"]["end"]);
    assert_eq!(edit["newText"], format!(" {project}"));

    // fixAll applies the column's suggestion, never the project.
    let all = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 12, "character": 0 } },
            "context": { "diagnostics": [], "only": ["source.fixAll.opentide"] }
        }),
    )["result"]
        .as_array()
        .unwrap()
        .clone();
    let edits = all
        .iter()
        .flat_map(|a| {
            a["edit"]["changes"][&uri]
                .as_array()
                .cloned()
                .unwrap_or_default()
        })
        .collect::<Vec<_>>();
    assert!(
        edits.iter().all(|e| !e["newText"]
            .as_str()
            .unwrap_or_default()
            .contains("project")),
        "{all:#?}"
    );
    assert!(edits.iter().any(|e| e["newText"] == "DeviceId"), "{all:#?}");
}

/// #887: an unknown SPL command's fix replaces the command, not its stage.
#[test]
fn an_spl_command_fix_keeps_the_stage_s_arguments() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/typo.spl";
    let text = "index=main | stast count by host";
    open(&mut lsp, uri, "spl", text);
    let diagnostics = published_for(&mut lsp, uri);
    let typo: Vec<&Value> = diagnostics
        .iter()
        .filter(|d| d["code"] == "spl_unknown_command")
        .collect();
    assert_eq!(typo.len(), 1, "{diagnostics:#?}");
    let found = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": typo[0]["range"],
            "context": { "diagnostics": [typo[0]] },
        }),
    )["result"]
        .as_array()
        .unwrap()
        .clone();
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0]["title"], "Apply suggestion: stats");
    let edit = &found[0]["edit"]["changes"][uri][0];
    assert_eq!(edit["newText"], "stats");
    assert_eq!(edit["range"]["start"]["character"], 13, "{edit}");
    assert_eq!(edit["range"]["end"]["character"], 18, "{edit}");
    // Applied, the edit keeps `count by host`.
    let start = usize::try_from(edit["range"]["start"]["character"].as_u64().unwrap()).unwrap();
    let end = usize::try_from(edit["range"]["end"]["character"].as_u64().unwrap()).unwrap();
    let fixed = format!("{}stats{}", &text[..start], &text[end..]);
    assert_eq!(fixed, "index=main | stats count by host");
}

/// P2.5: loads are logged, and a broken `visibility.toml` is shown once.
#[test]
fn a_broken_visibility_file_is_logged_and_shown_once() {
    let scratch = Scratch::new("broken-visibility");
    let configurations = scratch.0.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(configurations.join("visibility.toml"), "[[logsources]\n").unwrap();
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(&scratch.0) }));
    open(
        &mut lsp,
        "file:///tmp/a.kql",
        "kql",
        "SecurityEvent | take 1",
    );
    open(
        &mut lsp,
        "file:///tmp/b.kql",
        "kql",
        "SecurityEvent | take 1",
    );
    send(&mut lsp, 600, "shutdown", Value::Null);
    let seen = until_response(&mut lsp, 600);
    let shown: Vec<&Value> = seen
        .iter()
        .filter(|m| m["method"] == "window/showMessage")
        .collect();
    assert_eq!(shown.len(), 1, "{seen:#?}");
    assert_eq!(shown[0]["params"]["type"], 2);
    assert!(
        shown[0]["params"]["message"]
            .as_str()
            .unwrap()
            .contains("visibility.toml"),
        "{shown:?}"
    );
    assert!(
        seen.iter()
            .any(|m| m["method"] == "window/logMessage" && m["params"]["type"] == 2),
        "{seen:#?}"
    );
}

/// A hover on a finding adds the page of its lint, the text `opentide explain`
/// prints, below what the editor knows of the word.
#[test]
fn a_hover_on_a_lint_shows_its_page() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/lint-page.kql";
    let text = "SecurityEvent | summarize argmax(TimeGenerated, Account)\n";
    open(&mut lsp, uri, "kql", text);
    let diagnostics = published_for(&mut lsp, uri);
    let found = diagnostics
        .iter()
        .find(|d| d["code"] == "kql_deprecated_function")
        .unwrap_or_else(|| panic!("{diagnostics:#?}"));
    let mut hover = |position: Value| {
        lsp.request(
            "textDocument/hover",
            json!({ "textDocument": { "uri": uri }, "position": position }),
        )["result"]["contents"]["value"]
            .as_str()
            .unwrap_or_default()
            .to_owned()
    };
    let page = opentide_schema::configuration::pages::markdown("kql_deprecated_function").unwrap();
    for end in ["start", "end"] {
        let value = hover(found["range"][end].clone());
        assert_eq!(value.matches(page.trim_end()).count(), 1, "{end}: {value}");
    }
    let start = found["range"]["start"]["character"].as_u64().unwrap();
    for elsewhere in [start - 1, 3] {
        let value = hover(json!({ "line": 0, "character": elsewhere }));
        assert!(!value.contains("# kql_deprecated_function"), "{value}");
    }
    // The table keeps its documentation.
    assert!(!hover(json!({ "line": 0, "character": 3 })).is_empty());
}

/// P2.6: plain text for a client without Markdown, no list on a space in
/// YAML, versions on published diagnostics, and an outdated edit ignored.
#[test]
fn the_server_follows_what_the_client_can_do() {
    let caps = json!({ "textDocument": {
        "hover": { "contentFormat": ["plaintext"] },
        "publishDiagnostics": { "versionSupport": true }
    } });
    let (mut lsp, _) = start(json!({ "capabilities": caps }));
    let uri = "file:///tmp/plain.kql";
    open(
        &mut lsp,
        uri,
        "kql",
        "SecurityEvent | where EventID == 4688",
    );
    published_for(&mut lsp, uri);
    let hover = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 0, "character": 18 } }),
    );
    assert_eq!(hover["result"]["contents"]["kind"], "plaintext", "{hover}");
    assert!(
        !hover["result"]["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("**")
    );

    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 5 }, "contentChanges": [{ "text": TYPOS }] }),
    );
    loop {
        let message = lsp.read();
        if message["method"] == "textDocument/publishDiagnostics" {
            assert_eq!(message["params"]["version"], 5, "{message}");
            break;
        }
    }
    // Version 3 is older than the text the server has: dropped.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 3 }, "contentChanges": [{ "text": "SecurityEvent" }] }),
    );
    let fixes = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 60 } },
            "context": { "diagnostics": [] }
        }),
    );
    assert_eq!(fixes["result"].as_array().unwrap().len(), 2, "{fixes}");

    let yaml = "file:///tmp/objects/rules/space.yaml";
    open(
        &mut lsp,
        yaml,
        "opentide-yaml",
        "name: x\ndescription: a \n",
    );
    let space = |lsp: &mut Lsp, uri: &str, character: u32| {
        lsp.request(
            "textDocument/completion",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 0, "character": character },
                "context": { "triggerKind": 2, "triggerCharacter": " " }
            }),
        )
    };
    let in_yaml = space(&mut lsp, yaml, 6);
    assert!(in_yaml["result"].is_null(), "{in_yaml}");
    let kql = "file:///tmp/space.kql";
    open(&mut lsp, kql, "kql", "SecurityEvent | ");
    let in_kql = space(&mut lsp, kql, 16);
    assert!(!in_kql["result"].as_array().unwrap().is_empty(), "{in_kql}");
}

/// P3.1: a Tide object's symbols nest: sections, platform blocks, queries.
#[test]
fn tide_symbols_are_a_tree() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/objects/rules/tree.yaml";
    open(&mut lsp, uri, "opentide-yaml", &fixture(RULE));
    let symbols = lsp.request(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": uri } }),
    );
    let object = &symbols["result"][0];
    assert_eq!(
        object["detail"], "00000000-0000-4000-8003-000000000001",
        "{symbols}"
    );
    let configurations = object["children"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["name"] == "configurations")
        .unwrap_or_else(|| panic!("{symbols}"));
    let platform = &configurations["children"][0];
    assert!(platform["name"].is_string(), "{configurations}");
    assert_eq!(platform["children"][0]["kind"], 15, "{platform}");
}

/// P3.2, P3.3: links to ATT&CK and to referenced objects, and a lens on an
/// objective counting the rules that use it.
#[test]
fn links_and_lenses_come_from_the_index() {
    let scratch = workspace("links", true);
    let root = &scratch.0;
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let text = format!("{}\nreferences:\n  - T1059.001\n", fixture(RULE).trim_end());
    open(&mut lsp, &rule_uri, "opentide-yaml", &text);
    let links = lsp.request(
        "textDocument/documentLink",
        json!({ "textDocument": { "uri": rule_uri } }),
    );
    let targets: Vec<&str> = links["result"]
        .as_array()
        .unwrap()
        .iter()
        .map(|l| l["target"].as_str().unwrap())
        .collect();
    assert!(
        targets.contains(&"https://attack.mitre.org/techniques/T1059/001/"),
        "{targets:?}"
    );
    assert!(
        targets
            .iter()
            .any(|t| t.ends_with("objects/objectives/objective-1.0.yaml")),
        "{targets:?}"
    );

    let objective_uri = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    open(
        &mut lsp,
        &objective_uri,
        "opentide-yaml",
        &fixture(OBJECTIVE),
    );
    let lenses = lsp.request(
        "textDocument/codeLens",
        json!({ "textDocument": { "uri": objective_uri } }),
    );
    let lens = &lenses["result"][0];
    assert_eq!(
        lens["command"]["title"], "1 rule uses this objective",
        "{lenses}"
    );
    assert_eq!(lens["command"]["command"], "opentide.showReferences");
    assert_eq!(lens["command"]["arguments"][2][0]["uri"], rule_uri.as_str());
}

/// lint's file-name finding as a client sends it back with a code action
/// request: `filename_mismatch`, whose suggestion is the file name (KG-03;
/// the server reports it from `Workspace::editor_lint`, #926).
fn file_name_finding(text: &str, suggestion: &str) -> Value {
    let line = text.lines().position(|l| l.starts_with("name:")).unwrap();
    let name = text.lines().nth(line).unwrap();
    json!({
        "range": {
            "start": { "line": line, "character": 6 },
            "end": { "line": line, "character": name.len() }
        },
        "severity": 2,
        "code": "filename_mismatch",
        "source": "opentide",
        "message": "the file name is not the object's",
        "data": { "field_path": ["name"], "suggestion": suggestion }
    })
}

/// #926 (KG-03, KG-05): the editor shows lint's file name and metadata
/// findings, with `lint.toml`'s severities: `filename_mismatch`, which
/// suggests the file name the object's name gives and is renamed to it, and
/// `metadata_recommended`; a `lint.toml` that turns the checks off leaves
/// both out.
#[test]
fn lint_s_file_name_and_metadata_findings_are_published() {
    let scratch = workspace("lint-findings", true);
    let root = &scratch.0;
    let path = root.join("objects/rules/rule-1.0.yaml");
    let uri = file_uri(&path);
    let renaming = json!({ "workspace": { "workspaceEdit": {
        "documentChanges": true, "resourceOperations": ["create", "rename"]
    } } });
    let (mut lsp, _) = start(json!({ "capabilities": renaming, "rootUri": file_uri(root) }));
    open(&mut lsp, &uri, "opentide-yaml", &fixture(RULE));
    let published = published_for(&mut lsp, &uri);
    let found = |code: &str| {
        published
            .iter()
            .find(|d| d["code"] == code)
            .unwrap_or_else(|| panic!("no {code} in {published:#?}"))
            .clone()
    };
    let file_name = found("filename_mismatch");
    assert_eq!(file_name["severity"], 2, "{file_name}");
    assert_eq!(
        file_name["data"]["suggestion"], "sentinel-kql-rule.yaml",
        "{file_name}"
    );
    // No author, no organisation: lint's `info`.
    let metadata = found("metadata_recommended");
    assert_eq!(metadata["severity"], 4, "{metadata}");
    let actions = lsp.request(
        "textDocument/codeAction",
        json!({ "textDocument": { "uri": uri },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } },
                "context": { "diagnostics": [file_name] } }),
    );
    let titles: Vec<&str> = actions["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|a| a["title"].as_str())
        .collect();
    assert_eq!(
        titles,
        [
            "Rename the file to sentinel-kql-rule.yaml",
            "Allow filename_mismatch with a comment"
        ]
    );
    // The quick fix applies: its edit renames the file to the suggestion,
    // and the object under that name has no `filename_mismatch`.
    let rename = &actions["result"][0]["edit"]["documentChanges"][0];
    assert_eq!(rename["kind"], "rename", "{rename}");
    assert_eq!(rename["oldUri"], uri.as_str(), "{rename}");
    let renamed = root.join("objects/rules/sentinel-kql-rule.yaml");
    let renamed_uri = file_uri(&renamed);
    assert_eq!(rename["newUri"], renamed_uri.as_str(), "{rename}");
    std::fs::rename(&path, &renamed).unwrap();
    lsp.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    );
    let codes = codes_for(&mut lsp, &renamed_uri, &fixture(RULE));
    assert!(
        !codes.contains(&"filename_mismatch".to_string()),
        "{codes:?}"
    );
    drop(lsp);
    std::fs::rename(&renamed, &path).unwrap();

    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::fs::write(
        root.join(".opentide/configurations/lint.toml"),
        "[filenames]\nenabled = false\n\n[metadata]\nenabled = false\n",
    )
    .unwrap();
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    let codes = codes_for(&mut lsp, &uri, &fixture(RULE));
    assert!(
        !codes.contains(&"filename_mismatch".to_string()),
        "{codes:?}"
    );
    assert!(
        !codes.contains(&"metadata_recommended".to_string()),
        "{codes:?}"
    );
}

/// Whether a quick fix is the one that writes an allow comment (#5135).
fn is_allow(action: &Value) -> bool {
    let title = action["title"].as_str().unwrap_or_default();
    title.starts_with("Allow ") && title.ends_with(" with a comment")
}

/// #5135: an allow comment does in the editor what it does in `opentide lint`,
/// and the quick fix writes one, which the author ends with the reason.
#[test]
fn a_finding_is_allowed_with_a_comment_the_quick_fix_writes() {
    let scratch = workspace("allow-comment", true);
    let root = &scratch.0;
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    // A character of two UTF-16 units before the comment.
    let rule = fixture(RULE).replacen("Sentinel KQL Rule", "Sentinel KQL Rule 😀", 1);
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    open(&mut lsp, &uri, "opentide-yaml", &rule);
    let published = published_for(&mut lsp, &uri);
    let on = |published: &[Value], code: &str| {
        let found = published.iter().find(|d| d["code"] == code);
        found
            .unwrap_or_else(|| panic!("no {code} in {published:#?}"))
            .clone()
    };
    let action = |lsp: &mut Lsp, found: &Value| {
        let answer = lsp.request(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri }, "range": found["range"],
                    "context": { "diagnostics": [found] } }),
        );
        let actions = answer["result"].as_array().unwrap().clone();
        actions.into_iter().find(is_allow)
    };
    let named = on(&published, "filename_mismatch");
    let fix = action(&mut lsp, &named).unwrap();
    assert_eq!(fix["title"], "Allow filename_mismatch with a comment");
    assert_eq!(fix["kind"], "quickfix");
    assert_eq!(fix["diagnostics"][0], named);
    // The author has to end it: no client applies it unasked.
    assert_eq!(fix.get("isPreferred"), None);
    let edit = &fix["edit"]["changes"][&uri][0];
    let line = rule.lines().next().unwrap();
    let end = json!({ "line": 0, "character": line.encode_utf16().count() });
    assert_eq!(edit["range"], json!({ "start": end, "end": end }));
    let comment = "  # opentide:allow filename_mismatch -- ";
    assert_eq!(edit["newText"], comment);

    let mut version = 1;
    let mut change = |lsp: &mut Lsp, text: &str| {
        version += 1;
        lsp.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri, "version": version },
                    "contentChanges": [{ "text": text }] }),
        );
        published_for(lsp, &uri)
    };
    // Without a reason the finding stays, and the comment is one too, which no
    // comment allows. The line names the code: there is nothing to add.
    let unfinished = rule.replacen(line, &format!("{line}{comment}"), 1);
    let published = change(&mut lsp, &unfinished);
    let missing = on(&published, "allow_reason_missing");
    assert_eq!(missing["severity"], 2);
    assert_eq!(
        missing["range"]["start"]["character"],
        line.encode_utf16().count() + 2
    );
    assert_eq!(action(&mut lsp, &missing), None);
    let named = on(&published, "filename_mismatch");
    assert_eq!(action(&mut lsp, &named), None);

    let allowed = rule.replacen(line, &format!("{line}{comment}the wiki links to it"), 1);
    let codes = codes_of(&change(&mut lsp, &allowed));
    for gone in ["filename_mismatch", "allow_reason_missing", "allow_unused"] {
        assert!(!codes.contains(&gone.to_owned()), "{gone}: {codes:?}");
    }

    // Two findings of one line are two codes of one comment.
    let two = rule.replacen(
        line,
        &format!("{line}  # opentide:allow name_missing -- the wiki links to it"),
        1,
    );
    let named = on(&change(&mut lsp, &two), "filename_mismatch");
    let fix = action(&mut lsp, &named).unwrap();
    let named_already = format!("{line}  # opentide:allow name_missing");
    assert_eq!(
        fix["edit"]["changes"][&uri][0]["range"]["start"]["character"],
        named_already.encode_utf16().count()
    );
    assert_eq!(
        fix["edit"]["changes"][&uri][0]["newText"],
        ", filename_mismatch"
    );
}

/// A file outside every folder the editor opened follows the `lint.toml` of the
/// workspace its `objects/` is in; one that does not parse is offered no comment.
#[test]
fn a_comment_is_offered_as_the_lint_toml_around_a_loose_file_says() {
    let elsewhere = workspace("allow-comment-elsewhere", false);
    let scratch = workspace("allow-comment-loose", false);
    let root = &scratch.0;
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let offered = |text: &str| {
        let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(&elsewhere.0) }));
        open(&mut lsp, &uri, "opentide-yaml", text);
        let published = published_for(&mut lsp, &uri);
        assert!(!published.is_empty());
        let answer = lsp.request(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri },
                    "range": { "start": { "line": 0, "character": 0 },
                               "end": { "line": 999, "character": 0 } },
                    "context": { "diagnostics": published } }),
        );
        let actions = answer["result"].as_array().unwrap().iter();
        actions
            .filter(|action| is_allow(action))
            .map(|action| action["title"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    let named = "Allow filename_mismatch with a comment".to_owned();
    let rule = fixture(RULE);
    assert!(offered(&rule).contains(&named));
    assert_eq!(offered("name: [unclosed\n"), Vec::<String>::new());
    std::fs::write(
        root.join(".opentide/configurations/lint.toml"),
        "[[overrides]]\nname = \"names\"\nconditions = { kinds = [\"rule\"] }\n\
         codes = { filename_mismatch = \"warning\" }\nallow = false\n",
    )
    .unwrap();
    let refused = offered(&rule);
    assert!(!refused.contains(&named), "{refused:?}");
    // Raised to an error, it is a lint all the same.
    std::fs::write(
        root.join(".opentide/configurations/lint.toml"),
        "[codes]\nfilename_mismatch = \"error\"\n",
    )
    .unwrap();
    assert!(offered(&rule).contains(&named));
}

/// A query of its own has no YAML to hold a comment.
#[test]
fn no_comment_is_offered_in_a_query_file() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///allow-comment.kql";
    open(&mut lsp, uri, "kql", "search \"HOST-0042\"\n");
    let published = published_for(&mut lsp, uri);
    assert!(codes_of(&published).contains(&"kql_unscoped_search".to_owned()));
    let answer = lsp.request(
        "textDocument/codeAction",
        json!({ "textDocument": { "uri": uri }, "range": published[0]["range"],
                "context": { "diagnostics": published } }),
    );
    let actions = answer["result"].as_array().cloned().unwrap_or_default();
    assert!(!actions.iter().any(is_allow), "{actions:?}");
}

/// `allow = false` in `lint.toml`: the editor offers no comment, and one that is
/// there does nothing. Nor is one offered for an error of `validate`.
#[test]
fn no_comment_is_offered_where_none_is_accepted() {
    let scratch = workspace("allow-comment-refused", false);
    let root = &scratch.0;
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::fs::write(
        root.join(".opentide/configurations/lint.toml"),
        "[[overrides]]\nname = \"names\"\nconditions = { kinds = [\"rule\"] }\n\
         codes = { filename_mismatch = \"error\" }\nallow = false\n",
    )
    .unwrap();
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    let rule = fixture(RULE).replacen(
        "name: Sentinel KQL Rule",
        "name: Sentinel KQL Rule  # opentide:allow filename_mismatch -- why",
        1,
    );
    open(&mut lsp, &uri, "opentide-yaml", &rule);
    let published = published_for(&mut lsp, &uri);
    let codes = codes_of(&published);
    assert!(codes.contains(&"filename_mismatch".to_owned()), "{codes:?}");
    assert!(codes.contains(&"invalid_ref".to_owned()), "{codes:?}");
    // Asked for the whole file, by range alone.
    let answer = lsp.request(
        "textDocument/codeAction",
        json!({ "textDocument": { "uri": uri },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 400, "character": 0 } },
                "context": { "diagnostics": [] } }),
    );
    let titles: Vec<&str> = answer["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|action| action["title"].as_str())
        .filter(|title| title.starts_with("Allow "))
        .collect();
    assert!(
        titles
            .iter()
            .all(|title| !title.contains("filename_mismatch") && !title.contains("invalid_ref")),
        "{titles:?}"
    );
    assert!(
        titles.contains(&"Allow metadata_recommended with a comment"),
        "{titles:?} in {codes:?}"
    );
}

/// opentide 0.28.1 (#1028, language-server #250): a missing optional field
/// is information. A rule without `response` gets lint's
/// `recommended_field_missing` as an Information diagnostic (severity 3,
/// not a warning), at the top of the file; `[recommended] enabled = false` leaves
/// it out, and a rule with both fields has none.
#[test]
fn a_missing_recommended_field_is_a_hint() {
    let scratch = workspace("recommended-field", true);
    let root = &scratch.0;
    let path = root.join("objects/rules/rule-1.0.yaml");
    let full = fixture(RULE);
    let start_at = full.find("\nresponse:").unwrap() + 1;
    let end_at = full.find("\nconfigurations:").unwrap() + 1;
    let text = format!("{}{}", &full[..start_at], &full[end_at..]);
    std::fs::write(&path, &text).unwrap();
    let uri = file_uri(&path);
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    open(&mut lsp, &uri, "opentide-yaml", &text);
    let published = published_for(&mut lsp, &uri);
    let found: Vec<&Value> = published
        .iter()
        .filter(|d| d["code"] == "recommended_field_missing")
        .collect();
    assert_eq!(found.len(), 1, "{published:#?}");
    assert_eq!(found[0]["severity"], 4, "{}", found[0]);
    assert_eq!(found[0]["range"]["start"]["line"], 0, "{}", found[0]);
    assert!(
        found[0]["message"]
            .as_str()
            .unwrap()
            .contains("Recommended field missing: response"),
        "{}",
        found[0]
    );
    drop(lsp);

    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::fs::write(
        root.join(".opentide/configurations/lint.toml"),
        "[recommended]\nenabled = false\n",
    )
    .unwrap();
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    let codes = codes_for(&mut lsp, &uri, &text);
    assert!(
        !codes.contains(&"recommended_field_missing".to_string()),
        "{codes:?}"
    );
    drop(lsp);
    std::fs::write(&path, &full).unwrap();
    std::fs::remove_file(root.join(".opentide/configurations/lint.toml")).unwrap();
    let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
    let codes = codes_for(&mut lsp, &uri, &full);
    assert!(
        !codes.contains(&"recommended_field_missing".to_string()),
        "{codes:?}"
    );
}

/// #219: a file-name rename is offered only where it can land: not
/// for an unsaved `untitled:` buffer, which has no file to rename, and not
/// onto a path another open document already has.
#[test]
fn a_file_name_rename_lands_only_on_a_free_name() {
    let scratch = Scratch::new("filename-slug-no-rename");
    let path = scratch.0.join("objects/rules/not-the-slug.yaml");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let text = fixture(RULE);
    std::fs::write(&path, &text).unwrap();
    let uri = file_uri(&path);
    let whole =
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 200, "character": 0 } });
    let renaming = json!({ "workspace": { "workspaceEdit": {
        "documentChanges": true, "resourceOperations": ["create", "rename"]
    } } });
    let (mut lsp, _) = start(json!({ "capabilities": renaming, "rootUri": file_uri(&scratch.0) }));
    open(&mut lsp, &uri, "opentide-yaml", &text);
    published_for(&mut lsp, &uri);
    let suggestion = "process-creation.yaml".to_string();
    let slug = file_name_finding(&text, &suggestion);
    let actions = |lsp: &mut Lsp, uri: &str| {
        lsp.request(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri }, "range": whole, "context": { "diagnostics": [slug] } }),
        )["result"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|action| !is_allow(action))
            .cloned()
            .collect::<Vec<Value>>()
    };
    assert_eq!(actions(&mut lsp, &uri).len(), 1);

    // An unsaved buffer: nothing to rename.
    let untitled = "untitled:Untitled-1";
    open(&mut lsp, untitled, "opentide-yaml", &text);
    let found = actions(&mut lsp, untitled);
    assert!(found.is_empty(), "{found:#?}");

    // Another open document has the target path, not yet on disk.
    let taken = file_uri(&path.with_file_name(&suggestion));
    open(&mut lsp, &taken, "opentide-yaml", &text);
    let found = actions(&mut lsp, &uri);
    assert!(found.is_empty(), "{found:#?}");
}

/// P3.6: closed files are checked too, for a client that pulls.
#[test]
fn workspace_diagnostics_cover_closed_files() {
    let scratch = workspace("workspace-diagnostics", false);
    let capabilities = json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true } }
    });
    let (mut lsp, init) =
        start(json!({ "capabilities": capabilities, "rootUri": file_uri(&scratch.0) }));
    assert_eq!(
        init["capabilities"]["diagnosticProvider"]["workspaceDiagnostics"],
        true
    );
    let report = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let items = report["result"]["items"].as_array().unwrap();
    assert_eq!(items.len(), 1, "{report}");
    let rule = &items[0];
    assert!(rule["uri"].as_str().unwrap().ends_with("rule-1.0.yaml"));
    assert_eq!(rule["kind"], "full");
    let codes = codes_of(rule["items"].as_array().unwrap());
    assert!(codes.contains(&"invalid_ref".to_string()), "{codes:?}");
    // Asked again with its id: unchanged.
    let again = lsp.request(
        "workspace/diagnostic",
        json!({ "previousResultIds": [{ "uri": rule["uri"], "value": rule["resultId"] }] }),
    );
    assert_eq!(again["result"]["items"][0]["kind"], "unchanged", "{again}");
}

/// The editor's client pulls the workspace's diagnostics again two seconds
/// after every answer, for as long as it runs: a closed file's analysis is
/// made once, not on every pull, and typing in an object (or editing one on
/// disk) does not make it again, since no other object's analysis reads it.
/// A configuration change does.
#[test]
fn a_workspace_pull_analyses_each_closed_file_once() {
    let scratch = workspace("workspace-pull-cache", true);
    let capabilities = json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": {
            "diagnostics": { "refreshSupport": true },
            "didChangeWatchedFiles": { "dynamicRegistration": true }
        }
    });
    let (mut lsp, _) =
        start(json!({ "capabilities": capabilities, "rootUri": file_uri(&scratch.0) }));
    let objective = file_uri(&scratch.0.join("objects/objectives/objective-1.0.yaml"));
    let objective_text = fixture(OBJECTIVE);
    open(&mut lsp, &objective, "opentide-yaml", &objective_text);
    let closed_analyses = |lsp: &mut Lsp| {
        lsp.request("opentide/__stats", Value::Null)["result"]["closedAnalyses"]
            .as_u64()
            .unwrap()
    };
    let pull = |lsp: &mut Lsp| {
        let report = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["result"]["items"].as_array().unwrap().len()
    };
    // The rule is the one closed file; the objective is open.
    assert_eq!(pull(&mut lsp), 1);
    assert_eq!(closed_analyses(&mut lsp), 1);
    // Indexed and analysed from the workspace's parse: not parsed again (#4816).
    let parsed = lsp.request("opentide/__stats", Value::Null)["result"]["editorParsed"].clone();
    assert_eq!(parsed, 0, "the pull parsed a file the workspace had parsed");
    assert_eq!(pull(&mut lsp), 1);
    assert_eq!(
        closed_analyses(&mut lsp),
        1,
        "the second pull analysed again"
    );

    // A keystroke in the open object changes what the workspace's findings
    // are, not how the rule is analysed.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": objective, "version": 2 },
                "contentChanges": [{ "text": format!("{objective_text}\n# typed\n") }] }),
    );
    assert_eq!(pull(&mut lsp), 1);
    assert_eq!(
        closed_analyses(&mut lsp),
        1,
        "a keystroke made every closed file analysed again"
    );

    // A configuration file changed on disk is read by every analysis.
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{
            "uri": file_uri(&scratch.0.join(".opentide/configurations/platforms/sentinel.toml")),
            "type": 2
        }] }),
    );
    assert_eq!(pull(&mut lsp), 1);
    assert_eq!(
        closed_analyses(&mut lsp),
        2,
        "a configuration change kept the old analysis"
    );
}

/// The client pulls again two seconds after every answer: when nothing changed
/// since, the answer is the last one, not made again, and an edit (or any other
/// change of what an analysis reads) makes it again.
#[test]
fn a_workspace_pull_with_nothing_changed_is_answered_from_the_last_report() {
    let scratch = workspace("workspace-pull-report", true);
    let capabilities = json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": {
            "diagnostics": { "refreshSupport": true },
            "didChangeWatchedFiles": { "dynamicRegistration": true }
        }
    });
    let (mut lsp, _) =
        start(json!({ "capabilities": capabilities, "rootUri": file_uri(&scratch.0) }));
    let objective = file_uri(&scratch.0.join("objects/objectives/objective-1.0.yaml"));
    let objective_text = fixture(OBJECTIVE);
    open(&mut lsp, &objective, "opentide-yaml", &objective_text);
    let hits = |lsp: &mut Lsp| {
        lsp.request("opentide/__stats", Value::Null)["result"]["workspaceReportHits"]
            .as_u64()
            .unwrap()
    };
    let pull = |lsp: &mut Lsp, previous: Value| {
        lsp.request(
            "workspace/diagnostic",
            json!({ "previousResultIds": previous }),
        )
    };
    let first = pull(&mut lsp, json!([]));
    assert_eq!(hits(&mut lsp), 0);
    let rule = &first["result"]["items"][0];
    let again = pull(&mut lsp, json!([]));
    assert_eq!(hits(&mut lsp), 1, "the second pull was made again");
    assert_eq!(first["result"], again["result"], "a cached report differs");
    // What the client sends back, the cached report answers as unchanged.
    let third = pull(
        &mut lsp,
        json!([{ "uri": rule["uri"], "value": rule["resultId"] }]),
    );
    assert_eq!(hits(&mut lsp), 2);
    assert_eq!(third["result"]["items"][0]["kind"], "unchanged", "{third}");

    // A keystroke in an open object: what the workspace's findings are may
    // have changed, so the report is made again.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": objective, "version": 2 },
                "contentChanges": [{ "text": format!("{objective_text}\n# typed\n") }] }),
    );
    pull(&mut lsp, json!([]));
    assert_eq!(
        hits(&mut lsp),
        2,
        "a pull after an edit came from the old report"
    );
    pull(&mut lsp, json!([]));
    assert_eq!(hits(&mut lsp), 3);
}

/// The level of a rule's lint can follow its objective, another file: an edit
/// of the objective's priority changes what the next pull says of the closed
/// rule, for a client that watches files and one that does not.
#[test]
fn a_workspace_pull_follows_a_level_that_reads_the_objective() {
    let scratch = workspace("pull-objective-priority", true);
    let root = &scratch.0;
    let rule = fixture(RULE).replace("SecurityEvent\n", "search \"powershell\"\n");
    std::fs::write(root.join("objects/rules/rule-1.0.yaml"), rule).unwrap();
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::fs::write(
        root.join(".opentide/configurations/lint.toml"),
        "[codes]\nkql_unscoped_search = \"info\"\n\n[[overrides]]\nname = \"urgent\"\n\
         conditions = { objective_priority = [\"High\"] }\n\
         codes = { kql_unscoped_search = \"error\" }\n",
    )
    .unwrap();
    let uri = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    let objective = fixture(OBJECTIVE);
    let lower = objective.replace("priority: High", "priority: Low");
    assert_ne!(objective, lower);
    for watches in [true, false] {
        let mut workspace = json!({ "diagnostics": { "refreshSupport": true } });
        if watches {
            workspace["didChangeWatchedFiles"] = json!({ "dynamicRegistration": true });
        }
        let capabilities = json!({
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": workspace
        });
        let (mut lsp, _) =
            start(json!({ "capabilities": capabilities, "rootUri": file_uri(root) }));
        open(&mut lsp, &uri, "opentide-yaml", &objective);
        let severity = |lsp: &mut Lsp| {
            let report = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
            let items = report["result"]["items"].as_array().unwrap().clone();
            items
                .iter()
                .filter(|item| item["uri"].as_str().unwrap().ends_with("rule-1.0.yaml"))
                .flat_map(|item| item["items"].as_array().unwrap())
                .find(|found| found["code"] == "kql_unscoped_search")
                .unwrap_or_else(|| panic!("{report}"))["severity"]
                .clone()
        };
        assert_eq!(severity(&mut lsp), 1, "watches: {watches}");
        lsp.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri, "version": 2 },
                    "contentChanges": [{ "text": lower }] }),
        );
        assert_eq!(severity(&mut lsp), 4, "watches: {watches}");
    }
}

/// A query file has the levels of its workspace's `lint.toml`.
#[test]
fn an_open_query_has_the_levels_of_lint_toml() {
    let scratch = workspace("query-levels", true);
    let root = &scratch.0;
    let settings = root.join(".opentide/configurations/lint.toml");
    std::fs::create_dir_all(settings.parent().unwrap()).unwrap();
    let query = "search \"powershell\"\n| where TimeGenerated > ago(1h)\n";
    for (level, severity) in [("error", Some(1)), ("advisory", Some(3)), ("off", None)] {
        std::fs::write(
            &settings,
            format!("[codes]\nkql_unscoped_search = \"{level}\"\n"),
        )
        .unwrap();
        let uri = file_uri(&root.join("queries/hunt.kql"));
        let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": file_uri(root) }));
        open(&mut lsp, &uri, "kql", query);
        let published = published_for(&mut lsp, &uri);
        let found = published
            .iter()
            .find(|found| found["code"] == "kql_unscoped_search")
            .and_then(|found| found["severity"].as_i64());
        assert_eq!(found, severity, "{level}: {published:#?}");
    }
}

/// `opentide/analyze` of a Tide text whose file is in no object folder of the
/// workspace reports the engine's findings alone: `validate` checks no such
/// file. Without a workspace the text is one object's workspace of its own.
#[test]
fn analyze_of_a_file_beside_the_objects_checks_no_reference() {
    let scratch = workspace("analyze-beside", false);
    let beside = file_uri(&scratch.0.join("notes/rule.yaml"));
    for (root, uri, checked) in [
        (json!(file_uri(&scratch.0)), beside.as_str(), false),
        (Value::Null, "untitled:rule.yaml", true),
    ] {
        let (mut lsp, _) = start(json!({ "capabilities": {}, "rootUri": root }));
        let answer = lsp.request(
            "opentide/analyze",
            json!({ "language": "opentide-yaml", "text": fixture(RULE), "uri": uri }),
        );
        let codes = codes_of(answer["result"]["diagnostics"].as_array().unwrap());
        assert_eq!(
            codes.contains(&"invalid_ref".to_owned()),
            checked,
            "{codes:?}"
        );
    }
}

/// The codes of the diagnostics a workspace pull reports for the closed rule.
fn workspace_pull_codes(lsp: &mut Lsp) -> Vec<String> {
    let report = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let items = report["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"));
    let rule = items
        .iter()
        .find(|item| {
            item["uri"]
                .as_str()
                .is_some_and(|uri| uri.ends_with("rule-1.0.yaml"))
        })
        .unwrap_or_else(|| panic!("no report for the rule: {report}"));
    codes_of(rule["items"].as_array().unwrap_or(&Vec::new()))
}

fn workspace_pulling() -> Value {
    pulling(json!({ "workspace": { "diagnostics": { "refreshSupport": true } } }))
}

/// A client that does not watch files has the disk read again with each
/// batch, and the configuration resolved again: what a workspace pull
/// reports for a closed file follows a configuration written under it,
/// as it did before the pull's report was kept.
#[test]
fn without_a_watcher_a_workspace_pull_follows_a_configuration_written_on_disk() {
    let scratch = workspace("workspace-pull-no-watcher", true);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": workspace_pulling(), "rootUri": file_uri(root) }));
    // The objective is open; the rule is the closed file the pull reports.
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    let unknown = "config_enum_unknown".to_string();
    let codes = workspace_pull_codes(&mut lsp);
    assert!(!codes.contains(&unknown), "{codes:?}");

    let configurations = root.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(configurations.join("deployment.toml"), DESIGN_ONLY).unwrap();
    let codes = workspace_pull_codes(&mut lsp);
    assert!(
        codes.contains(&unknown),
        "a cached report hid the new configuration: {codes:?}"
    );

    std::fs::remove_file(configurations.join("deployment.toml")).unwrap();
    let codes = workspace_pull_codes(&mut lsp);
    assert!(!codes.contains(&unknown), "{codes:?}");
}

/// A file changed in an object folder `paths.toml` moved changes what the
/// workspace pull says of a rule that references it. The server asks the client
/// to watch the folder, and the event it sends makes the pull follow the disk.
#[test]
fn a_moved_object_folders_file_changed_on_disk_is_followed_by_the_next_pull() {
    let scratch = workspace("workspace-pull-moved-folder", false);
    let root = &scratch.0;
    let configurations = root.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(
        configurations.join("paths.toml"),
        "[paths.objects]\nobjective = \"objectives-moved/\"\n",
    )
    .unwrap();
    let moved = root.join("objectives-moved");
    std::fs::create_dir_all(&moved).unwrap();
    let objective = moved.join("objective-1.0.yaml");
    std::fs::write(&objective, fixture(OBJECTIVE)).unwrap();

    let capabilities = json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": {
            "diagnostics": { "refreshSupport": true },
            "didChangeWatchedFiles": { "dynamicRegistration": true, "relativePatternSupport": true }
        }
    });
    let (mut lsp, _) = start(json!({ "capabilities": capabilities, "rootUri": file_uri(root) }));
    let invalid = "invalid_ref".to_string();
    let codes = workspace_pull_codes(&mut lsp);
    assert!(!codes.contains(&invalid), "{codes:?}");

    std::fs::remove_file(&objective).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&objective), "type": 3 }] }),
    );
    let codes = workspace_pull_codes(&mut lsp);
    assert!(
        codes.contains(&invalid),
        "the pull did not follow the moved folder's file: {codes:?}"
    );
}

/// #4917: the object index reads the folders `validate` reads. A closed object
/// in a folder `paths.toml` names is reported and found by name, a file that
/// comes to it is too, and all of them go when `paths.toml` names another.
#[test]
fn the_closed_objects_of_a_moved_folder_are_reported() {
    let scratch = workspace("workspace-moved-closed", false);
    let root = &scratch.0;
    let configurations = root.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    let paths = configurations.join("paths.toml");
    let name = |folder: &str| {
        std::fs::write(
            &paths,
            format!("[paths.objects]\nobjective = \"{folder}/\"\n"),
        )
        .unwrap();
    };
    name("detections/objectives");
    let moved = root.join("detections/objectives");
    std::fs::create_dir_all(&moved).unwrap();
    let text = fixture(OBJECTIVE);
    let (first, second) = (moved.join("first.yaml"), moved.join("second.yaml"));
    std::fs::write(&first, &text).unwrap();

    let (mut lsp, _) =
        start(json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(root) }));
    let reported = |lsp: &mut Lsp| {
        let answer = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        let ids = result_ids(&answer);
        let ids = ids.as_array().unwrap();
        ids.iter()
            .map(|id| id["uri"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    let symbols = |lsp: &mut Lsp| {
        let found = lsp.request("workspace/symbol", json!({ "query": "objective" }));
        let found = found["result"].as_array().unwrap().iter();
        found
            .map(|symbol| symbol["location"]["uri"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    let changed = |lsp: &mut Lsp, path: &std::path::Path, kind: u8| {
        let changes = json!({ "changes": [{ "uri": file_uri(path), "type": kind }] });
        lsp.notify("workspace/didChangeWatchedFiles", changes);
    };
    assert!(reported(&mut lsp).contains(&file_uri(&first)));
    assert!(symbols(&mut lsp).contains(&file_uri(&first)));

    std::fs::write(&second, text.replacen("0000-4000", "0001-4000", 1)).unwrap();
    changed(&mut lsp, &second, 1);
    let now = reported(&mut lsp);
    assert!(now.contains(&file_uri(&first)) && now.contains(&file_uri(&second)));

    std::fs::remove_file(&second).unwrap();
    changed(&mut lsp, &second, 3);
    assert!(!reported(&mut lsp).contains(&file_uri(&second)));

    // Its folder gone in one event, and back.
    std::fs::rename(&moved, root.join("aside")).unwrap();
    changed(&mut lsp, &moved, 3);
    assert!(!reported(&mut lsp).contains(&file_uri(&first)));
    std::fs::rename(root.join("aside"), &moved).unwrap();
    changed(&mut lsp, &moved, 1);
    assert!(reported(&mut lsp).contains(&file_uri(&first)));

    name("elsewhere");
    changed(&mut lsp, &paths, 2);
    assert!(!reported(&mut lsp).contains(&file_uri(&first)));
    assert!(!symbols(&mut lsp).contains(&file_uri(&first)));
    name("detections/objectives");
    changed(&mut lsp, &paths, 2);
    assert!(reported(&mut lsp).contains(&file_uri(&first)));
}

/// `[paths.objects]` of the root at `root`: its objectives are in `folder`.
fn objectives_in(root: &std::path::Path, folder: &str) -> std::path::PathBuf {
    let configurations = root.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    let paths = configurations.join("paths.toml");
    let text = format!("[paths.objects]\nobjective = \"{folder}\"\n");
    std::fs::write(&paths, text).unwrap();
    paths
}

/// What each file's report says, by URI: its codes, sorted.
fn reported_codes(lsp: &mut Lsp) -> std::collections::BTreeMap<String, Vec<String>> {
    let answer = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let items = answer["result"]["items"].as_array().unwrap().iter();
    items
        .map(|item| {
            let codes = item["items"].as_array().unwrap().iter();
            let mut codes: Vec<String> = codes
                .map(|found| found["code"].as_str().unwrap().to_owned())
                .collect();
            codes.sort();
            (item["uri"].as_str().unwrap().to_owned(), codes)
        })
        .collect()
}

/// A folder two roots name is read again for both when a watcher reports a
/// file in it, whichever root is listed first, also when it is the `objects/`
/// of one of them.
#[test]
fn a_folder_two_roots_read_is_followed_by_both() {
    let scratch = Scratch::new("moved-shared");
    for (case, roots, folders, objective) in [
        ("beside", ["a", "b"], ["../shared/", "../shared/"], "shared"),
        (
            "nested",
            [".", "team"],
            ["team/objects/objectives/", "objects/objectives/"],
            "team/objects/objectives",
        ),
    ] {
        let base = scratch.0.join(case);
        for (root, folder) in roots.iter().zip(folders) {
            let root = base.join(root);
            std::fs::create_dir_all(root.join("objects/rules")).unwrap();
            std::fs::write(root.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
            objectives_in(&root, folder);
        }
        let objective = base.join(objective).join("objective-1.0.yaml");
        std::fs::create_dir_all(objective.parent().unwrap()).unwrap();
        std::fs::write(&objective, fixture(OBJECTIVE)).unwrap();
        let folders: Vec<Value> = roots
            .iter()
            .map(|root| json!({ "uri": file_uri(&base.join(root)), "name": root }))
            .collect();
        let params = json!({ "capabilities": pulling_and_watching(), "workspaceFolders": folders });
        let (mut lsp, _) = start(params.clone());
        let before = reported_codes(&mut lsp);
        // In a folder beside every root, a file is named as it resolves; in a root, as the client
        // named that root. The two differ where the temporary folder has a second name: it is a
        // link on macOS, and can be a short name on Windows (`RUNNER~1`).
        let named = if case == "beside" {
            <opentide_workspace::OsFs as opentide_workspace::FileSystem>::resolve(
                &opentide_workspace::OsFs,
                &objective,
            )
        } else {
            objective.clone()
        };
        assert!(before.contains_key(&file_uri(&named)), "{case}: {before:?}");

        std::fs::remove_file(&objective).unwrap();
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": file_uri(&objective), "type": 3 }] }),
        );
        let after = reported_codes(&mut lsp);
        assert_ne!(after, before, "{case}");
        let (mut fresh, _) = start(params);
        assert_eq!(after, reported_codes(&mut fresh), "{case}");
    }
}

/// An object folder that holds `.opentide/` (the root itself) does not take
/// the events of the configuration in it.
#[test]
fn a_configuration_file_in_a_moved_folder_is_still_configuration() {
    let scratch = workspace("moved-root", true);
    let root = &scratch.0;
    let paths = objectives_in(root, ".");
    let params = json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(root) });
    let (mut lsp, _) = start(params.clone());
    let before = reported_codes(&mut lsp);
    objectives_in(root, "elsewhere/");
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&paths), "type": 2 }] }),
    );
    let after = reported_codes(&mut lsp);
    assert_ne!(after, before);
    let (mut fresh, _) = start(params);
    assert_eq!(after, reported_codes(&mut fresh));
}

/// A moved folder that is a symbolic link holds each object once, by whichever
/// name the editor opens or reports it.
#[cfg(unix)]
#[test]
fn an_object_of_a_linked_moved_folder_is_one_object() {
    let scratch = workspace("moved-linked", false);
    let root = &scratch.0;
    let real = root.join("real");
    std::fs::create_dir_all(&real).unwrap();
    std::os::unix::fs::symlink(&real, root.join("linked")).unwrap();
    objectives_in(root, "linked/");
    let text = fixture(OBJECTIVE);
    std::fs::write(real.join("objective-1.0.yaml"), &text).unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(root) }));
    let symbol_names = |lsp: &mut Lsp| {
        let found = lsp.request("workspace/symbol", json!({ "query": "objective" }));
        let found = found["result"].as_array().unwrap().iter();
        found
            .map(|symbol| symbol["name"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(symbol_names(&mut lsp).len(), 1);

    let linked = root.join("linked/objective-1.0.yaml");
    let renamed = text.replacen("name: ", "name: Renamed ", 1);
    std::fs::write(&linked, &renamed).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&linked), "type": 2 }] }),
    );
    let found = symbol_names(&mut lsp);
    assert!(
        found.len() == 1 && found[0].starts_with("Renamed"),
        "{found:?}"
    );

    open(&mut lsp, &file_uri(&linked), "opentide-yaml", &renamed);
    assert_eq!(symbol_names(&mut lsp).len(), 1);
    let reports = reported_codes(&mut lsp);
    assert!(
        reports.keys().all(|uri| !uri.contains("objective")),
        "{reports:?}"
    );
}

/// A symbolic link at `objects/`, or at a family's folder in it, holds each
/// object once: at start, and after it was opened, edited, closed and saved.
#[cfg(unix)]
#[test]
fn an_object_behind_a_link_in_objects_is_one_object() {
    let scratch = Scratch::new("linked-objects");
    for (case, link, folder) in [
        ("whole", "objects", "real/objectives"),
        ("family", "objects/objectives", "real"),
    ] {
        let root = scratch.0.join(case).join("ws");
        let real = scratch.0.join(case).join("real");
        let folder = scratch.0.join(case).join(folder);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::create_dir_all(root.join(link).parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(&real, root.join(link)).unwrap();
        let text = fixture(OBJECTIVE);
        std::fs::write(folder.join("objective-1.0.yaml"), &text).unwrap();
        let (mut lsp, _) =
            start(json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(&root) }));
        let symbol_names = |lsp: &mut Lsp| {
            let found = lsp.request("workspace/symbol", json!({ "query": "objective" }));
            let found = found["result"].as_array().unwrap().iter();
            found
                .map(|symbol| symbol["name"].as_str().unwrap().to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(symbol_names(&mut lsp).len(), 1, "{case}: at start");
        assert_eq!(reported_codes(&mut lsp).len(), 1, "{case}: at start");

        let linked = root.join("objects/objectives/objective-1.0.yaml");
        let renamed = text.replacen("name: ", "name: Renamed ", 1);
        open(&mut lsp, &file_uri(&linked), "opentide-yaml", &renamed);
        assert_eq!(
            symbol_names(&mut lsp),
            ["Renamed Credential Access Objective"],
            "{case}: the buffer"
        );
        std::fs::write(&linked, &renamed).unwrap();
        lsp.notify(
            "textDocument/didClose",
            json!({ "textDocument": { "uri": file_uri(&linked) } }),
        );
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": file_uri(&linked), "type": 2 }] }),
        );
        assert_eq!(
            symbol_names(&mut lsp),
            ["Renamed Credential Access Objective"],
            "{case}: closed and saved"
        );
        assert_eq!(reported_codes(&mut lsp).len(), 1, "{case}: closed");

        // A watcher of the folder the link leads to names the file there.
        let file = folder.join("objective-1.0.yaml");
        let mut changed = |file: &std::path::Path, kind: u32| {
            lsp.notify(
                "workspace/didChangeWatchedFiles",
                json!({ "changes": [{ "uri": file_uri(file), "type": kind }] }),
            );
            let mut names = symbol_names(&mut lsp);
            names.sort();
            names
        };
        std::fs::write(&file, &text).unwrap();
        assert_eq!(
            changed(&file, 2),
            ["Credential Access Objective"],
            "{case}: edited"
        );
        let second = folder.join("second.yaml");
        let other = renamed.replace("-8002-000000000001", "-8002-000000000002");
        std::fs::write(&second, other).unwrap();
        assert_eq!(
            changed(&second, 1),
            [
                "Credential Access Objective",
                "Renamed Credential Access Objective"
            ],
            "{case}: added"
        );
        std::fs::remove_file(&second).unwrap();
        assert_eq!(
            changed(&second, 3),
            ["Credential Access Objective"],
            "{case}: deleted"
        );
    }
}

/// A client that watches no files is answered from the folders `paths.toml`
/// names now, by the first request after it changed.
#[test]
fn a_moved_folder_is_followed_without_a_watcher() {
    let scratch = workspace("moved-unwatched", false);
    let root = &scratch.0;
    objectives_in(root, "one/");
    for folder in ["one", "two"] {
        std::fs::create_dir_all(root.join(folder)).unwrap();
        let file = root.join(folder).join("objective-1.0.yaml");
        std::fs::write(file, fixture(OBJECTIVE)).unwrap();
    }
    let capabilities =
        pulling(json!({ "workspace": { "diagnostics": { "refreshSupport": true } } }));
    let (mut lsp, _) = start(json!({ "capabilities": capabilities, "rootUri": file_uri(root) }));
    let uri = |folder: &str| file_uri(&root.join(folder).join("objective-1.0.yaml"));
    let reports = reported_codes(&mut lsp);
    assert!(reports.contains_key(&uri("one")) && !reports.contains_key(&uri("two")));
    objectives_in(root, "two/");
    let reports = reported_codes(&mut lsp);
    assert!(reports.contains_key(&uri("two")) && !reports.contains_key(&uri("one")));
}

/// Every message the server sent the client since the last call (requests and
/// notifications), gathered as [`server_requests`] does.
fn server_messages(lsp: &mut Lsp) -> Vec<Value> {
    let mut seen = Vec::new();
    for id in [7000, 7001] {
        send(lsp, id, "opentide/__stats", Value::Null);
        seen.extend(
            until_response(lsp, id)
                .into_iter()
                .filter(|m| !(m["id"] == id && m.get("method").is_none())),
        );
    }
    seen
}

/// Every request the server sent the client since the last call: a request
/// the test sends in between is answered after them.
fn server_requests(lsp: &mut Lsp) -> Vec<Value> {
    // What the server asks after a batch is written after its answers: a second
    // request, answered in a batch of its own, gathers it.
    let mut asked = Vec::new();
    for id in [7000, 7001] {
        send(lsp, id, "opentide/__stats", Value::Null);
        asked.extend(
            until_response(lsp, id)
                .into_iter()
                .filter(|m| m.get("method").is_some() && m.get("id").is_some()),
        );
    }
    asked
}

/// The watchers of the registrations among `requests`, as `(base, pattern)`:
/// a relative pattern's folder and glob, or `("", glob)` for a string.
fn registered_watchers(requests: &[Value]) -> Vec<(String, String)> {
    let mut watchers = Vec::new();
    for request in requests {
        if request["method"] != "client/registerCapability" {
            continue;
        }
        for registration in request["params"]["registrations"].as_array().unwrap() {
            for watcher in registration["registerOptions"]["watchers"]
                .as_array()
                .unwrap()
            {
                let glob = &watcher["globPattern"];
                watchers.push(match glob.as_str() {
                    Some(text) => (String::new(), text.to_string()),
                    None => (
                        glob["baseUri"].as_str().unwrap().to_string(),
                        glob["pattern"].as_str().unwrap().to_string(),
                    ),
                });
            }
        }
    }
    watchers
}

/// What the workspace's own folders ask: the watchers outside the scratch
/// folder's parent, whose `.opentide/configurations/` is layered in whatever
/// is above the test's folder.
fn own_watchers(requests: &[Value], root: &std::path::Path) -> Vec<(String, String)> {
    let layered = root.parent().unwrap().join(".opentide/configurations");
    let by_path = format!(
        "{}/**/*.toml",
        layered.display().to_string().replace('\\', "/")
    );
    let layered = file_uri(&layered);
    registered_watchers(requests)
        .into_iter()
        .filter(|(base, glob)| !(*base == layered && glob == "**/*.toml") && *glob != by_path)
        .collect()
}

fn watching_relative() -> Value {
    json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": {
            "diagnostics": { "refreshSupport": true },
            "didChangeWatchedFiles": { "dynamicRegistration": true, "relativePatternSupport": true }
        }
    })
}

/// `paths.toml` in `root`, naming where the objectives are.
fn move_objectives(root: &std::path::Path, folder: &str) -> std::path::PathBuf {
    let configurations = root.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(
        configurations.join("paths.toml"),
        format!("[paths.objects]\nobjective = \"{folder}/\"\n"),
    )
    .unwrap();
    root.join(folder)
}

/// The folders the loaded workspace reads (where `paths.toml` put the
/// objects, a parent's configuration) are watched, from the moment the
/// workspace is loaded, and again when `paths.toml` moves one.
#[test]
fn the_folders_a_workspace_reads_are_watched_and_watched_again_when_they_move() {
    let scratch = workspace("workspace-watch-folders", false);
    let root = &scratch.0;
    let moved = move_objectives(root, "objectives-moved");
    std::fs::create_dir_all(&moved).unwrap();
    std::fs::write(moved.join("objective-1.0.yaml"), fixture(OBJECTIVE)).unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    // `paths.toml`'s folders are not known before the workspace loads.
    let first = server_requests(&mut lsp);
    let fixed = registered_watchers(&first);
    assert!(
        fixed
            .iter()
            .any(|(_, glob)| glob == "**/.opentide/states/deployment/**"),
        "the state shards are not watched: {fixed:?}"
    );
    assert!(
        !fixed
            .iter()
            .any(|(base, _)| base.contains("objectives-moved")),
        "{fixed:?}"
    );

    workspace_pull_codes(&mut lsp);
    let after_load = server_requests(&mut lsp);
    assert_eq!(
        own_watchers(&after_load, root),
        vec![(file_uri(&moved), "**".to_string())],
        "{after_load:#?}"
    );

    // Nothing changed: nothing is asked again.
    workspace_pull_codes(&mut lsp);
    assert!(server_requests(&mut lsp).is_empty());

    // `paths.toml` moves the objectives: the old folder is let go of.
    let elsewhere = move_objectives(root, "objectives-elsewhere");
    std::fs::create_dir_all(&elsewhere).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{
            "uri": file_uri(&root.join(".opentide/configurations/paths.toml")),
            "type": 2
        }] }),
    );
    workspace_pull_codes(&mut lsp);
    let moved_again = server_requests(&mut lsp);
    let methods: Vec<&str> = moved_again
        .iter()
        .map(|m| m["method"].as_str().unwrap())
        .filter(|method| method.contains("Capability"))
        .collect();
    assert_eq!(
        methods,
        ["client/unregisterCapability", "client/registerCapability"],
        "{moved_again:#?}"
    );
    assert_eq!(
        own_watchers(&moved_again, root),
        vec![(file_uri(&elsewhere), "**".to_string())]
    );
    let old = moved_again
        .iter()
        .find(|m| m["method"] == "client/unregisterCapability")
        .unwrap()["params"]["unregisterations"][0]["id"]
        .clone();
    let earlier = after_load
        .iter()
        .find(|m| m["method"] == "client/registerCapability")
        .unwrap()["params"]["registrations"][0]["id"]
        .clone();
    assert_eq!(old, earlier, "another registration was let go of");
}

/// A client that cannot watch a folder by a base and a pattern is asked by
/// the folder's whole path.
#[test]
fn a_client_without_relative_patterns_is_asked_to_watch_by_a_path_glob() {
    let scratch = workspace("workspace-watch-glob", false);
    let moved = move_objectives(&scratch.0, "objectives-moved");
    std::fs::create_dir_all(&moved).unwrap();
    let (mut lsp, _) = start(json!({ "capabilities": {
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true }, "didChangeWatchedFiles": { "dynamicRegistration": true } }
    }, "rootUri": file_uri(&scratch.0) }));
    server_requests(&mut lsp);
    workspace_pull_codes(&mut lsp);
    let watchers = own_watchers(&server_requests(&mut lsp), &scratch.0);
    assert_eq!(
        watchers,
        vec![(
            String::new(),
            format!("{}/**", moved.display().to_string().replace('\\', "/"))
        )]
    );
}

/// A configuration folder layered in from above the root is watched, and a
/// change in it is followed by the next pull.
#[test]
fn a_parents_configuration_folder_is_watched_and_followed() {
    let scratch = workspace("workspace-watch-parent", false);
    let root = scratch.0.join("child");
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::write(root.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    let parent = scratch.0.join(".opentide/configurations");
    std::fs::create_dir_all(&parent).unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(&root) }));
    let mut sent = Vec::new();
    all_server_requests(&mut lsp, &mut sent);
    let unknown = "config_enum_unknown".to_string();
    assert!(!workspace_pull_codes(&mut lsp).contains(&unknown));
    all_server_requests(&mut lsp, &mut sent);
    let watchers = watchers_in_force(&sent);
    assert!(
        watchers.contains(&(file_uri(&parent), "**/*.toml".to_string())),
        "{watchers:?}"
    );

    std::fs::write(parent.join("deployment.toml"), DESIGN_ONLY).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&parent.join("deployment.toml")), "type": 1 }] }),
    );
    let codes = workspace_pull_codes(&mut lsp);
    assert!(
        codes.contains(&unknown),
        "the parent's configuration was not followed: {codes:?}"
    );
}

/// A deployment state shard is read by `validate` alone: its event makes the
/// workspace's findings be made again, and no analysis.
#[test]
fn a_state_shard_written_on_disk_makes_the_next_pull_be_made_again() {
    let scratch = workspace("workspace-watch-shard", true);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    let stat = |lsp: &mut Lsp, key: &str| {
        lsp.request("opentide/__stats", Value::Null)["result"][key]
            .as_u64()
            .unwrap()
    };
    workspace_pull_codes(&mut lsp);
    workspace_pull_codes(&mut lsp);
    assert_eq!(stat(&mut lsp, "workspaceReportHits"), 1);
    let analyses = stat(&mut lsp, "closedAnalyses");

    let shards = root.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    let shard = shards.join("00000000-0000-4000-8003-000000000001.json");
    std::fs::write(&shard, "{}").unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&shard), "type": 1 }] }),
    );
    workspace_pull_codes(&mut lsp);
    assert_eq!(
        stat(&mut lsp, "workspaceReportHits"),
        1,
        "the pull after a shard was written came from the old report"
    );
    assert_eq!(
        stat(&mut lsp, "closedAnalyses"),
        analyses,
        "a shard changes no analysis"
    );
}

const SHARD_UUID: &str = "00000000-0000-4000-8003-000000000001";

/// A shard of `SHARD_UUID` that `validate` takes: the schema, its own UUID,
/// and a platform's vendor id in the shape it expects.
fn usable_shard() -> String {
    format!(
        r#"{{"schema":"deployment.state::1.0","object_uuid":"{SHARD_UUID}","platforms":{{"sentinel_one":{{"prod":"12"}}}}}}"#
    )
}

/// A workspace pull: its reports for the shard, `(uri, result id, codes)`,
/// with `previous` as the result ids the client holds.
fn shard_reports(
    lsp: &mut Lsp,
    previous: &[(String, String)],
) -> Vec<(String, String, Vec<String>)> {
    let previous: Vec<Value> = previous
        .iter()
        .map(|(uri, id)| json!({ "uri": uri, "value": id }))
        .collect();
    let report = lsp.request(
        "workspace/diagnostic",
        json!({ "previousResultIds": previous }),
    );
    report["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"))
        .iter()
        .filter(|item| {
            item["uri"].as_str().is_some_and(|uri| {
                uri.ends_with(&format!("/.opentide/states/deployment/{SHARD_UUID}.json"))
            })
        })
        .map(|item| {
            assert_eq!(item["kind"], "full", "{item}");
            (
                item["uri"].as_str().unwrap().to_string(),
                item["resultId"].as_str().unwrap().to_string(),
                codes_of(item["items"].as_array().unwrap_or(&Vec::new())),
            )
        })
        .collect()
}

/// `validate` reports a deployment state shard's findings on the shard
/// (#1750): the workspace pull has an entry for it, made again when the
/// watcher reports the shard changed, and an empty one once it is fixed, so
/// the client does not keep showing what was fixed. A shard's change scans
/// the shards again, and checks no object.
#[test]
fn a_state_shards_findings_are_in_the_workspace_pull_and_clear_when_fixed() {
    let scratch = workspace("workspace-shard-findings", true);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    let validations = |lsp: &mut Lsp| {
        let stats = lsp.request("opentide/__stats", Value::Null);
        stats["result"]["validations"]["full"].as_u64().unwrap()
    };
    assert!(shard_reports(&mut lsp, &[]).is_empty(), "no shard yet");
    let full = validations(&mut lsp);

    // A shard deploy wrote, then broke: not a JSON object.
    let shards = root.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    let shard = shards.join(format!("{SHARD_UUID}.json"));
    std::fs::write(&shard, "[]").unwrap();
    let event = |lsp: &mut Lsp, kind: u8| {
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": file_uri(&shard), "type": kind }] }),
        );
    };
    event(&mut lsp, 1);
    let reports = shard_reports(&mut lsp, &[]);
    assert_eq!(reports.len(), 1, "{reports:?}");
    assert_eq!(reports[0].2, vec!["deployment_state_shape"]);
    let (uri, shaped, _) = reports[0].clone();
    assert_eq!(
        validations(&mut lsp),
        full,
        "a shard's change checked every object again"
    );

    // Edited on disk: the finding follows the shard.
    std::fs::write(
        &shard,
        r#"{"schema":"deployment.state::1.0","object_uuid":"00000000-0000-4000-8003-000000000002","platforms":{}}"#,
    )
    .unwrap();
    event(&mut lsp, 2);
    let reports = shard_reports(&mut lsp, &[(uri.clone(), shaped.clone())]);
    assert_eq!(reports.len(), 1, "{reports:?}");
    assert_eq!(reports[0].2, vec!["deployment_state_uuid_mismatch"]);
    assert_ne!(reports[0].1, shaped);
    let mismatched = reports[0].1.clone();

    // Fixed: an empty report replaces the one the client holds, once.
    std::fs::write(&shard, usable_shard()).unwrap();
    event(&mut lsp, 2);
    let reports = shard_reports(&mut lsp, &[(uri.clone(), mismatched)]);
    assert_eq!(
        reports.len(),
        1,
        "the fixed shard was not cleared: {reports:?}"
    );
    assert!(reports[0].2.is_empty(), "{reports:?}");
    let cleared = reports[0].1.clone();
    assert!(
        shard_reports(&mut lsp, &[(uri.clone(), cleared)]).is_empty(),
        "a client that holds the empty report is not sent it again"
    );

    // Broken again, then deleted: the deletion clears it too.
    std::fs::write(&shard, "{").unwrap();
    event(&mut lsp, 2);
    let reports = shard_reports(&mut lsp, &[]);
    assert_eq!(reports.len(), 1, "{reports:?}");
    assert_eq!(reports[0].2, vec!["deployment_state_shape"]);
    let broken = reports[0].1.clone();
    std::fs::remove_file(&shard).unwrap();
    event(&mut lsp, 3);
    let reports = shard_reports(&mut lsp, &[(uri, broken)]);
    assert_eq!(
        reports.len(),
        1,
        "the deleted shard was not cleared: {reports:?}"
    );
    assert!(reports[0].2.is_empty(), "{reports:?}");
    assert_eq!(
        validations(&mut lsp),
        full,
        "a shard's change checked every object again"
    );
}

/// A workspace pull: its full reports for `uri`, `(result id, codes)`, with
/// `previous` as the result ids the client holds.
fn reports_for(
    lsp: &mut Lsp,
    previous: &[(String, String)],
    uri: &str,
) -> Vec<(String, Vec<String>)> {
    let previous: Vec<Value> = previous
        .iter()
        .map(|(uri, id)| json!({ "uri": uri, "value": id }))
        .collect();
    let report = lsp.request(
        "workspace/diagnostic",
        json!({ "previousResultIds": previous }),
    );
    report["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"))
        .iter()
        .filter(|item| item["uri"] == uri && item["kind"] == "full")
        .map(|item| {
            (
                item["resultId"].as_str().unwrap().to_string(),
                codes_of(item["items"].as_array().unwrap_or(&Vec::new())),
            )
        })
        .collect()
}

/// #1777: a closed object file the client holds findings of is cleared by
/// an empty report when it is no longer an object the pull reports on (its
/// UUID taken away, its YAML broken) and when it is deleted. A client keeps
/// what a workspace pull reported on a file until a later pull reports the
/// file again, so leaving it out left its findings on screen.
#[test]
fn a_closed_file_that_is_no_longer_an_object_or_is_gone_is_cleared() {
    let scratch = workspace("workspace-cleared-files", false);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let rule = root.join("objects/rules/rule-1.0.yaml");
    let uri = file_uri(&rule);
    let text = fixture(RULE);
    for (what, edit) in [
        (
            "its UUID taken away",
            Some(text.replace("  uuid: 00000000-0000-4000-8003-000000000001\n", "")),
        ),
        ("its YAML broken", Some(format!("{text}\n\tbroken: [\n"))),
        ("deleted", None),
    ] {
        std::fs::write(&rule, &text).unwrap();
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": uri, "type": 2 }] }),
        );
        // The rule names an objective the workspace does not hold.
        let reports = reports_for(&mut lsp, &[], &uri);
        assert_eq!(reports.len(), 1, "{what}: {reports:?}");
        assert!(
            reports[0].1.contains(&"invalid_ref".to_string()),
            "{what}: {reports:?}"
        );
        let held = (uri.clone(), reports[0].0.clone());
        let kind = match &edit {
            Some(edited) => {
                std::fs::write(&rule, edited).unwrap();
                2
            }
            None => {
                std::fs::remove_file(&rule).unwrap();
                3
            }
        };
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": uri, "type": kind }] }),
        );
        let reports = reports_for(&mut lsp, std::slice::from_ref(&held), &uri);
        assert_eq!(reports.len(), 1, "{what}: not cleared: {reports:?}");
        assert!(reports[0].1.is_empty(), "{what}: {reports:?}");
    }
}

/// Whether any of `codes` is a `deployment_state_*` code.
fn has_state_code(codes: &[String]) -> bool {
    codes
        .iter()
        .any(|code| code.starts_with("deployment_state_"))
}

/// A closed rule's shard finding is on the shard alone, as `validate` files
/// it on a full run: the runs narrowed to the files an edit or a watched
/// event changed check the rule's shard too, and filed what they found on the
/// rule, where it stayed once the shard was fixed. An open rule shows it, as
/// `validate --file` on the rule does (the editor's diagnostics are
/// `validate`'s, #678), and clears it once the shard is fixed.
#[test]
fn a_rules_shard_finding_is_on_the_shard_and_the_open_rule_and_clears_everywhere() {
    let scratch = workspace("workspace-shard-not-on-rule", true);
    let root = &scratch.0;
    let shards = root.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    // The rule's own shard (the rule's UUID is `SHARD_UUID`), broken.
    let shard = shards.join(format!("{SHARD_UUID}.json"));
    std::fs::write(&shard, "[]").unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let rule_path = root.join("objects/rules/rule-1.0.yaml");
    let rule = file_uri(&rule_path);
    let rule_codes = |lsp: &mut Lsp| -> Vec<String> {
        workspace_pull_items(lsp)
            .into_iter()
            .find(|(uri, _)| uri.ends_with("rule-1.0.yaml"))
            .map(|(_, codes)| codes)
            .unwrap_or_default()
    };
    assert!(!has_state_code(&rule_codes(&mut lsp)));
    assert_eq!(shard_reports(&mut lsp, &[]).len(), 1);

    // The closed rule written on disk: the narrowed run checks it again.
    let text = fixture(RULE);
    std::fs::write(&rule_path, format!("{text}\n")).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": rule, "type": 2 }] }),
    );
    let codes = rule_codes(&mut lsp);
    assert!(!has_state_code(&codes), "the closed rule: {codes:?}");
    let reports = shard_reports(&mut lsp, &[]);
    assert_eq!(reports.len(), 1, "{reports:?}");
    assert_eq!(reports[0].2, vec!["deployment_state_shape"]);

    // The rule open, then typed in.
    open(&mut lsp, &rule, "opentide-yaml", &text);
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": rule, "version": 2 },
                "contentChanges": [{ "text": format!("{text}\n\n") }] }),
    );
    let codes = pulled(&mut lsp, &rule);
    assert!(
        codes.iter().any(|code| code == "deployment_state_shape"),
        "the open rule: {codes:?}"
    );
    assert_eq!(shard_reports(&mut lsp, &[]).len(), 1);

    // Fixed: gone from the shard, and on neither rule nor shard after.
    std::fs::write(&shard, usable_shard()).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&shard), "type": 2 }] }),
    );
    assert!(shard_reports(&mut lsp, &[]).is_empty());
    let codes = pulled(&mut lsp, &rule);
    assert!(!has_state_code(&codes), "the open rule: {codes:?}");
}

/// An open rule whose shard is broken shows what `validate --file` on the
/// rule reports, where it reports it (#1750): the shard's finding on the
/// rule, over the first line. The language server's parity with `validate`
/// (`cargo xtask lsp parity`, `deployment-state-*`) failed on it when the
/// server dropped it. Before a workspace pull the open rule is checked on its
/// own; after one it is read from the findings of every object, a full run's,
/// which have the finding on the shard: the same finding is added.
#[test]
fn an_open_rule_shows_its_shard_finding_as_validate_file_does() {
    let scratch = workspace("workspace-shard-open-rule", true);
    let root = &scratch.0;
    let shards = root.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    let shard = shards.join(format!("{SHARD_UUID}.json"));
    std::fs::write(&shard, "[]").unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let rule_path = root.join("objects/rules/rule-1.0.yaml");
    let rule = file_uri(&rule_path);
    let text = std::fs::read_to_string(&rule_path).unwrap();
    open(&mut lsp, &rule, "opentide-yaml", &text);
    let first = text.lines().next().unwrap_or("");
    let over_the_first_line = json!({ "start": { "line": 0, "character": 0 },
        "end": { "line": 0, "character": first.encode_utf16().count() } });
    let state_of = |lsp: &mut Lsp| -> Vec<Value> {
        let report = lsp.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": rule } }),
        );
        report["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{report}"))
            .iter()
            .filter(|item| item["code"] == "deployment_state_shape")
            .cloned()
            .collect()
    };
    let state = state_of(&mut lsp);
    assert_eq!(state.len(), 1, "{state:?}");
    assert_eq!(state[0]["severity"], 1);
    assert_eq!(state[0]["range"], over_the_first_line, "{state:?}");

    // The findings of every object made, then the rule typed in.
    assert_eq!(shard_reports(&mut lsp, &[]).len(), 1);
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": rule, "version": 2 },
                "contentChanges": [{ "text": format!("{text}\n") }] }),
    );
    let state = state_of(&mut lsp);
    assert_eq!(state.len(), 1, "{state:?}");
    assert_eq!(state[0]["range"], over_the_first_line, "{state:?}");

    // Fixed on disk: the open rule clears.
    std::fs::write(&shard, usable_shard()).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&shard), "type": 2 }] }),
    );
    let codes = pulled(&mut lsp, &rule);
    assert!(!has_state_code(&codes), "the open rule: {codes:?}");
}

/// `validate` walks the folders below `deployment/` and reports a shard in
/// one (deploy never reads it): the watchers cover them, so such a shard is
/// shown, and cleared when it is deleted.
#[test]
fn a_shard_in_a_folder_below_deployment_is_shown_and_cleared() {
    let scratch = workspace("workspace-shard-subfolder", true);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let fixed = registered_watchers(&server_requests(&mut lsp));
    assert!(
        fixed
            .iter()
            .any(|(_, glob)| glob == "**/.opentide/states/deployment/**"),
        "the folders below deployment/ are not watched: {fixed:?}"
    );
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    let nested_reports = |lsp: &mut Lsp, previous: Value| -> Vec<(String, Vec<String>)> {
        let report = lsp.request(
            "workspace/diagnostic",
            json!({ "previousResultIds": previous }),
        );
        report["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{report}"))
            .iter()
            .filter(|item| {
                item["uri"]
                    .as_str()
                    .is_some_and(|uri| uri.contains("/.opentide/states/deployment/old/"))
            })
            .map(|item| {
                (
                    item["resultId"].as_str().unwrap().to_string(),
                    codes_of(item["items"].as_array().unwrap_or(&Vec::new())),
                )
            })
            .collect()
    };
    assert!(nested_reports(&mut lsp, json!([])).is_empty());

    let old = root.join(".opentide/states/deployment/old");
    std::fs::create_dir_all(&old).unwrap();
    let shard = old.join(format!("{SHARD_UUID}.json"));
    std::fs::write(&shard, usable_shard()).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&shard), "type": 1 }] }),
    );
    let reports = nested_reports(&mut lsp, json!([]));
    assert_eq!(reports.len(), 1, "{reports:?}");
    assert_eq!(reports[0].1, vec!["deployment_state_uuid_mismatch"]);
    let held = reports[0].0.clone();

    // The folder deleted: one event, for the folder.
    std::fs::remove_dir_all(&old).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&old), "type": 3 }] }),
    );
    let reports = nested_reports(
        &mut lsp,
        json!([{ "uri": file_uri(&shard), "value": held }]),
    );
    assert_eq!(
        reports.len(),
        1,
        "the deleted shard was not cleared: {reports:?}"
    );
    assert!(reports[0].1.is_empty(), "{reports:?}");
}

/// A shard broken before the server started is in the first workspace pull
/// (the run over every object scans the shards), placed at the start of the
/// file, and a document pull for it, as a client that has it open sends,
/// says the same.
#[test]
fn a_broken_shard_on_disk_is_in_the_first_pull_and_a_document_pull() {
    let scratch = workspace("workspace-shard-first-pull", true);
    let root = &scratch.0;
    let shards = root.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    let shard = shards.join(format!("{SHARD_UUID}.json"));
    std::fs::write(&shard, r#"{"schema":"x"}"#).unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let reports = shard_reports(&mut lsp, &[]);
    assert_eq!(reports.len(), 1, "{reports:?}");
    assert_eq!(reports[0].2, vec!["deployment_state_shape"]);

    let report = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": file_uri(&shard) } }),
    );
    let items = report["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"));
    assert_eq!(codes_of(items), vec!["deployment_state_shape"], "{report}");
    assert_eq!(items[0]["source"], "opentide");
    assert_eq!(items[0]["severity"], 1);
    assert_eq!(
        items[0]["range"]["start"],
        json!({ "line": 0, "character": 0 })
    );
}

/// Typing in an object checks that object, not every object of the workspace
/// again: the findings of every object are made once, and an edit that leaves
/// what other objects' checks read as it was checks the file it changed alone;
/// one that changes a name checks the files that may be told of it too; one
/// that changes a UUID checks them all again.
#[test]
fn a_keystroke_checks_the_file_it_changed_not_every_object() {
    let scratch = workspace("workspace-pull-incremental", true);
    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "rootUri": file_uri(&scratch.0)
    }));
    let objective = file_uri(&scratch.0.join("objects/objectives/objective-1.0.yaml"));
    let text = fixture(OBJECTIVE);
    open(&mut lsp, &objective, "opentide-yaml", &text);
    let validations = |lsp: &mut Lsp| {
        let stats = lsp.request("opentide/__stats", Value::Null);
        (
            stats["result"]["validations"]["full"].as_u64().unwrap(),
            stats["result"]["validations"]["partial"].as_u64().unwrap(),
        )
    };
    let edit = |lsp: &mut Lsp, version: i32, text: &str| {
        lsp.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": objective, "version": version },
                    "contentChanges": [{ "text": text }] }),
        );
        workspace_pull_codes(lsp)
    };
    workspace_pull_codes(&mut lsp);
    assert_eq!(
        validations(&mut lsp),
        (1, 0),
        "the first pull checks everything"
    );

    edit(&mut lsp, 2, &format!("{text}\n# typed\n"));
    assert_eq!(
        validations(&mut lsp),
        (1, 1),
        "a typed line checked every object again"
    );
    edit(&mut lsp, 3, &format!("{text}\n# typed again\n"));
    assert_eq!(validations(&mut lsp), (1, 2));

    let renamed = text.replacen("name: ", "name: Renamed ", 1);
    assert_ne!(renamed, text, "the fixture has a name");
    edit(&mut lsp, 4, &renamed);
    assert_eq!(
        validations(&mut lsp),
        (1, 3),
        "a new name checked every object again"
    );
    let other = renamed.replacen("8002-000000000001", "8002-0000000000ff", 1);
    assert_ne!(other, renamed, "the fixture has a UUID");
    edit(&mut lsp, 5, &other);
    assert_eq!(
        validations(&mut lsp),
        (2, 3),
        "a new UUID did not check every object again"
    );
}

/// A client that resolves a completion item's detail and reads `itemDefaults`
/// is sent the list of a Tide field's values (the ATT&CK techniques) as
/// labels: what every item would say again (the data `completionItem/resolve`
/// reads, the range each replaces) is said once. Applied as the client
/// applies them, the items are what a client that reads neither gets.
#[test]
fn the_values_of_a_tide_field_are_listed_by_label_and_say_the_same_once() {
    let text = fixture(RULE).replacen("  - T1059\n", "  - T10\n", 1);
    let line = text.lines().position(|l| l == "  - T10").unwrap();
    let uri = "file:///tmp/objects/rules/techniques.yaml";
    let complete = |capabilities: Value| {
        let (mut lsp, _) = start(json!({ "capabilities": capabilities }));
        open(&mut lsp, uri, "opentide-yaml", &text);
        let list = lsp.request(
            "textDocument/completion",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": 7 }
            }),
        );
        (lsp, list["result"].clone())
    };
    let (mut plain, whole) = complete(json!({}));
    let whole = whole
        .as_array()
        .expect("an array for a client with no defaults");
    let (mut lsp, list) = complete(json!({ "textDocument": { "completion": {
        "completionItem": {
            "labelDetailsSupport": true,
            "resolveSupport": { "properties": ["documentation", "detail"] }
        },
        "completionList": { "itemDefaults": ["commitCharacters", "editRange", "data"] }
    } } }));
    let items = list["items"]
        .as_array()
        .expect("a list for a client with defaults");
    // The techniques from T1000 to T1099 and their sub-techniques, each once
    // (each was listed twice, with its search hint, before #1745).
    assert!(whole.len() > 150, "the ATT&CK list: {}", whole.len());
    assert_eq!(items.len(), whole.len());
    assert_eq!(list["isIncomplete"], false);
    let size = |value: &Value| serde_json::to_string(value).unwrap().len();
    // A label, a kind, the name shown beside it and the text it is found by
    // (the label, the name and the aliases), and where it differs, the text:
    // about 64 bytes an item besides what it names, where each item that says
    // its data and its range again takes 330 more.
    // A label, a kind, the technique's name beside it (`labelDetails`) and the
    // text it is found by (the value, the name and the aliases): 167 bytes an
    // item here (30.8 KB for 185 techniques), where each item that says its
    // data and its range again takes 360.
    assert!(
        size(&list) < items.len() * 180,
        "labels: {} bytes for {} items, whole: {} bytes",
        size(&list),
        items.len(),
        size(&Value::Array(whole.clone()))
    );
    let defaults = &list["itemDefaults"];
    for (item, held) in items.iter().zip(whole).take(60) {
        // What the client makes of the item and the defaults.
        assert_eq!(item["label"], held["label"]);
        for key in ["data", "textEdit", "detail", "documentation"] {
            assert!(
                item.get(key).is_none(),
                "{key} is said once or resolved: {item}"
            );
        }
        let text = item.get("textEditText").unwrap_or(&item["label"]);
        assert_eq!(*text, held["textEdit"]["newText"]);
        assert_eq!(defaults["editRange"], held["textEdit"]["range"]);
        assert_eq!(defaults["data"], held["data"]);
        // And what resolving it gives, as a client sends it back.
        let mut sent = item.clone();
        sent["data"] = defaults["data"].clone();
        let resolved = lsp.request("completionItem/resolve", sent);
        let expected = plain.request("completionItem/resolve", held.clone());
        assert_eq!(
            resolved["result"]["documentation"],
            expected["result"]["documentation"]
        );
        assert_eq!(resolved["result"]["detail"], expected["result"]["detail"]);
        assert!(resolved["result"]["detail"].is_string(), "{resolved}");
    }
}

/// Each item's `(label, documentation, detail)`.
type Items = Vec<(String, Value, Value)>;

/// What a client that resolves documentation makes of each item at `line` and
/// `character` of `text` (the item, then resolved as the client sends it back)
/// is what a client that does not gets: `(label, documentation, detail)`.
fn resolved_and_plain(
    language: &str,
    uri: &str,
    text: &str,
    line: usize,
    character: usize,
) -> (Items, Items) {
    let complete = |capabilities: Value| {
        let (mut lsp, _) = start(json!({ "capabilities": capabilities }));
        open(&mut lsp, uri, language, text);
        let list = lsp.request(
            "textDocument/completion",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character }
            }),
        );
        let result = list["result"].clone();
        let defaults = result["itemDefaults"].clone();
        let items = result
            .as_array()
            .or_else(|| result["items"].as_array())
            .unwrap_or_else(|| panic!("{result}"))
            .clone();
        (lsp, items, defaults)
    };
    let (_plain_lsp, plain, _) = complete(json!({}));
    let (mut lsp, items, defaults) = complete(json!({ "textDocument": { "completion": {
        "completionItem": { "resolveSupport": { "properties": ["documentation", "detail"] } },
        "completionList": { "itemDefaults": ["commitCharacters", "editRange", "data"] }
    } } }));
    let resolved = items
        .iter()
        .map(|item| {
            let mut sent = item.clone();
            if sent.get("data").is_none() {
                sent["data"] = defaults["data"].clone();
            }
            let answer = lsp.request("completionItem/resolve", sent);
            let result = &answer["result"];
            (
                result["label"].as_str().unwrap().to_string(),
                result["documentation"].clone(),
                result["detail"].clone(),
            )
        })
        .collect();
    let plain = plain
        .iter()
        .map(|item| {
            (
                item["label"].as_str().unwrap().to_string(),
                item["documentation"].clone(),
                item["detail"].clone(),
            )
        })
        .collect();
    (resolved, plain)
}

/// A value that is not a field of the Tide models (an ECS value, a Bitdefender
/// target, `configurations.elastic.type`) keeps the documentation and the
/// detail the list gave it when the client resolves them: resolving gives it
/// no other field's.
#[test]
fn values_outside_the_tide_models_keep_their_documentation_when_resolved() {
    let head = "name: GravityZone rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000098
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
description: A GravityZone rule.
response:
  alert_severity: Critical
configurations:
  bitdefender:
    enabled: true
    schema: platform::bitdefender::1.0
    status: STAGING
";
    let bitdefender = format!("{head}    detection:\n      target: reg\n");
    let elastic = "name: Elastic rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000099
  schema: rule::1.0
  version: 1
configurations:
  elastic:
    enabled: true
    schema: platform::elastic::1.0
    status: STAGING
    type: ";
    let kuery = "event.category : ";
    let secops = "name: Google SecOps rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000097
  schema: rule::1.0
  version: 1
configurations:
  google_secops:
    enabled: true
    schema: platform::google_secops::1.0
    status: STAGING
    severity: ";
    // `(language, uri, text, line, character, documented)`: whether any item
    // of the site is documented by the list.
    let sites: [(&str, &str, String, usize, usize, bool); 4] = [
        (
            "opentide-yaml",
            "file:///tmp/objects/rules/bitdefender.yaml",
            bitdefender.clone(),
            bitdefender.lines().count() - 1,
            "      target: reg".len(),
            true,
        ),
        (
            "opentide-yaml",
            "file:///tmp/objects/rules/elastic.yaml",
            elastic.to_string(),
            elastic.lines().count() - 1,
            "    type: ".len(),
            true,
        ),
        (
            "kuery",
            "file:///tmp/ecs.kuery",
            kuery.to_string(),
            0,
            kuery.len(),
            true,
        ),
        // `Low`, `Medium` and `High` are values of other fields too, which
        // document them (the objective's severity SLAs): this field says
        // nothing of them, and resolving does not take theirs.
        (
            "opentide-yaml",
            "file:///tmp/objects/rules/secops.yaml",
            secops.to_string(),
            secops.lines().count() - 1,
            "    severity: ".len(),
            false,
        ),
    ];
    for (language, uri, text, line, character, documented) in sites {
        let (resolved, plain) = resolved_and_plain(language, uri, &text, line, character);
        assert!(!plain.is_empty(), "no completion at {uri}");
        assert_eq!(
            plain.iter().any(|(_, docs, _)| !docs.is_null()),
            documented,
            "what the list documents at {uri}: {plain:?}"
        );
        assert_eq!(resolved, plain, "resolving changed an item at {uri}");
    }
    // An item that names no field is documented from none, by its label.
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    for label in ["High", "query", "description"] {
        let bare = lsp.request(
            "completionItem/resolve",
            json!({ "label": label, "kind": 20 }),
        );
        assert!(
            bare["result"]
                .get("documentation")
                .is_none_or(Value::is_null),
            "{label} was documented by its label: {bare}"
        );
    }
}

/// The watchers in force after `requests`, in the order the server sent them:
/// each registration's, less those unregistered.
fn watchers_in_force(requests: &[Value]) -> Vec<(String, String)> {
    let mut registrations: Vec<(String, Vec<(String, String)>)> = Vec::new();
    for request in requests {
        match request["method"].as_str() {
            Some("client/registerCapability") => {
                for registration in request["params"]["registrations"].as_array().unwrap() {
                    registrations.push((
                        registration["id"].as_str().unwrap().to_string(),
                        registered_watchers(&[json!({
                            "method": "client/registerCapability",
                            "params": { "registrations": [registration] }
                        })]),
                    ));
                }
            }
            Some("client/unregisterCapability") => {
                for gone in request["params"]["unregisterations"].as_array().unwrap() {
                    registrations.retain(|(id, _)| id != gone["id"].as_str().unwrap());
                }
            }
            _ => {}
        }
    }
    registrations.into_iter().flat_map(|(_, w)| w).collect()
}

/// Every server request since the client started, across calls.
fn all_server_requests(lsp: &mut Lsp, so_far: &mut Vec<Value>) -> Vec<Value> {
    let fresh = server_requests(lsp);
    so_far.extend(fresh.clone());
    fresh
}

/// A workspace pull's reports, by file URI.
fn workspace_pull_items(lsp: &mut Lsp) -> Vec<(String, Vec<String>)> {
    let report = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    report["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"))
        .iter()
        .map(|item| {
            (
                item["uri"].as_str().unwrap().to_string(),
                codes_of(item["items"].as_array().unwrap_or(&Vec::new())),
            )
        })
        .collect()
}

/// `visibility.toml` is the root's own configuration file, which the fixed
/// globs name: once the workspace has loaded (and with it the folders it
/// reads), writing it still declares the datasets the open queries are
/// checked against.
#[test]
fn visibility_toml_written_after_the_workspace_loaded_rechecks_an_open_query() {
    let scratch = workspace("visibility-loaded", true);
    let root = &scratch.0;
    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "rootUri": file_uri(root)
    }));
    // The workspace loads with the first pull.
    workspace_pull_codes(&mut lsp);
    let uri = file_uri(&root.join("hunt.kql"));
    open(&mut lsp, &uri, "kql", "NTAIpDetails | take 1");
    assert!(pulled(&mut lsp, &uri).is_empty());

    let config = root.join(".opentide/configurations");
    std::fs::create_dir_all(&config).unwrap();
    let visibility = config.join("visibility.toml");
    std::fs::write(
        &visibility,
        "[[logsources]]\nname = \"NTANetAnalytics\"\ndescription = \"x\"\nsystem = \"sentinel\"\n",
    )
    .unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&visibility), "type": 1 }] }),
    );
    assert_eq!(
        pulled(&mut lsp, &uri),
        ["kql_table_not_declared"],
        "the file's event went to the configuration branch, not the datasets'"
    );
}

/// A root named through a symbolic link: the workspace names its folders
/// resolved, the editor by the link. The root's own folders are the fixed
/// globs', whatever the spelling, and the client is not asked for them twice.
#[cfg(unix)]
#[test]
fn a_root_named_through_a_symbolic_link_registers_no_folder_of_its_own() {
    let scratch = workspace("workspace-watch-link-real", true);
    let link = scratch.0.parent().unwrap().join(format!(
        "opentide-e2e-link-{}",
        scratch.0.file_name().unwrap().to_string_lossy()
    ));
    let _ = std::fs::remove_file(&link);
    std::os::unix::fs::symlink(&scratch.0, &link).unwrap();
    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "rootUri": file_uri(&link)
    }));
    server_requests(&mut lsp);
    workspace_pull_codes(&mut lsp);
    let after_load = server_requests(&mut lsp);
    let extra = own_watchers(&after_load, &link);
    let _ = std::fs::remove_file(&link);
    assert!(
        extra.is_empty(),
        "folders of the root's own were registered: {extra:?}"
    );
}

/// A configuration that does not resolve (it is being mended) does not take
/// the watch on the layered folder away, and one that is broken from the start
/// is watched too: the file that mends it is what is waited for.
#[test]
fn the_layered_configuration_stays_watched_while_it_does_not_resolve() {
    let scratch = workspace("workspace-watch-broken", false);
    let root = scratch.0.join("child");
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::write(root.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    let parent = scratch.0.join(".opentide/configurations");
    std::fs::create_dir_all(&parent).unwrap();
    let layered = (file_uri(&parent), "**/*.toml".to_string());
    let deployment = parent.join("deployment.toml");
    // Broken from the start.
    std::fs::write(&deployment, "[[statuses\n").unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(&root) }));
    let mut sent = Vec::new();
    all_server_requests(&mut lsp, &mut sent);
    workspace_pull_codes(&mut lsp);
    all_server_requests(&mut lsp, &mut sent);
    assert!(
        watchers_in_force(&sent).contains(&layered),
        "the broken layer is not watched: {:?}",
        watchers_in_force(&sent)
    );

    // Mended, then broken again once the workspace has loaded.
    std::fs::write(&deployment, DESIGN_ONLY).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&deployment), "type": 1 }] }),
    );
    let unknown = "config_enum_unknown".to_string();
    assert!(workspace_pull_codes(&mut lsp).contains(&unknown));
    all_server_requests(&mut lsp, &mut sent);
    std::fs::write(&deployment, "[[statuses\n").unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&deployment), "type": 2 }] }),
    );
    workspace_pull_codes(&mut lsp);
    all_server_requests(&mut lsp, &mut sent);
    assert!(
        watchers_in_force(&sent).contains(&layered),
        "the layer was let go of when it broke: {:?}",
        watchers_in_force(&sent)
    );
    // And what mends it is followed.
    std::fs::write(&deployment, DESIGN_ONLY).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&deployment), "type": 2 }] }),
    );
    assert!(workspace_pull_codes(&mut lsp).contains(&unknown));
}

/// A status the rule's block has, so the layer resolves and the rule has no
/// `config_enum_unknown`; [`DESIGN_ONLY`] without it is the layer that has.
const DESIGN_AND_STAGING: &str = "[[statuses]]\nname = \"DESIGN\"\ndescription = \"d\"\nstrategy = \"INERT\"\n\n[[statuses]]\nname = \"STAGING\"\ndescription = \"s\"\nstrategy = \"INERT\"\n";

/// Two workspace folders, each with a configuration layered in from its
/// parent, both resolving: a change to the second's makes its rule's findings
/// change, and only that (the first's layer is not the file that changed).
/// A path under neither root used to be handed to the first.
#[test]
fn a_parents_configuration_change_goes_to_the_root_it_is_layered_into() {
    let scratch = workspace("workspace-watch-two-parents", false);
    let rule = fixture(RULE);
    let child = |name: &str| {
        let root = scratch.0.join(name).join("child");
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::write(root.join("objects/rules/rule-1.0.yaml"), &rule).unwrap();
        let layer = root.parent().unwrap().join(".opentide/configurations");
        std::fs::create_dir_all(&layer).unwrap();
        std::fs::write(layer.join("deployment.toml"), DESIGN_AND_STAGING).unwrap();
        root
    };
    let (first, second) = (child("one"), child("two"));
    let folder =
        |root: &std::path::Path, name: &str| json!({ "uri": file_uri(root), "name": name });
    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "workspaceFolders": [folder(&first, "one"), folder(&second, "two")]
    }));
    let unknown = "config_enum_unknown".to_string();
    let by_root = |items: &[(String, Vec<String>)], root: &std::path::Path| {
        let rule = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
        items
            .iter()
            .find(|(uri, _)| *uri == rule)
            .map(|(_, codes)| codes.clone())
            .unwrap_or_else(|| panic!("no report for {rule}: {items:?}"))
    };
    let items = workspace_pull_items(&mut lsp);
    assert!(!by_root(&items, &first).contains(&unknown), "{items:?}");
    assert!(!by_root(&items, &second).contains(&unknown), "{items:?}");

    let deployment = second
        .parent()
        .unwrap()
        .join(".opentide/configurations/deployment.toml");
    std::fs::write(&deployment, DESIGN_ONLY).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&deployment), "type": 2 }] }),
    );
    let items = workspace_pull_items(&mut lsp);
    assert!(by_root(&items, &second).contains(&unknown), "{items:?}");
    assert!(
        !by_root(&items, &first).contains(&unknown),
        "the first root's findings changed with the second's parent: {items:?}"
    );
}

/// The workspace's folders `/w` and `/w/child`: the child's parent is `/w`,
/// whose configuration folder is also `/w`'s own. A change there is the outer
/// root's configuration as much as the child's layer: both are told, and the
/// client is not asked to watch the folder twice.
#[test]
fn a_nested_root_does_not_take_the_outer_roots_configuration_event() {
    let scratch = workspace("workspace-watch-nested", false);
    let outer = &scratch.0;
    let inner = outer.join("child");
    std::fs::create_dir_all(inner.join("objects/rules")).unwrap();
    std::fs::write(inner.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    let layer = outer.join(".opentide/configurations");
    std::fs::create_dir_all(&layer).unwrap();
    std::fs::write(layer.join("deployment.toml"), DESIGN_AND_STAGING).unwrap();
    let folder =
        |root: &std::path::Path, name: &str| json!({ "uri": file_uri(root), "name": name });
    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "workspaceFolders": [folder(outer, "outer"), folder(&inner, "inner")]
    }));
    let mut sent = Vec::new();
    all_server_requests(&mut lsp, &mut sent);
    let unknown = "config_enum_unknown".to_string();
    let codes_of_rule = |items: &[(String, Vec<String>)], root: &std::path::Path| {
        let rule = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
        items
            .iter()
            .find(|(uri, _)| *uri == rule)
            .map(|(_, codes)| codes.clone())
            .unwrap_or_else(|| panic!("no report for {rule}: {items:?}"))
    };
    let items = workspace_pull_items(&mut lsp);
    assert!(
        !codes_of_rule(&items, outer).contains(&unknown),
        "{items:?}"
    );
    assert!(
        !codes_of_rule(&items, &inner).contains(&unknown),
        "{items:?}"
    );
    all_server_requests(&mut lsp, &mut sent);
    let twice = watchers_in_force(&sent)
        .into_iter()
        .filter(|(base, _)| *base == file_uri(&layer))
        .count();
    assert_eq!(twice, 0, "the outer root's own folder was registered again");

    let deployment = layer.join("deployment.toml");
    std::fs::write(&deployment, DESIGN_ONLY).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&deployment), "type": 2 }] }),
    );
    let items = workspace_pull_items(&mut lsp);
    assert!(
        codes_of_rule(&items, outer).contains(&unknown),
        "the outer root was not told of its own configuration: {items:?}"
    );
    assert!(
        codes_of_rule(&items, &inner).contains(&unknown),
        "{items:?}"
    );
}

/// What each root's workspace has loaded so far, by root, as `(file reads,
/// parses, configuration resolutions)`.
fn loads_by_root(lsp: &mut Lsp) -> Vec<(u64, u64, u64)> {
    lsp.request("opentide/__stats", Value::Null)["result"]["roots"]
        .as_array()
        .unwrap()
        .iter()
        .map(|root| {
            (
                root["fileReads"].as_u64().unwrap(),
                root["parses"].as_u64().unwrap(),
                root["configResolutions"].as_u64().unwrap(),
            )
        })
        .collect()
}

/// A change to one root's layered configuration costs the others nothing:
/// the other folder's workspace is not opened again (which re-reads every
/// object) for a path that is not under it.
#[test]
fn a_layered_configuration_change_does_not_reload_the_other_roots() {
    let scratch = workspace("workspace-watch-reload", false);
    let rule = fixture(RULE);
    let child = |name: &str| {
        let root = scratch.0.join(name).join("child");
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::write(root.join("objects/rules/rule-1.0.yaml"), &rule).unwrap();
        let layer = root.parent().unwrap().join(".opentide/configurations");
        std::fs::create_dir_all(&layer).unwrap();
        std::fs::write(layer.join("deployment.toml"), DESIGN_AND_STAGING).unwrap();
        root
    };
    let (first, second) = (child("one"), child("two"));
    let folder =
        |root: &std::path::Path, name: &str| json!({ "uri": file_uri(root), "name": name });
    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "workspaceFolders": [folder(&first, "one"), folder(&second, "two")]
    }));
    workspace_pull_items(&mut lsp);
    let before = loads_by_root(&mut lsp);
    assert_eq!(before.len(), 2);

    let deployment = second
        .parent()
        .unwrap()
        .join(".opentide/configurations/deployment.toml");
    std::fs::write(&deployment, DESIGN_ONLY).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&deployment), "type": 2 }] }),
    );
    let items = workspace_pull_items(&mut lsp);
    assert!(
        items
            .iter()
            .any(|(_, codes)| codes.contains(&"config_enum_unknown".to_string())),
        "the change was not followed: {items:?}"
    );
    let after = loads_by_root(&mut lsp);
    assert_eq!(
        after[0], before[0],
        "the first root's workspace was loaded again for the second's configuration"
    );
    assert!(
        after[1].2 > before[1].2,
        "the second root's configuration was not resolved again: {before:?} {after:?}"
    );
}

/// `visibility.toml` of the outer one of two nested roots is also read by the
/// inner one, which layers the outer's configuration folder in: its
/// configuration is resolved again.
#[test]
fn a_nested_roots_layered_visibility_toml_is_followed() {
    let scratch = workspace("workspace-watch-nested-visibility", false);
    let outer = &scratch.0;
    let inner = outer.join("child");
    std::fs::create_dir_all(inner.join("objects/rules")).unwrap();
    std::fs::write(inner.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    let layer = outer.join(".opentide/configurations");
    std::fs::create_dir_all(&layer).unwrap();
    let folder =
        |root: &std::path::Path, name: &str| json!({ "uri": file_uri(root), "name": name });
    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "workspaceFolders": [folder(outer, "outer"), folder(&inner, "inner")]
    }));
    workspace_pull_items(&mut lsp);
    let before = loads_by_root(&mut lsp);

    let visibility = layer.join("visibility.toml");
    std::fs::write(
        &visibility,
        "[[logsources]]\nname = \"NTANetAnalytics\"\ndescription = \"x\"\nsystem = \"sentinel\"\n",
    )
    .unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&visibility), "type": 1 }] }),
    );
    workspace_pull_items(&mut lsp);
    let after = loads_by_root(&mut lsp);
    assert!(
        after[1].2 > before[1].2,
        "the inner root's configuration was not resolved again: {before:?} {after:?}"
    );
}

/// A root named through a symbolic link to a folder whose parent differs from
/// the link's: the configuration the workspace layers in is the resolved
/// root's parent's, and that is the folder watched and followed.
#[cfg(unix)]
#[test]
fn the_layered_folder_is_the_resolved_roots_parents() {
    let scratch = workspace("workspace-watch-link-parent", false);
    let real = scratch.0.join("real").join("child");
    std::fs::create_dir_all(real.join("objects/rules")).unwrap();
    std::fs::write(real.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    let layer = scratch.0.join("real/.opentide/configurations");
    std::fs::create_dir_all(&layer).unwrap();
    std::fs::write(layer.join("deployment.toml"), DESIGN_AND_STAGING).unwrap();
    let elsewhere = scratch.0.join("elsewhere");
    std::fs::create_dir_all(&elsewhere).unwrap();
    let link = elsewhere.join("child");
    std::os::unix::fs::symlink(&real, &link).unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(&link) }));
    let mut sent = Vec::new();
    all_server_requests(&mut lsp, &mut sent);
    let unknown = "config_enum_unknown".to_string();
    assert!(!workspace_pull_codes(&mut lsp).contains(&unknown));
    all_server_requests(&mut lsp, &mut sent);
    let watchers = watchers_in_force(&sent);
    // The workspace names the folder resolved (macOS's `/var` is `/private/var`).
    let spelled = |folder: &std::path::Path| {
        [
            file_uri(folder),
            file_uri(
                &folder
                    .canonicalize()
                    .unwrap_or_else(|_| folder.to_path_buf()),
            ),
        ]
    };
    assert!(
        spelled(&layer)
            .iter()
            .any(|base| watchers.contains(&(base.clone(), "**/*.toml".to_string()))),
        "the resolved parent's configuration is not watched: {watchers:?}"
    );
    assert!(
        !watchers
            .iter()
            .any(|(base, _)| *base == file_uri(&elsewhere.join(".opentide/configurations"))),
        "the link's parent was watched: {watchers:?}"
    );

    let deployment = layer.join("deployment.toml");
    std::fs::write(&deployment, DESIGN_ONLY).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&deployment), "type": 2 }] }),
    );
    assert!(
        workspace_pull_codes(&mut lsp).contains(&unknown),
        "the layered configuration was not followed"
    );
}

/// A brace cannot be escaped in a glob, so a folder with one is watched by
/// the folder above it; when that is above the workspace (here, a brace in
/// the name of the root's parent) the folder is not watched, never the
/// filesystem's root or a drive, and the log says so.
#[test]
fn a_brace_above_the_workspace_is_never_watched_by_a_folder_above_it() {
    let scratch = workspace("workspace-watch-brace-above", false);
    let root = scratch.0.join("{team}").join("child");
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::write(root.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    let layer = root.parent().unwrap().join(".opentide/configurations");
    std::fs::create_dir_all(&layer).unwrap();
    std::fs::write(layer.join("deployment.toml"), DESIGN_ONLY).unwrap();
    // A client that watches by path glob, without relative patterns.
    let (mut lsp, _) = start(json!({ "capabilities": {
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true }, "didChangeWatchedFiles": { "dynamicRegistration": true } }
    }, "rootUri": file_uri(&root) }));
    let mut seen = server_messages(&mut lsp);
    workspace_pull_codes(&mut lsp);
    seen.extend(server_messages(&mut lsp));
    let requests: Vec<Value> = seen
        .iter()
        .filter(|m| m.get("id").is_some() && m.get("method").is_some())
        .cloned()
        .collect();
    let above = scratch.0.display().to_string().replace('\\', "/");
    for (_, glob) in registered_watchers(&requests) {
        assert!(
            glob.starts_with("**") || glob.starts_with(&format!("{above}/{{team}}")),
            "a glob above the workspace was registered: {glob}"
        );
    }
    let warned = seen.iter().any(|m| {
        m["method"] == "window/logMessage"
            && m["params"]["type"] == 2
            && m["params"]["message"]
                .as_str()
                .is_some_and(|text| text.contains("brace"))
    });
    assert!(warned, "no warning was logged: {seen:?}");
}

/// A parent's `visibility.toml` is a layered configuration file, not the
/// root's own datasets: its event makes the workspace's findings be made
/// again, even while the root's own `visibility.toml` is open (an open buffer
/// is what the datasets' branch leaves alone).
#[test]
fn a_parents_visibility_toml_is_a_layered_configuration_file() {
    let scratch = workspace("workspace-watch-parent-visibility", true);
    let root = scratch.0.join("child");
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::write(root.join("objects/rules/rule-1.0.yaml"), fixture(RULE)).unwrap();
    let layer = scratch.0.join(".opentide/configurations");
    std::fs::create_dir_all(&layer).unwrap();
    let own = root.join(".opentide/configurations/visibility.toml");
    std::fs::create_dir_all(own.parent().unwrap()).unwrap();
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(&root) }));
    open(&mut lsp, &file_uri(&own), "toml", "");
    let hits = |lsp: &mut Lsp| {
        lsp.request("opentide/__stats", Value::Null)["result"]["workspaceReportHits"]
            .as_u64()
            .unwrap()
    };
    workspace_pull_codes(&mut lsp);
    workspace_pull_codes(&mut lsp);
    let before = hits(&mut lsp);
    assert_eq!(before, 1);

    let visibility = layer.join("visibility.toml");
    std::fs::write(
        &visibility,
        "[[logsources]]\nname = \"NTANetAnalytics\"\ndescription = \"x\"\nsystem = \"sentinel\"\n",
    )
    .unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&visibility), "type": 1 }] }),
    );
    workspace_pull_codes(&mut lsp);
    assert_eq!(
        hits(&mut lsp),
        before,
        "the pull after a layered visibility.toml came from the old report"
    );
}

/// Nothing is asked of the client before it has said `initialized`: what the
/// workspace reads is registered by the first batch after it, not by one that
/// came before.
#[test]
fn no_watcher_is_registered_before_the_client_is_initialized() {
    let scratch = workspace("workspace-watch-initialized", false);
    let moved = move_objectives(&scratch.0, "objectives-moved");
    std::fs::create_dir_all(&moved).unwrap();
    std::fs::write(moved.join("objective-1.0.yaml"), fixture(OBJECTIVE)).unwrap();
    let mut lsp = Lsp::spawn();
    let init = lsp.request(
        "initialize",
        json!({ "capabilities": watching_relative(), "rootUri": file_uri(&scratch.0) }),
    );
    assert!(init["result"]["capabilities"].is_object(), "{init}");
    // A batch before `initialized`: the workspace loads and the folders are known.
    workspace_pull_codes(&mut lsp);
    let mut early = server_messages(&mut lsp);
    early.extend(server_messages(&mut lsp));
    assert!(
        !early
            .iter()
            .any(|m| m["method"] == "client/registerCapability"),
        "a watcher was registered before `initialized`: {early:?}"
    );

    lsp.notify("initialized", json!({}));
    let mut late = server_messages(&mut lsp);
    workspace_pull_codes(&mut lsp);
    late.extend(server_messages(&mut lsp));
    let requests: Vec<Value> = late
        .iter()
        .filter(|m| m.get("id").is_some() && m.get("method").is_some())
        .cloned()
        .collect();
    let watchers = registered_watchers(&requests);
    assert!(
        watchers.iter().any(|(base, _)| *base == file_uri(&moved)),
        "the moved folder was not registered after `initialized`: {watchers:?}"
    );
}

/// A folder named with what a glob reads is watched by its own name; one with
/// a brace, which a glob cannot escape, by the folder above it.
#[test]
fn a_folder_with_a_glob_character_in_its_name_is_watched_by_its_name() {
    let scratch = workspace("workspace-watch-glob-chars", false);
    let moved = move_objectives(&scratch.0, "objectives [prod]");
    std::fs::create_dir_all(&moved).unwrap();
    let (mut lsp, _) = start(json!({ "capabilities": {
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true }, "didChangeWatchedFiles": { "dynamicRegistration": true } }
    }, "rootUri": file_uri(&scratch.0) }));
    server_requests(&mut lsp);
    workspace_pull_codes(&mut lsp);
    let watchers = own_watchers(&server_requests(&mut lsp), &scratch.0);
    let root = scratch.0.display().to_string().replace('\\', "/");
    assert_eq!(
        watchers,
        vec![(String::new(), format!("{root}/objectives [[]prod]/**"))]
    );

    move_objectives(&scratch.0, "{team}");
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{
            "uri": file_uri(&scratch.0.join(".opentide/configurations/paths.toml")),
            "type": 2
        }] }),
    );
    workspace_pull_codes(&mut lsp);
    let watchers = own_watchers(&server_requests(&mut lsp), &scratch.0);
    assert_eq!(watchers, vec![(String::new(), format!("{root}/**"))]);
}

/// A branch switch deletes `.opentide/states/` whole, which a client reports
/// as one event for the folder: the findings are made again, and the folders
/// are watched for it.
#[test]
fn deleting_the_states_folder_makes_the_next_pull_be_made_again() {
    let scratch = workspace("workspace-watch-states-folder", true);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let fixed = registered_watchers(&server_requests(&mut lsp));
    for glob in ["**/.opentide/states", "**/.opentide/states/deployment"] {
        assert!(
            fixed.iter().any(|(_, g)| g == glob),
            "{glob} not watched: {fixed:?}"
        );
    }
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    let hits = |lsp: &mut Lsp| {
        lsp.request("opentide/__stats", Value::Null)["result"]["workspaceReportHits"]
            .as_u64()
            .unwrap()
    };
    let shards = root.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(
        shards.join("00000000-0000-4000-8003-000000000001.json"),
        "{}",
    )
    .unwrap();
    workspace_pull_codes(&mut lsp);
    workspace_pull_codes(&mut lsp);
    let before = hits(&mut lsp);
    assert_eq!(before, 1);

    std::fs::remove_dir_all(root.join(".opentide/states")).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&root.join(".opentide/states")), "type": 3 }] }),
    );
    workspace_pull_codes(&mut lsp);
    assert_eq!(
        hits(&mut lsp),
        before,
        "the pull after the folder was deleted came from the old report"
    );
}

/// What nothing reports (no watcher) is never served from what was kept:
/// every pull is made again, as before.
#[test]
fn a_client_that_does_not_watch_files_is_never_served_a_kept_report() {
    let scratch = workspace("workspace-pull-no-cache", true);
    let (mut lsp, _) =
        start(json!({ "capabilities": workspace_pulling(), "rootUri": file_uri(&scratch.0) }));
    let objective = file_uri(&scratch.0.join("objects/objectives/objective-1.0.yaml"));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    for _ in 0..3 {
        workspace_pull_codes(&mut lsp);
    }
    let stats = lsp.request("opentide/__stats", Value::Null);
    assert_eq!(stats["result"]["workspaceReportHits"], 0, "{stats}");
    assert_eq!(stats["result"]["closedAnalyses"], 3, "{stats}");
}

/// A diagnostics request sent in the batch before `shutdown` is answered
/// as it was before diagnostics were answered last: not refused for the
/// server being shut down by then.
#[test]
fn a_diagnostics_request_before_shutdown_in_one_batch_is_answered() {
    let scratch = workspace("diagnostics-then-shutdown", true);
    let (mut lsp, _) = start(json!({
        "capabilities": workspace_pulling(),
        "rootUri": file_uri(&scratch.0)
    }));
    let uri = file_uri(&scratch.0.join("objects/rules/rule-1.0.yaml"));
    open(&mut lsp, &uri, "opentide-yaml", &fixture(RULE));
    hold(&mut lsp, 900, 3);
    send(
        &mut lsp,
        901,
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    send(
        &mut lsp,
        902,
        "workspace/diagnostic",
        json!({ "previousResultIds": [] }),
    );
    send(&mut lsp, 903, "shutdown", Value::Null);
    let seen = until_response(&mut lsp, 903);
    let reply = |id: i64| {
        seen.iter()
            .find(|m| m["id"] == id && m.get("method").is_none())
    };
    for id in [901, 902] {
        let answer = reply(id).unwrap_or_else(|| panic!("no answer to {id}: {seen:#?}"));
        assert!(answer.get("error").is_none(), "{id} was refused: {answer}");
        assert!(answer["result"].is_object(), "{answer}");
    }
}

/// A diagnostics request answered last is about a document that the batch
/// closes after it: it is `ContentModified`, not a report for a document
/// that is gone.
#[test]
fn a_deferred_diagnostics_request_for_a_document_closed_later_in_the_batch_is_outdated() {
    let scratch = workspace("diagnostics-then-close", true);
    let (mut lsp, _) = start(json!({
        "capabilities": workspace_pulling(),
        "rootUri": file_uri(&scratch.0)
    }));
    let uri = file_uri(&scratch.0.join("objects/rules/rule-1.0.yaml"));
    open(&mut lsp, &uri, "opentide-yaml", &fixture(RULE));
    hold(&mut lsp, 900, 3);
    send(
        &mut lsp,
        901,
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    lsp.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    );
    send(
        &mut lsp,
        902,
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 0, "character": 0 }
        }),
    );
    let seen = until_response(&mut lsp, 901);
    let answer = seen.iter().find(|m| m["id"] == 901).unwrap();
    assert_eq!(answer["error"]["code"], -32801, "{seen:#?}");
}

/// The diagnostics requests are the slow ones on a large workspace: what the
/// editor asks in the same batch (a hover, a completion) is answered first,
/// whatever the order they arrived in.
#[test]
fn a_batch_answers_diagnostics_after_hovers_and_completions() {
    let scratch = workspace("batch-order", true);
    let capabilities = json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true } }
    });
    let (mut lsp, _) =
        start(json!({ "capabilities": capabilities, "rootUri": file_uri(&scratch.0) }));
    let uri = file_uri(&scratch.0.join("objects/rules/rule-1.0.yaml"));
    let text = fixture(RULE);
    open(&mut lsp, &uri, "opentide-yaml", &text);
    hold(&mut lsp, 900, 4);
    let at = json!({ "textDocument": { "uri": uri }, "position": { "line": 0, "character": 2 } });
    send(
        &mut lsp,
        901,
        "workspace/diagnostic",
        json!({ "previousResultIds": [] }),
    );
    send(
        &mut lsp,
        902,
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    send(&mut lsp, 903, "textDocument/hover", at.clone());
    send(&mut lsp, 904, "textDocument/completion", at);
    // The two diagnostics requests are deferred in the order they arrived.
    let seen: Vec<Value> = until_response(&mut lsp, 902);
    let position = |id: i64| {
        seen.iter()
            .position(|m| m["id"] == id && m.get("method").is_none())
    };
    let (hover, completion) = (position(903), position(904));
    let (workspace_pull, document_pull) = (position(901), position(902));
    assert!(hover.is_some() && completion.is_some(), "{seen:#?}");
    assert!(
        workspace_pull.is_some() && document_pull.is_some(),
        "{seen:#?}"
    );
    assert!(
        hover < workspace_pull && completion < workspace_pull,
        "{seen:#?}"
    );
    assert!(workspace_pull < document_pull, "{seen:#?}");
    assert!(
        seen[workspace_pull.unwrap()]["result"]["items"].is_array(),
        "{seen:#?}"
    );
}

/// #215: a file-name finding's suggestion is a file name. A client that applies
/// `RenameFile` gets an action that renames the file; no client gets an edit
/// of the text, which is the object's name, and fixAll leaves it out.
#[test]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a range in a test document of a few lines"
)]
fn a_file_name_finding_is_a_rename_never_a_text_edit() {
    let scratch = Scratch::new("filename-slug-rename");
    let path = scratch.0.join("objects/rules/not-the-slug.yaml");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let text = fixture(RULE);
    std::fs::write(&path, &text).unwrap();
    let uri = file_uri(&path);
    let whole =
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 200, "character": 0 } });
    let renaming = json!({ "workspace": { "workspaceEdit": {
        "documentChanges": true, "resourceOperations": ["create", "rename"]
    } } });
    for (capabilities, renames) in [(json!({}), false), (renaming, true)] {
        let (mut lsp, _) =
            start(json!({ "capabilities": capabilities, "rootUri": file_uri(&scratch.0) }));
        open(&mut lsp, &uri, "opentide-yaml", &text);
        published_for(&mut lsp, &uri);
        let slug = &file_name_finding(&text, "process-creation.yaml");
        // The range is the name the file should be named after.
        let line = text
            .lines()
            .nth(slug["range"]["start"]["line"].as_u64().unwrap() as usize)
            .unwrap();
        let (start, end) = (
            slug["range"]["start"]["character"].as_u64().unwrap() as usize,
            slug["range"]["end"]["character"].as_u64().unwrap() as usize,
        );
        assert!(line.starts_with("name:"), "{line}");
        assert_eq!(&line[start..end], line["name: ".len()..].trim(), "{line}");

        let found = lsp.request(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri }, "range": whole, "context": { "diagnostics": [slug] } }),
        )["result"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|action| !is_allow(action))
            .cloned()
            .collect::<Vec<Value>>();
        if renames {
            let [action] = found.as_slice() else {
                panic!("{found:#?}")
            };
            let operation = &action["edit"]["documentChanges"][0];
            assert_eq!(operation["kind"], "rename", "{action:#}");
            assert_eq!(operation["oldUri"], uri.as_str());
            let suggestion = slug["data"]["suggestion"].as_str().unwrap();
            assert!(
                operation["newUri"]
                    .as_str()
                    .unwrap()
                    .ends_with(&format!("/{suggestion}")),
                "{action:#}"
            );
            assert!(action["edit"]["changes"].is_null(), "{action:#}");
        } else {
            assert!(found.is_empty(), "{found:#?}");
        }
        let fix_all = lsp.request(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri }, "range": whole, "context": { "diagnostics": [], "only": ["source.fixAll"] } }),
        )["result"]
            .clone();
        let edits = fix_all.to_string();
        assert!(!edits.contains(".yaml\""), "{fix_all:#}");
    }
}

/// A client that pulls diagnostics, with `extra` capabilities.
fn pulling(extra: Value) -> Value {
    let mut caps = json!({ "textDocument": { "diagnostic": { "dynamicRegistration": false } } });
    if let (Some(caps), Some(extra)) = (caps.as_object_mut(), extra.as_object()) {
        for (key, value) in extra {
            caps.insert(key.clone(), value.clone());
        }
    }
    caps
}

/// The codes of the document's diagnostics, pulled now.
fn pulled(lsp: &mut Lsp, uri: &str) -> Vec<String> {
    let reply = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    let items = reply["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{reply}"));
    codes_of(items)
}

/// `[[statuses]]` without `STAGING`, the status the rule's block has: what
/// `validate` reports as `config_enum_unknown` on it.
const DESIGN_ONLY: &str =
    "[[statuses]]\nname = \"DESIGN\"\ndescription = \"d\"\nstrategy = \"INERT\"\n";

/// UC-2.6: an open configuration buffer is the configuration `validate`
/// resolves for the objects, saved or not; closed, the disk is again.
#[test]
fn an_unsaved_configuration_buffer_changes_the_objects_findings() {
    let scratch = workspace("config-buffer", true);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let deployment = root.join(".opentide/configurations/deployment.toml");
    let deployment_uri = file_uri(&deployment);
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling(json!({})), "rootUri": file_uri(root) }));
    open(&mut lsp, &rule_uri, "opentide-yaml", &fixture(RULE));
    let unknown = "config_enum_unknown".to_string();
    assert!(!pulled(&mut lsp, &rule_uri).contains(&unknown));

    // Not on disk: the buffer alone declares the statuses.
    open(&mut lsp, &deployment_uri, "toml", DESIGN_ONLY);
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(codes.contains(&unknown), "{codes:?}");
    assert!(!deployment.exists());

    // An unsaved edit that declares STAGING clears it.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": deployment_uri },
                "contentChanges": [{ "text": format!(
                    "{DESIGN_ONLY}\n[[statuses]]\nname = \"STAGING\"\ndescription = \"s\"\nstrategy = \"PREVIEW\"\n"
                ) }] }),
    );
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(!codes.contains(&unknown), "{codes:?}");

    // Back to DESIGN alone, then closed: the bundled statuses again.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": deployment_uri },
                "contentChanges": [{ "text": DESIGN_ONLY }] }),
    );
    assert!(pulled(&mut lsp, &rule_uri).contains(&unknown));
    lsp.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": deployment_uri } }),
    );
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(!codes.contains(&unknown), "{codes:?}");
}

/// #914: a folder the editor names by another spelling than the one the
/// workspace resolves it to (a symbolic link here; macOS's `/var` for
/// `/private/var`, Windows' `RUNNER~1` for the long name) still has its
/// unsaved buffers and its edits checked: the server names each file as
/// the workspace does.
#[cfg(unix)]
#[test]
fn a_folder_opened_through_a_link_has_its_buffers_checked() {
    let scratch = workspace("linked-root", true);
    let link = scratch.0.with_file_name(format!(
        "{}-link",
        scratch.0.file_name().unwrap().to_string_lossy()
    ));
    let _ = std::fs::remove_file(&link);
    std::os::unix::fs::symlink(&scratch.0, &link).unwrap();
    let rule_uri = file_uri(&link.join("objects/rules/rule-1.0.yaml"));
    let deployment_uri = file_uri(&link.join(".opentide/configurations/deployment.toml"));
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling(json!({})), "rootUri": file_uri(&link) }));
    let rule = fixture(RULE);
    open(&mut lsp, &rule_uri, "opentide-yaml", &rule);
    let unknown = "config_enum_unknown".to_string();
    assert!(!pulled(&mut lsp, &rule_uri).contains(&unknown));

    // An unsaved configuration buffer is the configuration.
    open(&mut lsp, &deployment_uri, "toml", DESIGN_ONLY);
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(codes.contains(&unknown), "{codes:?}");

    // An edit of the rule is what is checked.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": rule_uri, "version": 2 },
                "contentChanges": [{ "text": rule.replacen("tlp: clear", "tlp: clearr", 1) }] }),
    );
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(codes.contains(&"vocab_unknown".to_string()), "{codes:?}");
    std::fs::remove_file(&link).unwrap();
}

/// UC-2.6: a client with no file watcher has the disk read again on each
/// request, and the configuration resolved again with it.
#[test]
fn without_a_watcher_a_configuration_changed_on_disk_is_read_again() {
    let scratch = workspace("config-poll", true);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling(json!({})), "rootUri": file_uri(root) }));
    open(&mut lsp, &rule_uri, "opentide-yaml", &fixture(RULE));
    let unknown = "config_enum_unknown".to_string();
    assert!(!pulled(&mut lsp, &rule_uri).contains(&unknown));

    let configurations = root.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(configurations.join("deployment.toml"), DESIGN_ONLY).unwrap();
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(codes.contains(&unknown), "{codes:?}");

    std::fs::remove_file(configurations.join("deployment.toml")).unwrap();
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(!codes.contains(&unknown), "{codes:?}");
}

/// UC-2.6: a folder under `objects/` deleted or created, which a watcher
/// reports as one event, reaches `validate`: the rule's objective goes and
/// comes back with its folder.
#[test]
fn a_folder_event_under_objects_reaches_the_findings() {
    let scratch = workspace("folder-event", true);
    let root = &scratch.0;
    let rule_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling(watch()), "rootUri": file_uri(root) }));
    let register = lsp.read();
    assert_eq!(
        register["method"], "client/registerCapability",
        "{register}"
    );
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    open(&mut lsp, &rule_uri, "opentide-yaml", &fixture(RULE));
    let invalid = "invalid_ref".to_string();
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(!codes.contains(&invalid), "{codes:?}");

    let objectives = root.join("objects/objectives");
    std::fs::remove_dir_all(&objectives).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&objectives), "type": 3 }] }),
    );
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(codes.contains(&invalid), "{codes:?}");

    std::fs::create_dir_all(&objectives).unwrap();
    std::fs::write(objectives.join("objective-1.0.yaml"), fixture(OBJECTIVE)).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&objectives), "type": 1 }] }),
    );
    let codes = pulled(&mut lsp, &rule_uri);
    assert!(!codes.contains(&invalid), "{codes:?}");
}

/// What a pull answers for a document, as the client reads it: the report's
/// kind, its id and the codes of its items. A report `unchanged` has no items.
fn pulled_report(lsp: &mut Lsp, uri: &str) -> (String, Option<String>, Vec<String>) {
    let reply = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert!(reply.get("error").is_none(), "{reply}");
    let result = &reply["result"];
    let kind = result["kind"].as_str().unwrap_or_default().to_string();
    let id = result["resultId"].as_str().map(str::to_string);
    let items = result["items"].as_array().cloned().unwrap_or_default();
    (kind, id, codes_of(&items))
}

/// The server's next request, and nothing else in front of it.
fn next_server_request(lsp: &mut Lsp) -> Value {
    let message = lsp.read();
    assert!(
        message.get("method").is_some() && message.get("id").is_some(),
        "expected a request from the server: {message}"
    );
    message
}

/// A pull that overtook its `didOpen` (a client that restarts replays its
/// open documents, and the pull is sent first) is for a file the server has
/// not seen opened: it is answered from the closed file, as the workspace pull
/// answers it, and not with an empty `full` report that the client keeps.
#[test]
fn a_pull_before_the_didopen_is_answered_from_the_file_on_disk() {
    let scratch = workspace("pull-before-open", false);
    let root = &scratch.0;
    let rule = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let deployment = file_uri(&root.join(".opentide/configurations/deployment.toml"));
    let (mut lsp, _) =
        start(json!({ "capabilities": workspace_pulling(), "rootUri": file_uri(root) }));
    // The workspace pull's answer for the closed rule is what the document
    // pull must give: the finding is the missing objective.
    open(&mut lsp, &deployment, "toml", DESIGN_ONLY);
    let workspace_codes = workspace_pull_codes(&mut lsp);
    let invalid = "invalid_ref".to_string();
    assert!(workspace_codes.contains(&invalid), "{workspace_codes:?}");

    // initialize, initialized, didOpen(A), pull(B), didOpen(B): B is not open
    // when it is pulled.
    let (kind, id, codes) = pulled_report(&mut lsp, &rule);
    assert_eq!(kind, "full");
    assert!(id.is_some());
    assert_eq!(codes, workspace_codes, "a pull of a closed file is empty");

    // Its id is the workspace pull's for the file: a client that pulls again
    // with it is told `unchanged`.
    let again = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": rule }, "previousResultId": id }),
    );
    assert_eq!(again["result"]["kind"], "unchanged", "{again}");
}

/// The bug as the extension's trace has it, from the first message: a pull
/// of a rule on disk before its `didOpen` shows the rule's finding, and the
/// `didOpen` that follows (the same text) leaves the client holding a report
/// that is right, and the server asking for a pull of what it answered
/// without the open text.
#[test]
fn the_extensions_pull_before_open_sequence_shows_the_finding() {
    let scratch = workspace("pull-before-open-sequence", false);
    let root = &scratch.0;
    let rule = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let notes = file_uri(&root.join(".opentide/configurations/deployment.toml"));
    let (mut lsp, _) =
        start(json!({ "capabilities": workspace_pulling(), "rootUri": file_uri(root) }));
    open(&mut lsp, &notes, "toml", DESIGN_ONLY);
    let (_, _, codes) = pulled_report(&mut lsp, &rule);
    let invalid = "invalid_ref".to_string();
    assert!(
        codes.contains(&invalid),
        "the finding was not shown: {codes:?}"
    );

    open(&mut lsp, &rule, "opentide-yaml", &fixture(RULE));
    let refresh = next_server_request(&mut lsp);
    assert_eq!(
        refresh["method"], "workspace/diagnostic/refresh",
        "{refresh}"
    );
    let (_, _, opened) = pulled_report(&mut lsp, &rule);
    assert_eq!(opened, codes, "the open document's findings are the file's");
}

/// The text the editor opens is not the file's: the report the server gave
/// for the closed file is stale, the server asks for a pull, and the pull is
/// of the open text.
#[test]
fn a_didopen_with_other_text_than_the_pulled_file_is_followed_by_a_refresh() {
    let scratch = workspace("pull-before-open-other-text", true);
    let root = &scratch.0;
    let rule = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    let (mut lsp, _) =
        start(json!({ "capabilities": workspace_pulling(), "rootUri": file_uri(root) }));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    let (_, _, closed) = pulled_report(&mut lsp, &rule);
    // The unsaved text is not the rule on disk: it is not an object at all.
    open(&mut lsp, &rule, "opentide-yaml", "not: a rule\n");
    let refresh = next_server_request(&mut lsp);
    assert_eq!(
        refresh["method"], "workspace/diagnostic/refresh",
        "{refresh}"
    );
    let (_, _, opened) = pulled_report(&mut lsp, &rule);
    assert_ne!(opened, closed, "the pull still answered the file on disk");
}

/// A document opened without having been pulled needs no refresh, and one
/// that was pulled is refreshed once: a second `didOpen` of it (a close and a
/// reopen) asks for nothing.
#[test]
fn only_a_document_pulled_before_it_was_opened_is_refreshed_and_once() {
    let scratch = workspace("pull-before-open-once", true);
    let root = &scratch.0;
    let rule = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    let (mut lsp, _) =
        start(json!({ "capabilities": workspace_pulling(), "rootUri": file_uri(root) }));
    // Never pulled while closed: opening it asks for no refresh.
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    let _ = pulled_report(&mut lsp, &objective);
    let stats = lsp.request("opentide/__stats", Value::Null);
    assert!(stats.get("error").is_none(), "{stats}");

    let _ = pulled_report(&mut lsp, &rule);
    open(&mut lsp, &rule, "opentide-yaml", &fixture(RULE));
    let refresh = next_server_request(&mut lsp);
    assert_eq!(
        refresh["method"], "workspace/diagnostic/refresh",
        "{refresh}"
    );
    lsp.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": rule } }),
    );
    open(&mut lsp, &rule, "opentide-yaml", &fixture(RULE));
    // The next thing the server says is the answer to this request: a second
    // refresh would come first.
    let id = lsp.next_id;
    lsp.write(&json!({ "jsonrpc": "2.0", "id": id, "method": "opentide/__stats" }));
    lsp.next_id += 1;
    let next = lsp.read();
    assert_eq!(next["id"], id, "an unexpected message: {next}");
    assert!(next.get("method").is_none(), "{next}");
}

/// A pull the server cannot answer is `ServerCancelled` with
/// `retriggerRequest`, so that the client asks again, and not an empty report
/// that it keeps. It is refused once: `vscode-languageclient` asks again at
/// once, with no delay, for as long as it is refused, and a document that
/// never opens (another YAML, which `didOpen` leaves alone) would be a loop.
/// The second pull is answered, and a `didOpen` that comes after still has the
/// client pull again.
#[test]
fn a_pull_the_server_cannot_answer_is_refused_once_for_the_client_to_retry() {
    let scratch = workspace("pull-cancelled", true);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": workspace_pulling(), "rootUri": file_uri(root) }));
    let outside = file_uri(
        &std::env::temp_dir().join("opentide-pull-cancelled-elsewhere/objects/rules/rule.yaml"),
    );
    // A file under the root that the workspace does not know (yet).
    let unknown = file_uri(&root.join("objects/rules/rule-9.9.yaml"));
    for uri in [&outside, &unknown] {
        let reply = lsp.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": uri } }),
        );
        assert_eq!(reply["error"]["code"], -32802, "{uri}: {reply}");
        assert_eq!(reply["error"]["data"]["retriggerRequest"], true, "{reply}");
        assert!(reply.get("result").is_none(), "{reply}");
        // Asked again, at once: answered, not refused in a loop.
        let (kind, id, codes) = pulled_report(&mut lsp, uri);
        assert_eq!(kind, "full", "{uri}");
        assert!(id.is_some(), "{uri}");
        assert!(codes.is_empty(), "{uri}: {codes:?}");
        // And not refused again, however often it is asked.
        let (kind, _, _) = pulled_report(&mut lsp, uri);
        assert!(kind == "full" || kind == "unchanged", "{uri}: {kind}");
    }
    // The document that was answered empty opens after all: the client is
    // asked to pull again, and the pull is of the open text.
    open(&mut lsp, &unknown, "opentide-yaml", &fixture(RULE));
    let refresh = next_server_request(&mut lsp);
    assert_eq!(
        refresh["method"], "workspace/diagnostic/refresh",
        "{refresh}"
    );
    let (_, _, codes) = pulled_report(&mut lsp, &unknown);
    assert!(
        !codes.is_empty(),
        "the open document shows nothing: {codes:?}"
    );
}

/// A workspace of `count` rules (the fixture's, each with its own UUID).
fn rules_workspace(name: &str, count: usize) -> Scratch {
    let scratch = workspace(name, false);
    let rule = fixture(RULE);
    let first_uuid = "00000000-0000-4000-8003-000000000001";
    assert!(rule.contains(first_uuid));
    for i in 2..=count {
        let text = rule.replacen(first_uuid, &format!("00000000-0000-4000-8003-{i:012}"), 1);
        std::fs::write(
            scratch.0.join(format!("objects/rules/rule-{i:04}.yaml")),
            text,
        )
        .unwrap();
    }
    scratch
}

/// The capabilities of a client that pulls diagnostics and watches files.
fn pulling_and_watching() -> Value {
    pulling(json!({ "workspace": {
        "diagnostics": { "refreshSupport": true },
        "didChangeWatchedFiles": { "dynamicRegistration": true },
    } }))
}

/// Queue the document's diagnostics (`1`) and the workspace's (`2`) as one
/// batch that pauses before them (`opentide/__sleep`, debug builds) until
/// the file `release` exists. The pulls are answered last in their batch,
/// so what the test sends before it writes `release` is input the
/// workspace pull finds waiting from its start, whatever the timing (#2041).
fn pulls_paused_until(lsp: &mut Lsp, uri: &str, release: &std::path::Path) {
    hold(lsp, 900, 3);
    send(
        lsp,
        1,
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    send(
        lsp,
        2,
        "workspace/diagnostic",
        json!({ "previousResultIds": [] }),
    );
    send(
        lsp,
        901,
        "opentide/__sleep",
        json!({ "ms": 60_000, "until": release }),
    );
}

/// A workspace pull the client cancels while it yields to the messages
/// behind it is answered `RequestCanceled`, after them.
#[test]
fn a_workspace_pull_cancelled_while_it_yields_is_answered_cancelled() {
    let scratch = rules_workspace("pull-yields-cancelled", 1000);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    open(&mut lsp, &uri, "opentide-yaml", &fixture(RULE));
    let release = root.join("released");
    pulls_paused_until(&mut lsp, &uri, &release);
    send(
        &mut lsp,
        3,
        "textDocument/foldingRange",
        json!({ "textDocument": { "uri": uri } }),
    );
    lsp.notify("$/cancelRequest", json!({ "id": 2 }));
    std::fs::write(&release, "").unwrap();
    let seen = until_response(&mut lsp, 2);
    let answered: Vec<i64> = seen
        .iter()
        .filter(|message| message.get("method").is_none())
        .filter_map(|message| message["id"].as_i64())
        .collect();
    assert_eq!(answered, [900, 901, 1, 3, 2], "{seen:#?}");
    assert_eq!(seen.last().unwrap()["error"]["code"], -32800, "{seen:#?}");
}

/// #1767: what VS Code sends after it opens a rule (QA's trace): the
/// document's diagnostics, the workspace's, then `documentSymbol`,
/// `codeAction`, `documentLink`, `inlayHint`, `foldingRange` and
/// `semanticTokens/full`. The six after the workspace pull are waiting
/// when the server starts it, on a workspace of 1,000 rules; each is
/// answered before the workspace pull, which yields to them and is answered
/// after, with every rule's report.
#[test]
fn document_requests_sent_during_a_workspace_pull_are_answered_first() {
    let scratch = rules_workspace("pull-yields", 1000);
    let root = &scratch.0;
    let rule = fixture(RULE);
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    open(&mut lsp, &uri, "opentide-yaml", &rule);
    let document = json!({ "textDocument": { "uri": uri } });
    let range =
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 5, "character": 0 } });
    // The pulls wait in their batch until the rest are sent: the workspace
    // pull then finds them waiting, and yields to them.
    let release = root.join("released");
    pulls_paused_until(&mut lsp, &uri, &release);
    let requests = [
        (3, "textDocument/documentSymbol", document.clone()),
        (
            4,
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri }, "range": range, "context": { "diagnostics": [] } }),
        ),
        (5, "textDocument/documentLink", document.clone()),
        (
            6,
            "textDocument/inlayHint",
            json!({ "textDocument": { "uri": uri }, "range": range }),
        ),
        (7, "textDocument/foldingRange", document.clone()),
        (8, "textDocument/semanticTokens/full", document.clone()),
    ];
    for (id, method, params) in requests {
        send(&mut lsp, id, method, params);
    }
    std::fs::write(&release, "").unwrap();
    let seen = until_response(&mut lsp, 2);
    let answered: Vec<i64> = seen
        .iter()
        .filter(|message| message.get("method").is_none())
        .filter_map(|message| message["id"].as_i64())
        .collect();
    let at = |id: i64| answered.iter().position(|seen| *seen == id);
    let pull = at(2).unwrap_or_else(|| panic!("{answered:?}"));
    for id in 3..=8 {
        let answer = at(id).unwrap_or_else(|| panic!("no answer to {id}: {answered:?}"));
        assert!(
            answer < pull,
            "request {id} waited for the workspace pull: {answered:?}"
        );
    }
    let report = seen.last().unwrap();
    let items = report["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"));
    // Every closed rule is reported: 999 (the opened one is the document's).
    assert_eq!(items.len(), 999, "{report}");
    let yields = lsp.request("opentide/__stats", Value::Null)["result"]["pullYields"]
        .as_u64()
        .unwrap();
    assert_eq!(yields, 1);
    // The first validation of every object ran once, to its end. Whether it
    // also stopped for these messages depends on timing (a many-core host can
    // finish its first batch before they wait), so that is not asserted here:
    // `checks.rs` and `opentide-workspace`'s tests hold stopping and resuming
    // deterministically.
    let stats = lsp.request("opentide/__stats", Value::Null);
    assert_eq!(stats["result"]["validations"]["full"], 1, "{stats}");
}

/// #1767: the server reads each folder and file of the disk once between
/// two messages that may say it changed, and a watcher's event is one: an
/// object file read earlier in a batch, then changed on disk, is read again
/// for the event that reports it later in the same batch, and the
/// workspace's diagnostics are the new text's.
#[test]
fn a_file_changed_on_disk_within_a_batch_is_read_again_for_its_event() {
    let scratch = workspace("disk-within-a-batch", true);
    let root = &scratch.0;
    let caps = pulling(json!({ "workspace": {
        "diagnostics": { "refreshSupport": true },
        "didChangeWatchedFiles": { "dynamicRegistration": true },
    } }));
    let (mut lsp, _) = start(json!({ "capabilities": caps, "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let rule = root.join("objects/rules/rule-1.0.yaml");
    // One batch: a request that reads every object file (the editor's index,
    // from the workspace it loads), a pause in which the rule changes on
    // disk (until the test, once the index is answered, writes it and then
    // the release file), the watcher's event for it, and the workspace's
    // diagnostics.
    let release = root.join("released");
    hold(&mut lsp, 1, 4);
    send(&mut lsp, 2, "workspace/symbol", json!({ "query": "" }));
    send(
        &mut lsp,
        3,
        "opentide/__sleep",
        json!({ "ms": 60_000, "until": release }),
    );
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&rule), "type": 2 }] }),
    );
    send(
        &mut lsp,
        4,
        "workspace/diagnostic",
        json!({ "previousResultIds": [] }),
    );
    until_response(&mut lsp, 2);
    let text = std::fs::read_to_string(&rule).unwrap();
    let changed = text.replacen("tlp: clear", "tlp: clearr", 1);
    assert_ne!(changed, text);
    std::fs::write(&rule, changed).unwrap();
    std::fs::write(&release, "").unwrap();
    let report = until_response(&mut lsp, 4).pop().unwrap();
    let items = report["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"));
    let rule_item = items
        .iter()
        .find(|item| {
            item["uri"]
                .as_str()
                .is_some_and(|uri| uri.ends_with("rule-1.0.yaml"))
        })
        .unwrap_or_else(|| panic!("no report for the rule: {report}"));
    let codes = codes_of(rule_item["items"].as_array().unwrap_or(&Vec::new()));
    assert!(codes.contains(&"vocab_unknown".to_string()), "{codes:?}");
}

/// A client that shows `labelDetails` and resolves documentation, as VS Code is.
fn vocabulary_client() -> Lsp {
    let capabilities = json!({ "textDocument": { "completion": {
        "completionItem": {
            "labelDetailsSupport": true,
            "resolveSupport": { "properties": ["documentation", "detail"] }
        },
        "completionList": { "itemDefaults": ["commitCharacters", "editRange", "data"] }
    } } });
    start(json!({ "capabilities": capabilities })).0
}

/// The items completion offers at the end of `text`, opened as `uri`, and the
/// `data` the list says once for them all (`null` when each says its own).
fn complete_at_end(lsp: &mut Lsp, uri: &str, text: &str) -> (Vec<Value>, Value) {
    open(lsp, uri, "opentide-yaml", text);
    let line = text.lines().count() - 1;
    let character = text.lines().last().unwrap().len();
    let list = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        }),
    );
    let result = list["result"].clone();
    let items = result
        .as_array()
        .or_else(|| result["items"].as_array())
        .unwrap_or_else(|| panic!("{result}"))
        .clone();
    (items, result["itemDefaults"]["data"].clone())
}

/// Each item's label, asserting that no value is offered twice, and none as
/// a schema search hint (`T1548 #Abuse Elevation Control Mechanism`).
fn labels_offered_once(items: &[Value]) -> std::collections::BTreeSet<&str> {
    let labels: std::collections::BTreeSet<&str> = items
        .iter()
        .filter_map(|item| item["label"].as_str())
        .collect();
    assert_eq!(labels.len(), items.len(), "a value is offered twice");
    assert!(
        labels.iter().all(|label| !label.contains(" #")),
        "a search hint is offered: {:?}",
        labels.iter().find(|label| label.contains(" #"))
    );
    labels
}

const THREAT_HEAD: &str = "name: Simulated actor
metadata:
  uuid: 00000000-0000-4000-8003-000000000099
  schema: threat::1.0
  version: 1
threat:
";

/// Completion of a vocabulary value (#1745 item 2): under `threat.mitre_attack`
/// each ATT&CK technique is one item, never also its schema search hint; its
/// name is shown beside it (`labelDetails.description`), the client finds it
/// by that name too (`filterText`), it inserts the bare value, and
/// `completionItem/resolve` documents it from the vocabulary, which the list
/// leaves to it.
#[test]
fn an_attack_technique_is_offered_once_named_and_documented_on_resolve() {
    let mut lsp = vocabulary_client();
    let head = format!("{THREAT_HEAD}  mitre_attack:\n    - T1059\n    - ");
    let (items, data) = complete_at_end(
        &mut lsp,
        "file:///tmp/objects/threats/techniques.yaml",
        &head,
    );
    let labels = labels_offered_once(&items);
    assert!(items.len() > 900, "{} items", items.len());
    let uac = items
        .iter()
        .find(|item| item["label"] == "T1548.002")
        .unwrap_or_else(|| panic!("no T1548.002 among {labels:?}"));
    assert_eq!(
        uac["labelDetails"]["description"],
        "Abuse Elevation Control Mechanism: Bypass User Account Control",
        "{uac}"
    );
    let filter = uac["filterText"].as_str().unwrap_or_default();
    assert!(
        filter.starts_with("T1548.002 ") && filter.contains("Bypass User Account Control"),
        "{uac}"
    );
    // The bare value is inserted, and the list carries no documentation.
    assert!(
        uac.get("textEditText").is_none()
            && uac
                .get("insertText")
                .is_none_or(|text| *text == "T1548.002"),
        "{uac}"
    );
    assert!(uac.get("documentation").is_none_or(Value::is_null), "{uac}");
    let mut sent = uac.clone();
    if sent.get("data").is_none() {
        sent["data"] = data;
    }
    let resolved = lsp.request("completionItem/resolve", sent)["result"].clone();
    let docs = resolved["documentation"]["value"]
        .as_str()
        .unwrap_or_default();
    assert_eq!(resolved["documentation"]["kind"], "markdown", "{resolved}");
    for said in [
        "Abuse Elevation Control Mechanism: Bypass User Account Control",
        "`T1548.002`",
        "Adversaries may bypass UAC mechanisms",
    ] {
        assert!(docs.contains(said), "resolve does not say {said:?}: {docs}");
    }
    // Typing a word of the name finds the technique.
    let (typed, _) = complete_at_end(
        &mut lsp,
        "file:///tmp/objects/threats/typed.yaml",
        &format!("{head}bypass"),
    );
    assert!(
        typed.iter().any(|item| item["label"] == "T1548.002"),
        "`bypass` does not find T1548.002: {typed:?}"
    );
    // The label does not extend the word typed: the item replaces nothing,
    // neither by its own edit nor by a range shared as a default.
    let text = format!("{head}bypass");
    let list = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": "file:///tmp/objects/threats/typed.yaml" },
            "position": { "line": text.lines().count() - 1, "character": text.lines().last().unwrap().len() }
        }),
    );
    assert!(
        list["result"]["itemDefaults"]["editRange"].is_null(),
        "{}",
        list["result"]["itemDefaults"]
    );
    let uac = list["result"]["items"]
        .as_array()
        .or_else(|| list["result"].as_array())
        .and_then(|items| items.iter().find(|item| item["label"] == "T1548.002"))
        .unwrap();
    assert!(uac.get("textEdit").is_none(), "{uac}");
}

/// An actor's `name` offers each actor once, named, and found by its aliases.
#[test]
fn a_threat_actor_is_offered_once_and_named() {
    let mut lsp = vocabulary_client();
    let actors = format!("{THREAT_HEAD}  actors:\n    - name: ");
    let (items, _) = complete_at_end(&mut lsp, "file:///tmp/objects/threats/actors.yaml", &actors);
    let labels = labels_offered_once(&items);
    assert!(items.len() > 1000, "{} items", items.len());
    let apt1 = items
        .iter()
        .find(|item| item["label"] == "att&ck::G0006")
        .unwrap_or_else(|| panic!("no att&ck::G0006 among {labels:?}"));
    assert_eq!(
        apt1["labelDetails"]["description"], "[Enterprise] APT1",
        "{apt1}"
    );
    assert!(
        apt1["filterText"]
            .as_str()
            .unwrap_or_default()
            .contains("Comment Crew"),
        "{apt1}"
    );
}

/// A client that neither shows `labelDetails` nor resolves an item (a bare
/// LSP client) reads a technique's name as the item's detail, and finds it by
/// the name as well.
#[test]
fn a_client_without_label_details_reads_the_name_as_the_detail() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let head = format!("{THREAT_HEAD}  mitre_attack:\n    - ");
    let (items, _) = complete_at_end(&mut lsp, "file:///tmp/objects/threats/bare.yaml", &head);
    labels_offered_once(&items);
    let uac = items
        .iter()
        .find(|item| item["label"] == "T1548.002")
        .expect("T1548.002");
    assert!(uac.get("labelDetails").is_none_or(Value::is_null), "{uac}");
    assert_eq!(
        uac["detail"], "Abuse Elevation Control Mechanism: Bypass User Account Control",
        "{uac}"
    );
    assert!(
        uac["filterText"]
            .as_str()
            .is_some_and(|text| text.contains("Bypass User Account Control")),
        "{uac}"
    );
    // Resolving it, as a client may still do, keeps the detail and documents it.
    let resolved = lsp.request("completionItem/resolve", uac.clone())["result"].clone();
    assert_eq!(resolved["detail"], uac["detail"], "{resolved}");
    assert!(
        resolved["documentation"]["value"]
            .as_str()
            .is_some_and(|docs| docs.contains("Adversaries may bypass UAC mechanisms")),
        "{resolved}"
    );
}

/// The frames of `out`, a server's whole output.
fn frames_of(out: &[u8]) -> Vec<Value> {
    let mut frames = Vec::new();
    let mut rest = out;
    while let Some(end) = rest.windows(4).position(|w| w == b"\r\n\r\n") {
        let header = std::str::from_utf8(&rest[..end]).unwrap();
        let length: usize = header
            .lines()
            .find_map(|line| line.strip_prefix("Content-Length:"))
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        let body = &rest[end + 4..end + 4 + length];
        frames.push(serde_json::from_slice(body).unwrap());
        rest = &rest[end + 4 + length..];
    }
    frames
}

/// A client that sends a workspace pull and closes its output without
/// `shutdown` (a script, a pipe) still gets the pull's answer: the end of
/// input is no message for the pull to yield to, and a pull a batch carried
/// is answered when the input ends (review of #1819).
#[test]
fn a_workspace_pull_is_answered_when_the_input_ends_while_it_runs() {
    use std::io::{Read as _, Write as _};
    let scratch = rules_workspace("pull-input-ends", 1000);
    let root = &scratch.0;
    let mut child = std::process::Command::new(common::bin())
        .arg("--stdio")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = child.stdout.take().unwrap();
    let reader = std::thread::spawn(move || {
        let mut out = Vec::new();
        stdout.read_to_end(&mut out).unwrap();
        out
    });
    let messages = [
        json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "capabilities": pulling_and_watching(), "rootUri": file_uri(root) } }),
        json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "workspace/diagnostic",
                "params": { "previousResultIds": [] } }),
    ];
    for message in messages {
        let body = serde_json::to_vec(&message).unwrap();
        write!(stdin, "Content-Length: {}\r\n\r\n", body.len()).unwrap();
        stdin.write_all(&body).unwrap();
    }
    stdin.flush().unwrap();
    // The end of input arrives while the pull runs.
    std::thread::sleep(std::time::Duration::from_millis(50));
    drop(stdin);
    let frames = frames_of(&reader.join().unwrap());
    let _ = child.wait();
    let pull = frames
        .iter()
        .find(|frame| frame["id"] == 2 && frame.get("method").is_none())
        .unwrap_or_else(|| panic!("the pull was never answered: {frames:#?}"));
    let items = pull["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{pull}"));
    assert_eq!(items.len(), 1000, "{pull}");
}

/// A workspace pull from a client that watches no files never yields:
/// nothing it finds is kept from one batch to the next for that client, so
/// an attempt that yields is lost, and a client that keeps sending would
/// starve it (review of #1819). The requests behind it wait, as before.
#[test]
fn a_workspace_pull_without_a_file_watcher_never_yields() {
    let scratch = rules_workspace("pull-no-watcher", 1000);
    let root = &scratch.0;
    let caps = pulling(json!({ "workspace": { "diagnostics": { "refreshSupport": true } } }));
    let (mut lsp, _) = start(json!({ "capabilities": caps, "rootUri": file_uri(root) }));
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    open(&mut lsp, &uri, "opentide-yaml", &fixture(RULE));
    // The pull is its batch's last frame: the request behind it waits in
    // the next batch, whatever the timing.
    hold(&mut lsp, 900, 1);
    send(
        &mut lsp,
        2,
        "workspace/diagnostic",
        json!({ "previousResultIds": [] }),
    );
    send(
        &mut lsp,
        3,
        "textDocument/foldingRange",
        json!({ "textDocument": { "uri": uri } }),
    );
    let seen = until_response(&mut lsp, 3);
    assert!(
        seen.iter()
            .any(|message| message["id"] == 2 && message.get("method").is_none()),
        "the pull yielded: {seen:#?}"
    );
    let yields = lsp.request("opentide/__stats", Value::Null)["result"]["pullYields"]
        .as_u64()
        .unwrap();
    assert_eq!(yields, 0);
}

/// A client that edits, while a workspace pull runs, a field the checks
/// across objects read (the rule's `name`, every 30 ms until the pull is
/// answered) makes each attempt check every object again before it reports
/// any file: the pull yields for at most a second after its first attempt,
/// then runs to its end, so it is answered while the edits go on (review of
/// #1819).
#[test]
fn a_workspace_pull_is_answered_while_the_client_keeps_editing() {
    use std::io::{BufRead as _, Read as _, Write as _};
    let scratch = rules_workspace("pull-keeps-editing", 1000);
    let root = &scratch.0;
    let rule = fixture(RULE);
    assert!(rule.starts_with("name: "), "{rule}");
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    open(&mut lsp, &uri, "opentide-yaml", &rule);
    send(
        &mut lsp,
        2,
        "workspace/diagnostic",
        json!({ "previousResultIds": [] }),
    );
    let answered = std::sync::atomic::AtomicBool::new(false);
    let Lsp { stdin, reader, .. } = &mut lsp;
    let in_time = std::thread::scope(|scope| {
        // The edits go out from a thread of their own, so they keep coming
        // whatever the server answers; the pull's answer stops them.
        let editor = scope.spawn(|| {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
            let mut version = 1;
            while !answered.load(std::sync::atomic::Ordering::SeqCst) {
                if std::time::Instant::now() >= deadline {
                    return false;
                }
                version += 1;
                let text = rule.replacen("name: ", &format!("name: Edit {version} "), 1);
                let body = serde_json::to_vec(&json!({ "jsonrpc": "2.0",
                    "method": "textDocument/didChange",
                    "params": { "textDocument": { "uri": uri, "version": version },
                                "contentChanges": [{ "text": text }] } }))
                .unwrap();
                write!(stdin, "Content-Length: {}\r\n\r\n", body.len()).unwrap();
                stdin.write_all(&body).unwrap();
                stdin.flush().unwrap();
                std::thread::sleep(std::time::Duration::from_millis(30));
            }
            true
        });
        loop {
            let mut length = 0;
            loop {
                let mut header = String::new();
                reader.read_line(&mut header).unwrap();
                let header = header.trim_end();
                if header.is_empty() {
                    break;
                }
                if let Some(value) = header.strip_prefix("Content-Length:") {
                    length = value.trim().parse().unwrap();
                }
            }
            let mut body = vec![0; length];
            reader.read_exact(&mut body).unwrap();
            let message: Value = serde_json::from_slice(&body).unwrap();
            if message["id"] == 2 && message.get("method").is_none() {
                assert!(message["result"]["items"].is_array(), "{message}");
                answered.store(true, std::sync::atomic::Ordering::SeqCst);
                break;
            }
        }
        editor.join().unwrap()
    });
    assert!(in_time, "the pull was not answered within 60 s of edits");
}

/// #1944: the workspace's symbols are placed from the index, and a code lens
/// reads each referencing file where it is kept: neither copies a file per
/// result. An open document is found by its path without comparing the
/// path of every open document on each lookup.
#[test]
fn symbols_and_lenses_copy_no_file_and_find_open_documents_by_path() {
    const RULES: usize = 10;
    let scratch = workspace("symbols-shared-text", true);
    let rules = scratch.0.join("objects/rules");
    let objective = file_uri(&scratch.0.join("objects/objectives/objective-1.0.yaml"));
    let rule_uris: Vec<(String, String)> = (0..RULES)
        .map(|n| {
            let path = rules.join(format!("rule-{n}.yaml"));
            let text = fixture(RULE)
                .replace("8003-000000000001", &format!("8003-0000000001{n:02}"))
                .replace("name: Sentinel KQL Rule", &format!("name: Rule é😀 {n}"));
            std::fs::write(&path, &text).unwrap();
            (file_uri(&path), text)
        })
        .collect();
    let (mut lsp, _) = start(json!({ "capabilities": watch(), "rootUri": file_uri(&scratch.0) }));
    open(&mut lsp, &objective, "opentide-yaml", &fixture(OBJECTIVE));
    for (uri, text) in &rule_uris {
        open(&mut lsp, uri, "opentide-yaml", text);
    }
    let counters = |lsp: &mut Lsp| {
        let stats = lsp.request("opentide/__stats", Value::Null);
        (
            stats["result"]["textCopies"].as_u64().unwrap(),
            stats["result"]["docPathKeys"].as_u64().unwrap(),
        )
    };

    let (copies, keys) = counters(&mut lsp);
    let symbols = lsp.request("workspace/symbol", json!({ "query": "" }));
    let symbols = symbols["result"].as_array().unwrap();
    // The rule fixture on disk, its ten copies and the objective.
    assert_eq!(symbols.len(), RULES + 2, "{symbols:?}");
    let rule = symbols
        .iter()
        .find(|s| s["name"] == "Rule é😀 3")
        .unwrap_or_else(|| panic!("{symbols:?}"));
    // `name: Rule é😀 3`: the value from column 6, `😀` two UTF-16 units.
    assert_eq!(
        rule["location"]["range"],
        json!({ "start": { "line": 0, "character": 6 }, "end": { "line": 0, "character": 16 } })
    );

    let lens = lsp.request(
        "textDocument/codeLens",
        json!({ "textDocument": { "uri": objective } }),
    );
    let locations = lens["result"][0]["command"]["arguments"][2]
        .as_array()
        .unwrap_or_else(|| panic!("{lens}"));
    assert_eq!(locations.len(), RULES + 1, "{lens}");
    assert!(
        locations
            .iter()
            .all(|l| l["range"]["start"] == json!({ "line": 16, "character": 17 })),
        "each at the rule's `detection_model`: {lens}"
    );
    let (copies_after, keys_after) = counters(&mut lsp);
    assert_eq!(copies_after, copies, "a symbol or a lens copied a file");
    assert!(
        keys_after - keys <= RULES as u64 + 1,
        "each lookup of an open document compared every open document's path: {} keys",
        keys_after - keys
    );
}

/// #1943: a keystroke in one open object runs the engine on that object
/// alone. The analysis of every open object is made again (what `validate`
/// says of one may change with another), but the engine's analysis of an
/// object reads no other object, and is kept per text. What each document
/// is told is what a server that opens the same texts tells it.
#[test]
fn a_keystroke_runs_the_engine_on_the_object_it_changed_alone() {
    const OPEN: usize = 10;
    let scratch = workspace("engine-analysis-per-text", true);
    let rules = scratch.0.join("objects/rules");
    let mut texts: Vec<(String, String)> = (0..OPEN)
        .map(|n| {
            let path = rules.join(format!("rule-{n}.yaml"));
            let text = fixture(RULE)
                .replace("8003-000000000001", &format!("8003-0000000001{n:02}"))
                .replace("name: Sentinel KQL Rule", &format!("name: Rule é😀 {n}"));
            std::fs::write(&path, &text).unwrap();
            (file_uri(&path), text)
        })
        .collect();
    let session = |texts: &[(String, String)]| {
        let (mut lsp, _) = start(json!({
            "capabilities": watching_relative(),
            "rootUri": file_uri(&scratch.0)
        }));
        for (uri, text) in texts {
            open(&mut lsp, uri, "opentide-yaml", text);
        }
        lsp
    };
    let pull_all = |lsp: &mut Lsp, texts: &[(String, String)]| -> Vec<Value> {
        texts
            .iter()
            .map(|(uri, _)| {
                let report = lsp.request(
                    "textDocument/diagnostic",
                    json!({ "textDocument": { "uri": uri } }),
                );
                report["result"]["items"].clone()
            })
            .collect()
    };
    let engine = |lsp: &mut Lsp| {
        lsp.request("opentide/__stats", Value::Null)["result"]["engineAnalyses"]
            .as_u64()
            .unwrap()
    };

    let mut lsp = session(&texts);
    pull_all(&mut lsp, &texts);
    assert_eq!(engine(&mut lsp), OPEN as u64, "each object once");
    let analyses = stats(&mut lsp);

    let typed = format!("{}\n# typé 😀\n", texts[0].1);
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": texts[0].0, "version": 2 },
                "contentChanges": [{ "text": typed }] }),
    );
    texts[0].1 = typed;
    let after = pull_all(&mut lsp, &texts);
    assert_eq!(
        engine(&mut lsp),
        OPEN as u64 + 1,
        "a keystroke ran the engine on every open object again"
    );
    assert_eq!(
        stats(&mut lsp),
        analyses + OPEN as u64,
        "the findings across objects are made again for each"
    );

    let mut fresh = session(&texts);
    assert_eq!(after, pull_all(&mut fresh, &texts));
    assert!(
        after
            .iter()
            .any(|items| !items.as_array().unwrap().is_empty()),
        "the comparison compares diagnostics: {after:?}"
    );
}

/// A server on `scratch`, with `env`, that has `open_rules` rules of it open:
/// it and the URI and text of each.
fn open_rules(
    scratch: &Scratch,
    open_rules: usize,
    env: &[(&str, &std::ffi::OsStr)],
) -> (Lsp, Vec<(String, String)>) {
    let rules = scratch.0.join("objects/rules");
    let texts: Vec<(String, String)> = (0..open_rules)
        .map(|n| {
            let path = rules.join(format!("rule-{n}.yaml"));
            let text = fixture(RULE)
                .replace("8003-000000000001", &format!("8003-0000000001{n:02}"))
                .replace("name: Sentinel KQL Rule", &format!("name: Rule é😀 {n}"));
            std::fs::write(&path, &text).unwrap();
            (file_uri(&path), text)
        })
        .collect();
    let mut lsp = Lsp::spawn_with_env(env);
    lsp.request(
        "initialize",
        json!({ "capabilities": watching_relative(), "rootUri": file_uri(&scratch.0) }),
    );
    lsp.notify("initialized", json!({}));
    for (uri, text) in &texts {
        open(&mut lsp, uri, "opentide-yaml", text);
    }
    (lsp, texts)
}

fn pull_all(lsp: &mut Lsp, texts: &[(String, String)]) {
    for (uri, _) in texts {
        let report = lsp.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": uri } }),
        );
        assert!(report["result"]["items"].is_array(), "{report}");
    }
}

/// Every count of `opentide/__stats`.
fn counts(lsp: &mut Lsp) -> Value {
    lsp.request("opentide/__stats", Value::Null)["result"].clone()
}

/// A keystroke in the first of `texts`.
fn type_in_first(lsp: &mut Lsp, texts: &mut [(String, String)]) {
    let typed = format!("{}\n# typé 😀\n", texts[0].1);
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": texts[0].0, "version": 2 },
                "contentChanges": [{ "text": typed }] }),
    );
    texts[0].1 = typed;
}

/// Waits until the server has generated a catalog.
fn wait_for_catalog(lsp: &mut Lsp) {
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(120);
    while counts(lsp)["catalogsBuilt"] == 0 {
        assert!(
            std::time::Instant::now() < deadline,
            "the catalogs were not generated"
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

/// #2169: a root's own field catalogs arrive after the first pulls of its
/// `rules` open rules (the server generates no catalog before a path the
/// test creates exists, `OPENTIDE_LSP_HOLD_CATALOGS`); a pull installs them
/// (pulled until one does), then a keystroke in one rule is pulled. How many
/// engine analyses ran after the first pulls: once the catalogs were
/// installed, and after the keystroke.
fn engine_analyses_across_late_catalogs(scratch: &Scratch, rules: usize) -> (u64, u64) {
    let hold = scratch.0.with_extension("hold");
    let _ = std::fs::remove_file(&hold);
    let (mut lsp, mut texts) = open_rules(
        scratch,
        rules,
        &[("OPENTIDE_LSP_HOLD_CATALOGS", hold.as_os_str())],
    );
    let engine = |lsp: &mut Lsp| counts(lsp)["engineAnalyses"].as_u64().unwrap();
    pull_all(&mut lsp, &texts);
    // The thread that generates them may not have begun by the first pulls.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(120);
    let mut before = counts(&mut lsp);
    while before["catalogsStarted"] == 0 && before["catalogsBuilt"] == 0 {
        assert!(std::time::Instant::now() < deadline, "{before}");
        std::thread::sleep(std::time::Duration::from_millis(20));
        before = counts(&mut lsp);
    }
    assert_eq!(before["catalogsStarted"], 1, "{before}");
    assert_eq!(before["catalogsBuilt"], 0, "{before}");
    assert_eq!(before["catalogInstalled"], false, "{before}");
    let first = engine(&mut lsp);
    assert_eq!(first, rules as u64, "each rule once");

    std::fs::write(&hold, "").unwrap();
    wait_for_catalog(&mut lsp);
    // `catalogsBuilt` counts a catalog before the server can hand it out (the
    // root's own thread is joined once finished), so a pull right after the
    // count can still find none to install: pull until one did.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(120);
    loop {
        pull_all(&mut lsp, &texts);
        let arrived = counts(&mut lsp);
        if arrived["catalogInstalled"] == true {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "the catalogs were generated but never installed: {arrived}"
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    // The pull that installed them can have been any of the rules': each has
    // been pulled since after this.
    pull_all(&mut lsp, &texts);
    let installed = engine(&mut lsp) - first;
    type_in_first(&mut lsp, &mut texts);
    pull_all(&mut lsp, &texts);
    let typed = engine(&mut lsp) - first;
    let _ = std::fs::remove_file(&hold);
    (installed, typed)
}

/// #5057: a root whose configuration is the bundled one uses the catalogs
/// compiled into the engine, and the server generates none: not at its start,
/// where it held up the first diagnostics, nor later. Nor does a keystroke run
/// the engine on another open object (#2169).
#[test]
fn the_bundled_configuration_generates_no_catalog() {
    const OPEN: usize = 4;
    let scratch = workspace("bundled-catalogs", true);
    let (mut lsp, mut texts) = open_rules(&scratch, OPEN, &[]);
    pull_all(&mut lsp, &texts);
    let first = counts(&mut lsp);
    assert_eq!(first["engineAnalyses"], OPEN, "each rule once: {first}");
    type_in_first(&mut lsp, &mut texts);
    pull_all(&mut lsp, &texts);
    let typed = counts(&mut lsp);
    assert_eq!(typed["engineAnalyses"], OPEN + 1, "{typed}");
    // The server's own threads work on after the first answers: watched for a
    // while, whatever they begin.
    let watched = std::time::Instant::now() + std::time::Duration::from_secs(2);
    while std::time::Instant::now() < watched {
        pull_all(&mut lsp, &texts);
        let later = counts(&mut lsp);
        assert_eq!(later["catalogsStarted"], 0, "{later}");
        assert_eq!(later["catalogInstalled"], false, "{later}");
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
}

/// #2169: a configuration of a root's own that changes nothing a catalog reads
/// has the catalogs compiled into the engine: arriving late, they run it on no
/// open object again.
#[test]
fn a_roots_catalogs_that_say_nothing_new_run_the_engine_on_nothing_again() {
    const OPEN: usize = 4;
    let scratch = workspace("late-equal-catalogs", true);
    let configurations = scratch.0.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(
        configurations.join("documentation.toml"),
        "folder_index_pages = false\n",
    )
    .unwrap();
    let hold = scratch.0.with_extension("hold");
    let _ = std::fs::remove_file(&hold);
    let (mut lsp, mut texts) = open_rules(
        &scratch,
        OPEN,
        &[("OPENTIDE_LSP_HOLD_CATALOGS", hold.as_os_str())],
    );
    pull_all(&mut lsp, &texts);
    std::fs::write(&hold, "").unwrap();
    wait_for_catalog(&mut lsp);
    // The thread ends just after it counts its catalog: pulled a while, so
    // that the catalog is handed out.
    for _ in 0..20 {
        pull_all(&mut lsp, &texts);
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    type_in_first(&mut lsp, &mut texts);
    pull_all(&mut lsp, &texts);
    let typed = counts(&mut lsp);
    let _ = std::fs::remove_file(&hold);
    assert_eq!(typed["engineAnalyses"], OPEN + 1, "{typed}");
    assert_eq!(typed["catalogInstalled"], false, "{typed}");
}

/// #2169: a root's own catalogs (its teams, from `deployment.toml`) hold
/// something else than the engine's: arriving late, they are what every
/// open object of the root is analysed with from then on, so the engine
/// runs on each again.
#[test]
fn a_roots_own_catalogs_arriving_late_run_the_engine_again() {
    const OPEN: usize = 4;
    let scratch = workspace("late-own-catalogs", true);
    let configurations = scratch.0.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(
        configurations.join("deployment.toml"),
        "[[responders]]\nname = \"Équipe 😀\"\ndescription = \"Our own\"\n",
    )
    .unwrap();
    let (installed, typed) = engine_analyses_across_late_catalogs(&scratch, OPEN);
    assert_eq!(
        installed, OPEN as u64,
        "the root's own catalogs did not reach every open rule"
    );
    assert_eq!(typed, installed + 1, "the keystroke's rule alone");
}

/// The `esql_unavailable` diagnostics of the document, pulled now: severity
/// and message.
fn esql_unavailable(lsp: &mut Lsp, uri: &str) -> Vec<(u64, String)> {
    let reply = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    reply["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{reply}"))
        .iter()
        .filter(|d| d["code"] == "esql_unavailable")
        .map(|d| {
            (
                d["severity"].as_u64().unwrap(),
                d["message"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

/// #1943: the engine's analysis is kept per text, so a change to the Elastic
/// tenants (`elastic.toml`, which the engine reads) must reach an open
/// Elastic rule whose text did not change: on disk with a watcher, as an
/// open buffer, when that buffer closes, and when the file is deleted. A
/// keystroke in another object does not take the finding away.
#[test]
fn elastic_tenants_changes_reach_an_open_elastic_rule_under_the_engine_cache() {
    let tenants = |version: &str| {
        format!("[[tenants]]\nname = \"é😀\"\n[tenants.setup]\nversion = \"{version}\"\n")
    };
    let scratch = workspace("engine-cache-elastic-tenants", true);
    let root = &scratch.0;
    let platforms = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    let elastic = platforms.join("elastic.toml");
    std::fs::write(&elastic, tenants("9.5")).unwrap();
    let elastic_uri = file_uri(&elastic);

    let rule_path = root.join("objects/rules/elastic-rule.yaml");
    let rule = format!(
        "{}  elastic:\n    type: esql\n    query: 'FROM logs-* | STATS a = ABSENT(host.name)'\n",
        fixture(RULE)
            .replace("8003-000000000001", "8003-000000000201")
            .replace("name: Sentinel KQL Rule", "name: Elastic rule é😀")
    );
    std::fs::write(&rule_path, &rule).unwrap();
    let rule_uri = file_uri(&rule_path);
    let other = fixture(RULE);
    let other_uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));

    let (mut lsp, _) = start(json!({
        "capabilities": watching_relative(),
        "rootUri": file_uri(root)
    }));
    workspace_pull_codes(&mut lsp);
    open(&mut lsp, &rule_uri, "opentide-yaml", &rule);
    open(&mut lsp, &other_uri, "opentide-yaml", &other);
    assert!(
        esql_unavailable(&mut lsp, &rule_uri).is_empty(),
        "9.5 has ABSENT"
    );

    // (A) On disk, 9.5 to 8.19, with the watcher's event.
    std::fs::write(&elastic, tenants("8.19")).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": elastic_uri, "type": 2 }] }),
    );
    let on_8_19 = esql_unavailable(&mut lsp, &rule_uri);
    assert_eq!(on_8_19.len(), 1, "{on_8_19:?}");
    assert_eq!(on_8_19[0].0, 2, "a warning: {on_8_19:?}");
    assert!(
        on_8_19[0].1.contains("Elasticsearch 8.19 rejects it"),
        "{on_8_19:?}"
    );

    // A keystroke in another open object keeps it.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": other_uri, "version": 2 },
                "contentChanges": [{ "text": format!("{other}\n# typé 😀\n") }] }),
    );
    assert_eq!(esql_unavailable(&mut lsp, &rule_uri), on_8_19);

    // (B) The open buffer wins over the disk: edited to 9.5, the finding goes.
    open(&mut lsp, &elastic_uri, "toml", &tenants("8.19"));
    assert_eq!(esql_unavailable(&mut lsp, &rule_uri), on_8_19);
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": elastic_uri, "version": 2 },
                "contentChanges": [{ "text": tenants("9.5") }] }),
    );
    assert!(
        esql_unavailable(&mut lsp, &rule_uri).is_empty(),
        "the buffer's 9.5 did not reach the rule"
    );

    // (C) Closed: the disk's 8.19 again.
    lsp.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": elastic_uri } }),
    );
    assert_eq!(esql_unavailable(&mut lsp, &rule_uri), on_8_19);

    // (D) Deleted: no declared stack, so every supported line is checked and
    // the finding names none.
    std::fs::remove_file(&elastic).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": elastic_uri, "type": 3 }] }),
    );
    let undeclared = esql_unavailable(&mut lsp, &rule_uri);
    assert_eq!(undeclared.len(), 1, "{undeclared:?}");
    assert_eq!(undeclared[0].0, 4, "hint: {undeclared:?}");
    assert!(
        !undeclared[0].1.contains("Elasticsearch 8.19 rejects it"),
        "{undeclared:?}"
    );
}

/// #2266: two object files under `objects/` can name one file: a link to
/// another object file. A watcher reports one of the two paths (a write
/// through the link reports the target, as VS Code's watcher does; a write
/// to the target reports the target alone), and the workspace pull then
/// reports both with the new text's findings, as a fresh server does.
#[cfg(unix)]
#[test]
fn a_watcher_event_for_one_of_two_linked_object_files_reads_both_again() {
    for reported in ["the link", "the target"] {
        let scratch = workspace(&format!("linked-objects-{}", reported.len()), true);
        let root = &scratch.0;
        let objects = root.join("objects");
        std::fs::remove_file(objects.join("rules/rule-1.0.yaml")).unwrap();
        std::fs::create_dir_all(objects.join("linked")).unwrap();
        let target = objects.join("linked/target.yaml");
        let link = objects.join("rules/r1.yaml");
        std::fs::write(&target, fixture(RULE)).unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let (mut lsp, _) = start(json!({
            "capabilities": watching_relative(),
            "rootUri": file_uri(root)
        }));
        let (link_uri, target_uri) = (file_uri(&link), file_uri(&target));
        let unknown = "kql_unknown_table".to_string();
        let codes = |lsp: &mut Lsp, uri: &str| -> Vec<String> {
            let items = workspace_pull_items(lsp);
            let found: Vec<_> = items.iter().filter(|(item, _)| item == uri).collect();
            assert_eq!(found.len(), 1, "{reported}: {uri}: {items:?}");
            found[0].1.clone()
        };
        for uri in [&link_uri, &target_uri] {
            assert!(!codes(&mut lsp, uri).contains(&unknown), "{reported}");
        }

        // The query reads a table nothing declares, written through the link.
        let edited = fixture(RULE).replace("SecurityEvent", "Contoso_Audit_CL");
        std::fs::write(&link, &edited).unwrap();
        let uri = if reported == "the link" {
            &link_uri
        } else {
            &target_uri
        };
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": uri, "type": 2 }] }),
        );
        for (what, uri) in [("link", &link_uri), ("target", &target_uri)] {
            assert!(
                codes(&mut lsp, uri).contains(&unknown),
                "reported {reported}: the {what} keeps the old analysis"
            );
        }

        // And back: the table is declared nowhere, so it is the old text's.
        std::fs::write(&target, fixture(RULE)).unwrap();
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": uri, "type": 2 }] }),
        );
        for (what, uri) in [("link", &link_uri), ("target", &target_uri)] {
            assert!(
                !codes(&mut lsp, uri).contains(&unknown),
                "reported {reported}: the {what} keeps the new analysis"
            );
        }
    }
}

/// The result ids a client holds after `report`, as the next pull sends them.
fn pull_ids(report: &Value) -> Vec<Value> {
    report["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| {
            let id = item.get("resultId").or_else(|| {
                item.get("unchangedDocumentDiagnosticReport")
                    .map(|unchanged| &unchanged["resultId"])
            });
            json!({ "uri": item["uri"], "value": id.unwrap() })
        })
        .collect()
}

/// Each file `report` reports, with the kind of its report.
fn pull_kinds(report: &Value) -> Vec<(String, String)> {
    report["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| {
            (
                item["uri"].as_str().unwrap().to_string(),
                item["kind"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

/// #2502: a workspace pull of an unchanged workspace visits no file, and
/// answers `unchanged` for each file the client holds a result id of; so
/// does a pull after a keystroke in an open object. A closed file written on
/// disk is visited again, and only it is answered in full.
#[test]
fn an_unchanged_workspace_pull_visits_no_file() {
    let scratch = workspace("workspace-pull-visits", true);
    unchanged_pull_visits_no_file(&scratch.0);
}

/// A pull that repeats the last one is answered from the kept bytes, whatever
/// its token: with this request's own id, and no longer once a file changed
/// or the client holds other ids.
#[test]
fn a_repeated_workspace_pull_is_answered_as_the_first_was() {
    let scratch = workspace("workspace-pull-repeated", true);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let hits = |lsp: &mut Lsp| {
        lsp.request("opentide/__stats", Value::Null)["result"]["repeatedPulls"]
            .as_u64()
            .unwrap()
    };
    let pull = |lsp: &mut Lsp, previous: &[Value], token: &str| {
        lsp.request(
            "workspace/diagnostic",
            json!({ "previousResultIds": previous, "partialResultToken": token }),
        )
    };
    let first = pull(&mut lsp, &[], "a");
    let held = pull_ids(&first);
    let unchanged = pull(&mut lsp, &held, "b");
    assert_eq!(hits(&mut lsp), 0, "the first pull with these ids");
    let repeated = pull(&mut lsp, &held, "c");
    assert_eq!(hits(&mut lsp), 1);
    assert_eq!(repeated["result"], unchanged["result"]);
    assert_ne!(repeated["id"], unchanged["id"]);

    // The client lost what it held: every file in full, as at first.
    let full = pull(&mut lsp, &[], "d");
    assert_eq!(hits(&mut lsp), 1);
    assert_eq!(full["result"], first["result"]);

    // A file changed: the ids are those of the kept answer, the answer is not.
    pull(&mut lsp, &held, "e");
    let before = hits(&mut lsp);
    let rule = root.join("objects/rules/rule-1.0.yaml");
    std::fs::write(
        &rule,
        fixture(RULE).replace("severity: High", "severity: Nope"),
    )
    .unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&rule), "type": 2 }] }),
    );
    let written = pull(&mut lsp, &held, "f");
    assert_eq!(hits(&mut lsp), before);
    let full: Vec<String> = pull_kinds(&written)
        .into_iter()
        .filter(|(_, kind)| kind == "full")
        .map(|(uri, _)| uri)
        .collect();
    assert_eq!(full, vec![file_uri(&rule)]);
}

/// A duplicate's finding on a closed file points at the UUID's line in the
/// open one: a line typed above it moves that, and the next workspace pull
/// says so, as a fresh server's does.
#[test]
fn a_closed_duplicate_points_at_the_open_files_line_as_it_moves() {
    let scratch = workspace("workspace-pull-duplicate", true);
    let root = &scratch.0;
    let copy = root.join("objects/rules/zz-copy.yaml");
    std::fs::write(&copy, fixture(RULE)).unwrap();
    let mut capabilities = watching_relative();
    capabilities["textDocument"]["publishDiagnostics"] = json!({ "relatedInformation": true });
    capabilities["textDocument"]["diagnostic"]["relatedInformation"] = json!(true);
    let params = json!({ "capabilities": capabilities, "rootUri": file_uri(root) });
    let rule = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    // The line each closed file's finding points at.
    let pointed = |lsp: &mut Lsp| -> Vec<u64> {
        let report = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|item| item["uri"] == file_uri(&copy).as_str())
            .flat_map(|item| item["items"].as_array().unwrap())
            .filter(|found| found["code"] == "duplicate_id")
            .flat_map(|found| found["relatedInformation"].as_array().unwrap())
            .map(|related| {
                related["location"]["range"]["start"]["line"]
                    .as_u64()
                    .unwrap()
            })
            .collect()
    };
    let (mut lsp, _) = start(params.clone());
    open(&mut lsp, &rule, "opentide-yaml", &fixture(RULE));
    let before = pointed(&mut lsp);
    assert_eq!(before.len(), 1);
    let typed = format!("# typed\n{}", fixture(RULE));
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": rule, "version": 2 },
                "contentChanges": [{ "text": typed }] }),
    );
    let after = pointed(&mut lsp);
    let (mut fresh, _) = start(params);
    open(&mut fresh, &rule, "opentide-yaml", &typed);
    assert_eq!(after, pointed(&mut fresh));
    assert_eq!(after, [before[0] + 1]);
}

/// The first pull of a client that watches files analyses the closed ones on
/// several threads; that of a client that watches nothing, one after another.
/// Both find the same, in rules that read each configuration the analysis
/// takes from the workspace: Elastic's tenants, Sysdig's definitions and
/// policies, Splunk's macros.
#[test]
fn closed_files_analysed_side_by_side_find_what_one_after_another_does() {
    let scratch = workspace("workspace-pull-parallel", true);
    let root = &scratch.0;
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    let platforms = ".opentide/configurations/platforms";
    write(
        &format!("{platforms}/elastic.toml"),
        "[[tenants]]\nname = \"old\"\n[tenants.setup]\nversion = \"8.19\"\n",
    );
    write(
        &format!("{platforms}/splunk.toml"),
        "[[tenants]]\nname = \"prod\"\n\n[[macros]]\nname = \"corp_hosts\"\nargs = [\"site\"]\ndefinition = \"host=$site$-*\"\ntenants = [\"prod\"]\n",
    );
    write(
        &format!("{platforms}/sysdig.toml"),
        "[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"us2\"\n\n[[macros]]\nname = \"ws_macro\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n",
    );
    let snapshot = ".opentide/catalogs/sysdig/us2";
    write(
        &format!("{snapshot}/meta.json"),
        r#"{"taken": "t", "tenant": "us2", "url": "https://sysdig.invalid"}"#,
    );
    write(
        &format!("{snapshot}/policies.json"),
        r#"[{"enabled": false, "id": 102, "managed": false, "name": "Quiet", "type": "falco"}]"#,
    );
    // Enough of each for more than one batch.
    for n in 0..50 {
        let head = |kind: char| {
            format!(
                "name: {kind} {n}\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000{kind}{n:04}\n  schema: rule::1.0\nconfigurations:\n"
            )
        };
        write(
            &format!("objects/rules/elastic-{n}.yaml"),
            &format!(
                "{}  elastic:\n    type: esql\n    query: 'FROM logs-* | STATS a = ABSENT(host.name)'\n",
                head('a')
            ),
        );
        write(
            &format!("objects/rules/splunk-{n}.yaml"),
            &format!(
                "{}  splunk:\n    query: 'index=a `corp_hosts` `corp_nope`'\n",
                head('b')
            ),
        );
        write(
            &format!("objects/rules/sysdig-{n}.yaml"),
            &format!(
                "{}  sysdig:\n    schema: platform::sysdig::1.1\n    tenants: [us2]\n    condition: ws_macro and proc.name = bash\n    output: shell %proc.name\n    policies:\n      - 102\n",
                head('c')
            ),
        );
    }
    let found = |capabilities: Value| -> std::collections::BTreeMap<String, Value> {
        let (mut lsp, _) =
            start(json!({ "capabilities": capabilities, "rootUri": file_uri(root) }));
        let report = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{report}"))
            .iter()
            .map(|item| {
                (
                    item["uri"].as_str().unwrap().to_owned(),
                    item["items"].clone(),
                )
            })
            .collect()
    };
    let side_by_side = found(watching_relative());
    let one_by_one = found(json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true } }
    }));
    for (name, code) in [
        ("elastic-7", "esql_unavailable"),
        ("splunk-7", "splunk_macro_arity"),
        ("sysdig-7", "sysdig_falco_not_deployed"),
        ("sysdig-7", "sysdig_policy_disabled"),
    ] {
        let uri = file_uri(&root.join(format!("objects/rules/{name}.yaml")));
        let codes = codes_of(side_by_side[&uri].as_array().unwrap());
        assert!(
            codes.iter().any(|found| found.contains(code)),
            "{name}: no {code} in {codes:?}"
        );
    }
    assert_eq!(side_by_side.len(), one_by_one.len());
    for (uri, items) in &one_by_one {
        assert_eq!(&side_by_side[uri], items, "{uri}");
    }
}

/// The same with the root named through a symbolic link, as macOS's
/// temporary folder (`/var` is `/private/var`) and Windows' (`RUNNER~1` for
/// the long name) name it: the workspace reports the files that changed under
/// the resolved folder, the editor opens them under the link (#2565).
#[cfg(unix)]
#[test]
fn an_unchanged_workspace_pull_through_a_symbolic_link_visits_no_file() {
    let scratch = workspace("workspace-pull-visits-real", true);
    let link = scratch.0.parent().unwrap().join(format!(
        "opentide-e2e-link-{}",
        scratch.0.file_name().unwrap().to_string_lossy()
    ));
    let _ = std::fs::remove_file(&link);
    std::os::unix::fs::symlink(&scratch.0, &link).unwrap();
    unchanged_pull_visits_no_file(&link);
    let _ = std::fs::remove_file(&link);
}

fn unchanged_pull_visits_no_file(root: &std::path::Path) {
    let (mut lsp, _) =
        start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) }));
    let objective = file_uri(&root.join("objects/objectives/objective-1.0.yaml"));
    let objective_text = fixture(OBJECTIVE);
    open(&mut lsp, &objective, "opentide-yaml", &objective_text);
    let stat = |lsp: &mut Lsp, key: &str| {
        lsp.request("opentide/__stats", Value::Null)["result"][key]
            .as_u64()
            .unwrap()
    };
    let pull = |lsp: &mut Lsp, previous: &[Value]| {
        lsp.request(
            "workspace/diagnostic",
            json!({ "previousResultIds": previous }),
        )
    };
    let first = pull(&mut lsp, &[]);
    assert!(pull_kinds(&first).iter().all(|(_, kind)| kind == "full"));
    let visited = stat(&mut lsp, "filesVisited");
    assert!(visited > 0);

    let held = pull_ids(&first);
    let again = pull(&mut lsp, &held);
    assert!(
        pull_kinds(&again)
            .iter()
            .all(|(_, kind)| kind == "unchanged")
    );
    assert_eq!(stat(&mut lsp, "filesVisited"), visited, "an unchanged pull");

    // A keystroke in the open object.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": objective, "version": 2 },
                "contentChanges": [{ "text": format!("{objective_text}\n# typed\n") }] }),
    );
    let typed = pull(&mut lsp, &pull_ids(&again));
    assert!(
        pull_kinds(&typed)
            .iter()
            .all(|(_, kind)| kind == "unchanged")
    );
    assert_eq!(stat(&mut lsp, "filesVisited"), visited, "after a keystroke");

    // The rule, closed, written on disk: it alone is visited and reported.
    let rule = root.join("objects/rules/rule-1.0.yaml");
    std::fs::write(
        &rule,
        fixture(RULE).replace("severity: High", "severity: Nope"),
    )
    .unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&rule), "type": 2 }] }),
    );
    let written = pull(&mut lsp, &pull_ids(&typed));
    let full: Vec<String> = pull_kinds(&written)
        .into_iter()
        .filter(|(_, kind)| kind == "full")
        .map(|(uri, _)| uri)
        .collect();
    assert_eq!(full, vec![file_uri(&rule)]);
    assert!(stat(&mut lsp, "filesVisited") > visited);
    let fresh = start(json!({ "capabilities": watching_relative(), "rootUri": file_uri(root) })).0;
    let mut fresh = fresh;
    open(&mut fresh, &objective, "opentide-yaml", &objective_text);
    let fresh = pull(&mut fresh, &[]);
    let by_uri = |report: &Value| -> Vec<(String, Value)> {
        let mut found: Vec<(String, Value)> = report["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|item| item["kind"] == "full")
            .map(|item| {
                (
                    item["uri"].as_str().unwrap().to_string(),
                    item["items"].clone(),
                )
            })
            .collect();
        found.sort_by(|a, b| a.0.cmp(&b.0));
        found
    };
    let written_all = pull(&mut lsp, &[]);
    assert_eq!(
        by_uri(&written_all),
        by_uri(&fresh),
        "as a fresh server reports"
    );
}

/// #2502: a workspace pull that finds a message already waiting stands aside
/// before it does anything, however small the workspace: a pull shorter than
/// the time a running pull needs before it may yield (20 ms) still lets a
/// completion sent as it began go first.
#[test]
fn a_workspace_pull_yields_at_its_start_to_a_waiting_completion() {
    let scratch = rules_workspace("pull-yields-at-start", 3);
    let root = &scratch.0;
    let (mut lsp, _) =
        start(json!({ "capabilities": pulling_and_watching(), "rootUri": file_uri(root) }));
    let register = lsp.read();
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));
    let uri = file_uri(&root.join("objects/rules/rule-1.0.yaml"));
    open(&mut lsp, &uri, "opentide-yaml", &fixture(RULE));
    let release = root.join("released");
    pulls_paused_until(&mut lsp, &uri, &release);
    send(
        &mut lsp,
        3,
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 1, "character": 0 },
                "context": { "triggerKind": 1 } }),
    );
    std::fs::write(&release, "").unwrap();
    let seen = until_response(&mut lsp, 2);
    let answered: Vec<i64> = seen
        .iter()
        .filter(|message| message.get("method").is_none())
        .filter_map(|message| message["id"].as_i64())
        .collect();
    let at = |id: i64| answered.iter().position(|seen| *seen == id).unwrap();
    assert!(
        at(3) < at(2),
        "the completion waited for the pull: {answered:?}"
    );
    let yields = lsp.request("opentide/__stats", Value::Null)["result"]["pullYields"]
        .as_u64()
        .unwrap();
    assert_eq!(yields, 1);
}

/// #2849: a lone `\r` and a `\r\n` end a line as LSP 3.17 says, so a client
/// that splits the text itself reads the server's positions at the same
/// places: diagnostics, hover, semantic tokens and an edit of a range.
#[test]
fn a_lone_cr_and_crlf_end_lines_for_every_answer() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/breaks.kql";
    // Lines: "SecurityEvent", "| wher EventID == 4688", "| projct Account".
    let text = "SecurityEvent\r| wher EventID == 4688\r\n| projct Account";
    open(&mut lsp, uri, "kql", text);
    let diagnostics = published_for(&mut lsp, uri);
    let range_of = |word: &str| -> Value {
        diagnostics
            .iter()
            .find(|d| d["message"].as_str().unwrap().contains(word))
            .unwrap_or_else(|| panic!("{word}: {diagnostics:#?}"))["range"]
            .clone()
    };
    // Each range starts at its word and ends on its own line, before the break.
    let wher = range_of("wher");
    assert_eq!(
        wher["start"],
        json!({ "line": 1, "character": 2 }),
        "{wher}"
    );
    assert_eq!(wher["end"]["line"], 1, "{wher}");
    let projct = range_of("projct");
    assert_eq!(
        projct["start"],
        json!({ "line": 2, "character": 2 }),
        "{projct}"
    );
    assert_eq!(projct["end"]["line"], 2, "{projct}");

    // Hover names the word at the client's position on line 2.
    let hover = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 2, "character": 9 } }),
    );
    assert!(
        hover["result"]["contents"]["value"]
            .as_str()
            .unwrap_or("")
            .contains("Account"),
        "{hover}"
    );

    // Semantic tokens move to the next line at each break: three lines hold
    // tokens, the last two starting at column 0 after a `|`.
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data: Vec<u64> = tokens["result"]["data"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| n.as_u64().unwrap())
        .collect();
    let (mut line, mut column, mut starts) = (0, 0, Vec::new());
    for token in data.chunks(5) {
        line += token[0];
        column = if token[0] == 0 {
            column + token[1]
        } else {
            token[1]
        };
        starts.push((line, column));
    }
    assert_eq!(starts.first(), Some(&(0, 0)), "{starts:?}");
    assert!(
        starts.contains(&(1, 0)) && starts.contains(&(2, 0)),
        "{starts:?}"
    );
    assert!(starts.iter().all(|&(l, _)| l <= 2), "{starts:?}");

    // An edit of a range replaces the word the client sees at it, and a
    // column past the line's end inserts before the line's break.
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [
            { "range": { "start": { "line": 1, "character": 2 }, "end": { "line": 1, "character": 6 } }, "text": "where" },
            { "range": { "start": { "line": 2, "character": 99 }, "end": { "line": 2, "character": 99 } }, "text": " | take 1" }
        ] }),
    );
    let diagnostics = published_for(&mut lsp, uri);
    assert!(
        diagnostics
            .iter()
            .all(|d| !d["message"].as_str().unwrap().contains("wher ")),
        "{diagnostics:#?}"
    );
}

/// #3313: the selection chain and the folding ranges read lines as LSP 3.17
/// does. Over a text whose lines end in a lone `\r`, a request at (1,3) used to
/// get the whole document as its one line.
#[test]
fn a_lone_cr_ends_lines_for_selection_and_folding_ranges() {
    let (mut lsp, _) = start(json!({ "capabilities": {} }));
    let uri = "file:///tmp/cr-ranges.kql";
    open(&mut lsp, uri, "kql", "SecurityEvent\r| wher x\r| take 1\r");
    let _ = published_for(&mut lsp, uri);
    let chain = lsp.request(
        "textDocument/selectionRange",
        json!({ "textDocument": { "uri": uri }, "positions": [{ "line": 1, "character": 3 }] }),
    );
    assert_eq!(
        chain["result"][0]["range"],
        json!({ "start": { "line": 1, "character": 0 }, "end": { "line": 1, "character": 8 } }),
        "{chain}"
    );

    let yaml = "file:///tmp/cr-fold.yaml";
    open(&mut lsp, yaml, "opentide-yaml", "a:\r  b\r  c\rd:\r  e\r");
    let folds = lsp.request(
        "textDocument/foldingRange",
        json!({ "textDocument": { "uri": yaml } }),
    );
    assert!(folds["result"].is_array(), "{folds}");
    let lines: Vec<(u64, u64)> = folds["result"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| {
            (
                f["startLine"].as_u64().unwrap(),
                f["endLine"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(lines, [(0, 2), (3, 4)], "{folds}");
}

/// The params of the workspace pull `id`, with a token for its parts.
fn in_parts(id: i64, previous: &Value) -> Value {
    json!({ "previousResultIds": previous, "partialResultToken": format!("parts-{id}") })
}

fn pull_in_parts(lsp: &mut Lsp, id: i64, previous: &Value) {
    send(lsp, id, "workspace/diagnostic", in_parts(id, previous));
}

/// What `messages` report under the token of pull `id`: the reports of each
/// part, in order.
fn parts_of(messages: &[Value], id: i64) -> Vec<Vec<Value>> {
    messages
        .iter()
        .filter(|message| message["method"] == "$/progress")
        .map(|message| {
            assert_eq!(message["params"]["token"], format!("parts-{id}"));
            message["params"]["value"]["items"]
                .as_array()
                .unwrap_or_else(|| panic!("{message}"))
                .clone()
        })
        .collect()
}

/// #4817: a client that gives a `partialResultToken` is sent the reports of
/// the files that are ready while the others are analysed, before the answer,
/// which is then empty (LSP: the whole result is in the parts). Together they
/// are what a client without a token is answered, each file once.
#[test]
fn a_workspace_pull_with_a_token_sends_what_is_ready_first() {
    let scratch = rules_workspace("pull-in-parts", 1200);
    let params = json!({
        "capabilities": pulling_and_watching(), "rootUri": file_uri(&scratch.0)
    });
    let (mut whole, _) = start(params.clone());
    let whole = whole.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let whole = whole["result"]["items"].as_array().unwrap();

    let (mut lsp, _) = start(params);
    pull_in_parts(&mut lsp, 700, &json!([]));
    let seen = until_response(&mut lsp, 700);
    assert_eq!(seen.last().unwrap()["result"], json!({ "items": [] }));
    let parts = parts_of(&seen, 700);
    assert!(parts.len() > 1, "{} parts", parts.len());
    assert_eq!(&parts.concat(), whole);

    // Asked again with what it holds: nothing to send in parts, one answer.
    let held: Vec<Value> = whole
        .iter()
        .map(|item| json!({ "uri": item["uri"], "value": item["resultId"] }))
        .collect();
    pull_in_parts(&mut lsp, 701, &json!(held));
    let seen = until_response(&mut lsp, 701);
    assert_eq!(parts_of(&seen, 701), Vec::<Vec<Value>>::new());
    let again = seen.last().unwrap()["result"]["items"].as_array().unwrap();
    assert_eq!(again.len(), whole.len());
    assert!(again.iter().all(|item| item["kind"] == "unchanged"));
}

/// A pull that sent parts yields to what the client sent meanwhile, and goes
/// on from there: a file it reported that changed since is reported again, one
/// that is gone is cleared, and what the client then shows is what a fresh
/// server finds.
#[test]
fn a_file_that_changes_after_its_part_was_sent_is_reported_again() {
    let scratch = rules_workspace("pull-parts-change", 1500);
    let params = json!({
        "capabilities": pulling_and_watching(), "rootUri": file_uri(&scratch.0)
    });
    let (mut lsp, _) = start(params.clone());
    pull_in_parts(&mut lsp, 700, &json!([]));
    // What the client shows: the last report of each file.
    let mut shown = std::collections::BTreeMap::new();
    let mut ids = std::collections::BTreeMap::new();
    let mut show = |items: &Value| {
        for item in items.as_array().unwrap() {
            if item["kind"] == "full" {
                let uri = item["uri"].as_str().unwrap().to_owned();
                ids.insert(uri.clone(), item["resultId"].clone());
                shown.insert(uri, item["items"].clone());
            }
        }
        ids.clone()
    };
    let mut changed = false;
    loop {
        let message = lsp.read_any();
        if message["id"] == 700 && message.get("method").is_none() {
            show(&message["result"]["items"]);
            break;
        }
        if message["method"] != "$/progress" {
            continue;
        }
        let items = &message["params"]["value"]["items"];
        show(items);
        if changed {
            continue;
        }
        changed = true;
        let path = |at: usize| {
            let uri = items[at]["uri"].as_str().unwrap();
            let name = uri.rsplit('/').next().unwrap();
            scratch.0.join("objects/rules").join(name)
        };
        let (edited, gone) = (path(0), path(1));
        let text = std::fs::read_to_string(&edited).unwrap();
        std::fs::write(&edited, text.replace("schema: rule::", "schema: rul::")).unwrap();
        std::fs::remove_file(&gone).unwrap();
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [
                { "uri": file_uri(&edited), "type": 2 }, { "uri": file_uri(&gone), "type": 3 }
            ] }),
        );
    }
    assert!(changed, "no part was sent");
    // Made before the change came, on a fast machine: the next pull says it.
    let held: Vec<Value> = show(&json!([]))
        .iter()
        .map(|(uri, id)| json!({ "uri": uri, "value": id }))
        .collect();
    let next = lsp.request("workspace/diagnostic", json!({ "previousResultIds": held }));
    show(&next["result"]["items"]);
    shown.retain(|_, items| !items.as_array().unwrap().is_empty());
    let (mut fresh, _) = start(params);
    let fresh = fresh.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let fresh: std::collections::BTreeMap<String, Value> = fresh["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|item| !item["items"].as_array().unwrap().is_empty())
        .map(|item| {
            (
                item["uri"].as_str().unwrap().to_owned(),
                item["items"].clone(),
            )
        })
        .collect();
    assert_eq!(shown, fresh);
}

/// A small workspace is answered at once, token or not.
#[test]
fn a_small_workspace_is_not_sent_in_parts() {
    let scratch = workspace("pull-one-part", true);
    let (mut lsp, _) = start(json!({
        "capabilities": pulling_and_watching(), "rootUri": file_uri(&scratch.0)
    }));
    pull_in_parts(&mut lsp, 700, &json!([]));
    let seen = until_response(&mut lsp, 700);
    assert!(parts_of(&seen, 700).is_empty());
    let answer = seen.last().unwrap();
    assert_eq!(answer["result"]["items"].as_array().unwrap().len(), 2);
}

/// Send pull `id` and say whether it is answered, not held: the server counts
/// the pulls it holds. Asked until one of the two is so, since a pull yields
/// to each question.
fn is_answered(lsp: &mut Lsp, id: i64, params: Value) -> bool {
    let held = |stats: &Value| stats["result"]["heldPulls"].as_u64().unwrap();
    let before = held(&lsp.request("opentide/__stats", Value::Null));
    send(lsp, id, "workspace/diagnostic", params);
    for probe in id * 1000.. {
        send(lsp, probe, "opentide/__stats", Value::Null);
        let seen = until_response(lsp, probe);
        if seen
            .iter()
            .any(|message| message["id"] == id && message.get("method").is_none())
        {
            return true;
        }
        if held(seen.last().unwrap()) > before {
            return false;
        }
    }
    unreachable!("a pull is answered or held");
}

/// What a client sends back of `answer`'s reports.
fn result_ids(answer: &Value) -> Value {
    let items = answer["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{answer}"));
    items
        .iter()
        .map(|item| json!({ "uri": item["uri"], "value": item["resultId"] }))
        .collect()
}

/// #4817: with `holdWorkspaceDiagnostics`, a workspace pull that would say
/// nothing new waits, while other requests are answered, until something
/// changes; a cancellation, the next pull and `shutdown` answer it.
#[test]
fn a_held_workspace_pull_is_answered_once_something_changes() {
    let scratch = workspace("pull-held", true);
    let (mut lsp, _) = start(json!({
        "capabilities": pulling_and_watching(),
        "rootUri": file_uri(&scratch.0),
        "initializationOptions": { "holdWorkspaceDiagnostics": true }
    }));
    // The first has something to say: it is not held.
    pull_in_parts(&mut lsp, 700, &json!([]));
    let first = until_response(&mut lsp, 700).pop().unwrap();
    let held = result_ids(&first);
    assert_eq!(held.as_array().unwrap().len(), 2, "{first}");

    assert!(!is_answered(&mut lsp, 701, in_parts(701, &held)));
    let rule = scratch.0.join("objects/rules/rule-1.0.yaml");
    std::fs::write(
        &rule,
        fixture(RULE).replace("schema: rule::", "schema: rul::"),
    )
    .unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&rule), "type": 2 }] }),
    );
    let answer = until_response(&mut lsp, 701).pop().unwrap();
    let changed: Vec<&Value> = answer["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|item| item["kind"] == "full")
        .collect();
    assert_eq!(changed.len(), 1, "{answer}");
    assert_eq!(changed[0]["uri"], file_uri(&rule));

    // Cancelled while held.
    let held = result_ids(&answer);
    assert!(!is_answered(&mut lsp, 702, in_parts(702, &held)));
    lsp.notify("$/cancelRequest", json!({ "id": 702 }));
    let cancelled = until_response(&mut lsp, 702).pop().unwrap();
    assert_eq!(cancelled["error"]["code"], -32800, "{cancelled}");

    // The next pull takes its place, and `shutdown` answers what is held.
    assert!(!is_answered(&mut lsp, 703, in_parts(703, &held)));
    pull_in_parts(&mut lsp, 704, &held);
    let replaced = until_response(&mut lsp, 703).pop().unwrap();
    assert_eq!(replaced["result"], json!({ "items": [] }));
    send(&mut lsp, 705, "shutdown", Value::Null);
    let last = until_response(&mut lsp, 705);
    let ids: Vec<&Value> = last.iter().map(|message| &message["id"]).collect();
    assert_eq!(ids, [704, 705], "{last:?}");
    assert_eq!(last[0]["result"], json!({ "items": [] }));
}

/// A pull is held only for a host that asked: a client that pulls once and
/// waits for the answer would otherwise wait for an edit. Nor is one without
/// a token, or of a client that watches no files.
#[test]
fn a_workspace_pull_is_not_held_unasked() {
    let scratch = workspace("pull-not-held", true);
    let hold = json!({ "holdWorkspaceDiagnostics": true });
    let unwatched = json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true } }
    });
    for (capabilities, options, token) in [
        (pulling_and_watching(), json!({}), true),
        (pulling_and_watching(), hold.clone(), false),
        (unwatched, hold, true),
    ] {
        let (mut lsp, _) = start(json!({
            "capabilities": capabilities,
            "rootUri": file_uri(&scratch.0),
            "initializationOptions": options
        }));
        let first = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        let ids = result_ids(&first);
        let params = if token {
            in_parts(701, &ids)
        } else {
            json!({ "previousResultIds": ids })
        };
        assert!(is_answered(&mut lsp, 701, params), "{options}");
    }
}

/// A server for the workspace at `root`, whose client asked for its pulls to
/// be held, and the ids of its first one.
fn holding(root: &std::path::Path) -> (Lsp, Value) {
    let (mut lsp, _) = start(json!({
        "capabilities": pulling_and_watching(),
        "rootUri": file_uri(root),
        "initializationOptions": { "holdWorkspaceDiagnostics": true }
    }));
    let first = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let ids = result_ids(&first);
    assert_eq!(ids.as_array().unwrap().len(), 2, "{first}");
    (lsp, ids)
}

/// A client that spells a URI its own way (VS Code escapes a drive's `:`, and
/// a `+`) is told its reports are unchanged, and its pull is held.
#[test]
fn a_report_is_unchanged_however_the_client_spells_its_uri() {
    let scratch = workspace("pull-a+b", true);
    let (mut lsp, ids) = holding(&scratch.0);
    let respelled: Value = ids
        .as_array()
        .unwrap()
        .iter()
        .map(|id| {
            let uri = id["uri"].as_str().unwrap();
            let own = uri.replace('+', "%2B").replace("rules", "%72ules");
            assert_ne!(own, uri);
            json!({ "uri": own, "value": id["value"] })
        })
        .collect();
    let again = json!({ "previousResultIds": respelled });
    let again = lsp.request("workspace/diagnostic", again);
    let items = again["result"]["items"].as_array().unwrap();
    assert_eq!(items.len(), 2, "{again}");
    assert!(
        items.iter().all(|item| item["kind"] == "unchanged"),
        "{again}"
    );
    // Held, though a pull without a token was answered the same just before.
    assert!(!is_answered(&mut lsp, 701, in_parts(701, &respelled)));
}

/// A held pull names what the client held when it asked. A document closed
/// since may leave it with another report, so the pull is answered, and the
/// client asks again with what it holds now.
#[test]
fn closing_a_document_answers_the_held_pull() {
    let scratch = workspace("pull-held-close", true);
    let (mut lsp, ids) = holding(&scratch.0);
    let uri = file_uri(&scratch.0.join("objects/rules/rule-1.0.yaml"));
    assert!(!is_answered(&mut lsp, 701, in_parts(701, &ids)));
    let text = fixture(RULE).replace("schema: rule::", "schema: rul::");
    open(&mut lsp, &uri, "opentide-yaml", &text);
    let params = json!({ "textDocument": { "uri": uri } });
    let shown = lsp.request("textDocument/diagnostic", params.clone());
    lsp.notify("textDocument/didClose", params);
    let released = until_response(&mut lsp, 701).pop().unwrap();
    assert_eq!(released["result"], json!({ "items": [] }));

    let now: Value = ids
        .as_array()
        .unwrap()
        .iter()
        .map(|id| {
            if id["uri"] == uri.as_str() {
                json!({ "uri": uri, "value": shown["result"]["resultId"] })
            } else {
                id.clone()
            }
        })
        .collect();
    assert_ne!(now, ids);
    pull_in_parts(&mut lsp, 702, &now);
    let answer = until_response(&mut lsp, 702).pop().unwrap();
    assert_eq!(result_ids(&answer), ids, "{answer}");
}

/// A file two roots hold is reported once, so a pull that repeats what the
/// client holds finds nothing new.
#[test]
fn a_file_of_two_nested_roots_is_reported_once() {
    let scratch = workspace("pull-nested-once", true);
    let folders = json!([
        { "uri": file_uri(&scratch.0.join("objects/rules")), "name": "inner" },
        { "uri": file_uri(&scratch.0), "name": "outer" }
    ]);
    let (mut lsp, _) = start(json!({
        "capabilities": pulling_and_watching(), "workspaceFolders": folders
    }));
    let first = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let ids = result_ids(&first);
    let uris: std::collections::BTreeSet<&str> = ids
        .as_array()
        .unwrap()
        .iter()
        .map(|id| id["uri"].as_str().unwrap())
        .collect();
    assert_eq!(uris.len(), ids.as_array().unwrap().len(), "{first}");
    let again = lsp.request("workspace/diagnostic", json!({ "previousResultIds": ids }));
    let items = again["result"]["items"].as_array().unwrap();
    assert!(
        items.iter().all(|item| item["kind"] == "unchanged"),
        "{again}"
    );
}
