//! Protocol tests over stdio. The CLI never speaks JSON-RPC; `--stdio` does.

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
use std::process::{Command, Stdio};

#[test]
fn initialize_and_analyze_kql() {
    let mut lsp = Lsp::spawn();
    let init = lsp.request(
        "initialize",
        json!({
            "capabilities": {},
            "rootUri": file_uri(&repo_root())
        }),
    );
    assert_eq!(init["result"]["serverInfo"]["name"], "opentide-lsp");
    assert_eq!(init["result"]["capabilities"]["hoverProvider"], true);
    assert!(
        init["result"]["capabilities"]["signatureHelpProvider"].is_object(),
        "{init}"
    );
    lsp.notify("initialized", json!({}));

    let kql = "SecurityEvent | where EventID == 4688 | take 1";
    lsp.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": "file:///tmp/sample.kql",
                "languageId": "kql",
                "version": 1,
                "text": kql
            }
        }),
    );
    let _diag = lsp.read(); // publishDiagnostics
    let hover = lsp.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": "file:///tmp/sample.kql" },
            "position": { "line": 0, "character": 16 }
        }),
    );
    assert!(
        hover["result"]["contents"]["value"]
            .as_str()
            .unwrap_or("")
            .contains("where"),
        "{hover}"
    );

    let event_hover = lsp.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": "file:///tmp/sample.kql" },
            "position": { "line": 0, "character": 24 }
        }),
    );
    let event_md = event_hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or("");
    assert!(
        event_md.contains("EventID"),
        "column hover for EventID, got {event_hover}"
    );

    let sig = lsp.request(
        "textDocument/signatureHelp",
        json!({
            "textDocument": { "uri": "file:///tmp/sample.kql" },
            "position": { "line": 0, "character": 16 }
        }),
    );
    assert!(
        sig["result"].is_null() || sig["result"].is_object(),
        "{sig}"
    );
    lsp.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": "file:///tmp/sample.kql" },
            "contentChanges": [{ "text": "SecurityEvent | where ago(" }]
        }),
    );
    let _ = lsp.read();
    let ago = lsp.request(
        "textDocument/signatureHelp",
        json!({
            "textDocument": { "uri": "file:///tmp/sample.kql" },
            "position": { "line": 0, "character": 26 }
        }),
    );
    let label = ago["result"]["signatures"][0]["label"]
        .as_str()
        .unwrap_or("");
    assert!(
        label.contains("ago("),
        "signature must be an object, got {ago}"
    );

    kql_tokens_completion_and_highlight(&mut lsp, kql);
}

fn kql_tokens_completion_and_highlight(lsp: &mut Lsp, kql: &str) {
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": "file:///tmp/sample.kql" } }),
    );
    assert!(!tokens["result"]["data"].as_array().unwrap().is_empty());

    let pipe_src = "SecurityEvent | ";
    lsp.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": "file:///tmp/pipe.kql",
                "languageId": "kql",
                "version": 1,
                "text": pipe_src
            }
        }),
    );
    let _ = lsp.read();
    let completion = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": "file:///tmp/pipe.kql" },
            "position": { "line": 0, "character": pipe_src.len() }
        }),
    );
    assert!(
        completion["result"]
            .as_array()
            .unwrap()
            .iter()
            .any(|i| i["label"] == "where"),
        "{completion}"
    );

    let compiled = lsp.request(
        "opentide/compiledKql",
        json!({ "query": "DeviceEvents | take 1", "tenant": "t1" }),
    );
    assert_eq!(compiled["result"]["compiled"], "DeviceEvents | take 1");

    let highlight = lsp.request(
        "opentide/highlight",
        json!({ "language": "kql", "text": kql }),
    );
    assert!(
        highlight["result"]["tokens"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["capture"] == "operator.pipe")
    );

    lsp.request("shutdown", json!(null));
    lsp.notify("exit", json!({}));
}

#[test]
fn unknown_spl_command_is_published() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    lsp.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": "file:///tmp/sample.spl",
                "languageId": "spl",
                "version": 1,
                "text": "index=main | bogus foo=bar"
            }
        }),
    );
    let msg = lsp.read();
    let diags = msg["params"]["diagnostics"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(
        diags.iter().any(|d| d["code"] == "spl_unknown_command"),
        "{msg}"
    );
}

#[test]
fn a_cursor_inside_an_escape_in_a_quoted_query_is_answered() {
    // `\u00e9` decodes to a two-byte `é` whose bytes both map onto the
    // escape: a cursor on its `u` once reached the KQL engine inside the
    // character and failed the request ("not a char boundary").
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let uri = "file:///tmp/escape.yaml";
    let line = r#"    query: "SecurityEvent | where Account == \"\u00e9\"""#;
    let text = format!(
        "name: Escape\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\nconfigurations:\n  sentinel:\n{line}\n"
    );
    published_codes(&mut lsp, uri, "opentide-yaml", &text);
    let escape = line.find(r"\u00e9").unwrap();
    for character in escape..escape + r"\u00e9".len() {
        for method in ["textDocument/completion", "textDocument/hover"] {
            let reply = lsp.request(
                method,
                json!({
                    "textDocument": { "uri": uri },
                    "position": { "line": 6, "character": character }
                }),
            );
            assert!(
                reply.get("error").is_none(),
                "{method} at {character}: {reply}"
            );
        }
    }
}

#[test]
fn tide_yaml_pull_diagnostics_and_symbols() {
    let mut lsp = Lsp::spawn();
    let root = repo_root().join("crates/testdata/workspaces/tide_corpus");
    lsp.request(
        "initialize",
        json!({
            "capabilities": {},
            "rootUri": file_uri(&root)
        }),
    );
    lsp.notify("initialized", json!({}));
    let path = root.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    let uri = file_uri(&path);
    lsp.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri,
                "languageId": "opentide-yaml",
                "version": 1,
                "text": text
            }
        }),
    );
    let _ = lsp.read();
    let pull = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert_eq!(pull["result"]["kind"], "full");
    let symbols = lsp.request(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert!(
        symbols["result"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["name"] == "Sentinel KQL Rule"),
        "{symbols}"
    );

    tide_yaml_hover_completion_and_resolve(&mut lsp, &uri, &text);
}

fn tide_yaml_hover_completion_and_resolve(lsp: &mut Lsp, uri: &str, text: &str) {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions in a test document of a few lines"
    )]
    fn pos(text: &str, needle: &str) -> (u32, u32) {
        let off = text.find(needle).expect(needle);
        let line = text[..off].bytes().filter(|b| *b == b'\n').count() as u32;
        let col = text[..off]
            .rsplit_once('\n')
            .map(|(_, rest)| rest.len())
            .unwrap_or(off) as u32;
        (line, col)
    }

    let (dline, dcol) = pos(text, "description:");
    let hover = lsp.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": dline, "character": dcol }
        }),
    );
    let hover_md = hover["result"]["contents"]["value"].as_str().unwrap_or("");
    assert!(
        hover_md.contains("Description") && hover_md.contains("required"),
        "field hover, got {hover}"
    );

    let (mline, mcol) = pos(text, "  tlp:");
    let completion = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": mline, "character": mcol }
        }),
    );
    let labels: Vec<&str> = completion["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|i| i["label"].as_str())
        .collect();
    assert!(labels.contains(&"author"), "{labels:?}");
    assert!(
        completion["result"]
            .as_array()
            .unwrap()
            .iter()
            .any(|i| i["documentation"]["value"]
                .as_str()
                .is_some_and(|d| d.contains("Author"))),
        "{completion}"
    );
    assert!(
        !labels.contains(&"High"),
        "no global vocab dump: {labels:?}"
    );

    // An item as the list sent it keeps its documentation; one that names no
    // field (no `data`) is documented from no field of the models by its label.
    let author = completion["result"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["label"] == "author")
        .cloned()
        .unwrap();
    let resolve = lsp.request("completionItem/resolve", author);
    assert!(
        resolve["result"]["documentation"]["value"]
            .as_str()
            .unwrap_or("")
            .contains("Author"),
        "{resolve}"
    );
    let bare = lsp.request(
        "completionItem/resolve",
        json!({ "label": "description", "kind": 5 }),
    );
    assert!(
        bare["result"]
            .get("documentation")
            .is_none_or(Value::is_null),
        "a bare item is documented by its label: {bare}"
    );

    tide_yaml_inlay_hints_and_compiled_spl(lsp, uri);
}

fn tide_yaml_inlay_hints_and_compiled_spl(lsp: &mut Lsp, uri: &str) {
    let inlays = lsp.request(
        "textDocument/inlayHint",
        json!({
            "textDocument": { "uri": uri },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 80, "character": 0 }
            }
        }),
    );
    assert!(
        inlays["result"]
            .as_array()
            .unwrap()
            .iter()
            .any(|h| h["label"][0]["value"]
                .as_str()
                .is_some_and(|l| l.to_lowercase().contains("objective"))
                // The label leads to the object (#185 P3.5).
                && h["label"][0]["location"]["uri"]
                    .as_str()
                    .is_some_and(|u| u.ends_with("objective-0001-credential-access.yaml"))),
        "{inlays}"
    );

    let compiled_spl = lsp.request(
        "opentide/compiledSpl",
        json!({ "query": "index=main | head 1" }),
    );
    assert_eq!(compiled_spl["result"]["compiled"], "index=main | head 1");
}

#[test]
fn cli_analyze_and_highlight_never_emit_jsonrpc() {
    let file = repo_root()
        .join("crates/testdata/workspaces/tide_corpus/objects/rules/rule-0001-sentinel-kql.yaml");
    let analyze = Command::new(bin())
        .args(["analyze", file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        analyze.status.success(),
        "{}",
        String::from_utf8_lossy(&analyze.stderr)
    );
    let stdout = String::from_utf8_lossy(&analyze.stdout);
    assert!(
        !stdout.contains("jsonrpc"),
        "CLI must not speak JSON-RPC: {stdout}"
    );
    let v: Value = serde_json::from_str(&stdout).unwrap();
    assert!(v.is_array());

    let highlight = Command::new(bin())
        .args([
            "highlight",
            file.to_str().unwrap(),
            "--language",
            "opentide-yaml",
        ])
        .output()
        .unwrap();
    assert!(highlight.status.success());
    let h: Value = serde_json::from_slice(&highlight.stdout).unwrap();
    let captures: Vec<_> = h["tokens"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["capture"].as_str().unwrap())
        .collect();
    assert!(captures.contains(&"tide.property"));
    assert!(
        captures
            .iter()
            .any(|c| *c == "keyword" || *c == "function" || *c == "type"),
        "{captures:?}"
    );
}

#[test]
fn highlight_html_contains_spans() {
    let file = repo_root().join("crates/testdata/corpus/kql/take_operator__valid.kql");
    let out = Command::new(bin())
        .args(["highlight", file.to_str().unwrap(), "--html"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let html = String::from_utf8_lossy(&out.stdout);
    assert!(html.contains("<span class=\"keyword\">") && html.contains("operator-pipe"));
}

#[test]
fn tide_structure_methods_are_not_whole_buffer_stubs() {
    // An empty root: the server indexes its workspace, and `/tmp` can hold anything.
    let scratch = Scratch::new("structure");
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(&scratch.0) }),
    );
    lsp.notify("initialized", json!({}));
    let yaml = "name: Sentinel Rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n  tlp: clear\ndescription: |\n  hello\n  world\n";
    let uri = file_uri(&scratch.0.join("struct-rule.yaml"));
    let uri = uri.as_str();
    lsp.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri,
                "languageId": "opentide-yaml",
                "version": 1,
                "text": yaml
            }
        }),
    );
    let _ = lsp.read();

    let folds = lsp.request(
        "textDocument/foldingRange",
        json!({ "textDocument": { "uri": uri } }),
    );
    let ranges = folds["result"].as_array().unwrap();
    assert!(ranges.len() > 1, "{folds}");
    assert!(
        ranges
            .iter()
            .all(|r| !(r["startLine"] == 0 && r["endLine"].as_u64().unwrap() >= 4)),
        "folding must not be one whole-buffer region: {folds}"
    );

    let sel = lsp.request(
        "textDocument/selectionRange",
        json!({
            "textDocument": { "uri": uri },
            "positions": [{ "line": 2, "character": 4 }]
        }),
    );
    let parent_end = sel["result"][0]["parent"]["range"]["end"]["line"]
        .as_u64()
        .unwrap();
    assert!(
        parent_end < 5,
        "selection parent must be the metadata block, got {sel}"
    );

    let symbols = lsp.request("workspace/symbol", json!({ "query": "Sentinel Rule" }));
    let range = &symbols["result"][0]["location"]["range"];
    assert_eq!(range["start"]["line"], 0);
    assert!(
        range["end"]["character"].as_u64().unwrap() > range["start"]["character"].as_u64().unwrap()
    );

    let actions = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 4, "character": 0 }, "end": { "line": 4, "character": 4 } },
            "context": { "diagnostics": [] }
        }),
    );
    assert_eq!(actions["result"].as_array().unwrap().len(), 0, "{actions}");

    lsp.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri },
            "contentChanges": [
                { "range": { "start": { "line": 0, "character": 6 }, "end": { "line": 0, "character": 6 } }, "text": "X" },
                { "range": { "start": { "line": 0, "character": 7 }, "end": { "line": 0, "character": 7 } }, "text": "Y" }
            ]
        }),
    );
    let _ = lsp.read();
    let after = lsp.request("workspace/symbol", json!({ "query": "XYSentinel" }));
    assert!(
        !after["result"].as_array().unwrap().is_empty(),
        "both incremental edits must apply, got {after}"
    );

    lsp.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    );
    let closed = lsp.read();
    assert_eq!(closed["method"], "textDocument/publishDiagnostics");
    assert!(
        closed["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    // Closed, it is a file the workspace holds no object of: a pull is not
    // answered with a report (an empty one is what a client keeps, and a
    // finding would be a stale one) but refused for the client to ask again.
    let pull = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert!(pull.get("result").is_none(), "{pull}");
    assert_eq!(pull["error"]["code"], -32802, "{pull}");
    assert_eq!(pull["error"]["data"]["retriggerRequest"], true, "{pull}");
}

#[test]
fn elastic_languages_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // The URI suffix selects the engine when the client reports no known id.
    let cases = [
        (
            "file:///tmp/r.esql",
            "plaintext",
            "FROM logs-* METADATA _id | WEHRE x == 1",
            "esql_unknown_command",
        ),
        (
            "file:///tmp/r.eql",
            "plaintext",
            "sequence with maxspan=5w [a where true] [b where true]",
            "eql_maxspan_unit",
        ),
        (
            "file:///tmp/r.kuery",
            "plaintext",
            "message: cannot run",
            "kuery_parse_error",
        ),
        (
            "file:///tmp/r.lucene",
            "plaintext",
            "a:1 and b:2",
            "lucene_lowercase_operator",
        ),
    ];
    for (uri, language_id, text, code) in cases {
        let codes = published_codes(&mut lsp, uri, language_id, text);
        assert!(codes.iter().any(|c| c == code), "{uri}: {codes:?}");
    }
    let rule = "\
name: Elastic rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000077
  schema: rule::1.1
configurations:
  elastic:
    status: STAGING
    query: 'process.name:cmd.exe and _exists_:host.name'
    type: query
";
    let codes = published_codes(
        &mut lsp,
        "file:///tmp/objects/rules/elastic-rule.yaml",
        "yaml",
        rule,
    );
    assert!(
        codes.iter().any(|c| c == "kuery_lucene_syntax"),
        "the Elastic block's kuery query is analysed: {codes:?}"
    );
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": "file:///tmp/r.esql" } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(data.len() >= 10, "semantic tokens for .esql: {tokens}");

    // ECS completion replaces the dotted prefix already typed.
    let text = "host.name:x and process.pa";
    published_codes(&mut lsp, "file:///tmp/c.kuery", "plaintext", text);
    let items = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": "file:///tmp/c.kuery" },
            "position": { "line": 0, "character": text.len() }
        }),
    );
    let item = items["result"]
        .as_array()
        .and_then(|a| a.iter().find(|i| i["label"] == "process.parent.name"))
        .cloned()
        .unwrap_or_else(|| panic!("ECS field completion: {items}"));
    assert_eq!(
        item["textEdit"]["range"]["start"]["character"], 16,
        "{item}"
    );
    assert_eq!(item["textEdit"]["newText"], "process.parent.name");
}

/// #2930: a caret column past the end of its line is clamped to the line, and
/// so is the dotted edit: its range stays on the line and starts at the word.
#[test]
fn dotted_completion_past_the_end_of_the_line_edits_the_word() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let text = "host.name:x and process.pa\nother";
    published_codes(&mut lsp, "file:///tmp/c2930.kuery", "plaintext", text);
    let items = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": "file:///tmp/c2930.kuery" },
            "position": { "line": 0, "character": 400 }
        }),
    );
    let item = items["result"]
        .as_array()
        .and_then(|a| a.iter().find(|i| i["label"] == "process.parent.name"))
        .cloned()
        .unwrap_or_else(|| panic!("ECS field completion: {items}"));
    assert_eq!(
        item["textEdit"]["range"],
        json!({
            "start": { "line": 0, "character": 16 },
            "end": { "line": 0, "character": 26 }
        }),
        "{item}"
    );
}

#[test]
fn falco_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let codes = published_codes(
        &mut lsp,
        "file:///tmp/r.falco",
        "plaintext",
        "spawned_process and proc.nmae = bash",
    );
    assert_eq!(codes, vec!["falco_unknown_field"], "raw .falco file");
    let text = "spawned_process and proc.name = bash";
    published_codes(&mut lsp, "file:///tmp/h.falco", "falco", text);
    let hover = lsp.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": "file:///tmp/h.falco" },
            "position": { "line": 0, "character": 3 }
        }),
    );
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default()
        .to_string();
    assert!(value.contains("macro"), "{hover}");
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": "file:///tmp/h.falco" } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(data.len() >= 20, "semantic tokens for .falco: {tokens}");
    let rule = "\
name: Shell in container
metadata:
  uuid: 00000000-0000-4000-8003-000000000078
  schema: rule::1.0
configurations:
  sysdig:
    status: STAGING
    condition: >
      spawned_process and container
      and proc.name in (my_shells)
    lists:
    - name: my_shells
      items: [bash, sh]
    macros:
    - name: unused
      condition: proc.pid >
";
    let codes = published_codes(
        &mut lsp,
        "file:///tmp/objects/rules/shell-in-container.yaml",
        "yaml",
        rule,
    );
    assert!(
        codes.iter().any(|c| c == "falco_parse_error"),
        "the block's macro condition is analysed: {codes:?}"
    );
    assert!(
        !codes.iter().any(|c| c == "falco_unknown_macro"),
        "the block's list resolves: {codes:?}"
    );
}

#[test]
fn yara_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // `.yar` and `.yara` select the engine when the client reports no known id.
    let broken = "rule a {\n  condition:\n    true and\n}\n";
    for uri in ["file:///tmp/r.yar", "file:///tmp/r.yara"] {
        let codes = published_codes(&mut lsp, uri, "plaintext", broken);
        assert_eq!(codes, ["yara_parse_error"], "{uri}");
    }
    let clean = "import \"pe\"\n\nrule a : tag {\n  strings:\n    $a = \"Global\\\\qx-7731\" wide\n  condition:\n    $a and pe.is_dll()\n}\n";
    let codes = published_codes(&mut lsp, "file:///tmp/clean.yar", "yara", clean);
    assert!(codes.is_empty(), "{codes:?}");
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": "file:///tmp/clean.yar" } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(data.len() >= 5 * 12, "semantic tokens for .yar: {tokens}");
}

#[test]
fn yara_editor_features_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let uri = "file:///tmp/editor.yar";
    let text = "import \"pe\"\nrule loader {\n  strings:\n    $cfg = \"CFG!\"\n  condition:\n    #cfg > 1 and pe.number_of_sections > 2 and pe.exports(\"x\")\n}\n";
    let codes = published_codes(&mut lsp, uri, "yara", text);
    assert!(codes.is_empty(), "{codes:?}");
    let pos = |needle: &str, delta: usize| {
        let at = text.find(needle).unwrap() + delta;
        let line = text[..at].matches('\n').count();
        let col = at - text[..at].rfind('\n').map_or(0, |i| i + 1);
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": col } })
    };
    // Hover: a module member, then a string count.
    let hover = lsp.request("textDocument/hover", pos("number_of_sections", 3));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        value.contains("pe.number_of_sections") && value.contains("integer"),
        "{hover}"
    );
    let hover = lsp.request("textDocument/hover", pos("#cfg", 2));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(value.contains("number of matches"), "{hover}");
    // Definition and references of `$cfg`.
    let def = lsp.request("textDocument/definition", pos("#cfg", 2));
    assert_eq!(def["result"]["range"]["start"]["line"], 3, "{def}");
    let mut refs = pos("#cfg", 2);
    refs["context"] = json!({ "includeDeclaration": true });
    let refs = lsp.request("textDocument/references", refs);
    assert_eq!(refs["result"].as_array().map(Vec::len), Some(2), "{refs}");
    // Signature help in `pe.exports(`.
    let sig = lsp.request("textDocument/signatureHelp", pos("\"x\")", 0));
    let sig_labels: Vec<&str> = sig["result"]["signatures"]
        .as_array()
        .map(|a| a.iter().filter_map(|s| s["label"].as_str()).collect())
        .unwrap_or_default();
    // YARA-X's return type: a predicate is boolean (#1225).
    assert!(sig_labels.contains(&"exports(string) -> boolean"), "{sig}");
    // Rename: prepared on the name, refused for a clash, applied with sigils.
    let prepared = lsp.request("textDocument/prepareRename", pos("#cfg", 2));
    assert_eq!(prepared["result"]["start"]["character"], 5, "{prepared}");
    let mut rename = pos("#cfg", 2);
    rename["newName"] = json!("bad name");
    let refused = lsp.request("textDocument/rename", rename.clone());
    assert_eq!(refused["error"]["code"], -32803, "{refused}");
    rename["newName"] = json!("config");
    let renamed = lsp.request("textDocument/rename", rename);
    let edits = renamed["result"]["changes"][uri]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert_eq!(edits.len(), 2, "{renamed}");
    assert!(edits.iter().all(|e| e["newText"] == "config"), "{renamed}");
    // Formatting the whole file with yara-x-fmt.
    let messy = "rule   a{condition:true}";
    published_codes(&mut lsp, "file:///tmp/messy.yar", "yara", messy);
    let formatted = lsp.request(
        "textDocument/formatting",
        json!({ "textDocument": { "uri": "file:///tmp/messy.yar" }, "options": { "tabSize": 2, "insertSpaces": true } }),
    );
    assert_eq!(
        formatted["result"][0]["newText"], "rule a {\n  condition:\n    true\n}\n",
        "{formatted}"
    );
    // Folding: the rule and its sections.
    let folds = lsp.request(
        "textDocument/foldingRange",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert!(
        folds["result"].as_array().is_some_and(|f| f.len() >= 3),
        "{folds}"
    );
    // Completion after `pe.`.
    let partial = "import \"pe\"\nrule b { condition: pe.";
    published_codes(&mut lsp, "file:///tmp/partial.yar", "yara", partial);
    let items = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": "file:///tmp/partial.yar" }, "position": { "line": 1, "character": partial.lines().nth(1).unwrap().len() } }),
    );
    let l = labels(items["result"].as_array().map_or(&[][..], |a| a.as_slice()));
    assert!(l.contains(&"imphash".to_string()), "{l:?}");
}

/// A rename in HarfangLab's decomposed form edits `strings` and `condition`.
#[test]
fn yara_rename_across_decomposed_fragments_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let uri = "file:///w/objects/rules/cmd-string.yaml";
    let text = "name: Cmd String\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\nconfigurations:\n  harfanglab:\n    yara:\n      meta:\n        context:\n          - file\n        os: Windows\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n        $cmd and #cmd > 1\n";
    published_codes(&mut lsp, uri, "opentide-yaml", text);
    let renamed = lsp.request(
        "textDocument/rename",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 14, "character": 17 }, "newName": "shell" }),
    );
    let edits = renamed["result"]["changes"][uri]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let lines: Vec<u64> = edits
        .iter()
        .filter_map(|e| e["range"]["start"]["line"].as_u64())
        .collect();
    assert_eq!(lines, [12, 14, 14], "{renamed}");
}

#[test]
fn cql_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // The `.cql` suffix selects the engine when the client reports no known id.
    let broken = "#event_simpleName=ProcessRollup2\n| groupBi([aid], function=count())\n";
    let codes = published_codes(&mut lsp, "file:///tmp/r.cql", "plaintext", broken);
    assert_eq!(codes, vec!["cql_unknown_function"], "raw .cql file");
    // The near match comes back as a quick fix on `groupBi`.
    let actions = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": "file:///tmp/r.cql" },
            "range": {
                "start": { "line": 1, "character": 2 },
                "end": { "line": 1, "character": 9 }
            },
            "context": { "diagnostics": [] }
        }),
    );
    let fix = &actions["result"][0];
    assert_eq!(fix["title"], "Apply suggestion: groupBy", "{actions}");
    assert_eq!(
        fix["edit"]["changes"]["file:///tmp/r.cql"][0]["newText"], "groupBy",
        "{actions}"
    );

    // The `cql` id, on a query that is clean.
    let uri = "file:///tmp/h.cql";
    let text = "#event_simpleName=ProcessRollup2 ImageFileName=/\\\\whoami\\.exe$/i\n| groupBy([aid, ComputerName], function=count())\n";
    let codes = published_codes(&mut lsp, uri, "cql", text);
    assert!(codes.is_empty(), "{codes:?}");
    let at = |line: u32, character: usize| {
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        })
    };
    let hover = lsp.request("textDocument/hover", at(1, 4));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        value.contains("groupBy(field, [function], [limit])")
            && value.contains("library.humio.com"),
        "{hover}"
    );
    // Inside `groupBy([aid, ...`: the omittable `field` parameter is active.
    let sig = lsp.request("textDocument/signatureHelp", at(1, 11));
    assert_eq!(
        sig["result"]["signatures"][0]["label"], "groupBy(field, [function], [limit])",
        "{sig}"
    );
    assert_eq!(sig["result"]["activeParameter"], 0, "{sig}");
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(data.len() >= 20, "semantic tokens for .cql: {tokens}");

    cql_completion_and_crowdstrike_block(&mut lsp);
}

fn cql_completion_and_crowdstrike_block(lsp: &mut Lsp) {
    // Completion: Falcon events after `#event_simpleName=`, replacing the
    // prefix typed; the parameters not given yet inside a call.
    let text = "#event_simpleName=Process";
    published_codes(lsp, "file:///tmp/c1.cql", "cql", text);
    let items = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": "file:///tmp/c1.cql" },
            "position": { "line": 0, "character": text.len() }
        }),
    );
    let item = items["result"]
        .as_array()
        .and_then(|a| a.iter().find(|i| i["label"] == "ProcessRollup2"))
        .cloned()
        .unwrap_or_else(|| panic!("Falcon event completion: {items}"));
    assert_eq!(
        item["textEdit"]["range"]["start"]["character"],
        "#event_simpleName=".len(),
        "{item}"
    );
    let text = "groupBy([aid], ";
    published_codes(lsp, "file:///tmp/c2.cql", "cql", text);
    let items = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": "file:///tmp/c2.cql" },
            "position": { "line": 0, "character": text.len() }
        }),
    );
    let l = labels(items["result"].as_array().map_or(&[][..], |a| a.as_slice()));
    assert!(
        l.contains(&"function".to_string()) && l.contains(&"limit".to_string()),
        "{l:?}"
    );
    assert!(!l.contains(&"field".to_string()), "`field` is given: {l:?}");

    // configurations.crowdstrike.query in a Tide rule is CQL.
    let rule = "\
name: CrowdStrike whoami
metadata:
  uuid: 00000000-0000-4000-8003-000000000081
  schema: rule::1.0
configurations:
  crowdstrike:
    status: STAGING
    query: |
      #event_simpleName=ProcessRollup2
      | groupBi([aid], function=count())
";
    let codes = published_codes(
        lsp,
        "file:///tmp/objects/rules/crowdstrike-whoami.yaml",
        "yaml",
        rule,
    );
    assert!(
        codes.iter().any(|c| c == "cql_unknown_function"),
        "the CrowdStrike block's query is analysed: {codes:?}"
    );
}

/// A Sysdig rule whose `condition` (line 7) and `output` (line 8) are given.
fn sysdig_rule(condition: &str, output: &str) -> String {
    format!(
        "name: Probe\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000079\n  schema: rule::1.0\nconfigurations:\n  sysdig:\n    status: STAGING\n    condition: {condition}\n    output: {output}\n    lists:\n    - name: my_shells\n      items: [bash, sh]\n"
    )
}

/// Completion at the end of the condition (or of the output) of a probe rule.
fn complete_at(
    lsp: &mut Lsp,
    uri: &str,
    condition: &str,
    output: &str,
    in_output: bool,
) -> Vec<Value> {
    let text = sysdig_rule(condition, output);
    published_codes(lsp, uri, "yaml", &text);
    let (line, character) = if in_output {
        (8, "    output: ".len() + output.len())
    } else {
        (7, "    condition: ".len() + condition.len())
    };
    let r = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        }),
    );
    r["result"].as_array().cloned().unwrap_or_default()
}

fn labels(items: &[Value]) -> Vec<String> {
    items
        .iter()
        .filter_map(|i| i["label"].as_str().map(str::to_string))
        .collect()
}

#[test]
fn falco_completion_follows_the_cursor_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));

    // Check position with a dotted prefix: filtered, each item replacing `proc.ex`.
    let items = complete_at(
        &mut lsp,
        "file:///tmp/objects/rules/c1.yaml",
        "spawned_process and proc.ex",
        "x",
        false,
    );
    assert!(!items.is_empty());
    for item in &items {
        let label = item["label"].as_str().unwrap();
        assert!(label.starts_with("proc.ex"), "{label}");
        assert_eq!(item["textEdit"]["newText"], label);
        assert_eq!(
            item["textEdit"]["range"]["start"]["character"],
            "    condition: spawned_process and ".len(),
            "{item}"
        );
        assert_eq!(item["filterText"], label);
    }
    assert!(labels(&items).contains(&"proc.exepath".to_string()));

    // Check position, no prefix: fields, the block's... default macros too.
    let items = complete_at(
        &mut lsp,
        "file:///tmp/objects/rules/c2.yaml",
        "proc.name = bash and ",
        "x",
        false,
    );
    let l = labels(&items);
    assert!(
        l.contains(&"proc.name".to_string()) && l.contains(&"spawned_process".to_string()),
        "{l:?}"
    );
    assert!(!l.contains(&"startswith".to_string()));

    // After a string field: the operators libsinsp's flt_is_comparable accepts
    // for CHARBUF; the byte-buffer operators are not among them. A Sysdig
    // block refuses every operator modifier (falco_modifier_unsupported), so
    // no modified operator is offered (#3507).
    let l = labels(&complete_at(
        &mut lsp,
        "file:///tmp/objects/rules/c3.yaml",
        "proc.name ",
        "x",
        false,
    ));
    for op in ["=", "startswith", "in", "exists", "regex"] {
        assert!(l.contains(&op.to_string()), "{op} in {l:?}");
    }
    assert!(
        !l.iter()
            .any(|op| ["anyof", "oneof", "allof"].iter().any(|m| op.ends_with(m))),
        "{l:?}"
    );
    assert!(
        !l.contains(&"bcontains".to_string()) && !l.contains(&"proc.name".to_string()),
        "{l:?}"
    );

    // After a numeric field: numeric operators, no string-only ones.
    let l = labels(&complete_at(
        &mut lsp,
        "file:///tmp/objects/rules/c4.yaml",
        "proc.pid ",
        "x",
        false,
    ));
    assert!(
        l.contains(&"<".to_string()) && !l.contains(&"startswith".to_string()),
        "{l:?}"
    );

    falco_completion_after_an_operator_and_in_the_output(&mut lsp);
}

fn falco_completion_after_an_operator_and_in_the_output(lsp: &mut Lsp) {
    // After an operator: the field's enumerated values, or nothing.
    let l = labels(&complete_at(
        lsp,
        "file:///tmp/objects/rules/c5.yaml",
        "fd.type = ",
        "x",
        false,
    ));
    assert!(
        l.contains(&"ipv4".to_string()) && l.contains(&"file".to_string()),
        "{l:?}"
    );
    let l = labels(&complete_at(
        lsp,
        "file:///tmp/objects/rules/c6.yaml",
        "evt.type = exec",
        "x",
        false,
    ));
    assert!(
        l.contains(&"execve".to_string()) && l.iter().all(|e| e.starts_with("exec")),
        "{l:?}"
    );
    let l = labels(&complete_at(
        lsp,
        "file:///tmp/objects/rules/c7.yaml",
        "proc.name startswith ",
        "x",
        false,
    ));
    assert!(l.is_empty(), "no values for a free string field: {l:?}");

    // Inside a value list: the block's lists first, then the defaults.
    let l = labels(&complete_at(
        lsp,
        "file:///tmp/objects/rules/c8.yaml",
        "proc.name in (",
        "x",
        false,
    ));
    assert_eq!(l.first().map(String::as_str), Some("my_shells"), "{l:?}");
    assert!(l.contains(&"shell_binaries".to_string()));
    let l = labels(&complete_at(
        lsp,
        "file:///tmp/objects/rules/c9.yaml",
        "fd.name startswith anyof (",
        "x",
        false,
    ));
    assert!(l.contains(&"my_shells".to_string()), "{l:?}");

    // In the output: fields after `%`.
    let items = complete_at(
        lsp,
        "file:///tmp/objects/rules/c10.yaml",
        "spawned_process",
        "shell %proc.na",
        true,
    );
    let l = labels(&items);
    assert!(
        l.contains(&"proc.name".to_string()) && l.iter().all(|f| f.starts_with("proc.na")),
        "{l:?}"
    );
    let l = labels(&complete_at(
        lsp,
        "file:///tmp/objects/rules/c11.yaml",
        "spawned_process",
        "shell ",
        true,
    ));
    assert!(l.is_empty(), "{l:?}");
}

#[test]
fn sysdig_lists_follow_falcos_load_order_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let rule = |lists: &str| {
        format!(
            "name: Lists\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000080\n  schema: rule::1.0\nconfigurations:\n  sysdig:\n    status: STAGING\n    condition: evt.type in (l1) and proc.name = bash\n    lists:\n{lists}"
        )
    };
    // l1 names the later l2: it still expands (to execve), so no finding at all
    // from the Falco checks or the block's constraints.
    let codes = published_codes(
        &mut lsp,
        "file:///tmp/objects/rules/lists-forward.yaml",
        "yaml",
        &rule("    - name: l1\n      items: [l2]\n    - name: l2\n      items: [execve]\n"),
    );
    assert!(
        !codes
            .iter()
            .any(|c| c.starts_with("falco_") || c.starts_with("sysdig_")),
        "{codes:?}"
    );
    // l1 names itself: the name stays literal, so as an event it is unknown
    // (in a Sysdig block a warning, sysdig-1.1, which the editor still shows).
    // The advisory on the item itself (`sysdig_list_self_reference`) is
    // `opentide lint`'s, and the block's constraints are `validate`'s: the
    // editor publishes no `sysdig_*` code of its own (UC-2.6, #821).
    let codes = published_codes(
        &mut lsp,
        "file:///tmp/objects/rules/lists-self.yaml",
        "yaml",
        &rule("    - name: l1\n      items: [l1, execve]\n"),
    );
    assert!(
        codes.iter().any(|c| c == "falco_unknown_event"),
        "{codes:?}"
    );
    assert!(!codes.iter().any(|c| c.starts_with("sysdig_")), "{codes:?}");
}

#[test]
fn falco_hover_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let uri = "file:///tmp/objects/rules/hover.yaml";
    let text = sysdig_rule(
        "spawned_process and proc.name in (my_shells, shell_binaries)",
        "shell %proc.name",
    );
    published_codes(&mut lsp, uri, "yaml", &text);
    let mut hover = |line: u32, character: usize| -> String {
        let r = lsp.request(
            "textDocument/hover",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character }
            }),
        );
        r["result"]["contents"]["value"]
            .as_str()
            .unwrap_or_default()
            .to_string()
    };
    let col = |needle: &str| text.lines().nth(7).unwrap().find(needle).unwrap() + 1;
    // A default macro, attributed to the stable rules file.
    let h = hover(7, col("spawned_process"));
    assert!(
        h.contains("execve") && h.contains("falco_rules.yaml"),
        "{h}"
    );
    assert!(!h.contains("sandbox"), "{h}");
    // A field: its type and description.
    let h = hover(7, col("proc.name"));
    assert!(h.contains("proc.name") && h.contains("CHARBUF"), "{h}");
    // The block's own list, and a default list.
    let h = hover(7, col("my_shells"));
    assert!(h.contains("this block") && h.contains("bash, sh"), "{h}");
    let h = hover(7, col("shell_binaries"));
    assert!(
        h.contains("Falco default rules") && h.contains("bash"),
        "{h}"
    );
    // A block key: the Tide field's documentation.
    let h = hover(6, 6);
    assert!(h.to_lowercase().contains("status"), "{h}");
}

/// What completion offers at `line`, `character` of `uri`.
fn completion_labels(lsp: &mut Lsp, uri: &str, line: u32, character: u32) -> Vec<String> {
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } }),
    );
    reply["result"]
        .as_array()
        .cloned()
        .or_else(|| reply["result"]["items"].as_array().cloned())
        .unwrap_or_default()
        .iter()
        .filter_map(|item| item["label"].as_str().map(str::to_string))
        .collect()
}

/// #926: hover and completion read the field catalog the models generate
/// for the root's configuration (its `deployment.toml` names the teams a
/// rule's `response.responders` takes), not a copy `opentide generate
/// schemas` committed under `.opentide/lsp/catalogs/generated/`, which here
/// offers a TLP the models do not know. The catalog is generated on a
/// thread of its own once the root's workspace has loaded: completion
/// offers the root's teams once it is ready.
#[test]
fn the_field_catalog_is_generated_from_the_models_for_the_root() {
    let scratch = Scratch::new("models-catalog");
    let root = &scratch.0;
    let catalogs = root.join(".opentide/lsp/catalogs/generated");
    std::fs::create_dir_all(&catalogs).unwrap();
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::write(
        catalogs.join("fields.json"),
        r#"{"opentide": "0.19.0", "fields": [
            {"schema": "rule", "path": "metadata", "name": "metadata", "type": "object"},
            {"schema": "rule", "path": "metadata.tlp", "name": "tlp", "type": "string",
             "enum": ["clear", "house"]}]}"#,
    )
    .unwrap();
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::fs::write(
        root.join(".opentide/configurations/deployment.toml"),
        "[[responders]]\nname = \"House Team\"\ndescription = \"Our own\"\n",
    )
    .unwrap();
    let rule = "name: House Rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n  tlp: \nresponse:\n  responders: \n";
    let uri = file_uri(&root.join("objects/rules/house-rule.yaml"));
    let mut lsp = Lsp::spawn();
    let init = lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    assert_eq!(
        init["result"]["capabilities"]["experimental"]["opentide"]["catalog"], "models",
        "{init}"
    );
    published_codes(&mut lsp, &uri, "opentide-yaml", rule);
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(120);
    let teams = loop {
        let teams = completion_labels(&mut lsp, &uri, 6, 14);
        if teams.iter().any(|team| team.contains("House Team"))
            || std::time::Instant::now() > deadline
        {
            break teams;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    assert!(
        teams.iter().any(|team| team.contains("House Team")),
        "{teams:?}"
    );
    let tlp = completion_labels(&mut lsp, &uri, 4, 7);
    assert!(tlp.contains(&"amber+strict".to_string()), "{tlp:?}");
    assert!(!tlp.contains(&"house".to_string()), "{tlp:?}");
}

fn cli_codes(file: &std::path::Path) -> Vec<String> {
    let out = Command::new(bin())
        .args(["analyze", file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let diagnostics: Vec<Value> = serde_json::from_slice(&out.stdout).unwrap();
    let mut codes: Vec<String> = diagnostics
        .iter()
        .map(|d| d["code"].as_str().unwrap().to_string())
        .collect();
    codes.sort();
    codes
}

/// #914: a Tide file no workspace holds is checked on its own: `analyze`
/// reports a reference to an object it does not hold as `invalid_ref`, as
/// the server does for an unsaved buffer (`opentide/analyze`), and both
/// report the same codes (the lsp-client package holds every transport to
/// the CLI's).
#[test]
fn a_file_outside_every_workspace_reports_what_the_server_does() {
    let root = std::env::temp_dir().join(format!("opentide-standalone-{}", std::process::id()));
    std::fs::create_dir_all(root.join("q")).unwrap();
    let file = root.join("q/query.yaml");
    let rule = "name: Two platforms\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000099\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Sentinel in a rule.\nstatus: STAGING\ndetection_model: 00000000-0000-4000-8002-000000000001\nconfigurations:\n  sentinel:\n    query: |\n      SecurityEvent\n      | where EventID == 4688\n";
    std::fs::write(&file, rule).unwrap();
    let cli = cli_codes(&file);
    std::fs::remove_dir_all(&root).ok();
    assert!(cli.contains(&"invalid_ref".to_string()), "{cli:?}");

    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    let reply = lsp.request(
        "opentide/analyze",
        json!({ "language": "opentide-yaml", "text": rule, "uri": "untitled:query.yaml" }),
    );
    let mut server: Vec<String> = reply["result"]["diagnostics"]
        .as_array()
        .unwrap_or_else(|| panic!("{reply}"))
        .iter()
        .map(|d| d["code"].as_str().unwrap().to_string())
        .collect();
    server.sort();
    assert_eq!(server, cli);
}

/// One workspace file that is not UTF-8 is left out of the index. It used to
/// fail `analyze` outright, and leave the stdio server with no index at all,
/// so every reference to another object was reported as unresolved.
#[test]
fn an_unreadable_workspace_file_does_not_break_analysis() {
    let corpus = repo_root().join("crates/testdata/workspaces/tide_corpus");
    let rule = "objects/rules/rule-0001-sentinel-kql.yaml";
    let expected = cli_codes(&corpus.join(rule));

    let scratch = Scratch::new("unreadable");
    copy_dir(&corpus, &scratch.0);
    std::fs::write(
        scratch.0.join("objects/rules/broken.yaml"),
        [0xff, 0xfe, 0x00],
    )
    .unwrap();
    assert_eq!(cli_codes(&scratch.0.join(rule)), expected);

    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(&scratch.0) }),
    );
    lsp.notify("initialized", json!({}));
    let path = scratch.0.join(rule);
    let text = std::fs::read_to_string(&path).unwrap();
    let mut published = published_codes(&mut lsp, &file_uri(&path), "opentide-yaml", &text);
    published.sort();
    assert_eq!(published, expected);
}

/// A raw query is analysed on its own: the CLI does not read the directories
/// around it, so an unreadable YAML there cannot fail it.
#[test]
fn a_raw_query_file_ignores_the_yaml_around_it() {
    let scratch = Scratch::new("raw-query");
    std::fs::write(scratch.0.join("broken.yaml"), [0xff, 0xfe, 0x00]).unwrap();
    let dir = scratch.0.join("queries");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("query.kql");
    std::fs::write(&file, "SecurityEvent | wher EventID == 1").unwrap();
    assert!(!cli_codes(&file).is_empty());
}

#[test]
fn an_undeclared_table_has_a_code_action_that_declares_it() {
    let scratch = Scratch::new("declare-table");
    let root = &scratch.0;
    let visibility = "\u{feff}[[logsources]]\nname = \"NTANetAnalytics\"\ndescription = \"Flows.\"\nsystem = \"sentinel\"\n";
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::fs::write(
        root.join(".opentide/configurations/visibility.toml"),
        visibility,
    )
    .unwrap();
    let uri = file_uri(&root.join("hunt.kql"));

    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    let codes = published_codes(&mut lsp, &uri, "kql", "NTAIpDetails | take 1");
    assert_eq!(codes, vec!["kql_table_not_declared".to_string()]);
    let actions = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 3 } },
            "context": { "diagnostics": [] }
        }),
    );
    let action = actions["result"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| {
            a["title"] == "Add a [[logsources]] entry declaring 'NTAIpDetails' to visibility.toml"
        })
        .unwrap_or_else(|| panic!("{actions}"))
        .clone();
    let changes = &action["edit"]["changes"];
    let (target, edits) = changes.as_object().unwrap().iter().next().unwrap();
    assert!(
        target.ends_with("/.opentide/configurations/visibility.toml"),
        "{target}"
    );
    assert_eq!(action["kind"], "quickfix", "{action}");
    // A new log source after the last line; the existing one is not edited.
    assert_eq!(
        edits[0]["newText"],
        "\n[[logsources]]\nname = \"NTAIpDetails\"\ndescription = \"\"\nsystem = \"sentinel\"\n"
    );
    assert_eq!(edits[0]["range"]["start"]["line"], 4);
    assert_eq!(edits[0]["range"]["start"]["character"], 0);
    assert_answers_finding(&action, "NTAIpDetails");
}

/// The code action names, in its `diagnostics`, the one finding of `name` it answers.
fn assert_answers_finding(action: &serde_json::Value, name: &str) {
    let answered = action["diagnostics"].as_array().unwrap();
    assert_eq!(answered.len(), 1, "{action}");
    let message = answered[0]["message"].as_str().unwrap();
    assert!(message.contains(&format!("'{name}'")), "{action}");
}

/// The declare quick fix for a `visibility.toml` it cannot edit safely (#2795):
/// `logsources` holds an entry that is not a table. With `disabledSupport` the
/// action is listed disabled, with the reason and no edit; without it, nothing
/// is offered. A name that is declared already gets no action either.
#[test]
fn the_declare_quick_fix_is_disabled_or_absent_where_the_file_cannot_take_it() {
    let visibility = "logsources = [{ name = \"NTANetAnalytics\", system = \"sentinel\" }, 1]\n";
    let declare_actions = |disabled_support: bool,
                           query: &str,
                           file: &str|
     -> Vec<serde_json::Value> {
        let scratch = Scratch::new("declare-refused");
        let root = &scratch.0;
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        std::fs::write(root.join(".opentide/configurations/visibility.toml"), file).unwrap();
        let uri = file_uri(&root.join("hunt.kql"));
        let mut lsp = Lsp::spawn();
        lsp.request(
            "initialize",
            json!({
                "capabilities": { "textDocument": { "codeAction": { "disabledSupport": disabled_support } } },
                "rootUri": file_uri(root)
            }),
        );
        published_codes(&mut lsp, &uri, "kql", query);
        let actions = lsp.request(
            "textDocument/codeAction",
            json!({
                "textDocument": { "uri": uri },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 3 } },
                "context": { "diagnostics": [] }
            }),
        );
        actions["result"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|a| {
                a["title"]
                    .as_str()
                    .is_some_and(|t| t.contains("visibility.toml"))
            })
            .cloned()
            .collect()
    };

    // Refused, and the client shows disabled actions: the reason, no edit.
    let actions = declare_actions(true, "NTAIpDetails | take 1", visibility);
    assert_eq!(actions.len(), 1, "{actions:?}");
    assert!(actions[0]["edit"].is_null(), "{}", actions[0]);
    assert_eq!(actions[0]["kind"], "quickfix", "{}", actions[0]);
    let reason = actions[0]["disabled"]["reason"].as_str().unwrap();
    assert!(reason.contains("logsources"), "{reason}");
    assert_answers_finding(&actions[0], "NTAIpDetails");

    // Refused, and the client does not: no action.
    assert!(declare_actions(false, "NTAIpDetails | take 1", visibility).is_empty());

    // Declared already: the diagnostic is stale (a watching client has not
    // told the server of the new file), so the action is offered to the
    // finding and `declare_dataset` answers `AlreadyDeclared`: no action.
    let scratch = Scratch::new("declare-already");
    let root = &scratch.0;
    let file = root.join(".opentide/configurations/visibility.toml");
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    let before = "[[logsources]]\nname = \"NTANetAnalytics\"\nsystem = \"sentinel\"\n";
    std::fs::write(&file, before).unwrap();
    let uri = file_uri(&root.join("hunt.kql"));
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
    let codes = published_codes(&mut lsp, &uri, "kql", "NTAIpDetails | take 1");
    assert_eq!(codes, vec!["kql_table_not_declared".to_string()]);
    let ask = |lsp: &mut Lsp| {
        let actions = lsp.request(
            "textDocument/codeAction",
            json!({
                "textDocument": { "uri": uri },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 3 } },
                "context": { "diagnostics": [] }
            }),
        );
        actions["result"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|a| {
                a["title"]
                    .as_str()
                    .is_some_and(|t| t.contains("NTAIpDetails"))
            })
            .count()
    };
    // Undeclared: the action is there (so the absence below is not vacuous).
    assert_eq!(ask(&mut lsp), 1);
    // The file now declares it, behind the server's back.
    let after =
        format!("{before}\n[[logsources]]\nname = \"NTAIpDetails\"\nsystem = \"sentinel\"\n");
    std::fs::write(&file, after).unwrap();
    assert_eq!(ask(&mut lsp), 0);
}

#[test]
fn an_undeclared_splunk_sourcetype_has_a_code_action_that_adds_it() {
    let scratch = Scratch::new("declare-index");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::fs::write(
        root.join(".opentide/configurations/visibility.toml"),
        "[[logsources]]\nname = \"WinEventLog:Security\"\ndescription = \"Events.\"\nsystem = \"splunk\"\n",
    )
    .unwrap();
    let uri = file_uri(&root.join("hunt.spl"));
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    let codes = published_codes(&mut lsp, &uri, "spl", "sourcetype=sysmon EventCode=1");
    assert!(
        codes.contains(&"spl_dataset_not_declared".to_string()),
        "{codes:?}"
    );
    let actions = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 17 } },
            "context": { "diagnostics": [] }
        }),
    );
    let action = actions["result"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["title"] == "Add a [[logsources]] entry declaring 'sysmon' to visibility.toml")
        .unwrap_or_else(|| panic!("{actions}"))
        .clone();
    let changes = &action["edit"]["changes"];
    let (_, edits) = changes.as_object().unwrap().iter().next().unwrap();
    assert_eq!(
        edits[0]["newText"],
        "\n[[logsources]]\nname = \"sysmon\"\ndescription = \"\"\nsystem = \"splunk\"\n"
    );
}

/// No visibility.toml: the quick fix on `kql_unknown_table` creates it, for
/// a client that can create files (#185 P2.4). Any other client gets no
/// such action.
#[test]
fn the_quick_fix_creates_visibility_toml_when_there_is_none() {
    let scratch = Scratch::new("declare-create");
    let root = &scratch.0;
    let uri = file_uri(&root.join("hunt.kql"));
    let request = json!({
        "textDocument": { "uri": uri },
        "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 3 } },
        "context": { "diagnostics": [] }
    });
    let title = "Add a [[logsources]] entry declaring 'MyCustom_CL' to visibility.toml";

    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    published_codes(&mut lsp, &uri, "kql", "MyCustom_CL | take 1");
    let actions = lsp.request("textDocument/codeAction", request.clone());
    assert!(
        !actions["result"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a["title"] == title),
        "{actions}"
    );
    drop(lsp);

    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({
            "capabilities": { "workspace": { "workspaceEdit": {
                "documentChanges": true, "resourceOperations": ["create"]
            } } },
            "rootUri": file_uri(root)
        }),
    );
    let codes = published_codes(&mut lsp, &uri, "kql", "MyCustom_CL | take 1");
    assert_eq!(codes, vec!["kql_unknown_table".to_string()]);
    let actions = lsp.request("textDocument/codeAction", request);
    let action = actions["result"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["title"] == title)
        .unwrap_or_else(|| panic!("{actions}"))
        .clone();
    assert_eq!(action["isPreferred"], true, "{action}");
    let changes = action["edit"]["documentChanges"].as_array().unwrap();
    assert_eq!(changes[0]["kind"], "create");
    let text = changes[1]["edits"][0]["newText"].as_str().unwrap();
    assert!(
        text.contains("name = \"MyCustom_CL\"\ndescription = \"\"\nsystem = \"sentinel\""),
        "{text}"
    );
}

/// A near miss of a known table is the error `kql_table_misspelt`, and the
/// editor still offers to declare it: the workspace may hold a table by that
/// name.
#[test]
fn the_quick_fix_declares_a_table_reported_as_misspelt() {
    let scratch = Scratch::new("declare-misspelt");
    let root = &scratch.0;
    let uri = file_uri(&root.join("hunt.kql"));
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({
            "capabilities": { "workspace": { "workspaceEdit": {
                "documentChanges": true, "resourceOperations": ["create"]
            } } },
            "rootUri": file_uri(root)
        }),
    );
    let codes = published_codes(&mut lsp, &uri, "kql", "SecurityEvnt | take 1");
    assert_eq!(codes, vec!["kql_table_misspelt".to_string()]);
    let actions = lsp.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 3 } },
            "context": { "diagnostics": [] }
        }),
    );
    let title = "Add a [[logsources]] entry declaring 'SecurityEvnt' to visibility.toml";
    assert!(
        actions["result"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a["title"] == title),
        "{actions}"
    );
}

/// The quick fix declares the dataset the finding carries, not one read out
/// of its message (#4704): the client's words may be anything. A client that
/// drops `data` gets the fix from the document's own findings.
#[test]
fn the_declare_fix_reads_the_findings_data_not_its_words() {
    let scratch = Scratch::new("declare-data");
    let root = &scratch.0;
    let uri = file_uri(&root.join("hunt.kql"));
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({
            "capabilities": { "workspace": { "workspaceEdit": {
                "documentChanges": true, "resourceOperations": ["create"]
            } } },
            "rootUri": file_uri(root)
        }),
    );
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": {
            "uri": uri, "languageId": "kql", "version": 1, "text": "MyCustom_CL | take 1"
        } }),
    );
    let own = published_for(&mut lsp, &uri)[0].clone();
    assert_eq!(
        own["data"]["undeclared"],
        json!({ "platform": "sentinel", "name": "MyCustom_CL" })
    );
    let mut titles = |diagnostic: &Value| -> Vec<String> {
        let actions = lsp.request(
            "textDocument/codeAction",
            json!({
                "textDocument": { "uri": uri },
                "range": diagnostic["range"],
                "context": { "diagnostics": [diagnostic] }
            }),
        );
        actions["result"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a["title"].as_str().unwrap().to_owned())
            .filter(|title| title.contains("[[logsources]]"))
            .collect()
    };
    let title = "Add a [[logsources]] entry declaring 'MyCustom_CL' to visibility.toml";
    let mut reworded = own.clone();
    reworded["message"] = json!("no log source holds 'another name'");
    assert_eq!(titles(&reworded), [title]);
    let mut bare = own;
    bare.as_object_mut().unwrap().remove("data");
    assert_eq!(titles(&bare), [title]);
    // Neither the data nor a finding of the document: nothing to declare.
    reworded.as_object_mut().unwrap().remove("data");
    assert_eq!(titles(&reworded), Vec::<String>::new());
}

/// visibility.toml applies as it is edited: in the editor, before it is
/// saved, and on disk, through the file watcher.
#[test]
#[expect(
    clippy::format_collect,
    reason = "a fixture of a few lines: the plainest way to write it"
)]
fn editing_visibility_toml_rechecks_open_queries() {
    let scratch = Scratch::new("visibility-live");
    let root = &scratch.0;
    let config = root.join(".opentide/configurations");
    std::fs::create_dir_all(&config).unwrap();
    let path = config.join("visibility.toml");
    let visibility_uri = file_uri(&path);
    let declare = |tables: &[&str]| {
        tables
            .iter()
            .map(|t| {
                format!(
                    "[[logsources]]\nname = \"{t}\"\ndescription = \"x\"\nsystem = \"sentinel\"\n\n"
                )
            })
            .collect::<String>()
    };
    let uri = file_uri(&root.join("hunt.kql"));

    let mut lsp = Lsp::spawn();
    let init = json!({
        "capabilities": { "workspace": { "didChangeWatchedFiles": { "dynamicRegistration": true } } },
        "rootUri": file_uri(root)
    });
    lsp.request("initialize", init);
    lsp.notify("initialized", json!({}));
    let register = lsp.read();
    assert_eq!(
        register["method"], "client/registerCapability",
        "{register}"
    );
    // The client's answer is not a request: the server says nothing back.
    lsp.write(&json!({ "jsonrpc": "2.0", "id": register["id"], "result": null }));

    // Nothing declared: a documented table is fine.
    assert!(published_codes(&mut lsp, &uri, "kql", "NTAIpDetails | take 1").is_empty());

    // Opened and edited in the editor, not saved.
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": {
            "uri": visibility_uri, "languageId": "toml", "version": 1,
            "text": declare(&["NTANetAnalytics"])
        } }),
    );
    assert_eq!(
        next_diagnostics(&mut lsp, &uri),
        vec!["kql_table_not_declared"]
    );
    // Mid-edit text that is not TOML keeps the declarations in use.
    lsp.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": visibility_uri, "version": 2 },
            "contentChanges": [{ "text": "[[logsources" }]
        }),
    );
    lsp.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": visibility_uri, "version": 3 },
            "contentChanges": [{ "text": declare(&["NTANetAnalytics", "NTAIpDetails"]) }]
        }),
    );
    assert!(next_diagnostics(&mut lsp, &uri).is_empty());

    // Closed unsaved: the file on disk (none) applies again.
    lsp.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": visibility_uri } }),
    );
    assert!(next_diagnostics(&mut lsp, &uri).is_empty());

    // Written outside the editor.
    std::fs::write(&path, declare(&["NTANetAnalytics"])).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": visibility_uri, "type": 1 }] }),
    );
    assert_eq!(
        next_diagnostics(&mut lsp, &uri),
        vec!["kql_table_not_declared"]
    );
}

/// A Tide document that starts with a UTF-8 byte-order mark gets the same
/// diagnostics, at the same places, as without it, and hover and completion
/// work in its query (#150). The editor counts no column for the mark.
#[test]
fn a_bom_tide_document_is_analysed_like_one_without() {
    let rule = "name: BOM Rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000150\n  schema: rule::1.0\nconfigurations:\n  sentinel:\n    query: |\n      SecurityEvent\n      | frobnicate EventID\n      | where \n";
    // One server per copy, so the two are not each other's `duplicate_id`.
    let uri = "file:///tmp/objects/rules/bom-rule.yaml";
    let mut published = Vec::new();
    let mut last = None;
    for text in [rule.to_string(), format!("\u{feff}{rule}")] {
        let lsp = last.insert(Lsp::spawn());
        lsp.request("initialize", json!({ "capabilities": {} }));
        lsp.notify("initialized", json!({}));
        lsp.notify(
            "textDocument/didOpen",
            json!({
                "textDocument": {
                    "uri": uri,
                    "languageId": "opentide-yaml",
                    "version": 1,
                    "text": text
                }
            }),
        );
        let msg = lsp.read();
        assert_eq!(msg["method"], "textDocument/publishDiagnostics", "{msg}");
        let mut diagnostics: Vec<(String, Value)> = msg["params"]["diagnostics"]
            .as_array()
            .cloned()
            .unwrap_or_default()
            .iter()
            .map(|d| {
                (
                    d["code"].as_str().unwrap_or("").to_string(),
                    d["range"].clone(),
                )
            })
            .collect();
        diagnostics.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.to_string().cmp(&b.1.to_string())));
        published.push(diagnostics);
    }
    assert!(
        published[0]
            .iter()
            .any(|(code, range)| code == "kql_unknown_operator" && range["start"]["line"] == 8),
        "{:?}",
        published[0]
    );
    assert_eq!(published[1], published[0]);
    let mut lsp = last.expect("the BOM copy's server");

    let hover = lsp.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 7, "character": 8 }
        }),
    );
    assert!(
        hover["result"]["contents"]["value"]
            .as_str()
            .unwrap_or("")
            .contains("SecurityEvent"),
        "{hover}"
    );
    let completion = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 9, "character": 14 }
        }),
    );
    assert!(
        completion["result"]
            .as_array()
            .unwrap()
            .iter()
            .any(|i| i["label"] == "EventID"),
        "{completion}"
    );
}

/// The standalone binary checks a configuration file natively, with
/// opentide-schema's models (UC-2.6, #821): it is `opentide-config`, never
/// parsed as YAML, and gets the models' findings, but no tokens, and no
/// hover without the host's schemas. Other TOML is not read at all.
#[test]
fn configuration_toml_is_checked_natively_without_a_host() {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    let open = |lsp: &mut Lsp, uri: &str, text: &str| {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": {
                "uri": uri, "languageId": "toml", "version": 1, "text": text
            }}),
        );
    };
    open(
        &mut lsp,
        "file:///w/Cargo.toml",
        "[package]\nname = \"x\"\n",
    );
    let sharing = "file:///w/.opentide/configurations/sharing.toml";
    open(
        &mut lsp,
        sharing,
        "[[misp]]\nname = \"misp-internal\"\ndistribution = \"this-community\"\n",
    );
    // Cargo.toml published nothing: the first frame is sharing.toml's.
    let msg = lsp.read();
    assert_eq!(msg["method"], "textDocument/publishDiagnostics", "{msg}");
    assert_eq!(msg["params"]["uri"], sharing, "{msg}");
    let found: Vec<(&str, &str)> = msg["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| {
            (
                d["code"].as_str().unwrap(),
                d["data"]["field_path"][2].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        found,
        [
            ("missing_field", "url"),
            ("missing_field", "api_key"),
            ("missing_field", "max_tlp"),
            ("unknown_key", "distribution"),
        ],
        "{msg}"
    );

    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": sharing } }),
    );
    assert_eq!(tokens["result"]["data"], json!([]), "{tokens}");
    let hover = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": sharing }, "position": { "line": 2, "character": 2 } }),
    );
    assert_eq!(hover["result"], Value::Null, "{hover}");
}

/// #178: an incremental edit after a multi-byte character panicked the
/// server (it read the UTF-16 column as a byte index).
#[test]
fn an_edit_after_a_multi_byte_character_keeps_the_server_running() {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    let uri = "file:///q.kql";
    let text = "SecurityEvent | where Account == \"日本\"";
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "kql", "version": 1, "text": text } }),
    );
    next_diagnostics(&mut lsp, uri);
    // Column 35 is after `日本`, and 36 after the emoji's two units.
    for (version, character, insert) in [(2, 35, "😀"), (3, 37, "é")] {
        lsp.notify(
            "textDocument/didChange",
            json!({
                "textDocument": { "uri": uri, "version": version },
                "contentChanges": [{
                    "range": {
                        "start": { "line": 0, "character": character },
                        "end": { "line": 0, "character": character }
                    },
                    "text": insert
                }]
            }),
        );
        next_diagnostics(&mut lsp, uri);
    }
    let reply = lsp.request("shutdown", Value::Null);
    assert_eq!(reply["result"], Value::Null, "{reply}");
}

/// #181: the server reads and indexes `objects/` once. An objective created
/// on disk after start is found through the file watcher, and also, for a
/// client that cannot watch files, on the next request.
#[test]
fn objects_written_after_start_are_indexed() {
    let source = repo_root().join("crates/testdata/objects");
    for watch in [true, false] {
        let root = std::env::temp_dir().join(format!(
            "opentide-index-cache-{}-{watch}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&root);
        let rules = root.join("objects/rules");
        std::fs::create_dir_all(&rules).unwrap();
        std::fs::create_dir_all(root.join("objects/objectives")).unwrap();
        let rule_text = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
        let rule = rules.join("rule-1.0.yaml");
        std::fs::write(&rule, &rule_text).unwrap();
        let rule_uri = file_uri(&rule);

        let mut lsp = Lsp::spawn();
        let capabilities = if watch {
            json!({ "workspace": { "didChangeWatchedFiles": { "dynamicRegistration": true } } })
        } else {
            json!({})
        };
        lsp.request(
            "initialize",
            json!({ "processId": null, "rootUri": file_uri(&root), "capabilities": capabilities }),
        );
        lsp.notify("initialized", json!({}));
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": rule_uri, "languageId": "opentide-yaml", "version": 1, "text": rule_text } }),
        );
        let before = codes_of(&published_for(&mut lsp, &rule_uri));
        assert!(before.contains(&"invalid_ref".to_string()), "{before:?}");

        let objective = root.join("objects/objectives/objective-1.0.yaml");
        std::fs::copy(source.join("objective-1.0.yaml"), &objective).unwrap();
        if watch {
            lsp.notify(
                "workspace/didChangeWatchedFiles",
                json!({ "changes": [{ "uri": file_uri(&objective), "type": 1 }] }),
            );
        } else {
            lsp.notify(
                "textDocument/didChange",
                json!({ "textDocument": { "uri": rule_uri, "version": 2 }, "contentChanges": [{ "text": rule_text }] }),
            );
        }
        let after = codes_of(&published_for(&mut lsp, &rule_uri));
        assert!(
            !after.contains(&"invalid_ref".to_string()),
            "watch={watch}: {after:?}"
        );
        let _ = std::fs::remove_dir_all(&root);
    }
}

/// #185 P0.1: editors send any YAML as `yaml`. Only Tide objects are read:
/// a CI workflow gets nothing, while a rule is analysed under `objects/` or,
/// in a folder `paths.toml` moved, when it names a Tide schema.
#[test]
fn only_tide_yaml_is_analysed() {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    let open = |lsp: &mut Lsp, uri: &str, text: &str| {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "yaml", "version": 1, "text": text } }),
        );
    };
    let rule =
        std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
            .unwrap();
    open(
        &mut lsp,
        "file:///w/.github/workflows/ci.yml",
        "name: CI\non: push\njobs: {}\n",
    );
    open(&mut lsp, "file:///w/.pre-commit-config.yaml", "repos: []\n");
    open(&mut lsp, "file:///w/detections/rules/r.yaml", &rule);
    // The first frame is the rule's: neither CI file published anything.
    let first = lsp.read();
    assert_eq!(
        first["params"]["uri"], "file:///w/detections/rules/r.yaml",
        "{first}"
    );
    open(
        &mut lsp,
        "file:///w/objects/rules/broken.yaml",
        "name: Broken\n",
    );
    // The rule is checked again (it may reference the new object), then the
    // new one.
    let mut second = lsp.read();
    while second["params"]["uri"] == "file:///w/detections/rules/r.yaml" {
        second = lsp.read();
    }
    assert_eq!(
        second["params"]["uri"], "file:///w/objects/rules/broken.yaml",
        "{second}"
    );
    assert!(
        !second["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
}

/// #185 P0.2: only `<root>/objects` is walked, and a symlinked directory is
/// not entered, so a link back up the tree indexes nothing twice.
#[test]
fn the_workspace_walk_stays_in_objects_and_ignores_symlinked_directories() {
    let source = repo_root().join("crates/testdata/objects");
    let root = std::env::temp_dir().join(format!("opentide-walk-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let rules = root.join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    let rule_text = std::fs::read_to_string(source.join("rules/rule-1.0.yaml")).unwrap();
    std::fs::write(rules.join("rule-1.0.yaml"), &rule_text).unwrap();
    // A copy of the same object outside objects/: never read.
    std::fs::create_dir_all(root.join("backup")).unwrap();
    std::fs::write(root.join("backup/rule-1.0.yaml"), &rule_text).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(&rules, rules.join("loop")).unwrap();

    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": file_uri(&root), "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    let uri = file_uri(&rules.join("rule-1.0.yaml"));
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": rule_text } }),
    );
    let codes = next_diagnostics(&mut lsp, &uri);
    assert!(!codes.contains(&"duplicate_id".to_string()), "{codes:?}");
    let symbols = lsp.request("workspace/symbol", json!({ "query": "" }));
    let count = symbols["result"].as_array().map_or(0, Vec::len);
    assert_eq!(count, 1, "{symbols}");
    let _ = std::fs::remove_dir_all(&root);
}

/// #185 P0.6: the LSP lifecycle, and the exit code that says whether the
/// client shut the server down first.
#[test]
fn the_lifecycle_is_enforced_and_the_exit_code_reports_it() {
    let hover = json!({ "textDocument": { "uri": "file:///q.kql" }, "position": { "line": 0, "character": 0 } });

    // Before initialize: a request is refused, a notification dropped.
    let mut lsp = Lsp::spawn();
    let early = lsp.request("textDocument/hover", hover.clone());
    assert_eq!(early["error"]["code"], -32002, "{early}");
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": "file:///q.kql", "languageId": "kql", "version": 1, "text": "T | wher x" } }),
    );
    let init = lsp.request("initialize", json!({ "capabilities": {} }));
    assert!(init["result"]["capabilities"].is_object(), "{init}");
    // Nothing was published for the dropped didOpen: the next frame is the
    // answer to the second initialize, which is refused.
    let again = lsp.request("initialize", json!({ "capabilities": {} }));
    assert_eq!(again["error"]["code"], -32600, "{again}");

    // After shutdown: requests are refused; exit then exits 0.
    assert_eq!(lsp.request("shutdown", Value::Null)["result"], Value::Null);
    let late = lsp.request("textDocument/hover", hover.clone());
    assert_eq!(late["error"]["code"], -32600, "{late}");
    lsp.notify("exit", Value::Null);
    assert_eq!(exit_code(lsp), 0);

    // exit without shutdown: 1.
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("exit", Value::Null);
    assert_eq!(exit_code(lsp), 1);

    // The stream ends without shutdown: 1.
    let status = Command::new(bin())
        .arg("--stdio")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(1));
}

/// UC-X.2 (#844): the test client ends its server with `exit` and the server
/// exits on its own (status 1: no `shutdown` came first), rather than being
/// killed, which would lose the coverage profile an instrumented build writes
/// at exit.
#[test]
fn the_test_client_ends_its_server_with_exit() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    let status = lsp.end().expect("the server exits within 10 s");
    assert_eq!(status.code(), Some(1), "{status:?}");
    // Ending it again finds it exited.
    assert_eq!(lsp.end().and_then(|s| s.code()), Some(1));
}

/// UC-X.2 (#844): dropping the client, as every test does, ends the server
/// the same way: it exits with a code, never by the kill that would lose its
/// coverage profile.
#[test]
fn dropping_the_test_client_lets_its_server_exit() {
    {
        let mut lsp = Lsp::spawn();
        lsp.request("initialize", json!({ "capabilities": {} }));
    }
    let exit = LAST_DROP_EXIT.with(std::cell::Cell::get);
    assert_eq!(
        exit,
        DropExit::Code(1),
        "the server was killed or not dropped"
    );
}

/// #185 P0.7: a frame whose body is not a message is answered with
/// `id: null`, and the session goes on.
#[test]
fn malformed_frames_are_answered_and_the_session_continues() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    for (body, code) in [
        ("{not json", -32700),
        (
            "[{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"shutdown\"}]",
            -32600,
        ),
    ] {
        raw(&mut lsp, body);
        let reply = lsp.read();
        assert_eq!(reply["error"]["code"], code, "{body}: {reply}");
        assert_eq!(reply["id"], Value::Null, "{reply}");
    }
    // No `jsonrpc` member and a lower-case header: still answered.
    raw(
        &mut lsp,
        r#"{"id": 7, "method": "textDocument/hover", "params": {"textDocument": {"uri": "file:///none.kql"}, "position": {"line": 0, "character": 0}}}"#,
    );
    let reply = lsp.read();
    assert_eq!(reply["id"], 7, "{reply}");
    // `"id": null` is not a valid id: answered with `id: null`.
    raw(
        &mut lsp,
        r#"{"jsonrpc": "2.0", "id": null, "method": "opentide/not-a-method"}"#,
    );
    let reply = lsp.read();
    assert!(reply.get("id").is_some_and(Value::is_null), "{reply}");
    assert_eq!(reply["error"]["code"], -32600, "{reply}");
    assert_eq!(lsp.request("shutdown", Value::Null)["result"], Value::Null);
}

/// #185 P0.5: a handler that panics fails its request, not the session.
#[test]
fn a_panicking_handler_fails_its_request_and_the_session_continues() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    let failed = lsp.request("opentide/__panic", Value::Null);
    assert_eq!(failed["error"]["code"], -32603, "{failed}");
    let hover = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": "file:///none.kql" }, "position": { "line": 0, "character": 0 } }),
    );
    assert!(hover.get("result").is_some(), "{hover}");
    assert_eq!(lsp.request("shutdown", Value::Null)["result"], Value::Null);
}

/// #185 P0.4: navigation reads and writes LSP columns (UTF-16 units) on
/// lines with multi-byte characters, where bytes and columns differ.
#[test]
fn navigation_uses_utf16_columns_after_multi_byte_characters() {
    let objective =
        std::fs::read_to_string(repo_root().join("crates/testdata/objects/objective-1.0.yaml"))
            .unwrap();
    let uuid = "00000000-0000-4000-8002-000000000001";
    assert!(objective.contains(uuid));
    let prefix = "# 😀日本é ";
    let line_text = format!("{prefix}{uuid}");
    let text = format!("name: Emoji 😀 notes\n{line_text}\n");
    let col = prefix.encode_utf16().count() as u64; // 8, where the byte index is 15

    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    let open = |lsp: &mut Lsp, uri: &str, text: &str| {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
        );
    };
    open(&mut lsp, "file:///w/objects/objectives/o.yaml", &objective);
    open(&mut lsp, "file:///w/objects/notes.yaml", &text);
    let at = |character: u64| json!({ "textDocument": { "uri": "file:///w/objects/notes.yaml" }, "position": { "line": 1, "character": character } });

    let definition = lsp.request("textDocument/definition", at(col + 3));
    assert!(
        definition["result"].is_object()
            || definition["result"]
                .as_array()
                .is_some_and(|a| !a.is_empty()),
        "{definition}"
    );

    let highlights = lsp.request("textDocument/documentHighlight", at(col + 3));
    let first = &highlights["result"][0]["range"];
    assert_eq!(first["start"]["character"], col, "{highlights}");
    assert_eq!(
        first["end"]["character"],
        col + uuid.len() as u64,
        "{highlights}"
    );

    let selection = lsp.request(
        "textDocument/selectionRange",
        json!({ "textDocument": { "uri": "file:///w/objects/notes.yaml" }, "positions": [{ "line": 1, "character": 0 }] }),
    );
    assert_eq!(
        selection["result"][0]["range"]["end"]["character"],
        line_text.encode_utf16().count() as u64,
        "{selection}"
    );
    assert_eq!(lsp.request("shutdown", Value::Null)["result"], Value::Null);
}

/// #185 P0.9: resolving a completion item keeps its `textEdit` and
/// `filterText` (the dotted field's replace range), and only adds docs.
#[test]
fn resolving_a_completion_item_keeps_its_edit() {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    let uri = "file:///q.esql";
    let text = "FROM logs-endpoint.events.process-* | WHERE process.pa";
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "esql", "version": 1, "text": text } }),
    );
    let items = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 0, "character": text.len() } }),
    );
    let item = items["result"]
        .as_array()
        .and_then(|items| items.iter().find(|item| item.get("textEdit").is_some()))
        .cloned()
        .unwrap_or_else(|| panic!("a dotted item with a textEdit: {items}"));
    let resolved = lsp.request("completionItem/resolve", item.clone());
    let resolved = &resolved["result"];
    for key in ["label", "textEdit", "filterText", "kind", "insertText"] {
        assert_eq!(resolved[key], item[key], "{key}: {resolved}");
    }
    assert_eq!(lsp.request("shutdown", Value::Null)["result"], Value::Null);
}

/// #185 P0.8: a client that pulls diagnostics and supports refresh gets
/// them only by pulling, with a refresh request when another file changes
/// what they say; any other client gets them only pushed. Never both.
#[test]
fn diagnostics_are_either_pulled_or_pushed_never_both() {
    let uri = "file:///q.kql";
    let text = "SecurityEvent | wher EventID == 4688";
    let pull_capabilities = json!({
        "textDocument": { "diagnostic": { "dynamicRegistration": false } },
        "workspace": { "diagnostics": { "refreshSupport": true } }
    });

    let mut lsp = Lsp::spawn();
    let init = lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": pull_capabilities }),
    );
    assert!(
        init["result"]["capabilities"]["diagnosticProvider"].is_object(),
        "{init}"
    );
    lsp.notify("initialized", json!({}));
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "kql", "version": 1, "text": text } }),
    );
    // Nothing is pushed: the next frame is the pull's answer.
    lsp.write(&json!({ "jsonrpc": "2.0", "id": 50, "method": "textDocument/diagnostic", "params": { "textDocument": { "uri": uri } } }));
    let pulled = lsp.read();
    assert_eq!(pulled["id"], 50, "nothing pushed before the pull: {pulled}");
    let items = pulled["result"]["items"].as_array().unwrap();
    assert!(!items.is_empty(), "{pulled}");
    assert!(
        items[0].get("data").is_some(),
        "pulled items carry data: {pulled}"
    );
    // visibility.toml changes what every document may say: ask for a pull.
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": "file:///w/.opentide/configurations/visibility.toml", "languageId": "toml", "version": 1, "text": "" } }),
    );
    let refresh = lsp.read();
    assert_eq!(
        refresh["method"], "workspace/diagnostic/refresh",
        "{refresh}"
    );
    assert_eq!(lsp.request("shutdown", Value::Null)["result"], Value::Null);

    let mut lsp = Lsp::spawn();
    let init = lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    assert!(
        init["result"]["capabilities"]
            .get("diagnosticProvider")
            .is_none(),
        "{init}"
    );
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "kql", "version": 1, "text": text } }),
    );
    let pushed = lsp.read();
    assert_eq!(
        pushed["method"], "textDocument/publishDiagnostics",
        "{pushed}"
    );
}

/// vscode.dev and github.dev: a document of a `vscode-vfs:` folder is no
/// `file:` URI, and a location in another object is that object's own URI,
/// not `file:///vscode-vfs://…`.
#[test]
fn a_definition_in_a_web_workspace_is_the_other_documents_own_uri() {
    let read = |path: &str| std::fs::read_to_string(repo_root().join(path)).unwrap();
    let folder = "vscode-vfs://github/org/repo";
    let rule_uri = format!("{folder}/objects/rules/rule-1.0.yaml");
    let objective_uri = format!("{folder}/objects/objectives/objective-1.0.yaml");
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "workspaceFolders": [{ "uri": folder, "name": "repo" }] }),
    );
    lsp.notify("initialized", json!({}));
    for (uri, path) in [
        (&objective_uri, "crates/testdata/objects/objective-1.0.yaml"),
        (&rule_uri, "crates/testdata/objects/rules/rule-1.0.yaml"),
    ] {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": read(path) } }),
        );
    }
    // `detection_model: <uuid>` is the rule's 17th line.
    let definition = lsp.request(
        "textDocument/definition",
        json!({ "textDocument": { "uri": rule_uri }, "position": { "line": 16, "character": 20 } }),
    );
    let result = &definition["result"];
    let location = if result.is_array() {
        &result[0]
    } else {
        result
    };
    assert_eq!(location["uri"], objective_uri.as_str(), "{definition}");
}

#[test]
fn exabeam_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // The `.exabeam` suffix selects the engine when the client reports no
    // known id; a raw file is a search.
    let broken = "activity_type:\"process-create\" AND user != \"SYSTEM\"\n";
    let codes = published_codes(&mut lsp, "file:///tmp/r.exabeam", "plaintext", broken);
    assert_eq!(codes, vec!["exabeam_not_equal"], "raw .exabeam file");
    let uri = "file:///tmp/h.exabeam";
    let text = "SELECT user, COUNT(*) AS n\nWHERE activity_type:\"app-login\" AND outcome:\"fail\"\nGROUP-BY user\n";
    let codes = published_codes(&mut lsp, uri, "exabeam", text);
    assert!(codes.is_empty(), "{codes:?}");
    let at = |line: u32, character: usize| {
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        })
    };
    let hover = lsp.request("textDocument/hover", at(1, 8));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(value.contains("activity_type"), "{hover}");
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(
        data.len() >= 5 * 15,
        "semantic tokens for .exabeam: {tokens}"
    );
}

#[test]
fn datadog_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // The `.datadog` suffix selects the engine when the client reports no
    // known id; a raw file is a search.
    let broken = "source:okta @evt.name:foo!bar\n";
    let codes = published_codes(&mut lsp, "file:///tmp/r.datadog", "plaintext", broken);
    assert_eq!(
        codes,
        vec!["datadog_unescaped_special"],
        "raw .datadog file"
    );
    let uri = "file:///tmp/h.datadog";
    let text = "source:okta @evt.outcome:FAILURE\n-@network.client.ip:10.* CIDR(@network.client.ip, 10.0.0.0/8)\n";
    let codes = published_codes(&mut lsp, uri, "datadog", text);
    assert!(codes.is_empty(), "{codes:?}");
    let at = |line: u32, character: usize| {
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        })
    };
    let hover = lsp.request("textDocument/hover", at(0, 15));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(value.contains("@evt.outcome"), "{hover}");
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(
        data.len() >= 5 * 10,
        "semantic tokens for .datadog: {tokens}"
    );
}

#[test]
fn s1ql_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // The `.s1ql` suffix selects the engine when the client reports no known
    // id; a raw file is a rule body.
    let broken = "event.type = 'Process Creation' AND src.process.name = null\n";
    let codes = published_codes(&mut lsp, "file:///tmp/r.s1ql", "plaintext", broken);
    assert_eq!(codes, vec!["s1ql_null_comparison"], "raw .s1ql file");
    let uri = "file:///tmp/h.s1ql";
    let text =
        "event.type = 'Process Creation' AND\ntgt.process.cmdline contains:anycase 'whoami'\n";
    let codes = published_codes(&mut lsp, uri, "s1ql", text);
    assert!(codes.is_empty(), "{codes:?}");
    let at = |line: u32, character: usize| {
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        })
    };
    let hover = lsp.request("textDocument/hover", at(0, 3));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(value.contains("event.type"), "{hover}");
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(data.len() >= 5 * 7, "semantic tokens for .s1ql: {tokens}");
}

#[test]
fn sigma_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // `.sigma` selects the engine when the client reports no known id; a
    // condition naming a search the rule lacks is an error.
    let broken = "title: t\nlogsource:\n  product: windows\n  category: process_creation\ndetection:\n  selection:\n    Image|endswith: '\\cmd.exe'\n  condition: selection and missing\n";
    let codes = published_codes(&mut lsp, "file:///tmp/r.sigma", "plaintext", broken);
    assert!(
        codes.iter().any(|code| code == "sigma_unknown_identifier"),
        "raw .sigma file: {codes:?}"
    );
    // A YAML document that is no Tide object and reads as Sigma is Sigma
    // (standard dialect), whatever its suffix and the id the editor sends.
    for (uri, id) in [
        ("file:///tmp/rule.yml", "yaml"),
        ("file:///tmp/rule.yaml", "yaml"),
        ("file:///tmp/rule.txt", "sigma"),
    ] {
        let codes = published_codes(&mut lsp, uri, id, broken);
        assert!(
            codes.iter().any(|code| code == "sigma_unknown_identifier"),
            "{uri} as {id}: {codes:?}"
        );
    }
    let uri = "file:///tmp/clean.sigma";
    let clean = "title: t\nlogsource:\n  product: windows\n  category: process_creation\ndetection:\n  selection:\n    Image|endswith: '\\cmd.exe'\n  condition: selection\n";
    let codes = published_codes(&mut lsp, uri, "sigma", clean);
    assert!(
        codes.iter().all(|code| code.starts_with("sigma_")),
        "{codes:?}"
    );
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(data.len() >= 5 * 8, "semantic tokens for .sigma: {tokens}");
}

/// sigma-1.0: a Tide object is never taken for Sigma, and YAML that is
/// neither is not read at all.
#[test]
fn a_tide_object_is_never_read_as_sigma() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // A Tide object that carries Sigma's top-level keys (a platform's
    // assembled document, say) is still Tide's: its codes are not `sigma_`.
    let object = "name: R\nmetadata:\n  uuid: 11111111-2222-4333-8444-555555555555\n  schema: rule::1.0\nlogsource:\n  product: windows\ndetection:\n  condition: selection\n";
    let codes = published_codes(&mut lsp, "file:///w/detections/r.yaml", "yaml", object);
    assert!(
        codes.iter().all(|code| !code.starts_with("sigma_")),
        "{codes:?}"
    );
    let codes = published_codes(&mut lsp, "file:///w/objects/rules/r.yaml", "yaml", object);
    assert!(
        codes.iter().all(|code| !code.starts_with("sigma_")),
        "{codes:?}"
    );
}

#[test]
fn yaral_over_stdio() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    // `.yaral` and `.yl2` select the engine when the client reports no known id.
    let broken = "rule a {\n  meta:\n    author = \"x\"\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\" and\n  condition:\n    $e\n}\n";
    for uri in ["file:///tmp/r.yaral", "file:///tmp/r.yl2"] {
        let codes = published_codes(&mut lsp, uri, "plaintext", broken);
        assert_eq!(codes, ["yaral_parse_error"], "{uri}");
    }
    let uri = "file:///tmp/clean.yaral";
    let text = "rule clean {\n  meta:\n    author = \"x\"\n  events:\n    $e.metadata.event_type = \"PROCESS_LAUNCH\"\n    $h = strings.to_lower($e.principal.hostname)\n  outcome:\n    $risk_score = 10\n  condition:\n    $e\n}\n";
    let codes = published_codes(&mut lsp, uri, "yaral", text);
    assert!(codes.is_empty(), "{codes:?}");
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data = tokens["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(data.len() >= 5 * 12, "semantic tokens for .yaral: {tokens}");
    let pos = |needle: &str, delta: usize| {
        let at = text.find(needle).unwrap() + delta;
        let line = text[..at].matches('\n').count();
        let col = at - text[..at].rfind('\n').map_or(0, |i| i + 1);
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": col } })
    };
    let hover = lsp.request("textDocument/hover", pos("event_type", 2));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(value.contains("metadata.event_type"), "{hover}");
    let hover = lsp.request("textDocument/hover", pos("to_lower", 2));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(value.contains("strings.to_lower("), "{hover}");
    let help = lsp.request(
        "textDocument/signatureHelp",
        pos("$e.principal.hostname)", 0),
    );
    assert!(
        help["result"]["signatures"][0]["label"]
            .as_str()
            .unwrap_or_default()
            .starts_with("strings.to_lower("),
        "{help}"
    );
    let completion = lsp.request("textDocument/completion", pos("principal.hostname", 10));
    let items = completion["result"]["items"]
        .as_array()
        .or(completion["result"].as_array())
        .cloned()
        .unwrap_or_default();
    assert!(
        items.iter().any(|i| i["label"] == "hostname"),
        "{completion}"
    );
}

/// #821: a fault of a Sysdig block is `validate`'s, reported once. The
/// editor had its own walk of the block (`sysdig_priority`, published beside
/// `validate`'s `schema_validation` naming the same constraint), so the same
/// fault showed twice.
#[test]
fn a_sysdig_block_fault_is_published_once() {
    let scratch = Scratch::new("sysdig-once");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let rule = "\
name: Loud priority
metadata:
  uuid: 00000000-0000-4000-8003-000000000081
  schema: rule::1.0
configurations:
  sysdig:
    status: STAGING
    priority: LOUD
    condition: spawned_process and proc.name = bash
    output: shell
";
    let path = root.join("objects/rules/loud-priority.yaml");
    std::fs::write(&path, rule).unwrap();
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    lsp.notify("initialized", json!({}));
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": file_uri(&path), "languageId": "opentide-yaml",
            "version": 1, "text": rule } }),
    );
    let diagnostics = published_for(&mut lsp, &file_uri(&path));
    // Every finding about the priority, whatever its code: the line of
    // `priority: LOUD` (from 0), or a message that names the constraint.
    let about_priority: Vec<&Value> = diagnostics
        .iter()
        .filter(|d| {
            d["range"]["start"]["line"] == 7
                || d["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("sysdig_priority"))
        })
        .collect();
    assert_eq!(about_priority.len(), 1, "{diagnostics:#?}");

    // The block's other advisories are `opentide lint`'s too: a tuning of a
    // rule the Falco default rules do not have is not published here.
    let tuning = "\
name: Tuning
metadata:
  uuid: 00000000-0000-4000-8003-000000000082
  schema: rule::1.0
configurations:
  sysdig:
    status: STAGING
    append_to_rule: No Such Falco Rule
    condition: proc.name = bash
";
    let path = root.join("objects/rules/tuning.yaml");
    std::fs::write(&path, tuning).unwrap();
    let codes = published_codes(&mut lsp, &file_uri(&path), "opentide-yaml", tuning);
    assert!(
        !codes.iter().any(|c| c == "falco_unknown_rule"),
        "{codes:?}"
    );
}

/// #2797: a YAML error at the end of a text with no final newline is reported
/// by the loader on the line after the last; the range stays in the text.
#[test]
fn analyze_clamps_a_yaml_parse_range_to_the_end_of_the_text() {
    let scratch = Scratch::new("analyze-yaml-past-the-end");
    let rules = scratch.0.join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    let file = rules.join("a.yaml");
    std::fs::write(&file, "name: [[").unwrap();
    let out = Command::new(bin())
        .arg("analyze")
        .arg(&file)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let found: Vec<Value> = serde_json::from_slice(&out.stdout).unwrap();
    let parse = found
        .iter()
        .find(|d| d["code"] == "yaml_parse")
        .unwrap_or_else(|| panic!("no yaml_parse in {found:?}"));
    let point = serde_json::json!({ "line": 0, "character": 8 });
    assert_eq!(parse["range"]["start"], point, "{parse}");
    assert_eq!(parse["range"]["end"], point, "{parse}");
}

/// `analyze --blocks` adds a Tide object's platform-block findings, which
/// `opentide lint` reports and the server does not (UC-2.6, #821): the
/// Falco oracle reads the engine's whole judgement of a rule this way.
#[test]
fn analyze_blocks_adds_the_platform_block_findings() {
    let scratch = Scratch::new("analyze-blocks");
    let rules = scratch.0.join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    let file = rules.join("self-list.yaml");
    std::fs::write(
        &file,
        "name: Self list\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000084\n  \
         schema: rule::1.0\nconfigurations:\n  sysdig:\n    status: STAGING\n    \
         condition: proc.name in (l1)\n    lists:\n    - name: l1\n      items: [l1, bash]\n",
    )
    .unwrap();
    let codes = |extra: &[&str]| -> Vec<String> {
        let out = Command::new(bin())
            .arg("analyze")
            .arg(&file)
            .args(extra)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let found: Vec<Value> = serde_json::from_slice(&out.stdout).unwrap();
        found
            .iter()
            .map(|d| d["code"].as_str().unwrap().to_string())
            .collect()
    };
    let plain = codes(&[]);
    assert!(
        !plain.iter().any(|c| c == "sysdig_list_self_reference"),
        "{plain:?}"
    );
    let blocks = codes(&["--blocks"]);
    assert!(
        blocks.iter().any(|c| c == "sysdig_list_self_reference"),
        "{blocks:?}"
    );
}

/// `(line, start, length, token type)` of each semantic token in `result`,
/// the delta encoding undone, the type named from the server's legend.
fn decoded_tokens(init: &Value, tokens: &Value) -> Vec<(u64, u64, u64, String)> {
    let legend = &init["result"]["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"];
    let data: Vec<u64> = tokens["result"]["data"]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_u64).collect())
        .unwrap_or_default();
    let (mut line, mut start) = (0, 0);
    data.as_chunks::<5>()
        .0
        .iter()
        .map(|t| {
            if t[0] > 0 {
                start = 0;
            }
            line += t[0];
            start += t[1];
            let kind = legend[usize::try_from(t[3]).unwrap()]
                .as_str()
                .unwrap_or_default()
                .to_owned();
            (line, start, t[2], kind)
        })
        .collect()
}

/// The semantic tokens of `rule` as `(text, token type)`, text read from the rule.
fn token_texts(lsp: &mut Lsp, init: &Value, uri: &str, rule: &str) -> Vec<(String, String)> {
    published_codes(lsp, uri, "yaml", rule);
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let lines: Vec<&str> = rule.lines().collect();
    decoded_tokens(init, &tokens)
        .into_iter()
        .map(|(line, start, len, kind)| {
            // Columns and lengths are UTF-16 units, as the protocol counts them.
            let units: Vec<u16> = lines[usize::try_from(line).unwrap()]
                .encode_utf16()
                .collect();
            let from = usize::try_from(start).unwrap();
            let to = from + usize::try_from(len).unwrap();
            (String::from_utf16(&units[from..to]).unwrap(), kind)
        })
        .collect()
}

#[test]
fn conditions_and_message_templates_have_semantic_tokens_over_stdio() {
    // #1919: a Datadog case condition and `message`, and a Graylog aggregation condition are
    // no query language, so no engine coloured them; the platform model's field syntax does.
    let mut lsp = Lsp::spawn();
    let init = lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let rule = "\
name: Datadog failed logins
metadata:
  uuid: 00000000-0000-4000-8003-000000000091
  schema: rule::1.0
configurations:
  datadog:
    status: STAGING
    queries:
      - name: failed
        query: source:okta @evt.outcome:FAILURE
    cases:
      - condition: failed > 10 && failed <= 99.5
        status: high
    message: |
      Login by {{@usr.id}} ({{severity}}).
      {{#is_match \"@evt.name\" \"login\"}}check{{/is_match}}
";
    let found = token_texts(
        &mut lsp,
        &init,
        "file:///tmp/objects/rules/datadog-conditions.yaml",
        rule,
    );
    let has = |text: &str, kind: &str| found.iter().any(|(t, k)| t == text && k == kind);
    // The condition: a query name, comparisons, a number, the logic.
    assert!(has("failed", "variable"), "{found:?}");
    assert!(
        has(">", "operator") && has("&&", "operator") && has("<=", "operator"),
        "{found:?}"
    );
    assert!(has("10", "number") && has("99.5", "number"), "{found:?}");
    // The message: variables, an attribute, a conditional, the text around them.
    assert!(has("@usr.id", "property"), "{found:?}");
    assert!(has("severity", "variable"), "{found:?}");
    assert!(has("#is_match", "keyword"), "{found:?}");
    assert!(
        has("\"login\"", "string") && has("Login", "string"),
        "{found:?}"
    );
    // The query is still the Datadog engine's.
    assert!(has("@evt.outcome", "property"), "{found:?}");

    datadog_unicode_and_quoted_messages_have_tokens(&mut lsp, &init);
}

fn datadog_unicode_and_quoted_messages_have_tokens(lsp: &mut Lsp, init: &Value) {
    // UTF-16 columns after a non-BMP and an accented character, with CRLF line ends.
    let rule = "\
name: Datadog unicode
metadata:
  uuid: 00000000-0000-4000-8003-000000000093
  schema: rule::1.0
configurations:
  datadog:
    status: STAGING
    cases:
      - condition: failed > 10
    message: |
      Login \u{1F512} é {{@usr.id}} \u{1F512}{{severity}} ünï
";
    let rule = rule.replace('\n', "\r\n");
    let found = token_texts(
        lsp,
        init,
        "file:///tmp/objects/rules/datadog-unicode.yaml",
        &rule,
    );
    let has = |text: &str, kind: &str| found.iter().any(|(t, k)| t == text && k == kind);
    assert!(has("@usr.id", "property"), "{found:?}");
    assert!(has("severity", "variable"), "{found:?}");
    assert!(
        has("\u{1F512}", "string") && has("é", "string") && has("ünï", "string"),
        "{found:?}"
    );
    assert!(
        has("failed", "variable") && has("10", "number"),
        "{found:?}"
    );

    datadog_quoted_message_and_graylog_condition_have_tokens(lsp, init);
}

fn datadog_quoted_message_and_graylog_condition_have_tokens(lsp: &mut Lsp, init: &Value) {
    // A double-quoted message: the escaped quotes of its arguments are one token each.
    let rule = "\
name: Datadog quoted
metadata:
  uuid: 00000000-0000-4000-8003-000000000094
  schema: rule::1.0
configurations:
  datadog:
    status: STAGING
    message: \"Hi {{@usr.id}} {{#is_match \\\"@a\\\" \\\"b\\\"}}t{{/is_match}}\"
";
    let found = token_texts(
        lsp,
        init,
        "file:///tmp/objects/rules/datadog-quoted.yaml",
        rule,
    );
    let has = |text: &str, kind: &str| found.iter().any(|(t, k)| t == text && k == kind);
    assert!(has("@usr.id", "property"), "{found:?}");
    assert!(has("#is_match", "keyword"), "{found:?}");
    assert!(
        has("\\\"@a\\\"", "string") && has("\\\"b\\\"", "string"),
        "{found:?}"
    );

    let rule = "\
name: Graylog slow requests
metadata:
  uuid: 00000000-0000-4000-8003-000000000092
  schema: rule::1.0
configurations:
  graylog:
    status: STAGING
    query: source:web
    aggregation:
      condition: avg(took_ms) > 5 AND NOT count() < 2
";
    let found = token_texts(
        lsp,
        init,
        "file:///tmp/objects/rules/graylog-condition.yaml",
        rule,
    );
    let has = |text: &str, kind: &str| found.iter().any(|(t, k)| t == text && k == kind);
    // `function.builtin` is a `function` token (the server sends the base type).
    assert!(has("avg", "function"), "{found:?}");
    assert!(has("took_ms", "property"), "{found:?}");
    assert!(has("AND", "keyword") && has("NOT", "keyword"), "{found:?}");
    assert!(has(">", "operator") && has("<", "operator"), "{found:?}");
    assert!(has("5", "number") && has("2", "number"), "{found:?}");
}

#[test]
fn cql_in_a_crowdstrike_block_and_hunt_over_stdio() {
    // 0.24.0's "CQL in the editor": the CrowdStrike block's query and a
    // `system: crowdstrike` hunt get CQL's hover, completion, highlighting
    // and diagnostics, as a `.cql` file does (C1, #790).
    let mut lsp = Lsp::spawn();
    let init = lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let uri = "file:///tmp/objects/rules/crowdstrike-hover.yaml";
    let rule = "\
name: CrowdStrike whoami
metadata:
  uuid: 00000000-0000-4000-8003-000000000082
  schema: rule::1.0
configurations:
  crowdstrike:
    status: STAGING
    query: |
      #event_simpleName=ProcessRollup2
      | groupBy([aid, ComputerName], function=count())
";
    let codes = published_codes(&mut lsp, uri, "yaml", rule);
    assert!(
        !codes.iter().any(|c| c.starts_with("cql_")),
        "a clean CQL query: {codes:?}"
    );
    let at = |line: u32, character: usize| {
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        })
    };
    // Hover on `groupBy` (line 9, after `      | `).
    let hover = lsp.request("textDocument/hover", at(9, 10));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        value.contains("groupBy(field, [function], [limit])"),
        "hover on the block's groupBy: {hover}"
    );
    // Highlighting: the query lines carry CQL tokens, `groupBy` a function.
    let tokens = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let decoded = decoded_tokens(&init, &tokens);
    assert!(
        decoded.iter().any(|(line, start, len, kind)| *line == 9
            && *start == 8
            && *len == 7
            && kind == "function"),
        "`groupBy` is a function token: {decoded:?}"
    );
    assert!(
        decoded.iter().any(|(line, ..)| *line == 8),
        "the event filter is highlighted: {decoded:?}"
    );

    crowdstrike_block_completion_and_hunt(&mut lsp);
}

fn crowdstrike_block_completion_and_hunt(lsp: &mut Lsp) {
    // Completion of a Falcon event inside the block.
    let uri = "file:///tmp/objects/rules/crowdstrike-complete.yaml";
    let rule = "\
name: CrowdStrike complete
metadata:
  uuid: 00000000-0000-4000-8003-000000000083
  schema: rule::1.0
configurations:
  crowdstrike:
    status: STAGING
    query: |
      #event_simpleName=Process
";
    published_codes(lsp, uri, "yaml", rule);
    let items = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 8, "character": "      #event_simpleName=Process".len() }
        }),
    );
    let l = labels(items["result"].as_array().map_or(&[][..], |a| a.as_slice()));
    assert!(
        l.contains(&"ProcessRollup2".to_string()),
        "Falcon events in the block: {l:?}"
    );

    // A hunt with `system: crowdstrike` is CQL too.
    let uri = "file:///tmp/objects/rules/crowdstrike-hunt.yaml";
    let rule = "\
name: CrowdStrike hunt
metadata:
  uuid: 00000000-0000-4000-8003-000000000084
  schema: rule::1.0
response:
  procedure:
    searches:
      - system: crowdstrike
        query: '#event_simpleName=DnsRequest | groupBi([aid])'
";
    let codes = published_codes(lsp, uri, "yaml", rule);
    assert!(
        codes.iter().any(|c| c == "cql_unknown_function"),
        "the hunt's query is analysed: {codes:?}"
    );
    assert!(
        !codes.iter().any(|c| c == "crowdstrike_unsupported"),
        "retired: {codes:?}"
    );
    // Hover on `DnsRequest`, the Falcon event the hunt filters on.
    let hover = lsp.request("textDocument/hover", at_uri(uri, 8, 38));
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        value.starts_with("`DnsRequest`: Falcon sensor event"),
        "hover on the hunt's event: {hover}"
    );
}

fn at_uri(uri: &str, line: u32, character: usize) -> Value {
    json!({
        "textDocument": { "uri": uri },
        "position": { "line": line, "character": character }
    })
}

/// Completion, rename and folding read the document around every position
/// of multi-byte text, the middle of a surrogate pair included (#1946): the
/// server answers each request and stays up.
#[test]
fn editor_requests_read_multi_byte_documents_whole() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let documents = [
        (
            "file:///tmp/multi.yar",
            "yara",
            "rule é😀 {\n  strings:\n    $é = \"😀\" /* é😀\n */\n  condition:\n    #é > 1 and $é\n}\n",
        ),
        (
            "file:///tmp/multi.kql",
            "kql",
            "Sécurité😀 | whére é😀.process.na == \"😀\" | projéct-awy é",
        ),
    ];
    for (uri, language, text) in documents {
        published_codes(&mut lsp, uri, language, text);
        for (line_number, line) in text.split('\n').enumerate() {
            let units = line.encode_utf16().count();
            for character in 0..=units + 1 {
                let position = json!({
                    "textDocument": { "uri": uri },
                    "position": { "line": line_number, "character": character }
                });
                for method in ["textDocument/completion", "textDocument/prepareRename"] {
                    let answer = lsp.request(method, position.clone());
                    assert!(
                        answer.get("result").is_some() || answer.get("error").is_some(),
                        "{method} at {line_number}:{character}: {answer}"
                    );
                }
            }
        }
        let folding = lsp.request(
            "textDocument/foldingRange",
            json!({ "textDocument": { "uri": uri } }),
        );
        assert!(folding.get("result").is_some(), "{folding}");
    }
}

/// #3507: a Sysdig block refuses every operator modifier
/// (`falco_modifier_unsupported`): its completion offers none and the hover
/// on one says Sysdig refuses it. A plain `.falco` file still offers them.
#[test]
fn falco_modifiers_over_stdio_follow_the_block() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));

    let plain = "proc.name ";
    published_codes(&mut lsp, "file:///tmp/m.falco", "falco", plain);
    let r = lsp.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": "file:///tmp/m.falco" },
            "position": { "line": 0, "character": plain.len() }
        }),
    );
    let l = labels(&r["result"].as_array().cloned().unwrap_or_default());
    assert!(l.contains(&"startswith anyof".to_string()), "{l:?}");

    let condition = "proc.name startswith anyof (a, b)";
    let uri = "file:///tmp/objects/rules/m1.yaml";
    published_codes(&mut lsp, uri, "yaml", &sysdig_rule(condition, "x"));
    let at = "    condition: ".len() + condition.find("anyof").unwrap_or(0) + 1;
    let hover = lsp.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 7, "character": at }
        }),
    );
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        value.contains("Sysdig does not parse the `anyof` operator modifier")
            && value.contains("on every source (`falco_modifier_unsupported`)")
            && !value.contains("libsinsp"),
        "{hover}"
    );
}

/// The standalone binary judges an exclusion's lifetime as `opentide validate`
/// does: an entry added against the merge base with the default branch is held
/// to the head commit's date, and a merged one is not checked again.
#[test]
fn an_added_exclusions_lifetime_counts_from_the_head_commit() {
    let scratch = Scratch::new("lifetime");
    let root = scratch.0.canonicalize().unwrap();
    let platforms = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"alpha\"\n",
    )
    .unwrap();
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let file = root.join("objects/rules/a.yaml");
    let entry = |name: &str| {
        format!(
            "      - name: {name}\n        reason: r\n        owner: o\n        \
             tenants: [alpha]\n        expires: 2999-01-01\n        \
             match: [{{field: Computer, is: a}}]\n"
        )
    };
    let written = |entries: &str| {
        format!(
            "name: Scanner\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  \
             schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  \
             modified: 2026-01-02\n  tlp: clear\ndescription: d\nstatus: STAGING\n\
             configurations:\n  sentinel:\n    status: STAGING\n    query: SecurityEvent\n    \
             exclusions:\n{entries}"
        )
    };
    std::fs::write(&file, written(&entry("merged"))).unwrap();
    let git = |args: &[&str]| {
        let status = Command::new("git")
            .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .current_dir(&root)
            .env("GIT_COMMITTER_DATE", "2020-01-01T00:00:00Z")
            .status()
            .unwrap();
        assert!(status.success(), "git {args:?}");
    };
    git(&["init", "--quiet", "--initial-branch=main"]);
    git(&["add", "."]);
    git(&["commit", "--quiet", "-m", "rules"]);
    let text = written(&format!("{}{}", entry("merged"), entry("added")));
    std::fs::write(&file, &text).unwrap();

    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(&root) }),
    );
    lsp.notify("initialized", json!({}));
    let uri = file_uri(&file);
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": {
            "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
    let lifetime: Vec<String> = published_for(&mut lsp, &uri)
        .iter()
        .filter(|d| d["code"] == "exclusion_lifetime")
        .map(|d| d["message"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(
        lifetime,
        ["exclusion `added` expires 2999-01-01, more than 365 days after 2020-01-01"]
    );
}

/// Help before `exclusion_adds_alerts` (#5013): the hover of `exclusions` says
/// what the rule takes, and the completion of an entry's `field` offers only
/// the keys on a rule that takes an entry on them alone.
#[test]
fn an_exclusion_is_helped_before_it_is_refused() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    let rule = |platform: &str, block: &str| {
        format!(
            "name: A\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: \
             rule::1.0\nconfigurations:\n  {platform}:\n    status: PRODUCTION\n{block}    \
             exclusions:\n      - name: a\n        match:\n          - field: \n            \
             is: x\n"
        )
    };
    let new_terms = "    type: new_terms\n    new_terms:\n      fields: [user.name]\n";
    for (name, platform, block, keys, said) in [
        (
            "new-terms",
            "elastic",
            new_terms,
            &["user.name"][..],
            "**This rule takes only an exclusion whose conditions are all on `user.name`**",
        ),
        (
            "sentinel",
            "sentinel",
            // A table opentide has no schema for: no column is offered.
            "    query: Custom_CL\n",
            &[][..],
            "**This rule takes every exclusion.**",
        ),
    ] {
        let text = rule(platform, block);
        let uri = format!("file:///tmp/{name}.yaml");
        published_codes(&mut lsp, &uri, "opentide-yaml", &text);
        let at = |needle: &str, past: usize| {
            let (line, found) = text
                .lines()
                .enumerate()
                .find_map(|(line, held)| Some((line, held.find(needle)?)))
                .expect(needle);
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": found + past }
            })
        };
        let completion = lsp.request("textDocument/completion", at("field: ", "field: ".len()));
        let labels: Vec<&str> = completion["result"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect();
        assert_eq!(labels, keys, "{completion}");
        let hover = lsp.request("textDocument/hover", at("exclusions:", 1));
        let value = hover["result"]["contents"]["value"].as_str().unwrap();
        assert!(value.contains(said), "{value}");
        assert!(value.contains("The filter lands on "), "{value}");
    }
    lsp.request("shutdown", json!(null));
    lsp.notify("exit", json!({}));
}

/// Completion of an entry's `field` offers the columns of the query's result,
/// where the filter lands (#5132).
#[test]
fn an_exclusions_field_is_completed_with_the_result_s_columns() {
    let mut lsp = Lsp::spawn();
    lsp.request("initialize", json!({ "capabilities": {} }));
    lsp.notify("initialized", json!({}));
    for (name, query, columns) in [
        (
            "project",
            "SigninLogs | project UserPrincipalName, IPAddress",
            ["UserPrincipalName", "IPAddress"],
        ),
        (
            "summarize",
            "SigninLogs | summarize Attempts = count() by AppDisplayName",
            ["AppDisplayName", "Attempts"],
        ),
    ] {
        let text = format!(
            "name: A\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: \
             rule::1.0\nconfigurations:\n  sentinel:\n    status: PRODUCTION\n    query: \
             {query}\n    exclusions:\n      - name: a\n        match:\n          - field: \
             \n            is: x\n"
        );
        let uri = format!("file:///tmp/{name}.yaml");
        published_codes(&mut lsp, &uri, "opentide-yaml", &text);
        let (line, found) = text
            .lines()
            .enumerate()
            .find_map(|(line, held)| Some((line, held.find("field: ")?)))
            .unwrap();
        let completion = lsp.request(
            "textDocument/completion",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": found + "field: ".len() }
            }),
        );
        let labels: Vec<&str> = completion["result"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect();
        assert_eq!(labels, columns, "{completion}");
    }
    lsp.request("shutdown", json!(null));
    lsp.notify("exit", json!({}));
}
