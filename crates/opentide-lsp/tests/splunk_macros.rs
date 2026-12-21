//! Splunk search macros in the editor (splunk-macros-1.0, #3554), over
//! stdio: a Splunk rule's calls resolved and expanded against the
//! `[[macros]]` of `platforms/splunk.toml` on disk, go to definition from a
//! call into its entry, and the file's own findings and hover.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Lsp, Scratch, codes_of, file_uri, published_for};
use serde_json::json;

const SPLUNK: &str = "[[tenants]]\nname = \"prod\"\n[tenants.setup]\nurl = \"https://splunk.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n\n[[macros]]\nname = \"corp_piped\"\ndefinition = \"index=a |\"\ntenants = [\"prod\"]\n\n[[macros]]\nname = \"corp_hosts\"\nargs = [\"site\"]\ndefinition = \"host=$site$-*\"\ntenants = [\"prod\", \"dr\"]\n";

const RULE: &str = "name: r\nconfigurations:\n  splunk:\n    query: '`corp_piped` | stats count by `corp_hosts(eu)` `corp_hosts` `corp_nope`'\n";

fn workspace(name: &str) -> (Scratch, std::path::PathBuf) {
    let scratch = Scratch::new(&format!("splunk-macros-{name}"));
    let root = scratch.0.clone();
    let folder = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("splunk.toml"), SPLUNK).unwrap();
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    (scratch, root)
}

fn start(root: &std::path::Path) -> Lsp {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {}, "rootUri": file_uri(root) }),
    );
    lsp.notify("initialized", json!({}));
    lsp
}

fn open(lsp: &mut Lsp, uri: &str, language: &str, text: &str) -> Vec<serde_json::Value> {
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": language, "version": 1, "text": text } }),
    );
    published_for(lsp, uri)
}

#[test]
fn a_rules_calls_are_resolved_expanded_and_lead_to_their_entry() {
    let (_scratch, root) = workspace("rule");
    let mut lsp = start(&root);
    let uri = file_uri(&root.join("objects/rules/r.yaml"));
    let published = open(&mut lsp, &uri, "opentide-yaml", RULE);
    let codes: Vec<String> = codes_of(&published)
        .into_iter()
        .filter(|code| code.starts_with("splunk_macro_"))
        .collect();
    assert_eq!(
        codes,
        [
            "splunk_macro_arity",
            "splunk_macro_unknown",
            "splunk_macro_expansion",
            "splunk_macro_expansion"
        ],
        "{published:?}"
    );
    let expansion = published
        .iter()
        .find(|d| d["code"] == "splunk_macro_expansion")
        .unwrap();
    // At the call, on the query's line.
    assert_eq!(expansion["range"]["start"]["line"], 3);
    assert_eq!(
        expansion["range"]["start"]["character"],
        RULE.lines().nth(3).unwrap().find("`corp_piped`").unwrap()
    );
    // Go to definition: the entry's name in splunk.toml.
    let line = RULE.lines().nth(3).unwrap();
    let character = line.find("corp_hosts(eu)").unwrap() + 2;
    let found = lsp.request(
        "textDocument/definition",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 3, "character": character } }),
    );
    let target = &found["result"];
    assert_eq!(
        target["uri"],
        file_uri(&root.join(".opentide/configurations/platforms/splunk.toml"))
    );
    let name_line = SPLUNK
        .lines()
        .position(|l| l == "name = \"corp_hosts\"")
        .unwrap();
    assert_eq!(target["range"]["start"]["line"], name_line);
    assert_eq!(target["range"]["start"]["character"], 7);
    // Hover: the definition and the expansion.
    let hover = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 3, "character": character } }),
    );
    let text = hover["result"]["contents"].to_string();
    assert!(text.contains("host=eu-*"), "{text}");
}

/// A client that watches no files is answered from the disk as it is at
/// each request: a macro added to `splunk.toml` since resolves.
#[test]
fn a_macro_added_on_disk_resolves_on_the_next_request() {
    let (_scratch, root) = workspace("added");
    let mut lsp = start(&root);
    let uri = file_uri(&root.join("objects/rules/r.yaml"));
    let unknown = |published: &[serde_json::Value]| {
        codes_of(published)
            .into_iter()
            .filter(|code| code == "splunk_macro_unknown")
            .count()
    };
    let published = open(&mut lsp, &uri, "opentide-yaml", RULE);
    assert_eq!(unknown(&published), 1, "{published:?}");
    std::fs::write(
        root.join(".opentide/configurations/platforms/splunk.toml"),
        format!(
            "{SPLUNK}\n[[macros]]\nname = \"corp_nope\"\ndefinition = \"index=b\"\ntenants = [\"prod\"]\n"
        ),
    )
    .unwrap();
    lsp.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": RULE }] }),
    );
    let published = published_for(&mut lsp, &uri);
    assert_eq!(unknown(&published), 0, "{published:?}");
}

#[test]
fn the_files_entries_are_checked_and_hovered() {
    let (_scratch, root) = workspace("toml");
    let mut lsp = start(&root);
    let uri = file_uri(&root.join(".opentide/configurations/platforms/splunk.toml"));
    let text = SPLUNK.replace("host=$site$-*", "(host=$site$");
    let published = open(&mut lsp, &uri, "toml", &text);
    let codes: Vec<String> = codes_of(&published)
        .into_iter()
        .filter(|code| code.starts_with("splunk_macro_"))
        .collect();
    assert_eq!(
        codes,
        ["splunk_macro_tenant", "splunk_macro_definition"],
        "{published:?}"
    );
    let name_line = text
        .lines()
        .position(|l| l == "name = \"corp_hosts\"")
        .unwrap();
    let hover = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": name_line, "character": 9 } }),
    );
    let shown = hover["result"]["contents"].to_string();
    assert!(shown.contains("Splunk search macro"), "{shown}");
    assert!(shown.contains("corp_hosts(1)"), "{shown}");
}
