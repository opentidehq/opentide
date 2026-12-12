//! The `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, an
//! organisation's Falco macros and lists (#3493, #3560), over stdio: Falco's
//! findings on a macro's condition, the tenants checked and completed against
//! the file's own `[[tenants]]`, hover over a name, and the refusal of the
//! `platforms/sysdig-falco.toml` that 1.3.0 read.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Lsp, Scratch, file_uri, published_for};
use serde_json::{Value, json};

const SYSDIG: &str = "enabled = true\n[[tenants]]\nname = \"eu3\"\nurl = \"https://eu3.invalid\"\n\n[[tenants]]\nname = \"lab\"\nurl = \"https://lab.invalid\"\n";

const FALCO: &str = "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\", \"prod\"]\nitems = [\"gitlab-runner\", 8080]\n\n[[macros]]\nname = \"ci_build\"\ntenants = [\"eu3\"]\ncondition = \"container.nope = 1\"\n\n[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\"]\nitems = [1]\n\n[[lists]]\nname = \"later\"\ntenants = [\"eu3\", ]\nitems = [1]\n";

/// `sysdig.toml`: the tenants, then the entries `falco`.
fn sysdig(falco: &str) -> String {
    format!("{SYSDIG}\n{falco}")
}

/// The lines of `sysdig.toml` before the entries.
fn shift() -> u64 {
    SYSDIG.lines().count() as u64 + 1
}

fn workspace(name: &str) -> (Scratch, std::path::PathBuf) {
    let scratch = Scratch::new(&format!("sysdig-falco-{name}"));
    let root = scratch.0.clone();
    let folder = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("sysdig.toml"), sysdig(FALCO)).unwrap();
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

fn open(lsp: &mut Lsp, uri: &str) -> Vec<Value> {
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": sysdig(FALCO) } }),
    );
    published_for(lsp, uri)
}

/// The line of `sysdig.toml` the first line of the entries holding `needle`
/// is on.
fn line_of(needle: &str) -> u64 {
    FALCO
        .lines()
        .position(|line| line.contains(needle))
        .unwrap() as u64
        + shift()
}

#[test]
fn the_file_is_checked_against_falco_and_the_configured_tenants() {
    let (_scratch, root) = workspace("checked");
    let uri = file_uri(&root.join(".opentide/configurations/platforms/sysdig.toml"));
    let mut lsp = start(&root);
    let found = open(&mut lsp, &uri);
    let at = |code: &str| -> Vec<u64> {
        found
            .iter()
            .filter(|d| d["code"] == code)
            .map(|d| d["range"]["start"]["line"].as_u64().unwrap())
            .collect()
    };
    assert_eq!(
        at("falco_unknown_field"),
        [line_of("container.nope")],
        "{found:?}"
    );
    assert_eq!(
        at("sysdig_falco_tenant"),
        [line_of("\"prod\"")],
        "{found:?}"
    );
    assert_eq!(
        at("sysdig_falco_duplicate"),
        [FALCO
            .lines()
            .collect::<Vec<_>>()
            .iter()
            .rposition(|line| line.contains("name = \"ci_runners\""))
            .unwrap() as u64
            + shift()],
        "{found:?}"
    );
    // The tenants' own lines are no entry's.
    assert!(
        found
            .iter()
            .all(|d| d["range"]["start"]["line"].as_u64().unwrap() >= shift()
                || !d["code"].as_str().unwrap_or("").starts_with("sysdig_falco")),
        "{found:?}"
    );
}

#[test]
fn tenants_are_completed_and_a_name_is_hovered() {
    let (_scratch, root) = workspace("assist");
    let uri = file_uri(&root.join(".opentide/configurations/platforms/sysdig.toml"));
    let mut lsp = start(&root);
    let _ = open(&mut lsp, &uri);
    let index = FALCO
        .lines()
        .position(|line| line.contains("\"later\""))
        .unwrap()
        + 1;
    let line = index as u64 + shift();
    let column = FALCO.lines().nth(index).unwrap().find(", ]").unwrap() as u64 + 2;
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": column } }),
    );
    let items = match &reply["result"] {
        Value::Array(items) => items.clone(),
        other => other["items"].as_array().cloned().unwrap_or_default(),
    };
    let labels: Vec<&str> = items.iter().filter_map(|i| i["label"].as_str()).collect();
    assert_eq!(labels, ["lab"], "{reply}");

    let reply = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": line_of("name = \"ci_runners\""), "character": 12 } }),
    );
    let shown = reply["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        shown.starts_with("**ci_runners** · Falco list, 2 items"),
        "{reply}"
    );
    assert!(shown.contains("`eu3`, `prod`"), "{reply}");
}

/// The same file, closed: the pull of the workspace and of the file report it
/// as the open buffer is reported, with the engine's findings and the parser's
/// at their values, and a base-missing append.
#[test]
fn a_closed_file_is_reported_by_the_workspace_pull_and_the_file_pull() {
    let (_scratch, root) = workspace("closed");
    let folder = root.join(".opentide/configurations/platforms");
    let text = "[[lists]]\nname = \"a\"\ntenants = [\"nope\"]\nitems = [1]\n\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = = execve\"\n\n[[lists]]\nname = \"nobody_has_this\"\nappend = true\ntenants = [\"eu3\"]\nitems = [2]\n";
    let text = &sysdig(text);
    std::fs::write(folder.join("sysdig.toml"), text).unwrap();
    let uri = file_uri(&folder.join("sysdig.toml"));
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": { "diagnostics": { "refreshSupport": true } },
        }, "rootUri": file_uri(&root) }),
    );
    lsp.notify("initialized", json!({}));
    let line = |code: &str, items: &[Value]| -> Vec<u64> {
        items
            .iter()
            .filter(|d| d["code"] == code)
            .map(|d| d["range"]["start"]["line"].as_u64().unwrap())
            .collect()
    };
    let check = |items: &[Value]| {
        let at = |lines: &[u64]| -> Vec<u64> { lines.iter().map(|l| l + shift()).collect() };
        assert_eq!(line("sysdig_falco_tenant", items), at(&[2]), "{items:?}");
        assert_eq!(line("falco_parse_error", items), at(&[8]), "{items:?}");
        assert_eq!(
            line("sysdig_falco_base_missing", items),
            at(&[11]),
            "{items:?}"
        );
    };

    let one = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    check(
        one["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{one}")),
    );

    let all = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let reported = all["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{all}"))
        .iter()
        .find(|report| report["uri"] == uri.as_str())
        .unwrap_or_else(|| panic!("the closed file is in the pull: {all}"));
    check(reported["items"].as_array().unwrap());
}

/// An open file is the editor's: the pull of the workspace does not report
/// what is on disk, and the pull of another file does not report this one.
#[test]
fn the_file_is_reported_once_and_only_for_itself() {
    let (_scratch, root) = workspace("once");
    let folder = root.join(".opentide/configurations/platforms");
    let bad = "[[lists]]\nname = \"a\"\ntenants = [\"nope\"]\nitems = [1]\n";
    let bad = &sysdig(bad);
    std::fs::write(folder.join("sysdig.toml"), bad).unwrap();
    let uri = file_uri(&folder.join("sysdig.toml"));
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": { "diagnostics": { "refreshSupport": true } },
        }, "rootUri": file_uri(&root) }),
    );
    lsp.notify("initialized", json!({}));

    // Another closed file is not this one.
    let other = file_uri(&root.join("objects/rules/none.yaml"));
    let reply = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": other } }),
    );
    assert!(
        !reply.to_string().contains("sysdig_falco_tenant"),
        "{reply}"
    );

    // Open with the fault mended: the disk's finding is not reported.
    let mended = bad.replace("\"nope\"", "\"eu3\"");
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": mended } }),
    );
    let all = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    assert!(!all.to_string().contains("sysdig_falco_tenant"), "{all}");
}

/// Applying the completion of a tenant typed inside a string leaves a valid
/// array: the string is the name, not `"lab""`.
#[test]
fn a_tenant_completed_inside_a_string_is_one_string() {
    let (_scratch, root) = workspace("string");
    let folder = root.join(".opentide/configurations/platforms");
    let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"l\"]\nitems = [1]\n";
    let text = &sysdig(text);
    std::fs::write(folder.join("sysdig.toml"), text).unwrap();
    let uri = file_uri(&folder.join("sysdig.toml"));
    let mut lsp = start(&root);
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": text } }),
    );
    let _ = published_for(&mut lsp, &uri);
    let line = usize::try_from(shift()).unwrap() + 2;
    let column = text.lines().nth(line).unwrap().find("l\"]").unwrap() + 1;
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": column } }),
    );
    let items = match &reply["result"] {
        Value::Array(items) => items.clone(),
        other => other["items"].as_array().cloned().unwrap_or_default(),
    };
    let item = items
        .iter()
        .find(|item| item["label"] == "lab")
        .unwrap_or_else(|| panic!("{reply}"));
    let edit = &item["textEdit"];
    let start = usize::try_from(edit["range"]["start"]["character"].as_u64().unwrap()).unwrap();
    let end = usize::try_from(edit["range"]["end"]["character"].as_u64().unwrap()).unwrap();
    let source = text.lines().nth(line).unwrap();
    let applied = format!(
        "{}{}{}",
        source.get(..start).unwrap(),
        edit["newText"].as_str().unwrap(),
        source.get(end..).unwrap()
    );
    assert_eq!(applied, "tenants = [\"eu3\", \"lab\"]", "{reply}");
}

/// A `sysdig.toml` still being typed is not TOML: no tenant of its entries
/// is judged until it is.
#[test]
fn a_sysdig_toml_being_typed_judges_no_tenant() {
    let (_scratch, root) = workspace("typing");
    let uri = file_uri(&root.join(".opentide/configurations/platforms/sysdig.toml"));
    let mut lsp = start(&root);
    let typing = sysdig("[[lists]]\nname = \"a\"\ntenants = [\"nope\"]\nitems = [1]\n")
        .replace("[[tenants]]\nname = \"lab\"", "[[tenants]\nname = \"lab\"");
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": typing } }),
    );
    let found = published_for(&mut lsp, &uri);
    assert!(
        !found.iter().any(|d| d["code"] == "sysdig_falco_tenant"),
        "{found:?}"
    );
}

/// The `platforms/sysdig-falco.toml` that 1.3.0 read is refused at its first
/// character, closed or open, and never read: its entries are no entry of
/// the workspace (#3560).
#[test]
fn the_moved_file_is_refused_and_not_read() {
    let (_scratch, root) = workspace("moved");
    let moved = root.join(".opentide/configurations/platforms/sysdig-falco.toml");
    let old = "[[lists]]\nname = \"only_there\"\ntenants = [\"nope\"]\nitems = [1]\n";
    std::fs::write(&moved, old).unwrap();
    let uri = file_uri(&moved);
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": {
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": { "diagnostics": { "refreshSupport": true } },
        }, "rootUri": file_uri(&root) }),
    );
    lsp.notify("initialized", json!({}));
    let refused = |items: &[Value]| {
        let codes: Vec<&str> = items.iter().filter_map(|d| d["code"].as_str()).collect();
        assert_eq!(codes, ["sysdig_falco_file_moved"], "{items:?}");
        assert_eq!(items[0]["range"]["start"]["line"], 0, "{items:?}");
        assert_eq!(items[0]["range"]["start"]["character"], 0, "{items:?}");
        let message = items[0]["message"].as_str().unwrap();
        assert!(message.contains("platforms/sysdig.toml"), "{message}");
    };

    let all = lsp.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
    let reported = all["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{all}"))
        .iter()
        .find(|report| report["uri"] == uri.as_str())
        .unwrap_or_else(|| panic!("the moved file is in the pull: {all}"));
    refused(reported["items"].as_array().unwrap());
    // Its list and its tenant `nope` are judged nowhere: the file is not read.
    assert!(!all.to_string().contains("only_there"), "{all}");
    assert!(!all.to_string().contains("'nope'"), "{all}");

    let one = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    refused(
        one["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{one}")),
    );

    // Open, and not TOML: the same one finding.
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": "[[lists\n" } }),
    );
    let open = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    refused(
        open["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{open}")),
    );
}

/// The Falco in the file's strings is sent as semantic tokens, at the bytes
/// the file wrote it with: a basic string with an escaped quote, a literal
/// string, a multi-line string, and a list's items.
#[test]
fn the_falco_in_the_strings_is_highlighted() {
    let (_scratch, root) = workspace("tokens");
    let folder = root.join(".opentide/configurations/platforms");
    let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"proc.name in (\\\"a b\\\") and some_macro\"\n\n[[macros]]\nname = \"n\"\ntenants = [\"eu3\"]\ncondition = '''\n  evt.type = open\n  and other_macro\n'''\n\n[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"gitlab-runner\", 8080]\n";
    let text = &sysdig(text);
    std::fs::write(folder.join("sysdig.toml"), text).unwrap();
    let uri = file_uri(&folder.join("sysdig.toml"));
    let mut lsp = start(&root);
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": text } }),
    );
    let _ = published_for(&mut lsp, &uri);
    let reply = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data: Vec<usize> = reply["result"]["data"]
        .as_array()
        .unwrap_or_else(|| panic!("{reply}"))
        .iter()
        .map(|n| usize::try_from(n.as_u64().unwrap()).unwrap())
        .collect();
    let lines: Vec<&str> = text.lines().collect();
    // (the text each token covers, its type index), decoded from the deltas.
    let mut found: Vec<(String, usize)> = Vec::new();
    let (mut line, mut start) = (0usize, 0usize);
    for token in data.chunks(5) {
        line += token[0];
        start = if token[0] == 0 {
            start + token[1]
        } else {
            token[1]
        };
        let covered: String = lines[line].chars().skip(start).take(token[2]).collect();
        found.push((covered, token[3]));
    }
    let covers = |needle: &str| found.iter().any(|(t, _)| t == needle);
    assert!(covers("proc.name"), "{found:?}");
    assert!(covers("some_macro"), "{found:?}");
    assert!(covers("\\\"a b\\\""), "{found:?}");
    assert!(covers("evt.type"), "{found:?}");
    assert!(covers("other_macro"), "{found:?}");
    assert!(covers("gitlab-runner"), "{found:?}");
    assert!(covers("8080"), "{found:?}");
    // A token on every line the strings are on, none on `name =` or a key.
    assert!(!covers("name"), "{found:?}");
    assert!(!covers("tenants"), "{found:?}");
}
