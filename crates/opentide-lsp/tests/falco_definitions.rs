//! Files under the Falco definitions' folder (`paths.objects.falco`, default
//! `objects/falco-definitions/`) are Tide objects of the `falco` family
//! (#3493), over stdio: the model's `falco_definition_*` findings, the
//! Falco engine's findings on `falco.condition`, completion of the family's
//! fields and hover.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Lsp, Scratch, file_uri, published_codes};
use serde_json::{Value, json};

const MACRO: &str = "name: Build containers\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000152\n  schema: falco::1.0\n  version: 1\n  created: '2026-12-11'\n  modified: '2026-12-11'\n  tlp: clear\ndescription: |\n  Containers built from the CI registry.\nfalco:\n  macro: ci_build_container\n  condition: container.image.repository startswith registry.example.com/ci/\nconfigurations:\n  sysdig:\n    status: PRODUCTION\n";

fn workspace(name: &str) -> (Scratch, std::path::PathBuf) {
    let scratch = Scratch::new(&format!("falco-definitions-{name}"));
    let root = scratch.0.clone();
    std::fs::create_dir_all(root.join("objects/falco-definitions")).unwrap();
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

fn items(reply: &Value) -> Vec<Value> {
    match &reply["result"] {
        Value::Array(items) => items.clone(),
        other => other["items"].as_array().cloned().unwrap_or_default(),
    }
}

fn labels(reply: &Value) -> Vec<String> {
    items(reply)
        .iter()
        .filter_map(|item| item["label"].as_str().map(str::to_owned))
        .collect()
}

/// A valid macro in the family's folder has no finding.
#[test]
fn a_valid_definition_has_no_findings() {
    let (_scratch, root) = workspace("valid");
    let path = root.join("objects/falco-definitions/build-containers.yaml");
    std::fs::write(&path, MACRO).unwrap();
    let mut lsp = start(&root);
    let codes = published_codes(&mut lsp, &file_uri(&path), "opentide-yaml", MACRO);
    assert_eq!(codes, Vec::<String>::new());
}

/// The model's constraints, each at its field, and the Falco engine's
/// findings on the condition.
#[test]
fn a_definition_is_checked_as_the_falco_family() {
    let (_scratch, root) = workspace("checked");
    let path = root.join("objects/falco-definitions/both.yaml");
    // Both `macro` and `list` (falco_definition_kind), and a condition that
    // names a field Falco does not know.
    let text = MACRO
        .replace(
            "  macro: ci_build_container\n",
            "  macro: ci_build_container\n  list: ci_runners\n",
        )
        .replace(
            "container.image.repository startswith",
            "container.image.nope startswith",
        );
    std::fs::write(&path, &text).unwrap();
    let mut lsp = start(&root);
    let codes = published_codes(&mut lsp, &file_uri(&path), "opentide-yaml", &text);
    assert!(
        codes.iter().any(|c| c == "falco_definition_kind"),
        "{codes:?}"
    );
    assert!(
        codes.iter().any(|c| c == "falco_unknown_field"),
        "{codes:?}"
    );
}

/// An appended macro's condition is a fragment: it starts with `and` or `or`
/// and the Falco engine reads it as one.
#[test]
fn an_appended_condition_is_a_fragment() {
    let (_scratch, root) = workspace("append");
    let path = root.join("objects/falco-definitions/append.yaml");
    let text = MACRO
        .replace(
            "  macro: ci_build_container\n",
            "  macro: ci_build_container\n  append: true\n",
        )
        .replace(
            "container.image.repository startswith registry.example.com/ci/",
            "and container.image.repository startswith registry.example.com/ci/",
        );
    std::fs::write(&path, &text).unwrap();
    let mut lsp = start(&root);
    let codes = published_codes(&mut lsp, &file_uri(&path), "opentide-yaml", &text);
    assert_eq!(codes, Vec::<String>::new());

    // The same fragment in a macro that is not an append is not a whole
    // condition.
    let whole = root.join("objects/falco-definitions/whole.yaml");
    let text = text.replace("  append: true\n", "").replace("0152", "0154");
    std::fs::write(&whole, &text).unwrap();
    let codes = published_codes(&mut lsp, &file_uri(&whole), "opentide-yaml", &text);
    assert_eq!(codes, ["falco_append_condition"]);

    // An append that is not a fragment: the model's finding alone.
    let lone = root.join("objects/falco-definitions/lone.yaml");
    let text = MACRO
        .replace(
            "  macro: ci_build_container\n",
            "  macro: ci_build_container\n  append: true\n",
        )
        .replace("0152", "0155");
    std::fs::write(&lone, &text).unwrap();
    let codes = published_codes(&mut lsp, &file_uri(&lone), "opentide-yaml", &text);
    assert_eq!(codes, ["falco_append_condition"]);
}

/// Completion offers the family's fields under `falco:` and its values, and
/// hover describes a field.
#[test]
fn the_family_has_completion_and_hover() {
    let (_scratch, root) = workspace("assist");
    let path = root.join("objects/falco-definitions/assist.yaml");
    let text = MACRO.replace(
        "  condition: container.image.repository startswith registry.example.com/ci/\n",
        "  condition: container.image.repository startswith registry.example.com/ci/\n  \n",
    );
    std::fs::write(&path, &text).unwrap();
    let uri = file_uri(&path);
    let mut lsp = start(&root);
    let _ = published_codes(&mut lsp, &uri, "opentide-yaml", &text);
    let line = text
        .lines()
        .position(|line| line == "  ")
        .expect("the empty line") as u64;
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": 2 } }),
    );
    let offered = labels(&reply);
    for field in ["list", "items", "append"] {
        assert!(
            offered.iter().any(|label| label == field),
            "{field}: {offered:?}"
        );
    }
    assert!(
        !offered.iter().any(|label| label == "configurations"),
        "a sibling of `falco`, not its child: {offered:?}"
    );

    // Hover over `append`'s sibling `macro`.
    let at = text
        .lines()
        .position(|line| line.starts_with("  macro:"))
        .expect("the macro line") as u64;
    let reply = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": at, "character": 4 } }),
    );
    let shown = reply["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(shown.to_lowercase().contains("macro"), "{reply}");
}

/// The condition is highlighted as Falco.
#[test]
fn the_condition_is_highlighted_as_falco() {
    let (_scratch, root) = workspace("tokens");
    let path = root.join("objects/falco-definitions/tokens.yaml");
    std::fs::write(&path, MACRO).unwrap();
    let uri = file_uri(&path);
    let mut lsp = start(&root);
    let _ = published_codes(&mut lsp, &uri, "opentide-yaml", MACRO);
    let reply = lsp.request(
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    let data = reply["result"]["data"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let line = MACRO
        .lines()
        .position(|line| line.starts_with("  condition:"))
        .unwrap() as u64;
    // Tokens are five integers each: line delta, start delta, length, type,
    // modifiers; some token lies on the condition's line.
    let mut current = 0;
    let mut on_condition = 0;
    for token in data.chunks(5) {
        current += token[0].as_u64().unwrap();
        if current == line && token[2].as_u64().unwrap() > 0 {
            on_condition += 1;
        }
    }
    assert!(
        on_condition >= 3,
        "{on_condition} tokens on line {line}: {reply}"
    );
}
