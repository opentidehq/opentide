//! The Sigma document the editor and `validate` check for a HarfangLab `sigma` block is the one
//! deploy sends (harfanglab-1.0, "The assembled document", #1561): `opentide-analysis` assembles
//! it from the block's YAML, with a map back to the file, and `opentide-compile` writes it with
//! its YAML serialiser. The two crates cannot depend on each other (one layer), so this test, at
//! the layer above both, holds them equal: the same text, line for line, for each rule, but
//! `status`, which deploy writes as HarfangLab's own word (`testing`) and the analysed document
//! leaves out (it is not a Sigma `status`).

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace and fixture here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_analysis::tide::extract_injections;
use opentide_compile::{Owned, Rule, harfanglab};
use opentide_core::LanguageId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const TENANT: &str = r#"{"name":"t","setup":{"url":"https://hl.example/","source_id":"src-1"}}"#;

fn workspace(text: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.create_dir("/ws/objects/objectives");
    fs.write("/ws/objects/rules/r0.yaml", text.to_owned());
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// The `content` of the Sigma rule deploy writes for the rule `text`.
fn deployed(text: &str) -> String {
    let workspace = workspace(text);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let uuid = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap();
    let object = index
        .get("rule", &uuid.to_ascii_lowercase())
        .unwrap_or_else(|| panic!("the rule is not indexed: {text}"));
    let rule = Rule::new(object.root().unwrap(), None);
    let tenant =
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(TENANT).unwrap())
            .unwrap();
    let writes = harfanglab::compile(&cx, &rule, &tenant).unwrap();
    assert_eq!(writes.len(), 1);
    writes[0]
        .body
        .get("content")
        .and_then(opentide_core::json::Json::as_str)
        .unwrap()
        .to_owned()
}

/// The document the editor checks for the rule `text`.
fn analysed(text: &str) -> String {
    let found = extract_injections(text);
    let sigma: Vec<_> = found
        .iter()
        .filter(|query| query.language == LanguageId::Sigma)
        .collect();
    assert_eq!(sigma.len(), 1, "{text}");
    sigma[0].inner.clone()
}

/// A rule with the block `block` (under `harfanglab:`), the top-level text `top` and the
/// description `description`.
fn rule(top: &str, description: &str, block: &str) -> String {
    format!(
        "name: HL Rule\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000007e1\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Team\n\
         {description}{top}configurations:\n  harfanglab:\n    status: STAGING\n{block}"
    )
}

const HEAD: &str = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n";

fn sigma(selections: &str, condition: &str, tail: &str) -> String {
    format!("    sigma:\n{HEAD}{selections}      condition: {condition}\n{tail}")
}

/// Each rule: a name and its text.
fn rules() -> Vec<(&'static str, String)> {
    let plain = "        - name: s\n          field: Image\n          value: x.exe\n";
    let high = "response:\n  alert_severity: High\n";
    let desc = "description: A rule.\n";
    vec![
        ("minimal", rule("", desc, &sigma(plain, "s", ""))),
        (
            "full",
            rule(
                high,
                desc,
                &format!(
                    "    maturity: Testing\n    tags: [attack.execution, \"x y\"]\n{}",
                    sigma(
                        "        - name: a\n          field: Image\n          modifiers: [endswith]\n          value: x.exe\n        - name: a\n          field: Flag\n          value: true\n        - name: b\n          field: Count\n          value: 3\n        - name: b\n          field: Ratio\n          value: 1.50\n        - name: c\n          field: Cmd\n          modifiers: [contains, all]\n          value: [x, y]\n",
                        "a and b",
                        "      false_positives: [admins]\n"
                    )
                ),
            ),
        ),
        (
            "quoted values",
            rule(
                "",
                desc,
                &sigma(
                    "        - name: s\n          field: Image\n          modifiers: [endswith]\n          value: '*\\cmd.exe'\n        - name: s\n          field: CommandLine\n          modifiers: [contains, all]\n          value:\n            - ' -enc'\n            - 'yes'\n            - '5'\n            - 10.0.0.1\n            - 'a: b'\n            - 'a #b'\n            - \"tab\\there\"\n            - é\n            - ''\n        - name: s\n          field: User\n          value: ''\n        - name: s\n          field: Hash\n          value: 0x1F\n",
                    "s",
                    "",
                ),
            ),
        ),
        (
            "multi-line description and condition",
            rule(
                "",
                "description: |\n  First line.\n\n  Third: line.\n",
                &sigma(
                    "        - name: s\n          field: Image\n          value: x.exe\n        - name: t\n          field: Image\n          value: y.exe\n",
                    "|\n        s\n        and not t\n",
                    "",
                ),
            ),
        ),
        (
            "stripped and kept breaks",
            rule(
                "",
                "description: |-\n  One.\n",
                &sigma(
                    "        - name: s\n          field: Image\n          value: x.exe\n",
                    ">-\n        s\n",
                    "",
                ),
            ),
        ),
        (
            "names that need quotes",
            format!(
                "name: 'A: rule'\n{}",
                rule("", desc, &sigma(
                    "        - name: '1'\n          field: Image\n          value: x.exe\n        - name: 'a b'\n          field: 'F:ield'\n          value: y\n",
                    "'1' and 'a b'",
                    "",
                ))
                .strip_prefix("name: HL Rule\n")
                .unwrap()
            ),
        ),
        (
            "no description, no author, an upper-case uuid",
            rule("", "", &sigma(plain, "s", ""))
                .replace("  author: Team\n", "")
                .replace(
                    "00000000-0000-4000-8005-0000000007e1",
                    "00000000-0000-4000-8005-0000000007E1",
                ),
        ),
        (
            "severities",
            rule("response:\n  alert_severity: Weird\n", desc, &sigma(plain, "s", "")),
        ),
        (
            "a repeated field",
            rule(
                "",
                desc,
                &sigma(
                    "        - name: s\n          field: Image\n          value: a\n        - name: s\n          field: Image\n          value: b\n",
                    "s",
                    "",
                ),
            ),
        ),
    ]
}

/// `content` without its `status:` line.
fn without_status(content: &str) -> String {
    content
        .lines()
        .filter(|line| !line.starts_with("status: "))
        .map(|line| format!("{line}\n"))
        .collect()
}

#[test]
fn the_analysed_document_is_the_one_deploy_sends() {
    for (name, text) in rules() {
        // The repeated field is the one document that differs: deploy keeps the last of two
        // equal keys, and the analysed document keeps both so the engine can report it.
        let deployed = without_status(&deployed(&text));
        let analysed = analysed(&text);
        if name == "a repeated field" {
            assert_eq!(
                analysed,
                deployed.replace("        Image: b\n", "        Image: a\n        Image: b\n"),
                "{name}"
            );
        } else {
            assert_eq!(analysed, deployed, "{name}");
        }
    }
}
