//! A rule's Sysdig `policies` against the tenants' snapshots (#3453), over
//! stdio: completion, hover, the four diagnostics, the stale-name hint, and a
//! snapshot rewritten by `opentide sync sysdig` (a watched file) reaching an
//! open rule. The snapshots are synthetic.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Lsp, Scratch, file_uri};
use serde_json::{Value, json};

const RULE: &str = "name: Probe\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000003453\n  schema: rule::1.0\nconfigurations:\n  sysdig:\n    schema: platform::sysdig::1.1\n    status: STAGING\n    condition: proc.name = bash\n    output: shell %proc.name\n    priority: WARNING\n    policies:\n      - 101  # Old name\n      - 103\n      - 201\n      - 999\n      - 102\n      - \n";

fn policies(runtime: &str) -> String {
    format!(
        r#"[
  {{"enabled": true, "id": 101, "managed": false, "name": "{runtime}", "type": "falco"}},
  {{"enabled": false, "id": 102, "managed": false, "name": "Quiet", "type": "falco"}},
  {{"enabled": true, "id": 103, "managed": true, "name": "Sysdig Runtime", "type": "falco"}},
  {{"enabled": true, "id": 104, "managed": false, "name": "Spare", "type": "falco"}},
  {{"enabled": true, "id": 105, "managed": false, "name": "Runtime detections", "type": "falco"}},
  {{"enabled": true, "id": 106, "managed": false, "name": "Détection réseau", "type": "falco"}},
  {{"enabled": true, "id": 201, "managed": false, "name": "Cloud", "type": "awscloudtrail"}}
]
"#
    )
}

/// A workspace with the rule and two tenants' snapshots: `eu3` with every
/// policy, `lab` with 101 alone.
fn workspace(name: &str) -> (Scratch, std::path::PathBuf) {
    // One directory per test: the tests run on threads of one process, and a
    // shared directory is removed and rewritten under another test.
    let scratch = Scratch::new(&format!("sysdig-policies-{name}"));
    let root = scratch.0.clone();
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::write(root.join("objects/rules/probe.yaml"), RULE).unwrap();
    for (tenant, text) in [
        ("eu3", policies("Runtime")),
        (
            "lab",
            r#"[{"enabled": true, "id": 101, "managed": false, "name": "Runtime", "type": "falco"}]"#
                .to_owned(),
        ),
    ] {
        let folder = root.join(".opentide/catalogs/sysdig").join(tenant);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(
            folder.join("meta.json"),
            format!(r#"{{"taken": "2026-12-10T00:00:00Z", "tenant": "{tenant}", "url": "https://sysdig.invalid"}}"#),
        )
        .unwrap();
        std::fs::write(folder.join("policies.json"), text).unwrap();
    }
    (scratch, root)
}

fn start(root: &std::path::Path) -> Lsp {
    start_with(
        root,
        json!({
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": {
                "diagnostics": { "refreshSupport": true },
                "didChangeWatchedFiles": { "dynamicRegistration": true, "relativePatternSupport": true }
            }
        }),
    )
}

fn start_with(root: &std::path::Path, capabilities: Value) -> Lsp {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "capabilities": capabilities, "rootUri": file_uri(root) }),
    );
    lsp.notify("initialized", json!({}));
    lsp
}

fn open(lsp: &mut Lsp, uri: &str, text: &str) {
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
}

/// The codes a snapshot check reports; the empty item the completion is
/// asked on is validate's `sysdig_policy_id`.
const SNAPSHOT_CODES: [&str; 4] = [
    "sysdig_policy_missing",
    "sysdig_policy_type_mismatch",
    "sysdig_policy_managed",
    "sysdig_policy_disabled",
];

/// The pulled snapshot findings, as (line, code, severity).
fn findings(lsp: &mut Lsp, uri: &str) -> Vec<(u64, String, u64)> {
    let reply = lsp.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    let mut out: Vec<(u64, String, u64)> = reply["result"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{reply}"))
        .iter()
        .filter(|d| {
            d["code"]
                .as_str()
                .is_some_and(|code| SNAPSHOT_CODES.contains(&code))
        })
        .map(|d| {
            (
                d["range"]["start"]["line"].as_u64().unwrap(),
                d["code"].as_str().unwrap().to_owned(),
                d["severity"].as_u64().unwrap(),
            )
        })
        .collect();
    out.sort();
    out
}

fn hints(lsp: &mut Lsp, uri: &str) -> Vec<(u64, String)> {
    hints_in(lsp, uri, 0, 40)
}

/// The hints of the lines `first` to `last`, as the editor asks for its view.
fn hints_in(lsp: &mut Lsp, uri: &str, first: u32, last: u32) -> Vec<(u64, String)> {
    let reply = lsp.request(
        "textDocument/inlayHint",
        json!({ "textDocument": { "uri": uri },
                "range": { "start": { "line": first, "character": 0 }, "end": { "line": last, "character": 0 } } }),
    );
    reply["result"]
        .as_array()
        .unwrap_or_else(|| panic!("{reply}"))
        .iter()
        .filter_map(|hint| {
            Some((
                hint["position"]["line"].as_u64()?,
                hint["label"].as_str()?.to_owned(),
            ))
        })
        .collect()
}

fn items(reply: &Value) -> Vec<Value> {
    match &reply["result"] {
        Value::Array(items) => items.clone(),
        other => other["items"].as_array().cloned().unwrap_or_default(),
    }
}

#[test]
fn a_rules_policies_are_completed_and_checked_against_the_snapshots() {
    let (_scratch, root) = workspace("checked");
    let uri = file_uri(&root.join("objects/rules/probe.yaml"));
    let mut lsp = start(&root);
    open(&mut lsp, &uri, RULE);

    // Diagnostics: lines 12 to 16 hold 101, 103, 201, 999 and 102.
    let error = 1;
    let warning = 2;
    assert_eq!(
        findings(&mut lsp, &uri),
        [
            (13, "sysdig_policy_managed".to_owned(), error),
            (13, "sysdig_policy_missing".to_owned(), warning),
            (14, "sysdig_policy_missing".to_owned(), warning),
            (14, "sysdig_policy_type_mismatch".to_owned(), error),
            (15, "sysdig_policy_missing".to_owned(), warning),
            (16, "sysdig_policy_disabled".to_owned(), warning),
            (16, "sysdig_policy_missing".to_owned(), warning),
        ]
    );

    // Completion on the empty item: the fitting custom policies not written.
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 17, "character": 8 } }),
    );
    let offered = items(&reply);
    let labels: Vec<&str> = offered
        .iter()
        .filter_map(|item| item["label"].as_str())
        .collect();
    assert_eq!(
        labels,
        [
            "Spare · falco · 104",
            "Runtime detections · falco · 105",
            "Détection réseau · falco · 106"
        ],
        "{reply}"
    );
    let edit = &offered[0]["textEdit"];
    assert_eq!(edit["newText"], "104  # Spare", "{reply}");
    assert_eq!(edit["range"]["start"]["character"], 8, "{reply}");
    assert_eq!(offered[0]["filterText"], "Spare 104", "{reply}");

    // Hover over 101: its name and state on each tenant.
    let reply = lsp.request(
        "textDocument/hover",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 12, "character": 9 } }),
    );
    let shown = reply["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    assert!(shown.contains("**Runtime** · `falco` · 101"), "{reply}");
    assert!(shown.contains("`lab`: enabled"), "{reply}");

    // The comment after 101 says an old name.
    assert_eq!(hints(&mut lsp, &uri), [(12, "now: Runtime".to_owned())]);
    // Only the lines asked for: before it, after it, and it alone.
    assert!(hints_in(&mut lsp, &uri, 0, 11).is_empty());
    assert!(hints_in(&mut lsp, &uri, 13, 40).is_empty());
    assert_eq!(hints_in(&mut lsp, &uri, 12, 12).len(), 1);

    // A sync renames 101 on eu3: the open rule's hint follows the watched file.
    let eu3 = root.join(".opentide/catalogs/sysdig/eu3/policies.json");
    std::fs::write(&eu3, policies("Old name")).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&eu3), "type": 2 }] }),
    );
    assert!(
        hints(&mut lsp, &uri).is_empty(),
        "eu3, the first tenant, now says Old name"
    );

    // A tenant's snapshot removed: lab's findings go with it.
    std::fs::remove_dir_all(root.join(".opentide/catalogs/sysdig/lab")).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&root.join(".opentide/catalogs/sysdig/lab")), "type": 3 }] }),
    );
    let after: Vec<String> = findings(&mut lsp, &uri)
        .into_iter()
        .map(|(line, code, _)| format!("{line} {code}"))
        .collect();
    assert_eq!(
        after,
        [
            "13 sysdig_policy_managed",
            "14 sysdig_policy_type_mismatch",
            "15 sysdig_policy_missing",
            "16 sysdig_policy_disabled",
        ]
    );
}

/// Without a snapshot nothing is offered or reported, and completion falls
/// back to what it offered before.
#[test]
fn a_workspace_without_snapshots_checks_nothing() {
    let (_scratch, root) = workspace("none");
    std::fs::remove_dir_all(root.join(".opentide/catalogs")).unwrap();
    let uri = file_uri(&root.join("objects/rules/probe.yaml"));
    let mut lsp = start(&root);
    open(&mut lsp, &uri, RULE);
    assert!(findings(&mut lsp, &uri).is_empty());
    assert!(hints(&mut lsp, &uri).is_empty());
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": 17, "character": 8 } }),
    );
    assert!(
        items(&reply)
            .iter()
            .all(|item| !item["label"].as_str().unwrap_or_default().contains(" · ")),
        "{reply}"
    );
}

/// The item labelled `label` at the end of `line` (0-based), after `typed`.
fn completed(lsp: &mut Lsp, uri: &str, line: u32, typed: &str, label: &str) -> Value {
    let character = u32::try_from(typed.encode_utf16().count()).unwrap();
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } }),
    );
    // The client filters by `filterText`; the server offers every candidate.
    items(&reply)
        .into_iter()
        .find(|item| item["label"] == label)
        .unwrap_or_else(|| panic!("no {label}: {reply}"))
}

#[test]
fn a_policy_searched_by_words_of_its_name_replaces_them_all() {
    let (_scratch, root) = workspace("search");
    let uri = file_uri(&root.join("objects/rules/probe.yaml"));
    let mut lsp = start(&root);
    for (version, typed, label, inserted) in [
        (
            1,
            "      - Runtime det",
            "Runtime detections · falco · 105",
            "105  # Runtime detections",
        ),
        (
            2,
            "      - Détection ré",
            "Détection réseau · falco · 106",
            "106  # Détection réseau",
        ),
    ] {
        let text = RULE.replace("      - \n", &format!("{typed}\n"));
        if version == 1 {
            open(&mut lsp, &uri, &text);
        } else {
            lsp.notify(
                "textDocument/didChange",
                json!({ "textDocument": { "uri": uri, "version": version }, "contentChanges": [{ "text": text }] }),
            );
        }
        let item = completed(&mut lsp, &uri, 17, typed, label);
        let edit = &item["textEdit"];
        assert_eq!(edit["newText"], inserted, "{item}");
        // From after `- ` to the cursor: the whole name typed so far.
        assert_eq!(
            edit["range"]["start"],
            json!({ "line": 17, "character": 8 }),
            "{item}"
        );
        let end = typed.encode_utf16().count();
        assert_eq!(
            edit["range"]["end"],
            json!({ "line": 17, "character": end }),
            "{item}"
        );
    }
}

/// A client that watches no files: the snapshots are read again with each
/// batch, so a sync shows without an event.
#[test]
fn unwatched_a_synced_snapshot_reaches_the_next_request() {
    let (_scratch, root) = workspace("unwatched");
    let uri = file_uri(&root.join("objects/rules/probe.yaml"));
    let mut lsp = start_with(
        &root,
        json!({ "textDocument": { "diagnostic": { "dynamicRegistration": false } } }),
    );
    open(&mut lsp, &uri, RULE);
    assert_eq!(hints(&mut lsp, &uri), [(12, "now: Runtime".to_owned())]);
    std::fs::write(
        root.join(".opentide/catalogs/sysdig/eu3/policies.json"),
        policies("Old name"),
    )
    .unwrap();
    assert!(
        hints(&mut lsp, &uri).is_empty(),
        "the snapshot read before the sync"
    );
}

/// A rule whose block names no `policies` joins the policies the tenant's
/// `sysdig.toml` lists whose type, in the snapshot, is its source's:
/// `sysdig_policy_required` at the block's `status` when none is, on each
/// tenant the snapshots give the types of, and none while the listed policy
/// is of the type (or the snapshot is absent).
#[test]
fn a_rule_that_joins_no_listed_policy_is_flagged_only_where_the_snapshot_says() {
    let (_scratch, root) = workspace("required");
    let bare = RULE.replace("    policies:\n      - 101  # Old name\n      - 103\n      - 201\n      - 999\n      - 102\n      - \n", "");
    assert!(!bare.contains("policies"));
    let rule_path = root.join("objects/rules/bare.yaml");
    std::fs::write(&rule_path, &bare).unwrap();
    let toml = |ids: &[u32]| {
        let mut tables = String::new();
        for id in ids {
            tables.push_str(&format!("\n[[tenants.setup.policies]]\nid = {id}\n"));
        }
        format!(
            "[[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://x\"\napi_token = \"$X\"\n{tables}\n[[tenants]]\nname = \"lab\"\n[tenants.setup]\nurl = \"https://y\"\napi_token = \"$Y\"\n\n[[tenants.setup.policies]]\nid = 101\n"
        )
    };
    let platforms = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    // eu3 lists only 201, an `awscloudtrail` policy: no falco policy for a
    // syscall rule. `lab` lists 101, a falco one.
    std::fs::write(platforms.join("sysdig.toml"), toml(&[201])).unwrap();
    let uri = file_uri(&rule_path);
    let mut lsp = start(&root);
    open(&mut lsp, &uri, &bare);
    let required = |lsp: &mut Lsp| -> Vec<(u64, String, u64)> {
        let reply = lsp.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": uri } }),
        );
        reply["result"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{reply}"))
            .iter()
            .filter(|d| d["code"] == "sysdig_policy_required")
            .map(|d| {
                (
                    d["range"]["start"]["line"].as_u64().unwrap(),
                    d["message"].as_str().unwrap().to_owned(),
                    d["severity"].as_u64().unwrap(),
                )
            })
            .collect()
    };
    let found = required(&mut lsp);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, 7, "at the block's status line");
    assert!(
        found[0]
            .1
            .starts_with("the rule joins no policy on `eu3`: "),
        "{}",
        found[0].1
    );
    assert_eq!(found[0].2, 1, "an error");

    // The tenant lists a falco policy as well: nothing is flagged.
    let changed = |lsp: &mut Lsp| {
        lsp.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": file_uri(&platforms.join("sysdig.toml")), "type": 2 }] }),
        );
    };
    std::fs::write(platforms.join("sysdig.toml"), toml(&[201, 101])).unwrap();
    changed(&mut lsp);
    assert!(required(&mut lsp).is_empty());

    // No snapshot, no types: silent, never a guess.
    std::fs::write(platforms.join("sysdig.toml"), toml(&[])).unwrap();
    changed(&mut lsp);
    assert_eq!(required(&mut lsp).len(), 1, "eu3 lists none now");
    std::fs::remove_dir_all(root.join(".opentide/catalogs")).unwrap();
    lsp.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&root.join(".opentide/catalogs/sysdig")), "type": 3 }] }),
    );
    assert!(required(&mut lsp).is_empty());
}
