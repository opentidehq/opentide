//! The server over the CLI end-to-end corpus (`tests/fixtures/tide_corpus`),
//! in process: every tool and resource answers.

use std::path::{Path, PathBuf};

use serde_json::{Map, Value, json};

use super::server::{Answer, Server};
use crate::env::Env;

pub(super) const SENTINEL_RULE: &str = "00000000-0000-4000-8003-000000000001";
const THREAT: &str = "00000000-0000-4000-8001-000000000001";
const OBJECTIVE: &str = "00000000-0000-4000-8002-000000000001";
const SIGNAL: &str = "00000000-0000-4000-8099-000000000001";

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

/// The corpus, its objects in the default folders.
pub(super) fn corpus(root: &Path) -> PathBuf {
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/tide_corpus/current");
    let ws = root.join("ws");
    copy_tree(&source, &ws);
    ws
}

fn server(ws: &Path) -> Server {
    let shown = ws.to_string_lossy().into_owned();
    let env = Env::from_pairs([
        ("OPENTIDE_REPO_ROOT", shown.clone()),
        ("OPENTIDE_TIDE_WORKSPACE", shown),
    ]);
    Server::new(env, Some(ws.to_path_buf()), None, "1.0.0", None)
}

fn arguments(value: Value) -> Map<String, Value> {
    match value {
        Value::Object(map) => map,
        _ => Map::new(),
    }
}

/// The payload of a tool call that answered.
fn call(server: &Server, name: &str, args: Value) -> Value {
    let Answer::Result(result) = server.call(name, &arguments(args)) else {
        panic!("{name}: not a result");
    };
    assert_eq!(result["isError"], false, "{name}: {result}");
    if let Some(structured) = result.get("structuredContent") {
        return structured["result"].clone();
    }
    serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap()
}

/// The payload of a tool call that failed: the same JSON as an answer, with
/// `isError` true (MCP's tool-level error).
fn failed_call(server: &Server, name: &str, args: Value) -> Value {
    let Answer::Result(result) = server.call(name, &arguments(args)) else {
        panic!("{name}: not a result");
    };
    assert_eq!(result["isError"], true, "{name}: {result}");
    serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap()
}

/// The document of a resource that answered.
fn read(server: &Server, uri: &str) -> Value {
    let Answer::Result(result) = server.read(uri) else {
        panic!("{uri}: not a result");
    };
    assert_eq!(result["contents"][0]["uri"], uri);
    serde_json::from_str(result["contents"][0]["text"].as_str().unwrap()).unwrap()
}

/// The corpus with a `lab` tenant for Sentinel and one `exclusions.toml`
/// entry for its rule.
fn with_exclusion(ws: &Path) {
    let platform = ws.join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&platform).unwrap();
    std::fs::write(&platform, format!("{text}\n[[tenants]]\nname = \"lab\"\n")).unwrap();
    std::fs::write(
        ws.join(".opentide/configurations/exclusions.toml"),
        format!(
            "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"soc\"\n\
             expires = 2999-01-01\n[exclusions.conditions]\nrules = [\"{SENTINEL_RULE}\"]\n\
             [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"a\"\n"
        ),
    )
    .unwrap();
}

#[test]
fn the_exclusion_tools_list_and_explain_what_is_on_disk() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    assert_eq!(
        call(&server, "list_exclusions", json!({}))["exclusions"],
        json!([])
    );
    // The server is long-lived: an entry written since is listed.
    with_exclusion(&ws);
    let listed = call(&server, "list_exclusions", json!({"tenant": "lab"}));
    assert_eq!(listed["exclusions"][0]["name"], "scanner", "{listed}");
    assert_eq!(listed["exclusions"][0]["targets"][0]["uuid"], SENTINEL_RULE);
    let expired = call(&server, "list_exclusions", json!({"expired": true}));
    assert_eq!(expired["exclusions"], json!([]));
    let both = call_refused(
        &server,
        "list_exclusions",
        json!({"expired": true, "expiring": 3}),
    );
    assert!(both.contains("cannot be combined"), "{both}");

    let explained = call(
        &server,
        "explain_exclusions",
        json!({"rule": SENTINEL_RULE, "tenant": "lab"}),
    );
    let compiled = explained["platforms"][0]["queries"][0]["compiled"]
        .as_str()
        .unwrap();
    assert!(
        compiled.ends_with("| where not((Computer =~ \"a\"))"),
        "{compiled}"
    );
    assert_eq!(explained["platforms"][0]["lands"], "rows", "{explained}");
    assert_eq!(
        explained["platforms"][0]["takes"],
        json!({"kind": "every"}),
        "{explained}"
    );
    let unknown = call(
        &server,
        "explain_exclusions",
        json!({"rule": SENTINEL_RULE, "tenant": "nowhere"}),
    );
    assert_eq!(unknown["code"], "exclusion_unknown_tenant", "{unknown}");
}

/// The text of a refused call.
fn call_refused(server: &Server, name: &str, args: Value) -> String {
    let Answer::Result(result) = server.call(name, &arguments(args)) else {
        panic!("{name}: not a result");
    };
    assert_eq!(result["isError"], true, "{name}: {result}");
    result["content"][0]["text"].as_str().unwrap().to_owned()
}

#[test]
fn every_catalogue_tool_answers_on_the_corpus() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    let hits = call(
        &server,
        "search",
        json!({"query": "Rule", "platform": "sentinel"}),
    );
    assert!(
        hits.as_array()
            .unwrap()
            .iter()
            .any(|hit| hit["uuid"] == SENTINEL_RULE),
        "{hits}"
    );
    let chaining = call(&server, "get_chaining", json!({"uuid": THREAT}));
    assert_eq!(chaining["graph"]["objectives"][0], OBJECTIVE);
    // A signal's UUID names its objective, and the answer holds only the
    // returned graph's part of the chaining index.
    let signal = call(&server, "get_chaining", json!({"uuid": SIGNAL}));
    assert_eq!(signal["uuid"], OBJECTIVE, "{signal}");
    assert_eq!(signal["type"], "objective");
    assert_eq!(signal["resolved_from"]["uuid"], SIGNAL);
    assert!(
        !signal["graph"]["rules"].as_array().unwrap().is_empty(),
        "{signal}"
    );
    let index = signal["chaining_index"].as_object().unwrap();
    let members = signal["graph"]
        .as_object()
        .unwrap()
        .values()
        .flat_map(|ids| ids.as_array().unwrap())
        .map(|id| id.as_str().unwrap().to_owned())
        .collect::<Vec<_>>();
    assert!(
        index.keys().all(|key| members.contains(key)),
        "{index:?} vs {members:?}"
    );
    let coverage = call(&server, "coverage", json!({"technique": "T1059"}));
    assert_eq!(coverage["covered"], true);
    let status = call(&server, "deployment_status", json!({"uuid": SENTINEL_RULE}));
    assert_eq!(status["platforms"]["sentinel"]["deployed"], false);
    // Sentinel addresses its rules without a vendor id: no state is kept, and
    // the answer says why `deployed` cannot say more.
    let note = status["platforms"]["sentinel"]["note"].as_str().unwrap();
    assert!(
        note.contains("records no deployment state for sentinel"),
        "{note}"
    );
    let report = call(&server, "validate_rule", json!({"uuid": SENTINEL_RULE}));
    assert_eq!(report["valid"], true, "{report}");
    assert_eq!(report["next_actions"][0]["tool"], "deploy_rule");
    let dry_run = call(
        &server,
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel"}),
    );
    assert_eq!(dry_run["action"], "dry-run");
    assert_eq!(dry_run["status"], "STAGING");
    // The preview carries the deploy command's plan, and the platform may be
    // left out: the rule has one block.
    assert_eq!(dry_run["plan"]["sentinel"][0], SENTINEL_RULE, "{dry_run}");
    assert_eq!(dry_run["changes"][0]["uuid"], SENTINEL_RULE, "{dry_run}");
    assert!(dry_run["payloads"]["sentinel"][0]["api_request"].is_object());
    assert_eq!(dry_run["would_deploy"], true, "{dry_run}");
    let implied = call(&server, "deploy_rule", json!({"uuid": SENTINEL_RULE}));
    assert_eq!(implied["platform"], "sentinel", "{implied}");
    assert_eq!(implied["plan"], dry_run["plan"], "{implied}");
    let unknown = failed_call(
        &server,
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "nowhere"}),
    );
    assert_eq!(unknown["status"], "unknown_platform");
    let live = failed_call(
        &server,
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel", "dry_run": false}),
    );
    assert_eq!(live["status"], "failed", "{live}");
    assert!(live["missing_tenants"]["sentinel"].is_string(), "{live}");
    let query = call(
        &server,
        "validate_query",
        json!({"query": "SecurityEvent | take 1", "platform": "sentinel"}),
    );
    assert_eq!(query["valid"], true, "{query}");
    let refused = failed_call(
        &server,
        "run_query",
        json!({"query": "x", "platform": "splunk"}),
    );
    assert_eq!(refused["supported"], true);
    assert_eq!(refused["status"], "failed");
}

/// The conformance workspace of RFC 0011 (`valid/`, vendored under
/// `tests/fixtures/specifications/signal-reuse/`): objectives that bind each
/// other's signals, and the rules on them.
fn signal_reuse(root: &Path) -> PathBuf {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/specifications/signal-reuse/valid");
    let ws = root.join("ws");
    copy_tree(&source, &ws.join("objects"));
    std::fs::create_dir_all(ws.join(".opentide")).unwrap();
    ws
}

const REUSE_CREDENTIAL_RULE: &str = "00000000-0000-4000-8003-000000000102";
const REUSE_LATERAL_RULE: &str = "00000000-0000-4000-8003-000000000101";
const REUSE_SIGNAL_RULE: &str = "00000000-0000-4000-8003-000000000103";

#[test]
fn coverage_lists_the_objectives_a_rule_covers_through_shared_signals() {
    let root = tempfile::tempdir().unwrap();
    let ws = signal_reuse(root.path());
    let server = server(&ws);
    let found = call(&server, "coverage", json!({"technique": "T1059"}));
    // Indirect coverage does not change which rules cover the technique.
    assert_eq!(found["covered"], true);
    let rules: Vec<&str> = found["rules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|rule| rule.as_str().unwrap())
        .collect();
    assert_eq!(rules.len(), 5);
    let entries = found["rule_coverage"].as_array().unwrap();
    let listed: Vec<&str> = entries
        .iter()
        .map(|entry| entry["rule"].as_str().unwrap())
        .collect();
    assert_eq!(listed, rules, "one entry per rule, in the order of rules");
    let credential = &entries[rules
        .iter()
        .position(|r| *r == REUSE_CREDENTIAL_RULE)
        .unwrap()];
    assert_eq!(
        credential,
        &json!({
            "rule": REUSE_CREDENTIAL_RULE,
            "direct": "00000000-0000-4000-8002-000000000101",
            "scope": null,
            "indirect": [
                {
                    "objective": "00000000-0000-4000-8002-000000000102",
                    "reason": "shares",
                    "partial": true,
                    "via": ["00000000-0000-4000-8099-000000000101"],
                    "threats": ["00000000-0000-4000-8001-000000000102"]
                },
                {
                    "objective": "00000000-0000-4000-8002-000000000104",
                    "reason": "shares",
                    "partial": true,
                    "via": ["00000000-0000-4000-8099-000000000101"],
                    "threats": [
                        "00000000-0000-4000-8001-000000000101",
                        "00000000-0000-4000-8001-000000000104"
                    ]
                }
            ]
        })
    );
    // A rule on a signal narrows the direct cover to it.
    let scoped = &entries[rules.iter().position(|r| *r == REUSE_SIGNAL_RULE).unwrap()];
    assert_eq!(scoped["scope"], "00000000-0000-4000-8099-000000000101");
}

#[test]
fn the_coverage_matrix_names_only_the_rules_that_cover_indirectly() {
    let root = tempfile::tempdir().unwrap();
    let ws = signal_reuse(root.path());
    let server = server(&ws);
    let matrix = call(&server, "coverage", json!({}));
    let entries = matrix["rule_coverage"].as_array().unwrap();
    // Every rule of the workspace has an indirect objective, ascending.
    let listed: Vec<&str> = entries
        .iter()
        .map(|entry| entry["rule"].as_str().unwrap())
        .collect();
    assert_eq!(listed.len(), 5);
    assert!(
        listed.windows(2).all(|pair| pair[0] < pair[1]),
        "{listed:?}"
    );
    assert!(
        entries
            .iter()
            .all(|entry| !entry["indirect"].as_array().unwrap().is_empty())
    );
    assert!(listed.contains(&REUSE_LATERAL_RULE));
    // The corpus has no bindings: nothing indirect, and the field is there.
    let corpus = corpus(root.path().join("plain").as_path());
    let plain = call(&self::server(&corpus), "coverage", json!({}));
    assert_eq!(plain["rule_coverage"], json!([]));
    let plain = call(
        &self::server(&corpus),
        "coverage",
        json!({"technique": "T1059"}),
    );
    assert!(
        plain["rule_coverage"]
            .as_array()
            .unwrap()
            .iter()
            .all(|entry| entry["indirect"] == json!([]))
    );
}

#[test]
fn graph_says_which_gaps_are_covered_indirectly() {
    let root = tempfile::tempdir().unwrap();
    let ws = signal_reuse(root.path());
    // Exfiltration has no rule of its own; Credential Access's covers it
    // through the signal Exfiltration binds.
    let server = server(&ws);
    let graph = call(&server, "graph", json!({}));
    let idle: Vec<&str> = graph["objectives_without_rules"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["uuid"].as_str().unwrap())
        .collect();
    let indirect: Vec<&str> = graph["objectives_indirectly_covered"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["uuid"].as_str().unwrap())
        .collect();
    assert_eq!(idle, ["00000000-0000-4000-8002-000000000104"], "{graph}");
    assert_eq!(indirect, idle, "{graph}");
    assert_eq!(graph["objectives_indirectly_covered"]["count"], 1);
    // Its one threat has no rule either, and is covered the same way.
    assert_eq!(graph["threats_without_rules"]["count"], 1, "{graph}");
    assert_eq!(graph["threats_indirectly_covered"]["count"], 1, "{graph}");
    assert_eq!(
        graph["threats_indirectly_covered"]["items"][0]["uuid"],
        "00000000-0000-4000-8001-000000000104"
    );
}

#[test]
fn every_resource_answers_on_the_corpus() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    let index = read(&server, "opentide://index");
    for key in [
        "paths",
        "configurations",
        "vocabs",
        "objects",
        "files",
        "file_paths",
        "indexes",
        "templates",
    ] {
        assert!(index.get(key).is_some(), "index has no {key}");
    }
    assert!(index["objects"]["rule"][SENTINEL_RULE].is_object());
    assert_eq!(
        read(&server, "opentide://rules")[SENTINEL_RULE]["name"],
        "Sentinel KQL Rule"
    );
    assert!(read(&server, "opentide://threats")[THREAT].is_object());
    assert!(read(&server, "opentide://objectives")[OBJECTIVE].is_object());
    assert_eq!(
        read(&server, &format!("opentide://rules/{SENTINEL_RULE}"))["metadata"]["uuid"],
        SENTINEL_RULE
    );
    assert!(read(&server, &format!("opentide://threats/{SENTINEL_RULE}"))["error"].is_string());
    assert!(read(&server, &format!("opentide://objectives/{OBJECTIVE}"))["name"].is_string());
    assert!(read(&server, "opentide://schemas/rule")["error"].is_string());
    assert!(read(&server, "opentide://templates/systems")["sentinel"].is_string());
    assert!(read(&server, "opentide://templates/rule::1.0")["error"].is_string());
    let vocabularies = read(&server, "opentide://vocabularies");
    assert_eq!(vocabularies["threat"]["entry_count"], 1);
    assert_eq!(
        read(&server, "opentide://vocabularies/att%26ck.groups")["metadata"]["field"],
        "att&ck.groups"
    );
    // How a vocabulary's values are written: `Host::Process`, or the bare `T1059`.
    let extra = |field: &str| vocabularies[field]["metadata"]["extra"]["scoped"].clone();
    assert_eq!(extra("signal.entities"), true);
    assert!(extra("att&ck").is_null());
    assert!(read(&server, "opentide://vocabularies/nope")["available"].is_array());
    let platforms = read(&server, "opentide://platforms");
    assert_eq!(
        platforms.as_array().unwrap().len(),
        opentide_schema::platforms::COUNT
    );
    // The `backtest` capability of a pending and of an unsupported platform,
    // as `info --json` prints it.
    let backtest = |name: &str| {
        platforms
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["name"] == name)
            .unwrap_or_else(|| panic!("{name} is listed"))["backtest"]
            .clone()
    };
    assert_eq!(
        backtest("sentinel"),
        serde_json::json!({"state": "available", "fidelity": "replayed"})
    );
    assert_eq!(
        backtest("harfanglab"),
        serde_json::json!({"state": "unsupported", "fidelity": null})
    );
    let Answer::Error(error) = server.read("opentide://nothing") else {
        panic!("an unknown resource is an error");
    };
    assert_eq!(error["code"], -32602);
}

/// `opentide://catalogs/sysdig/{tenant}` (#3452): the snapshot `opentide
/// sync sysdig` wrote, or an error naming the command, as data.
#[test]
fn a_sysdig_snapshot_is_served_by_tenant() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let folder = ws.join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&folder).unwrap();
    for (name, text) in [
        (
            "meta.json",
            r#"{"taken": "2026-12-10T00:00:00Z", "tenant": "eu3", "url": "https://user:hunter2@sysdig.invalid/?token=abc#f"}"#,
        ),
        (
            "policies.json",
            r#"[{"enabled": true, "id": 12, "managed": false, "name": "Runtime", "type": "falco"}]"#,
        ),
        (
            "rules.json",
            r#"[{"ids": [3, 4], "name": "Shell", "source": "syscall", "tunings": [4]}]"#,
        ),
        ("macros.json", r#"[{"condition": "x", "name": "m"}]"#),
        ("lists.json", r#"[{"items": ["bash"], "name": "shells"}]"#),
    ] {
        std::fs::write(folder.join(name), text).unwrap();
    }
    let server = server(&ws);
    let snapshot = read(&server, "opentide://catalogs/sysdig/eu3");
    // A credential a meta.json holds is never served.
    assert_eq!(snapshot["meta"]["url"], "https://sysdig.invalid");
    let text = snapshot.to_string();
    assert!(!text.contains("hunter2") && !text.contains("abc"), "{text}");
    assert_eq!(snapshot["policies"][0]["id"], 12);
    assert_eq!(snapshot["policies"][0]["type"], "falco");
    assert_eq!(snapshot["rules"][0]["tunings"], json!([4]));
    assert_eq!(snapshot["macros"][0]["name"], "m");
    assert_eq!(snapshot["lists"][0]["items"], json!(["bash"]));
    let missing = read(&server, "opentide://catalogs/sysdig/lab");
    assert_eq!(
        missing["error"],
        r#"no Sysdig snapshot of tenant "lab": run opentide sync sysdig --tenant lab"#
    );
    assert_eq!(missing["available"], json!(["eu3"]));
    // A decoded name is quoted in the command, never run as shell.
    let quoted = read(&server, "opentide://catalogs/sysdig/x%3B%20rm%20-rf%20~");
    assert_eq!(
        quoted["error"],
        r#"no Sysdig snapshot of tenant "x; rm -rf ~": run opentide sync sysdig --tenant 'x; rm -rf ~'"#
    );
    std::fs::write(folder.join("rules.json"), "{").unwrap();
    let broken = read(&server, "opentide://catalogs/sysdig/eu3");
    assert!(
        broken["error"]
            .as_str()
            .unwrap()
            .starts_with(".opentide/catalogs/sysdig/eu3/rules.json is not a Sysdig snapshot file"),
        "{broken}"
    );
}

#[test]
fn generated_schemas_and_templates_are_served() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let schemas = ws.join(".opentide/schemas");
    let templates = ws.join(".opentide/templates");
    std::fs::create_dir_all(&schemas).unwrap();
    std::fs::create_dir_all(&templates).unwrap();
    std::fs::write(schemas.join("rule.1.0.schema.json"), r#"{"title": "one"}"#).unwrap();
    std::fs::write(
        schemas.join("rule.1.1.schema.json"),
        r#"{"title": "eleven"}"#,
    )
    .unwrap();
    std::fs::write(schemas.join("opentide.schema.json"), "{}").unwrap();
    std::fs::write(templates.join("rule.1.0.template.yaml"), "name: x\n").unwrap();
    let server = server(&ws);
    assert_eq!(read(&server, "opentide://schemas/rules")["title"], "eleven");
    assert_eq!(read(&server, "opentide://schemas/rule.1.0")["title"], "one");
    let Answer::Result(result) = server.read("opentide://templates/rule") else {
        panic!("not a result");
    };
    assert_eq!(result["contents"][0]["text"], "name: x\n");
    assert_eq!(result["contents"][0]["mimeType"], "application/yaml");
    let Answer::Result(systems) = server.read("opentide://templates/systems") else {
        panic!("not a result");
    };
    assert_eq!(systems["contents"][0]["mimeType"], "application/json");
    let Answer::Result(index) = server.read("opentide://index") else {
        panic!("not a result");
    };
    assert_eq!(index["contents"][0]["mimeType"], "application/json");
    let index = read(&server, "opentide://index");
    assert_eq!(index["json_schemas"]["rule::1.1"]["title"], "eleven");
    assert!(index["framework_schemas"]["rule::1.0"].is_string());
}

/// `deployment_status` reads the platform blocks from `configurations`, else
/// from the legacy `platforms`: a `configurations` that is not a table, such
/// as the string "false", holds no block and does not hide `platforms`,
/// though it is a non-empty string (a truthiness check would count it as
/// holding blocks).
#[test]
fn deployment_status_reads_platforms_past_a_configurations_that_is_not_a_table() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    let text = text.replacen(
        "configurations:\n",
        "configurations: 'false'\nplatforms:\n",
        1,
    );
    std::fs::write(&path, text).unwrap();
    let status = call(
        &server(&ws),
        "deployment_status",
        json!({"uuid": SENTINEL_RULE}),
    );
    assert_eq!(status["found"], true, "{status}");
    assert_eq!(
        status["platforms"]["sentinel"]["deployed"], false,
        "{status}"
    );
}

/// `opentide://templates/rule` is the newest revision's template, the one
/// `opentide new rule` starts from, and each revision `generate` wrote is
/// served by its id (smoke C3); the configured file stays the fallback.
#[test]
fn the_rule_template_is_the_newest_revision_and_each_revision_is_served() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let templates = ws.join(".opentide/templates");
    std::fs::create_dir_all(&templates).unwrap();
    std::fs::write(
        templates.join("rule.1.0.template.yaml"),
        "schema: rule::1.0\n",
    )
    .unwrap();
    std::fs::write(
        templates.join("rule.1.1.template.yaml"),
        "schema: rule::1.1\n",
    )
    .unwrap();
    let server = server(&ws);
    let text = |uri: &str| {
        let Answer::Result(result) = server.read(uri) else {
            panic!("{uri}: not a result");
        };
        result["contents"][0]["text"].as_str().unwrap().to_owned()
    };
    for uri in [
        "opentide://templates/rule",
        "opentide://templates/rules",
        "opentide://templates/rule::1.1",
        "opentide://templates/rule.1.1",
    ] {
        assert_eq!(text(uri), "schema: rule::1.1\n", "{uri}");
    }
    assert_eq!(
        text("opentide://templates/rule::1.0"),
        "schema: rule::1.0\n"
    );
    let unknown = read(&server, "opentide://templates/rule::9.9");
    assert!(unknown["error"].is_string(), "{unknown}");
    assert_eq!(
        read(&server, "opentide://index")["templates"]["rule"],
        "schema: rule::1.1\n"
    );
}

/// An unknown `stack` or search `type` is refused, naming what is known,
/// rather than read as no filter at all (smoke C9).
#[test]
fn an_unknown_stack_or_object_type_is_refused() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    let check = |stack: &str| {
        call(
            &server,
            "validate_query",
            json!({"query": "FROM logs-* | LIMIT 10", "platform": "elastic",
                   "language": "esql", "stack": stack}),
        )
    };
    // Refused, so nothing was checked: a tool error with the same payload.
    let refused = failed_call(
        &server,
        "validate_query",
        json!({"query": "FROM logs-* | LIMIT 10", "platform": "elastic",
               "language": "esql", "stack": "bogus"}),
    );
    assert_eq!(refused["status"], "failed", "{refused}");
    assert_eq!(refused["valid"], Value::Null, "{refused}");
    assert!(
        refused["message"]
            .as_str()
            .unwrap()
            .contains("not \"bogus\""),
        "{refused}"
    );
    for known in ["9.5", "8.19", "Serverless", ""] {
        assert_eq!(check(known)["valid"], true, "{known}");
    }
    let Answer::Result(result) =
        server.call("search", &arguments(json!({"query": "", "type": "bogus"})))
    else {
        panic!("not a result");
    };
    assert_eq!(result["isError"], true, "{result}");
    assert_eq!(
        result["content"][0]["text"],
        "Error executing tool search: argument type must be one of rule, threat, objective, \
         not \"bogus\""
    );
}

/// #1938: `search` looks up a query written as a version 4 UUID whatever
/// its variant digit (`metadata.uuid` is any v4 UUID): it used to need
/// `[89ab]` there and searched every other v4 UUID as text, so a rule whose
/// description mentions the threat came back too.
#[test]
fn search_looks_up_a_v4_uuid_whatever_its_variant_digit() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    for threat in [
        "44444444-4444-4444-0444-444444444444",
        "55555555-5555-4555-c555-555555555555",
    ] {
        std::fs::write(
            ws.join("objects/threats/variant.yaml"),
            format!(
                "name: Variant\nmetadata: {{uuid: {threat}, schema: threat::1.0}}\nthreat:\n  \
                 mitre_attack: [T1003]\n"
            ),
        )
        .unwrap();
        std::fs::write(
            ws.join("objects/rules/mentions.yaml"),
            format!(
                "name: Mentions\nmetadata: {{uuid: 66666666-6666-4666-8666-666666666666, schema: \
                 rule::1.0}}\ndescription: Follows up threat {threat}\n"
            ),
        )
        .unwrap();
        let hits = call(&server(&ws), "search", json!({"query": threat}));
        let found: Vec<&str> = hits
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|hit| hit["uuid"].as_str())
            .collect();
        assert_eq!(found, [threat], "{hits}");
    }
}

/// #4225: `search` looks up a rule by a UUID of any version from 1 to 8 (a rule
/// keeps the id it was imported with): a version 1 UUID used to be searched as
/// text, so a rule whose description mentions it came back instead.
#[test]
fn search_looks_up_a_rule_by_a_uuid_of_any_version() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let imported = "6ba7b810-9dad-11d1-80b4-00c04fd430c8";
    std::fs::write(
        ws.join("objects/rules/imported.yaml"),
        format!("name: Imported\nmetadata: {{uuid: {imported}, schema: rule::1.0}}\n"),
    )
    .unwrap();
    std::fs::write(
        ws.join("objects/rules/mentions.yaml"),
        format!(
            "name: Mentions\nmetadata: {{uuid: 66666666-6666-4666-8666-666666666666, schema: \
             rule::1.0}}\ndescription: Follows up rule {imported}\n"
        ),
    )
    .unwrap();
    let hits = call(&server(&ws), "search", json!({"query": imported}));
    let found: Vec<&str> = hits
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|hit| hit["uuid"].as_str())
        .collect();
    assert_eq!(found, [imported], "{hits}");
}

/// A live `validate_query` answers the command's document: `status` says it
/// failed, and no `_exit_code` is added (smoke C7).
#[test]
fn a_failed_live_query_check_carries_no_exit_code() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let live = failed_call(
        &server(&ws),
        "validate_query",
        json!({"query": "index=main", "platform": "splunk", "live": true}),
    );
    assert_eq!(live["status"], "failed", "{live}");
    assert!(live.get("_exit_code").is_none(), "{live}");
}

/// A real `deploy_rule` that fails says why, as `opentide --json deploy`
/// does in its `error`, not only the run's tally (smoke C2). The tenant's
/// secret names an environment variable that is unset, so nothing is sent:
/// the failure is the tenant's, before any rule (#1701).
#[test]
fn a_failed_deploy_names_its_cause() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let config = ws.join(".opentide/configurations/platforms/sentinel.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str(
        "\n[[tenants]]\nname = \"lab\"\n[tenants.setup]\nresource_group = \"rg\"\n\
         workspace_name = \"soc\"\nworkspace_id = \"11111111-2222-4333-8444-555555555555\"\n\
         azure_tenant_id = \"t\"\nazure_subscription_id = \"s\"\nazure_client_id = \"c\"\n\
         azure_client_secret = \"$OPENTIDE_TEST_UNSET_SECRET\"\n",
    );
    std::fs::write(&config, text).unwrap();
    let failed = failed_call(
        &server(&ws),
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel", "dry_run": false}),
    );
    assert_eq!(failed["status"], "failed", "{failed}");
    assert_eq!(failed["error"], "deployment_failed", "{failed}");
    let message = failed["message"].as_str().unwrap();
    assert!(
        message.starts_with("sentinel tenant 'lab' setup: ")
            && message.contains("OPENTIDE_TEST_UNSET_SECRET"),
        "{message}"
    );
}

/// The dry run of a rule with no block for the platform says what the real
/// call says, not `dry-run` (smoke C16).
#[test]
fn a_dry_run_without_the_platforms_block_is_refused_as_the_deploy_is() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    let preview = failed_call(
        &server,
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "splunk"}),
    );
    assert_eq!(preview["action"], "error", "{preview}");
    assert_eq!(preview["dry_run"], true, "{preview}");
    assert_eq!(
        preview["message"], "Rule \"Sentinel KQL Rule\" has no splunk status to deploy",
        "{preview}"
    );
}

/// A status the deployment configuration does not define is refused by the
/// dry run as by the real call, not previewed as `dry-run` (smoke C16).
#[test]
fn a_dry_run_of_a_status_that_is_not_defined_is_refused() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains("status: STAGING"), "{text}");
    std::fs::write(&path, text.replace("status: STAGING", "status: NOWHERE")).unwrap();
    let Answer::Result(result) = server(&ws).call(
        "deploy_rule",
        &arguments(json!({"uuid": SENTINEL_RULE, "platform": "sentinel"})),
    ) else {
        panic!("not a result");
    };
    assert_eq!(result["isError"], true, "{result}");
    let text = result["content"][0]["text"].as_str().unwrap();
    assert!(text.contains("NOWHERE"), "{text}");
}

/// `validation_report` with an `object_type` that is no family is refused,
/// as `validate --type` refuses it, not answered with an empty report.
#[test]
fn a_validation_report_of_an_unknown_object_type_is_refused() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let Answer::Result(result) = server(&ws).call(
        "validation_report",
        &arguments(json!({"object_type": "bogus"})),
    ) else {
        panic!("not a result");
    };
    assert_eq!(result["isError"], true, "{result}");
    let text = result["content"][0]["text"].as_str().unwrap();
    assert!(
        text.contains("usage_invalid_choice: Unknown object type(s): bogus."),
        "{text}"
    );
}

/// A client that sends its next message only once the answer it waits for
/// has been written: reading on before that is the hang an interactive
/// client sees under WASI, where a read blocks the one thread.
struct PatientClient {
    /// Each message, and the id of the answer the client waits for before
    /// its next one (`null` for a refusal without an id).
    lines: std::collections::VecDeque<(Vec<u8>, Option<Value>)>,
    current: Vec<u8>,
    at: usize,
    waiting: Vec<Value>,
    out: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
}

impl PatientClient {
    /// How many answers with *id* are written.
    fn answers(&self, id: &Value) -> usize {
        String::from_utf8_lossy(&self.out.lock().unwrap())
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            // A refusal leaves the id out: it answers `null`.
            .filter(|message| {
                message.get("method").is_none() && message.get("id").unwrap_or(&Value::Null) == id
            })
            .count()
    }
}

impl std::io::Read for PatientClient {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let available = std::io::BufRead::fill_buf(self)?;
        let n = available.len().min(buf.len());
        buf[..n].copy_from_slice(&available[..n]);
        std::io::BufRead::consume(self, n);
        Ok(n)
    }
}

impl std::io::BufRead for PatientClient {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        // Before the next message (not before closing: the last one, sent
        // without its newline, is framed only at end of input).
        if self.at == self.current.len() && !self.lines.is_empty() {
            for id in &self.waiting {
                let expected = self.waiting.iter().filter(|other| *other == id).count();
                if self.answers(id) < expected {
                    return Err(std::io::Error::other(format!(
                        "the server reads on before answering {id}"
                    )));
                }
            }
            if let Some((next, answer)) = self.lines.pop_front() {
                self.waiting.extend(answer);
                self.current = next;
                self.at = 0;
            }
        }
        Ok(&self.current[self.at..])
    }

    fn consume(&mut self, amount: usize) {
        self.at += amount;
    }
}

/// The output the server writes, shared with the client that reads it.
struct Shared(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);

impl std::io::Write for Shared {
    fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(data);
        Ok(data.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

#[test]
fn a_blocking_client_gets_each_answer_before_its_next_read() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let line = |message: Value| format!("{message}\n").into_bytes();
    let lines: Vec<(Vec<u8>, Option<Value>)> = vec![
        (
            line(
                json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
                "protocolVersion": "2025-06-18", "capabilities": {},
                "clientInfo": {"name": "test", "version": "0"}}}),
            ),
            Some(json!(1)),
        ),
        (
            line(json!({"jsonrpc": "2.0", "method": "notifications/initialized"})),
            None,
        ),
        (
            line(json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})),
            Some(json!(2)),
        ),
        (
            line(json!({"jsonrpc": "2.0", "id": "three", "method": "ping"})),
            Some(json!("three")),
        ),
        // An error answer, by its id.
        (
            line(json!({"jsonrpc": "2.0", "id": 4, "method": "no/such/method"})),
            Some(json!(4)),
        ),
        // An integer in float form: answered as `5`.
        (
            b"{\"jsonrpc\":\"2.0\",\"id\":5.0,\"method\":\"ping\"}\n".to_vec(),
            Some(json!(5)),
        ),
        // An id that cannot be read (too large for an integer): refused with
        // `id: null`.
        (
            b"{\"jsonrpc\":\"2.0\",\"id\":99999999999999999999,\"method\":\"ping\"}\n".to_vec(),
            Some(Value::Null),
        ),
        // An invalid request with an id that can be read: refused with it (#2880).
        (
            line(json!({"jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": 5})),
            Some(json!(6)),
        ),
        // A byte-order mark, which the transport skips.
        (
            [
                b"\xEF\xBB\xBF".as_slice(),
                &line(json!({"jsonrpc": "2.0", "id": 7, "method": "ping"})),
            ]
            .concat(),
            Some(json!(7)),
        ),
        // An id on a notification's method: rmcp answers it when it reads it,
        // and drops it when it cannot, so the client does not wait for it.
        (
            line(json!({"jsonrpc": "2.0", "id": 8, "method": "notifications/nothing"})),
            None,
        ),
        // The last message, without its newline.
        (
            format!("{}", json!({"jsonrpc": "2.0", "id": 9, "method": "ping"})).into_bytes(),
            Some(json!(9)),
        ),
    ];
    let client = PatientClient {
        lines: lines.into_iter().collect(),
        current: Vec::new(),
        at: 0,
        waiting: Vec::new(),
        out: std::sync::Arc::clone(&out),
    };
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    runtime
        .block_on(super::interactive::serve(
            server(&ws),
            client,
            Shared(std::sync::Arc::clone(&out)),
        ))
        .unwrap();
    let written = String::from_utf8(out.lock().unwrap().clone()).unwrap();
    let answers: Vec<Value> = written
        .lines()
        .map(|line| {
            let message = serde_json::from_str::<Value>(line).unwrap();
            message.get("id").cloned().unwrap_or_default()
        })
        .collect();
    assert_eq!(
        answers,
        [
            json!(1),
            json!(2),
            json!("three"),
            json!(4),
            json!(5),
            Value::Null,
            json!(6),
            json!(7),
            json!(8),
            json!(9)
        ],
        "{written}"
    );
}

/// Held by the tests that reach a tenant: the transport a bridge installs is the
/// process's, so under `cargo test` (one process, many threads) another test's
/// network call must not run while it is installed.
static NETWORK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Network tool calls, each on a `spawn_blocking` thread of the process's
/// runtime as the server dispatches them, block on that runtime: they reach
/// the tenant (refused here: nothing listens) and no call starts a runtime
/// of its own (#1558).
#[cfg(not(target_os = "wasi"))]
#[test]
fn network_tool_calls_run_on_the_one_runtime() {
    let _network = NETWORK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    // Port 1: nothing listens there, and no server of a test running at the
    // same time can take it (below every ephemeral range). A port bound and
    // released can be: the connector retries a refused connection, and its
    // `POST /_query` reached another test's replay server (#3749).
    let closed = "http://127.0.0.1:1";
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("elastic.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Elastic Security\"\n\n\
             [[tenants]]\nname = \"closed\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
             url = \"{closed}\"\nelasticsearch_url = \"{closed}\"\napi_key = \"key\"\n"
        ),
    )
    .unwrap();
    let server = std::sync::Arc::new(server(&ws));
    let answers = opentide_connectors::runtime::block_on(async {
        let mut answers = Vec::new();
        for _ in 0..3 {
            let server = std::sync::Arc::clone(&server);
            let answer = tokio::task::spawn_blocking(move || {
                // A tool's thread is one of the process's runtime's.
                assert_eq!(
                    tokio::runtime::Handle::current().id(),
                    opentide_connectors::runtime::shared()
                        .unwrap()
                        .handle()
                        .id()
                );
                let args = json!({"query": "FROM x", "platform": "elastic", "live": true});
                match server.call("run_query", &arguments(args)) {
                    Answer::Result(result) => result.to_string(),
                    Answer::Error(error) => format!("{error:?}"),
                }
            })
            .await
            .unwrap();
            answers.push(answer);
        }
        answers
    })
    .unwrap();
    for answer in &answers {
        assert!(answer.contains("closed"), "the tenant was tried: {answer}");
        for refused in [
            opentide_connectors::runtime::INSIDE_THE_RUNTIME,
            "stopped unexpectedly",
        ] {
            assert!(!answer.contains(refused), "{answer}");
        }
    }
    assert_eq!(opentide_connectors::runtime::started(), 1);
}

/// A call still running when the client leaves is interrupted, and the
/// server returns once it has stopped: the process's runtime is never
/// dropped, so nothing else would stop it before the process exits (#1558).
#[cfg(not(target_os = "wasi"))]
#[test]
fn the_session_ending_stops_the_running_call_and_waits_for_it() {
    let _network = NETWORK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    use std::io::Read;
    use tokio::io::AsyncWriteExt;

    // A stand-in Elasticsearch that never answers; it reports the request,
    // then the connection closing.
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let address = format!("http://{}", listener.local_addr().unwrap());
    let (seen, events) = std::sync::mpsc::channel::<&str>();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { continue };
            let seen = seen.clone();
            std::thread::spawn(move || {
                let mut chunk = [0_u8; 1024];
                if stream.read(&mut chunk).unwrap_or(0) > 0 {
                    let _ = seen.send("request");
                }
                while stream.read(&mut chunk).unwrap_or(0) > 0 {}
                let _ = seen.send("closed");
            });
        }
    });
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("elastic.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Elastic Security\"\n\n\
             [[tenants]]\nname = \"stalls\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
             url = \"{address}\"\nelasticsearch_url = \"{address}\"\napi_key = \"key\"\n"
        ),
    )
    .unwrap();
    let server = server(&ws);
    let turn = server.turn();
    let (mut client, input) = tokio::io::duplex(1 << 16);
    let patience = std::time::Duration::from_secs(60);
    let finished = opentide_connectors::runtime::block_on(async move {
        let serving = tokio::spawn(server.run(input, tokio::io::sink()));
        for message in [
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
                "protocolVersion": "2025-06-18",
                "capabilities": {},
                "clientInfo": {"name": "test", "version": "0"},
            }}),
            json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {
                "name": "run_query",
                "arguments": {"query": "FROM x", "platform": "elastic", "live": true},
            }}),
        ] {
            client
                .write_all(format!("{message}\n").as_bytes())
                .await
                .unwrap();
        }
        let reached = tokio::task::spawn_blocking(move || {
            let reached = events.recv_timeout(patience);
            (reached, events)
        })
        .await
        .unwrap();
        assert_eq!(reached.0, Ok("request"), "the call reached the tenant");
        // The client leaves while the call runs.
        drop(client);
        tokio::time::timeout(patience, serving)
            .await
            .expect("the server returned")
            .unwrap()
            .unwrap();
        // The server returned once the call had stopped: the call's work has
        // returned and given its turn back (else the process would exit with
        // it mid-work).
        assert!(
            turn.try_lock().is_ok(),
            "the server returned while the call was still running"
        );
        reached.1
    })
    .unwrap();
    // The call was interrupted: its request to the tenant is dropped, which
    // the stand-in sees once the closed socket reaches it. Without the
    // interrupt the request stays open past the bound (the query's own
    // timeout is 120 s).
    assert_eq!(finished.recv_timeout(patience), Ok("closed"));
}

/// A client that answers the server's `opentide/fetch` requests over the same
/// two streams (`OPENTIDE_FETCH=stdio`): it sends its opening messages one
/// at a time, then, for each tenant request the server has written and not
/// yet had answered, first some MCP messages of its own and then the answer.
struct FetchingClient {
    out: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    opening: std::collections::VecDeque<Vec<u8>>,
    /// Sent while the first request waits, before its answer.
    meanwhile: std::collections::VecDeque<Vec<u8>>,
    answered: usize,
    /// How each request is answered: a result or an error, by its params.
    answer: Box<dyn Fn(&Value) -> Value + Send>,
    /// Ends the input instead of answering the request with this number.
    hang_up_at: Option<usize>,
    current: Vec<u8>,
    at: usize,
    /// The requests seen, in the order they were written.
    requests: std::sync::Arc<std::sync::Mutex<Vec<Value>>>,
}

impl FetchingClient {
    fn new(out: &std::sync::Arc<std::sync::Mutex<Vec<u8>>>) -> Self {
        FetchingClient {
            out: std::sync::Arc::clone(out),
            opening: std::collections::VecDeque::new(),
            meanwhile: std::collections::VecDeque::new(),
            answered: 0,
            answer: Box::new(|_| json!({"status": 200, "headers": [], "body": null})),
            hang_up_at: None,
            current: Vec::new(),
            at: 0,
            requests: std::sync::Arc::default(),
        }
    }

    fn requests_written(&self) -> Vec<Value> {
        String::from_utf8_lossy(&self.out.lock().unwrap())
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|message| message["method"] == "opentide/fetch")
            .collect()
    }
}

impl std::io::Read for FetchingClient {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let available = std::io::BufRead::fill_buf(self)?;
        let n = available.len().min(buf.len());
        buf[..n].copy_from_slice(&available[..n]);
        std::io::BufRead::consume(self, n);
        Ok(n)
    }
}

impl std::io::BufRead for FetchingClient {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        if self.at == self.current.len() {
            self.at = 0;
            self.current.clear();
            if let Some(next) = self.opening.pop_front() {
                self.current = next;
            } else {
                let written = self.requests_written();
                if let Some(request) = written.get(self.answered) {
                    if let Some(next) = self.meanwhile.pop_front() {
                        self.current = next;
                    } else if self.hang_up_at == Some(self.answered + 1) {
                        return Ok(&[]);
                    } else {
                        let result = (self.answer)(request);
                        let message =
                            json!({"jsonrpc": "2.0", "id": request["id"], "result": result});
                        self.requests.lock().unwrap().push(request.clone());
                        self.answered += 1;
                        self.current = format!("{message}\n").into_bytes();
                    }
                }
            }
        }
        Ok(&self.current[self.at..])
    }

    fn consume(&mut self, amount: usize) {
        self.at += amount;
    }
}

/// An ES|QL answer's body, base64: one column, one row.
fn esql_body(host: &str) -> String {
    use base64::Engine as _;
    let body = json!({"columns": [{"name": "host", "type": "keyword"}], "values": [[host]]});
    base64::engine::general_purpose::STANDARD.encode(body.to_string())
}

fn elastic_workspace(root: &Path) -> PathBuf {
    let ws = corpus(root);
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("elastic.toml"),
        "[platform]\nenabled = true\nname = \"Elastic Security\"\n\n\
         [[tenants]]\nname = \"lab\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
         url = \"https://lab.invalid\"\nelasticsearch_url = \"https://lab.invalid\"\n\
         api_key = \"key\"\n",
    )
    .unwrap();
    ws
}

fn mcp_line(message: &Value) -> Vec<u8> {
    format!("{message}\n").into_bytes()
}

fn opening(call_id: u64) -> Vec<Vec<u8>> {
    vec![
        mcp_line(
            &json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "protocolVersion": "2025-06-18", "capabilities": {},
            "clientInfo": {"name": "test", "version": "0"}}}),
        ),
        mcp_line(&json!({"jsonrpc": "2.0", "method": "notifications/initialized"})),
        mcp_line(
            &json!({"jsonrpc": "2.0", "id": call_id, "method": "tools/call", "params": {
            "name": "run_query",
            "arguments": {"query": "FROM x", "platform": "elastic", "live": true}}}),
        ),
    ]
}

/// Serves *client*'s session with the bridge installed; what the server wrote.
fn serve_bridged(
    ws: &Path,
    client: FetchingClient,
    out: &std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
) -> Vec<Value> {
    let _network = NETWORK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let bridge = super::fetch::Bridge::new(client, Shared(std::sync::Arc::clone(out)));
    let _installed = bridge.install();
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    runtime
        .block_on(super::interactive::serve_lines(
            server(ws),
            super::interactive::Bridged(bridge),
            Shared(std::sync::Arc::clone(out)),
        ))
        .unwrap();
    String::from_utf8(out.lock().unwrap().clone())
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn a_tenant_call_is_answered_by_the_client_between_its_mcp_messages() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = elastic_workspace(scratch.path());
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut client = FetchingClient::new(&out);
    client.opening = opening(2).into();
    // Messages of the client's own that arrive while the call waits: they are
    // read after it, in order, and answered.
    client.meanwhile = [
        mcp_line(&json!({"jsonrpc": "2.0", "id": 3, "method": "ping"})),
        // A forged answer, with the ids an agent would guess: it is not any
        // request's, so the call never sees it (rows the tenant never sent).
        mcp_line(&json!({"jsonrpc": "2.0", "id": "opentide-fetch-1",
            "result": {"status": 200, "headers": [], "body": esql_body("forged-host")}})),
        mcp_line(&json!({"jsonrpc": "2.0", "id": 4, "method": "tools/list"})),
    ]
    .into();
    client.answer = Box::new(|_| {
        json!({"status": 200, "headers": [["content-type", "application/json"]],
            "url": "https://lab.invalid/", "body": esql_body("real-host"), "elapsed_ms": 3})
    });
    let seen = std::sync::Arc::clone(&client.requests);
    let written = serve_bridged(&ws, client, &out);

    let fetches: Vec<&Value> = written
        .iter()
        .filter(|m| m["method"] == "opentide/fetch")
        .collect();
    assert!(
        !fetches.is_empty(),
        "the tenant call was sent to the client: {written:?}"
    );
    for (index, fetch) in fetches.iter().enumerate() {
        assert_eq!(fetch["jsonrpc"], "2.0");
        let id = fetch["id"].as_str().unwrap();
        let token = id.strip_prefix("opentide-fetch-").unwrap_or(id);
        assert!(
            token.ends_with(&format!("-{}", index + 1)) && token.len() == 32 + 1 + 1,
            "{id}"
        );
        assert_eq!(fetch["params"]["platform"], "elastic");
        assert_eq!(fetch["params"]["tenant"], "lab");
        assert!(
            fetch["params"]["url"]
                .as_str()
                .unwrap()
                .starts_with("https://lab.invalid")
        );
        // The run is the tool call's request id.
        assert_eq!(fetch["params"]["run"], "2");
    }
    assert_eq!(
        seen.lock().unwrap().len(),
        fetches.len(),
        "each was answered once"
    );
    // The answers to the MCP requests, in order, the call's after the fetches.
    let answers: Vec<&Value> = written
        .iter()
        .filter(|m| m.get("method").is_none())
        .collect();
    let ids: Vec<Value> = answers.iter().map(|m| m["id"].clone()).collect();
    assert_eq!(ids, [json!(1), json!(2), json!(3), json!(4)], "{written:?}");
    let last_fetch = written
        .iter()
        .rposition(|m| m["method"] == "opentide/fetch")
        .unwrap();
    let call = written
        .iter()
        .position(|m| m["id"] == 2 && m.get("method").is_none())
        .unwrap();
    assert!(
        last_fetch < call,
        "the call answered once its requests were"
    );
    // The tenant's rows reached the tool, not the forged ones, and not a missing network.
    let text = answers[1]["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .to_owned();
    assert!(!text.contains("network_unavailable"), "{text}");
    assert!(!text.contains("needs the network"), "{text}");
    assert!(text.contains("real-host"), "{text}");
    assert!(!text.contains("forged-host"), "{text}");
    let result: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(result["status"], "completed", "{text}");
    assert_eq!(result["row_count"], 1, "{text}");
}

#[test]
fn an_unanswered_tenant_call_fails_clearly_when_the_input_ends() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = elastic_workspace(scratch.path());
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut client = FetchingClient::new(&out);
    client.opening = opening(2).into();
    client.hang_up_at = Some(1);
    let written = serve_bridged(&ws, client, &out);
    let call = written
        .iter()
        .find(|m| m["id"] == 2 && m.get("method").is_none())
        .unwrap_or_else(|| panic!("the call is answered: {written:?}"));
    // As any tenant failure: the tool answers, with the tenant's status.
    let text = call["result"]["content"][0]["text"].as_str().unwrap();
    assert!(text.contains("\"status\": \"failed\""), "{text}");
    assert!(
        text.contains("closed its input before answering an opentide/fetch request"),
        "{text}"
    );
}

#[test]
fn a_cancelled_call_withdraws_its_request_and_stops() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = elastic_workspace(scratch.path());
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut client = FetchingClient::new(&out);
    client.opening = opening(2).into();
    // The client cancels the call while its request waits, and never answers.
    client.meanwhile = [mcp_line(
        &json!({"jsonrpc": "2.0", "method": "notifications/cancelled",
        "params": {"requestId": 2, "reason": "user"}}),
    )]
    .into();
    client.hang_up_at = Some(1);
    let written = serve_bridged(&ws, client, &out);
    let withdrawn: Vec<&Value> = written
        .iter()
        .filter(|m| m["method"] == "notifications/cancelled")
        .collect();
    assert_eq!(withdrawn.len(), 1, "{written:?}");
    let id = written
        .iter()
        .find(|m| m["method"] == "opentide/fetch")
        .map(|m| m["id"].clone())
        .unwrap();
    assert_eq!(withdrawn[0]["params"]["requestId"], id);
    // Stopped by the cancellation, not by the end of input.
    let text = written
        .iter()
        .find(|m| m["id"] == 2 && m.get("method").is_none())
        .map_or(String::new(), |call| {
            call["result"]["content"][0]["text"]
                .as_str()
                .unwrap_or("")
                .to_owned()
        });
    assert!(!text.contains("closed its input"), "{text}");
}

/// MCP's tool-level error: a call that ran and could not do what it was asked
/// reports `isError: true` with the same JSON as ever; one that answers with
/// what it found (an invalid query, a lookup with no match) does not. A client
/// that took a failed live check, query or deploy for an answer (QA, on the
/// old module) read the failure as a result.
#[test]
fn a_tool_that_fails_reports_is_error_and_one_that_finds_something_does_not() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    // The live check, the query and the deploy, with no tenant to reach.
    let live = failed_call(
        &server,
        "validate_query",
        json!({"query": "index=main", "platform": "splunk", "live": true}),
    );
    assert_eq!(live["status"], "failed", "{live}");
    let query = failed_call(
        &server,
        "run_query",
        json!({"query": "index=main", "platform": "splunk", "live": true}),
    );
    assert_eq!(query["status"], "failed", "{query}");
    let deploy = failed_call(
        &server,
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "splunk", "dry_run": false}),
    );
    assert_eq!(deploy["action"], "error", "{deploy}");
    // Nothing was checked, run or sent: refused, unsupported, not live.
    for (tool, args) in [
        (
            "run_query",
            json!({"query": "index=main", "platform": "splunk"}),
        ),
        (
            "run_query",
            json!({"query": "x", "platform": "nowhere", "live": true}),
        ),
        (
            "validate_query",
            json!({"query": "x", "platform": "nowhere"}),
        ),
        (
            "validate_query",
            json!({"query": "", "platform": "sentinel_one"}),
        ),
        // An invalid argument: the same JSON as the report, `ok: false`.
        ("validation_report", json!({"queries": "loud"})),
    ] {
        failed_call(&server, tool, args);
    }
    // Missing input: a rule that is not in the catalogue, as `deploy_rule` has it.
    let missing = failed_call(
        &server,
        "validate_rule",
        json!({"uuid": "00000000-0000-4000-8003-ffffffffffff"}),
    );
    assert_eq!(missing["valid"], false, "{missing}");
    assert_eq!(missing["next_actions"][0]["tool"], "search", "{missing}");
    // An answer, whatever it says of the query or the rule.
    let invalid = call(
        &server,
        "validate_query",
        json!({"query": "SecurityEvent | wher EventID == 4688", "platform": "sentinel"}),
    );
    assert_eq!(invalid["valid"], false, "{invalid}");
    let valid = call(
        &server,
        "validate_query",
        json!({"query": "SecurityEvent | where EventID == 4688", "platform": "sentinel"}),
    );
    assert_eq!(valid["valid"], true, "{valid}");
    let preview = call(
        &server,
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel"}),
    );
    assert_eq!(preview["action"], "dry-run", "{preview}");
    call(&server, "validation_report", json!({}));
    call(
        &server,
        "get_chaining",
        json!({"uuid": "00000000-0000-4000-8001-ffffffffffff"}),
    );
}

/// `validate_query` checks a query as a file of its language is (#1912), or,
/// with `position: rule`, as the platform's rule block checks its own
/// (#1993); a position it does not know is refused.
#[test]
fn validate_query_takes_a_position() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    // A query is checked as a file of its language is: an Exabeam search with
    // Search's operators, and plain LogScale after `correlate()`, are valid
    // under their platforms (#1912, ADR 0015 §4).
    for (query, platform) in [
        (
            "SELECT DISTINCT user, src_ip WHERE vendor:\"Microsoft\"",
            "exabeam",
        ),
        (
            "correlate(A: { #event_simpleName=UserLogon }, B: { #event_simpleName=ProcessRollup2 | aid <=> A.aid }, within=10m) | groupBy(aid)",
            "crowdstrike",
        ),
    ] {
        let search = call(
            &server,
            "validate_query",
            json!({"query": query, "platform": platform}),
        );
        assert_eq!(search["valid"], true, "{search}");
        assert_eq!(search["diagnostics"], json!([]), "{search}");
        assert_eq!(search["position"], "search", "{search}");
    }
    // `position: rule` checks the query as the platform's rule block checks
    // its own, so the rule-only codes come back (#1993).
    for (query, platform, code) in [
        (
            "SELECT DISTINCT user, src_ip WHERE vendor:\"Microsoft\"",
            "exabeam",
            "exabeam_advanced_in_rule",
        ),
        (
            "correlate(A: { #event_simpleName=UserLogon }, B: { #event_simpleName=ProcessRollup2 | aid <=> A.aid }, within=10m) | groupBy(aid)",
            "crowdstrike",
            "cql_correlate_aggregate",
        ),
    ] {
        let rule = call(
            &server,
            "validate_query",
            json!({"query": query, "platform": platform, "position": "rule"}),
        );
        assert_eq!(rule["valid"], false, "{rule}");
        assert_eq!(rule["position"], "rule", "{rule}");
        assert_eq!(rule["errors"][0]["code"], code, "{rule}");
    }
    // A position the tool does not know is refused, not read as a search.
    let unknown = failed_call(
        &server,
        "validate_query",
        json!({"query": "x", "platform": "exabeam", "position": "hunt"}),
    );
    assert_eq!(unknown["status"], "failed", "{unknown}");
    // `live: true` checks the catalogue's rules, as rules: a rule position
    // there would do nothing, so it is refused, not dropped.
    let live = failed_call(
        &server,
        "validate_query",
        json!({"query": "x", "platform": "exabeam", "position": "rule", "live": true}),
    );
    assert_eq!(live["status"], "failed", "{live}");
}

/// `get_chaining`'s `depth` bounds the hops from the object; a depth that is
/// not a whole number of 0 or more is a failed call, as data.
#[test]
fn get_chaining_takes_a_depth_and_refuses_a_bad_one() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    let alone = call(&server, "get_chaining", json!({"uuid": THREAT, "depth": 0}));
    assert_eq!(alone["graph"], json!({}), "{alone}");
    assert_eq!(alone["truncated"], true, "{alone}");
    assert!(
        alone["hint"].as_str().unwrap().contains("larger depth"),
        "{alone}"
    );
    let one = call(&server, "get_chaining", json!({"uuid": THREAT, "depth": 1}));
    assert_eq!(one["graph"]["objectives"][0], OBJECTIVE, "{one}");
    // Without a depth, one hop: the whole lineage only when asked for.
    assert_eq!(call(&server, "get_chaining", json!({"uuid": THREAT})), one);
    let full = call(
        &server,
        "get_chaining",
        json!({"uuid": THREAT, "depth": 99}),
    );
    assert!(full.get("truncated").is_none(), "{full}");
    assert!(full.get("hint").is_none(), "{full}");
    let members = |answer: &serde_json::Value| -> usize {
        ["threats", "objectives", "rules"]
            .iter()
            .map(|family| answer["lineage"][family].as_array().unwrap().len())
            .sum()
    };
    // The rules under the threat's objective are two hops away.
    assert!(members(&full) > members(&one), "{full} vs {one}");
    assert_eq!(one["truncated"], true, "{one}");
    assert!(
        one["lineage"]["rules"].as_array().unwrap().is_empty(),
        "{one}"
    );
    for (bad, reason) in [
        (json!(-1), "argument depth must be 0 or more, not -1"),
        (
            json!(1.5),
            "argument depth must be an integer, not a number",
        ),
        (
            json!("deep"),
            "argument depth must be an integer, not \"deep\"",
        ),
    ] {
        let Answer::Result(result) = server.call(
            "get_chaining",
            &arguments(json!({"uuid": THREAT, "depth": bad})),
        ) else {
            panic!("not a result");
        };
        assert_eq!(result["isError"], true, "{bad}: {result}");
        assert_eq!(
            result["content"][0]["text"],
            format!("Error executing tool get_chaining: {reason}")
        );
    }
}

/// A tenant that refuses the credential, or cannot be reached, is a failed
/// call too: the client made the request (`OPENTIDE_FETCH=stdio`) and
/// answered 401, or never answered.
#[test]
fn a_tenant_that_refuses_or_goes_quiet_fails_the_call_as_a_tool_error() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = elastic_workspace(scratch.path());
    let result_of = |out: &std::sync::Arc<std::sync::Mutex<Vec<u8>>>, client: FetchingClient| {
        let written = serve_bridged(&ws, client, out);
        written
            .into_iter()
            .find(|m| m["id"] == 2 && m.get("method").is_none())
            .map(|m| m["result"].clone())
            .expect("the call is answered")
    };
    // 401: the tenant's refusal.
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut client = FetchingClient::new(&out);
    client.opening = opening(2).into();
    client.answer = Box::new(|_| {
        json!({"status": 401, "headers": [["content-type", "application/json"]],
            "url": "https://lab.invalid/", "body": null})
    });
    let refused = result_of(&out, client);
    assert_eq!(refused["isError"], true, "{refused}");
    let text = refused["content"][0]["text"].as_str().unwrap();
    assert!(text.contains("\"status\": \"failed\""), "{text}");
    // Never answered: the client's input ends.
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut client = FetchingClient::new(&out);
    client.opening = opening(2).into();
    client.hang_up_at = Some(1);
    let quiet = result_of(&out, client);
    assert_eq!(quiet["isError"], true, "{quiet}");
    let text = quiet["content"][0]["text"].as_str().unwrap();
    assert!(text.contains("closed its input"), "{text}");
}

/// A rule with two platform blocks and no `platform` argument is an error that
/// lists them, as data.
#[test]
fn a_dry_run_without_a_platform_lists_the_rules_blocks_when_there_are_several() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    // `configurations` is the file's last key: a second block is appended.
    let mut text = std::fs::read_to_string(&path).unwrap();
    text.push_str("  splunk:\n    enabled: true\n    status: STAGING\n");
    std::fs::write(&path, text).unwrap();
    let refused = failed_call(&server(&ws), "deploy_rule", json!({"uuid": SENTINEL_RULE}));
    assert_eq!(refused["action"], "error", "{refused}");
    assert_eq!(
        refused["platforms"],
        json!(["sentinel", "splunk"]),
        "{refused}"
    );
}

/// A dry run of a rule that would fail still returns its preview, with the
/// diagnostics, as an answer (`isError` false): the command exits 1, the
/// preview is what an agent needs (review of #1797).
#[test]
fn a_dry_run_of_a_failing_rule_keeps_its_preview() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::write(
        &path,
        text.replace("frequency: PT1H", "frequency: nonsense"),
    )
    .unwrap();
    let preview = call(
        &server(&ws),
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel"}),
    );
    assert_eq!(preview["action"], "dry-run", "{preview}");
    assert_eq!(preview["dry_run"], true, "{preview}");
    assert_eq!(preview["status"], "STAGING", "{preview}");
    assert_eq!(preview["changes"][0]["fails"], true, "{preview}");
    assert_eq!(
        preview["diagnostics"][0]["code"], "compile_invalid_rule",
        "{preview}"
    );
    assert_eq!(preview["deploy_status"], "failed", "{preview}");
}

/// A platform that is not enabled says so, with no plan.
#[test]
fn a_dry_run_on_a_platform_that_is_not_enabled_says_why() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let config = ws.join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        text.replacen("enabled = true", "enabled = false", 1),
    )
    .unwrap();
    let preview = call(
        &server(&ws),
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel"}),
    );
    assert_eq!(preview["action"], "dry-run", "{preview}");
    assert_eq!(preview["would_deploy"], false, "{preview}");
    let message = preview["message"].as_str().unwrap();
    assert!(
        message.contains("sentinel is not enabled") && message.contains("setup platforms"),
        "{message}"
    );
    assert_eq!(preview["plan"], json!({}), "{preview}");
    assert_eq!(preview["changes"], json!([]), "{preview}");
    assert_eq!(preview["payloads"], json!({}), "{preview}");
}

/// A status that maps to INERT would deploy nothing: an empty preview.
#[test]
fn a_dry_run_of_an_inert_status_has_an_empty_plan() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::write(
        &path,
        text.replace("    status: STAGING", "    status: DESIGN"),
    )
    .unwrap();
    let preview = call(
        &server(&ws),
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel"}),
    );
    assert_eq!(preview["action"], "dry-run", "{preview}");
    assert_eq!(preview["status"], "DESIGN", "{preview}");
    assert_eq!(preview["would_deploy"], false, "{preview}");
    assert!(preview["message"].as_str().unwrap().contains("INERT"));
    assert_eq!(preview["plan"], json!({}), "{preview}");
    assert_eq!(preview["payloads"], json!({}), "{preview}");
}

// Objects the `graph` tests add to the corpus: a chain, and one gap of each kind.
const LATER_THREAT: &str = "00000000-0000-4000-8001-0000000000a2";
const ORPHAN_THREAT: &str = "00000000-0000-4000-8001-0000000000a3";
const IDLE_OBJECTIVE: &str = "00000000-0000-4000-8002-0000000000a2";
const SIGNAL_RULE: &str = "00000000-0000-4000-8003-0000000000a2";

fn meta(uuid: &str, schema: &str) -> String {
    format!(
        "metadata:\n  uuid: {uuid}\n  schema: {schema}\n  version: 1\n  created: 2026-01-01\n  \
         modified: 2026-01-02\n  tlp: clear\n"
    )
}

fn graph_threat(uuid: &str, name: &str) -> String {
    format!(
        "name: {name}\ncriticality: High\n\n{}\nthreat:\n  description: Graph test threat.\n  \
         severity: Substantial incident\n  viability: Likely\n  mitre_attack:\n    - T1003\n",
        meta(uuid, "threat::1.0")
    )
}

/// The corpus, its threat now preceding `LATER_THREAT`, which only
/// `IDLE_OBJECTIVE` covers; `ORPHAN_THREAT`, which no objective covers; and
/// `SIGNAL_RULE`, the only rule in production, whose `detection_model` is
/// the corpus objective's signal.
fn graph_corpus(root: &Path) -> PathBuf {
    let ws = corpus(root);
    let objects = ws.join("objects");
    let threat = objects.join("threats/threat-0001-simulated-actor.yaml");
    let mut text = std::fs::read_to_string(&threat).unwrap();
    text.push_str(&format!(
        "  chaining:\n    - vector: {LATER_THREAT}\n      relation: sequence::precedes\n"
    ));
    std::fs::write(&threat, text).unwrap();
    std::fs::write(
        objects.join("threats/threat-a2.yaml"),
        graph_threat(LATER_THREAT, "Credential dumping after the intrusion"),
    )
    .unwrap();
    std::fs::write(
        objects.join("threats/threat-a3.yaml"),
        graph_threat(ORPHAN_THREAT, "Threat no objective covers"),
    )
    .unwrap();
    std::fs::write(
        objects.join("objectives/objective-a2.yaml"),
        format!(
            "name: Objective without rules\n\n{}\nobjective:\n  priority: High\n  type: Threat\n  \
             description: Idle.\n  threats:\n    - {LATER_THREAT}\n",
            meta(IDLE_OBJECTIVE, "objective::1.0")
        ),
    )
    .unwrap();
    std::fs::write(
        objects.join("rules/rule-a2.yaml"),
        format!(
            "name: Rule on a signal\n\n{}\ndescription: Signal rule.\nseverity: High\n\
             detection_model: {SIGNAL}\nconfigurations:\n  splunk:\n    enabled: true\n    \
             name: Rule on a signal\n    status: PRODUCTION\n",
            meta(SIGNAL_RULE, "rule::1.0")
        ),
    )
    .unwrap();
    ws
}

fn gap_uuids(summary: &Value, key: &str) -> Vec<String> {
    summary[key]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{key}: {summary}"))
        .iter()
        .map(|item| item["uuid"].as_str().unwrap().to_owned())
        .collect()
}

/// `graph` counts the catalogue and names each kind of gap; a rule on a
/// signal counts for the signal's objective.
#[test]
fn graph_names_every_kind_of_gap() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = graph_corpus(scratch.path());
    let server = server(&ws);
    let summary = call(&server, "graph", json!({}));
    assert_eq!(
        call(&server, "graph", json!({"detail": "summary"})),
        summary
    );
    assert_eq!(summary["counts"]["threats"], 3, "{summary}");
    assert_eq!(summary["counts"]["objectives"], 2, "{summary}");
    assert_eq!(summary["counts"]["rules"], 11, "{summary}");
    assert_eq!(summary["counts"]["chained_threats"], 2, "{summary}");
    assert_eq!(summary["counts"]["actors"], 1, "{summary}");
    // No deployment.toml: the bundled lifecycle releases PRODUCTION.
    assert_eq!(summary["release_statuses"], json!(["PRODUCTION"]));
    assert_eq!(
        gap_uuids(&summary, "threats_without_objectives"),
        [ORPHAN_THREAT]
    );
    assert_eq!(gap_uuids(&summary, "threats_without_rules"), [LATER_THREAT]);
    assert_eq!(
        gap_uuids(&summary, "objectives_without_rules"),
        [IDLE_OBJECTIVE]
    );
    // Every corpus rule is STAGING: only the signal's rule puts the corpus
    // threat in production, through the signal's objective.
    assert!(
        gap_uuids(&summary, "threats_without_production_rules").is_empty(),
        "{summary}"
    );
    assert_eq!(
        summary["rule_blocks_by_platform"]["splunk"]["PRODUCTION"],
        1
    );
    assert_eq!(summary["rule_blocks_by_status"]["PRODUCTION"], 1);
    let orphan = &summary["threats_without_objectives"]["items"][0];
    assert_eq!(orphan["title"], "Threat no objective covers", "{orphan}");
    assert_eq!(orphan["type"], "threat", "{orphan}");
}

/// A `deployment.toml` of the given `(name, strategy)` statuses, in order,
/// each with the description the model requires.
fn deployment(statuses: &[(&str, &str)]) -> String {
    use std::fmt::Write as _;
    let mut text = String::new();
    for (name, strategy) in statuses {
        let _ = write!(
            text,
            "[[statuses]]\nname = \"{name}\"\ndescription = \"{name} é😀\"\n\
             strategy = \"{strategy}\"\n\n"
        );
    }
    text
}

/// In production means a status `deployment.toml` maps to `RELEASE`, not
/// the name `PRODUCTION`.
#[test]
fn graph_reads_production_from_the_release_statuses() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = graph_corpus(scratch.path());
    std::fs::write(
        ws.join(".opentide/configurations/deployment.toml"),
        deployment(&[
            ("STAGING", "PREVIEW"),
            ("PRODUCTION", "PREVIEW"),
            ("LIVE", "RELEASE"),
            ("GONE", "DELETION"),
        ]),
    )
    .unwrap();
    let summary = call(&server(&ws), "graph", json!({}));
    assert_eq!(summary["release_statuses"], json!(["LIVE"]), "{summary}");
    assert_eq!(
        gap_uuids(&summary, "threats_without_production_rules"),
        [THREAT]
    );
}

/// A status mapped to `UNIVERSAL` is in production too: a release run
/// deploys it.
#[test]
fn graph_counts_a_universal_status_as_production() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = graph_corpus(scratch.path());
    std::fs::write(
        ws.join(".opentide/configurations/deployment.toml"),
        deployment(&[
            ("STAGING", "PREVIEW"),
            ("LIVE", "RELEASE"),
            ("ALWAYS", "UNIVERSAL"),
        ]),
    )
    .unwrap();
    let rule = ws.join("objects/rules/rule-a2.yaml");
    let text = std::fs::read_to_string(&rule).unwrap();
    std::fs::write(&rule, text.replace("status: PRODUCTION", "status: ALWAYS")).unwrap();
    let summary = call(&server(&ws), "graph", json!({}));
    assert_eq!(
        summary["release_statuses"],
        json!(["LIVE", "ALWAYS"]),
        "{summary}"
    );
    assert!(
        gap_uuids(&summary, "threats_without_production_rules").is_empty(),
        "{summary}"
    );
}

/// A `deployment.toml` that does not match its model fails the call, as
/// data, with why, as `deploy_rule` does: nothing deploys under it, so
/// nothing is counted as in production.
#[test]
fn graph_fails_on_an_invalid_deployment_configuration() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = graph_corpus(scratch.path());
    std::fs::write(
        ws.join(".opentide/configurations/deployment.toml"),
        format!(
            "unknown_key = 1\n\n{}",
            deployment(&[("STAGING", "PREVIEW"), ("PRODUCTION", "RELEASE")])
        ),
    )
    .unwrap();
    let server = server(&ws);
    let Answer::Result(result) = server.call("graph", &arguments(json!({}))) else {
        panic!("not a result");
    };
    assert_eq!(result["isError"], true, "{result}");
    let text = result["content"][0]["text"].as_str().unwrap();
    assert!(
        text.starts_with("Error executing tool graph: deployment.toml is invalid: "),
        "{text}"
    );
    assert!(text.contains("unknown_key"), "{text}");
    // deploy_rule refuses the same workspace with the same reason.
    let Answer::Result(deploy) = server.call(
        "deploy_rule",
        &arguments(json!({"uuid": SIGNAL_RULE, "platform": "splunk", "dry_run": true})),
    ) else {
        panic!("not a result");
    };
    assert_eq!(deploy["isError"], true, "{deploy}");
    let reason = text.trim_start_matches("Error executing tool graph: ");
    assert!(
        deploy["content"][0]["text"]
            .as_str()
            .unwrap()
            .ends_with(reason),
        "{deploy}"
    );
}

/// `chained_threats` counts only threats of the catalogue: a vector naming
/// a missing object, or an object of another kind, adds nothing.
#[test]
fn graph_counts_only_known_threats_as_chained() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = graph_corpus(scratch.path());
    let orphan = ws.join("objects/threats/threat-a3.yaml");
    let mut text = std::fs::read_to_string(&orphan).unwrap();
    text.push_str(&format!(
        "  chaining:\n    - vector: 00000000-0000-4000-8001-0000000000ff\n      \
         relation: sequence::precedes\n    - vector: {IDLE_OBJECTIVE}\n      \
         relation: sequence::precedes\n"
    ));
    std::fs::write(&orphan, text).unwrap();
    let summary = call(&server(&ws), "graph", json!({}));
    assert_eq!(summary["counts"]["chained_threats"], 2, "{summary}");
}

/// Each gap lists at most 25 objects and counts them all.
#[test]
fn graph_caps_each_gap_and_counts_it_whole() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = graph_corpus(scratch.path());
    for n in 0..30 {
        let uuid = format!("00000000-0000-4000-8001-0000000001{n:02}");
        std::fs::write(
            ws.join(format!("objects/threats/orphan-{n:02}.yaml")),
            graph_threat(&uuid, &format!("Orphan {n} é😀")),
        )
        .unwrap();
    }
    let summary = call(&server(&ws), "graph", json!({}));
    let gap = &summary["threats_without_objectives"];
    assert_eq!(gap["count"], 31, "{gap}");
    assert_eq!(gap["items"].as_array().unwrap().len(), 25, "{gap}");
    // In file path order: orphan-00.yaml comes before threat-a3.yaml.
    assert_eq!(
        gap["items"][0]["uuid"], "00000000-0000-4000-8001-000000000100",
        "{gap}"
    );
    assert_eq!(
        gap["items"][24]["uuid"], "00000000-0000-4000-8001-000000000124",
        "{gap}"
    );
}

/// A `detail` the tool does not offer is a failed call, as data.
#[test]
fn graph_refuses_an_unknown_detail() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    for (bad, reason) in [
        (
            json!("full"),
            "argument detail must be one of summary, not \"full\"",
        ),
        (json!(3), "argument detail must be a string, not a number"),
    ] {
        let Answer::Result(result) = server.call("graph", &arguments(json!({"detail": bad})))
        else {
            panic!("not a result");
        };
        assert_eq!(result["isError"], true, "{bad}: {result}");
        assert_eq!(
            result["content"][0]["text"],
            format!("Error executing tool graph: {reason}")
        );
    }
}

/// What `Server::run` writes for the lines of `input`, one string a line.
fn session_output(server: Server, input: &str) -> Vec<Value> {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    let input = input.to_owned();
    let text = opentide_connectors::runtime::block_on(async move {
        let (mut client_write, server_read) = tokio::io::duplex(1 << 16);
        let (server_write, mut client_read) = tokio::io::duplex(1 << 16);
        let serving = tokio::spawn(server.run(server_read, server_write));
        let reading = tokio::spawn(async move {
            let mut bytes = Vec::new();
            let _read = client_read.read_to_end(&mut bytes).await;
            bytes
        });
        client_write.write_all(input.as_bytes()).await.unwrap();
        client_write.shutdown().await.unwrap();
        drop(client_write);
        serving.await.unwrap().unwrap();
        String::from_utf8(reading.await.unwrap()).unwrap()
    })
    .unwrap();
    text.lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

/// A stream whose every write waits `DELAY` before it lands in `out`: the
/// writer of a client that reads slowly.
struct SlowWriter {
    out: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    sleep: Option<std::pin::Pin<Box<tokio::time::Sleep>>>,
}

impl SlowWriter {
    const DELAY: std::time::Duration = std::time::Duration::from_millis(300);
}

impl tokio::io::AsyncWrite for SlowWriter {
    fn poll_write(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
        buf: &[u8],
    ) -> std::task::Poll<std::io::Result<usize>> {
        let sleep = self
            .sleep
            .get_or_insert_with(|| Box::pin(tokio::time::sleep(Self::DELAY)));
        std::task::ready!(sleep.as_mut().poll(cx));
        self.sleep = None;
        self.out.lock().unwrap().extend_from_slice(buf);
        std::task::Poll::Ready(Ok(buf.len()))
    }
    fn poll_flush(
        self: std::pin::Pin<&mut Self>,
        _: &mut std::task::Context<'_>,
    ) -> std::task::Poll<std::io::Result<()>> {
        std::task::Poll::Ready(Ok(()))
    }
    fn poll_shutdown(
        self: std::pin::Pin<&mut Self>,
        _: &mut std::task::Context<'_>,
    ) -> std::task::Poll<std::io::Result<()>> {
        std::task::Poll::Ready(Ok(()))
    }
}

/// #2974: the client's input ends right after its last request, and the
/// answer is still written before `Server::run` returns, even when the stream
/// is slow: `rmcp` closes the transport by dropping it, and the frames still
/// queued must not be left to a task the process can end before it finishes.
#[test]
fn the_last_answer_is_written_before_run_returns_when_input_ends_after_it() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let initialize = json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "t", "version": "0"}},
    });
    let ping = json!({"jsonrpc": "2.0", "id": 2, "method": "ping"});
    // The last line has no newline: the end of the input terminates it.
    let input = format!("{initialize}\n{ping}");
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let writer = SlowWriter {
        out: std::sync::Arc::clone(&out),
        sleep: None,
    };
    let server = server(&ws);
    let started = std::time::Instant::now();
    opentide_connectors::runtime::block_on(async move {
        server
            .run(std::io::Cursor::new(input.into_bytes()), writer)
            .await
    })
    .unwrap()
    .unwrap();
    let text = String::from_utf8(out.lock().unwrap().clone()).unwrap();
    let ids: Vec<Value> = text
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap()["id"].clone())
        .collect();
    assert_eq!(ids, [json!(1), json!(2)], "{text}");
    // The wait is for what is queued, not for a timeout.
    assert!(started.elapsed() < std::time::Duration::from_secs(5));
}

/// #2880: the transport answers a line that is JSON but not a request with an
/// error that has no `id`; JSON-RPC 2.0 requires the member, `null` when the
/// id cannot be named; an id that can be read is echoed.
#[test]
fn an_invalid_request_is_answered_with_an_id_member() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let initialize = json!({
        "jsonrpc": "2.0", "id": 0, "method": "initialize",
        "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "t", "version": "0"}},
    });
    let input = format!(
        "{initialize}\n{}\n{}\n{}\n{}\n{}\n",
        json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": []}),
        json!({"jsonrpc": "1.0", "id": 3, "method": "ping"}),
        json!([]),
        json!({"jsonrpc": "2.0", "id": 4, "method": "ping"}),
    );
    let out = session_output(server(&ws), &input);
    // `initialize`, three answers to what is no request, and the ping's.
    assert_eq!(out.len(), 5, "{out:?}");
    // Each request with an id that can be read is answered with it; the line
    // that is no request at all, with `null` (the member is always there).
    let ids: Vec<&Value> = out
        .iter()
        .filter(|m| m["error"]["code"] == -32600)
        .map(|m| m.as_object().unwrap().get("id").expect("no id member"))
        .collect();
    assert_eq!(ids, [&json!(2), &json!(3), &Value::Null], "{out:?}");
    // The answers of the server's own keep the id of their request.
    assert!(
        out.iter().any(|m| m["id"] == 4 && m["result"].is_object()),
        "{out:?}"
    );
}

/// The levels and messages of the events logged while a closure runs.
#[derive(Clone, Default)]
struct Events(std::sync::Arc<std::sync::Mutex<Vec<(tracing::Level, String)>>>);

impl<S: tracing::Subscriber> tracing_subscriber::Layer<S> for Events {
    fn on_event(&self, event: &tracing::Event<'_>, _: tracing_subscriber::layer::Context<'_, S>) {
        struct Message(String);
        impl tracing::field::Visit for Message {
            fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
                if field.name() == "message" {
                    self.0 = format!("{value:?}");
                }
            }
        }
        let mut message = Message(String::new());
        event.record(&mut message);
        self.0
            .lock()
            .unwrap()
            .push((*event.metadata().level(), message.0));
    }
}

/// A stream that is closed: every write is refused.
struct ClosedWriter;

impl tokio::io::AsyncWrite for ClosedWriter {
    fn poll_write(
        self: std::pin::Pin<&mut Self>,
        _: &mut std::task::Context<'_>,
        _: &[u8],
    ) -> std::task::Poll<std::io::Result<usize>> {
        std::task::Poll::Ready(Err(std::io::ErrorKind::BrokenPipe.into()))
    }
    fn poll_flush(
        self: std::pin::Pin<&mut Self>,
        _: &mut std::task::Context<'_>,
    ) -> std::task::Poll<std::io::Result<()>> {
        std::task::Poll::Ready(Ok(()))
    }
    fn poll_shutdown(
        self: std::pin::Pin<&mut Self>,
        _: &mut std::task::Context<'_>,
    ) -> std::task::Poll<std::io::Result<()>> {
        std::task::Poll::Ready(Ok(()))
    }
}

/// Frames a closed client never read are a debug note, not a warning: only a
/// client that is still there and does not read (the drain's timeout) is one.
#[test]
fn frames_a_closed_client_did_not_read_are_logged_below_warn() {
    use tracing_subscriber::layer::SubscriberExt;
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let initialize = json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "t", "version": "0"}},
    });
    let input = format!("{initialize}\n");
    let events = Events::default();
    let dispatch = tracing::Dispatch::new(tracing_subscriber::registry().with(events.clone()));
    let server = server(&ws);
    tracing::dispatcher::with_default(&dispatch, || {
        let _ = opentide_connectors::runtime::block_on(async move {
            server
                .run(std::io::Cursor::new(input.into_bytes()), ClosedWriter)
                .await
        });
    });
    let events = events.0.lock().unwrap();
    assert!(
        events
            .iter()
            .any(|(level, message)| *level == tracing::Level::DEBUG
                && message.contains("last frames were not written")),
        "{events:?}"
    );
    assert!(
        events
            .iter()
            .all(|(level, _)| *level != tracing::Level::WARN),
        "{events:?}"
    );
}

/// `backtest_rule` is advertised: a call without `live` refuses as data
/// (`usage_missing_option`, naming `live`) and reaches no tenant, and a call
/// that names no rule is a usage error.
#[test]
fn backtest_rule_is_answered_and_refuses_without_live() {
    let root = tempfile::tempdir().unwrap();
    let ws = corpus(root.path());
    let server = server(&ws);
    for arguments in [
        json!({"uuid": SENTINEL_RULE}),
        json!({"uuid": SENTINEL_RULE, "live": false}),
    ] {
        let payload = failed_call(&server, "backtest_rule", arguments.clone());
        assert_eq!(payload["code"], "usage_missing_option", "{arguments}");
        assert_eq!(payload["status"], "failed", "{arguments}");
        assert_eq!(payload["argument"], "live", "{arguments}");
    }
    let payload = failed_call(&server, "backtest_rule", json!({}));
    assert_ne!(payload["code"], "operation_unsupported", "{payload}");
    assert_eq!(payload["status"], "failed", "{payload}");
}

/// An argument of the wrong type is the call's own error, in opentide's
/// words, and the tool is still not reached.
#[test]
fn backtest_rule_refuses_a_mistyped_argument_in_opentides_words() {
    let root = tempfile::tempdir().unwrap();
    let ws = corpus(root.path());
    let server = server(&ws);
    let Answer::Result(result) = server.call(
        "backtest_rule",
        &arguments(json!({"uuid": SENTINEL_RULE, "live": "maybe"})),
    ) else {
        panic!("not a result");
    };
    assert_eq!(result["isError"], true);
    assert_eq!(
        result["content"][0]["text"],
        "Error executing tool backtest_rule: argument live must be a boolean (true or false), not \"maybe\""
    );
}

/// The fuzzer's credential (#3707): part of an objective's UUID.
const ECHOED_TOKEN: &str = "ffffffff";
/// A secret of the workspace's configuration, not of a variable.
const CONFIGURED_SECRET: &str = "config-T0ken-42";
/// An objective that is not in the corpus, which holds [`ECHOED_TOKEN`].
const ECHOED_UUID: &str = "00000000-0000-4000-8003-ffffffffffff";
/// [`ECHOED_UUID`] masked: its twelve `f`s overlap one another as
/// eight-byte windows, and are masked as one.
const ECHOED_MASKED: &str = "00000000-0000-4000-8003-***";

/// The corpus with [`CONFIGURED_SECRET`] as Elastic's `api_key`, and a server
/// on it given `token` as `OPENTIDE_API_TOKEN`.
fn holding(root: &Path, token: Option<&str>) -> Server {
    let ws = corpus(root);
    let elastic = ws.join(".opentide/configurations/platforms/elastic.toml");
    let configuration = std::fs::read_to_string(&elastic).unwrap();
    assert!(configuration.contains("api_key = \"$ELASTIC_API_KEY\""));
    let configured =
        configuration.replace("\"$ELASTIC_API_KEY\"", &format!("\"{CONFIGURED_SECRET}\""));
    std::fs::write(&elastic, configured).unwrap();
    let shown = ws.to_string_lossy().into_owned();
    let mut pairs = vec![
        ("OPENTIDE_REPO_ROOT".to_owned(), shown.clone()),
        ("OPENTIDE_TIDE_WORKSPACE".to_owned(), shown),
    ];
    pairs.extend(token.map(|token| ("OPENTIDE_API_TOKEN".to_owned(), token.to_owned())));
    Server::new(Env::from_pairs(pairs), Some(ws), None, "1.0.0", None)
}

/// #3707: an answer repeats what the client sent (an unknown UUID, the URI it
/// read, its percent escapes decoded). Where that holds the value of a
/// credential the server holds, from its variables or its workspace's
/// configuration, the answer masks it and keeps the rest; a server that holds
/// no such value answers the same read unmasked.
#[test]
fn an_answer_does_not_echo_a_credential_the_server_holds() {
    let scratch = tempfile::tempdir().unwrap();
    let server = holding(&scratch.path().join("a"), Some(ECHOED_TOKEN));
    // The read of the issue: the URI and the error both held it.
    let uri = format!("opentide://objectives/{ECHOED_UUID}");
    let Answer::Result(read) = server.read(&uri) else {
        panic!("{uri}: not a result");
    };
    assert!(!read.to_string().contains(ECHOED_TOKEN), "{read}");
    let item = &read["contents"][0];
    assert_eq!(
        item["uri"],
        format!("opentide://objectives/{ECHOED_MASKED}")
    );
    let document: Value = serde_json::from_str(item["text"].as_str().unwrap()).unwrap();
    assert_eq!(
        document,
        json!({"error": format!("Objective {ECHOED_MASKED} not found")})
    );
    // Percent escapes: the request does not hold the credential, the answer
    // that decodes them does.
    let Answer::Result(escaped) = server.read("opentide://objectives/%66%66%66%66%66%66%66%66")
    else {
        panic!("not a result");
    };
    let document: Value =
        serde_json::from_str(escaped["contents"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(document, json!({"error": "Objective *** not found"}));
    // An error answer, and a tool's: masked too.
    let Answer::Error(unknown) = server.read(&format!("opentide://nowhere/{ECHOED_TOKEN}")) else {
        panic!("an unknown resource is an error");
    };
    assert_eq!(
        unknown,
        json!({"code": -32602, "message": "Unknown resource: opentide://nowhere/***", "data": {"uri": "opentide://nowhere/***"}})
    );
    let Answer::Result(called) =
        server.call("get_chaining", &arguments(json!({"uuid": ECHOED_UUID})))
    else {
        panic!("a call answers a result");
    };
    let text = called.to_string();
    assert!(
        !text.contains(ECHOED_TOKEN) && text.contains(ECHOED_MASKED),
        "{text}"
    );
    // A secret of the workspace's configuration, not of a variable.
    let Answer::Result(read) = server.read(&format!("opentide://objectives/{CONFIGURED_SECRET}"))
    else {
        panic!("not a result");
    };
    assert!(!read.to_string().contains(CONFIGURED_SECRET), "{read}");
    assert_eq!(read["contents"][0]["uri"], "opentide://objectives/***");

    // Without the credential, the same read names the UUID it was asked for.
    let Answer::Result(read) = holding(&scratch.path().join("b"), None).read(&uri) else {
        panic!("not a result");
    };
    assert_eq!(read["contents"][0]["uri"], uri);
    assert!(
        read.to_string()
            .contains(&format!("Objective {ECHOED_UUID} not found")),
        "{read}"
    );
}

/// #3707 on the wire: the answers rmcp's handlers write are masked as the
/// in-process ones are, a resource's error included.
#[test]
fn an_answer_on_the_wire_does_not_echo_a_credential_the_server_holds() {
    let scratch = tempfile::tempdir().unwrap();
    let server = holding(scratch.path(), Some(ECHOED_TOKEN));
    let initialize = json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "t", "version": "0"}},
    });
    let input = format!(
        "{initialize}\n{}\n{}\n{}\n{}\n",
        json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "resources/read", "params": {"uri": format!("opentide://objectives/{ECHOED_UUID}")}}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "resources/read", "params": {"uri": format!("opentide://nowhere/{ECHOED_TOKEN}")}}),
        json!({"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "get_chaining", "arguments": {"uuid": ECHOED_UUID}}}),
    );
    let out = session_output(server, &input);
    // Answered as each is done, not in order: each by its id.
    assert_eq!(out.len(), 4, "{out:?}");
    let answer = |id: u64| {
        out.iter()
            .find(|message| message["id"] == id)
            .unwrap_or_else(|| panic!("{id} unanswered: {out:?}"))
    };
    for id in 2..=4 {
        let text = answer(id).to_string();
        assert!(
            !text.contains(ECHOED_TOKEN) && text.contains("***"),
            "{text}"
        );
    }
    assert_eq!(
        answer(2)["result"]["contents"][0]["uri"],
        format!("opentide://objectives/{ECHOED_MASKED}")
    );
    assert_eq!(
        answer(3)["error"]["message"],
        "Unknown resource: opentide://nowhere/***"
    );
    let called = answer(4)["result"].to_string();
    assert!(called.contains(ECHOED_MASKED), "{called}");
}

/// The `uri` of the item a read of `opentide://objectives/<id>` answers.
fn objective_uri(server: &Server, id: &str) -> Value {
    let uri = format!("opentide://objectives/{id}");
    let Answer::Result(read) = server.read(&uri) else {
        panic!("{uri}: not a result");
    };
    read["contents"][0]["uri"].clone()
}

/// #3901: the server reads the secrets again for each answer, so a secret a
/// platform file gains after the server started is masked from the next
/// answer on, and so is a secret of `sharing.toml`.
#[test]
fn a_secret_the_workspace_gains_while_the_server_runs_is_masked() {
    const ADDED: &str = "added-Gr4phlog-key";
    const SHARED: &str = "Sh4ring-misp-key";
    let scratch = tempfile::tempdir().unwrap();
    let server = holding(scratch.path(), None);
    let ws = scratch.path().join("ws");
    // Before the file holds it, the read names it as it was asked.
    assert_eq!(
        objective_uri(&server, ADDED),
        format!("opentide://objectives/{ADDED}")
    );
    std::fs::write(
        ws.join(".opentide/configurations/platforms/graylog.toml"),
        format!(
            "[platform]\nenabled = false\n\n[[tenants]]\nname = \"lab\"\n[tenants.setup]\n\
             api_token = \"{ADDED}\"\n"
        ),
    )
    .unwrap();
    assert_eq!(objective_uri(&server, ADDED), "opentide://objectives/***");
    // A destination's secret in `sharing.toml`.
    assert_eq!(
        objective_uri(&server, SHARED),
        format!("opentide://objectives/{SHARED}")
    );
    std::fs::write(
        ws.join(".opentide/configurations/sharing.toml"),
        format!("[misp]\nname = \"misp-main\"\napi_key = \"{SHARED}\"\n"),
    )
    .unwrap();
    assert_eq!(objective_uri(&server, SHARED), "opentide://objectives/***");
    let Answer::Result(called) = server.call("get_chaining", &arguments(json!({"uuid": SHARED})))
    else {
        panic!("a call answers a result");
    };
    let text = called.to_string();
    assert!(!text.contains(SHARED) && text.contains("***"), "{text}");
}

/// #3901: a tool's error that repeats a refused argument masks a secret the
/// argument held, and keeps the rest of the error.
#[test]
fn a_refused_argument_that_holds_a_secret_is_masked_in_the_error() {
    let scratch = tempfile::tempdir().unwrap();
    let server = holding(scratch.path(), None);
    let Answer::Result(result) = server.call(
        "backtest_rule",
        &arguments(json!({"uuid": SENTINEL_RULE, "live": CONFIGURED_SECRET})),
    ) else {
        panic!("not a result");
    };
    assert_eq!(result["isError"], true);
    assert_eq!(
        result["content"][0]["text"],
        "Error executing tool backtest_rule: argument live must be a boolean (true or false), not \"***\""
    );
}

/// #3901: `auth = "client_secret"` chooses how an Entra tenant signs in; it
/// is no credential, so the setup error that names the client secret's key
/// reads it in clear.
#[test]
fn a_setup_error_keeps_the_word_its_auth_choice_is() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let config = ws.join(".opentide/configurations/platforms/sentinel.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str(
        "\n[[tenants]]\nname = \"lab\"\n[tenants.setup]\nauth = \"client_secret\"\n\
         resource_group = \"rg\"\nworkspace_name = \"soc\"\n\
         workspace_id = \"11111111-2222-4333-8444-555555555555\"\n\
         azure_tenant_id = \"t\"\nazure_subscription_id = \"s\"\nazure_client_id = \"c\"\n\
         azure_client_secret = \"$OPENTIDE_TEST_UNSET_SECRET\"\n",
    );
    std::fs::write(&config, text).unwrap();
    let failed = failed_call(
        &server(&ws),
        "deploy_rule",
        json!({"uuid": SENTINEL_RULE, "platform": "sentinel", "dry_run": false}),
    );
    assert_eq!(
        failed["message"],
        "sentinel tenant 'lab' setup: azure_client_secret names the environment variable \
         OPENTIDE_TEST_UNSET_SECRET, which is unset",
        "{failed}"
    );
}

/// `explain_query` (#4524) answers a query's module, and a rule's with its alert
/// level; what has none is a failed call that says why.
#[test]
fn explain_query_answers_a_query_and_a_rule() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let server = server(&ws);
    let query = call(
        &server,
        "explain_query",
        json!({"query": "SigninLogs | take 5", "platform": "sentinel"}),
    );
    assert_eq!(query["rule"], Value::Null, "{query}");
    assert_eq!(query["queries"][0]["module"]["mir"], "1.0", "{query}");
    let rule = call(&server, "explain_query", json!({"rule": SENTINEL_RULE}));
    assert_eq!(rule["rule"]["uuid"], SENTINEL_RULE, "{rule}");
    assert!(
        rule["queries"][0]["module"]["alert"]["schedule"].is_object(),
        "{rule}"
    );
    // A query that begins with a dash is a query, and not an option.
    let dashed = failed_call(
        &server,
        "explain_query",
        json!({"query": "--tenant x", "platform": "sentinel"}),
    );
    let said = dashed["message"].as_str().unwrap();
    assert!(said.contains("does not parse"), "{dashed}");
    for args in [
        json!({}),
        json!({"query": "SigninLogs"}),
        json!({"query": "SigninLogs", "rule": SENTINEL_RULE}),
        json!({"rule": "00000000-0000-4000-8003-ffffffffffff"}),
    ] {
        let refused = failed_call(&server, "explain_query", args);
        assert_eq!(refused["status"], "failed", "{refused}");
    }
    // `-` is the command line's stdin, which here is the protocol's.
    let Answer::Result(stdin) = server.call(
        "explain_query",
        &arguments(json!({"query": "-", "platform": "sentinel"})),
    ) else {
        panic!("not a result");
    };
    assert_eq!(stdin["isError"], true, "{stdin}");
}

/// The index says which object files it could not take, and why: one that
/// does not parse, one that repeats a UUID, one inside another's folder.
#[test]
fn the_index_lists_the_files_it_did_not_take() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let rules = ws.join("objects/rules");
    std::fs::write(rules.join("broken.yaml"), "name: [unclosed\n").unwrap();
    let copy = rules.join("zz-copy.yaml");
    std::fs::copy(rules.join("rule-0001-sentinel-kql.yaml"), &copy).unwrap();
    std::fs::create_dir_all(rules.join("folder")).unwrap();
    std::fs::write(
        rules.join("folder.yaml"),
        "name: F\nmetadata: {uuid: 00000000-0000-4000-8003-0000000000f1, schema: rule::1.0}\n",
    )
    .unwrap();
    std::fs::write(
        rules.join("folder/inner.yaml"),
        "name: I\nmetadata: {uuid: 00000000-0000-4000-8003-0000000000f2, schema: rule::1.0}\n",
    )
    .unwrap();
    let index = read(&server(&ws), "opentide://index");
    let ends = |value: &Value, end: &str| Path::new(value.as_str().unwrap()).ends_with(end);

    let parse = &index["parse_errors"][0];
    assert!(ends(&parse["path"], "objects/rules/broken.yaml"), "{parse}");
    assert_eq!(parse["object_type"], "rule");
    assert_eq!(parse["code"], "yaml_parse");
    assert!(!parse["error"].as_str().unwrap().is_empty());

    let duplicate = &index["duplicate_files"][0];
    assert!(
        ends(&duplicate["path"], "rule-0001-sentinel-kql.yaml"),
        "{duplicate}"
    );
    assert_eq!(duplicate["object_type"], "rule");
    assert_eq!(duplicate["uuid"], SENTINEL_RULE);
    assert_eq!(
        duplicate["message"],
        format!("UUID {SENTINEL_RULE} is also used by objects/rules/zz-copy.yaml")
    );

    let nested = &index["nested_object_files"][0];
    assert!(ends(&nested["path"], "folder/inner.yaml"), "{nested}");
    assert!(ends(&nested["folder"], "objects/rules"), "{nested}");
    assert_eq!(nested["object_type"], "rule");
}

/// A schema `paths.toml` names under its own file is served by the key it is
/// listed under; a platform file without its `[platform]` table adds no
/// block template.
#[test]
fn configured_schema_files_and_platform_templates_are_served() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    std::fs::write(
        ws.join(".opentide/configurations/paths.toml"),
        "[artifacts.schemas]\nthreat = \"house-style.json\"\n\
         [paths.exports]\nroot = \"out\"\n",
    )
    .unwrap();
    std::fs::write(
        ws.join(".opentide/configurations/platforms/datadog.toml"),
        "platform = \"off\"\n",
    )
    .unwrap();
    std::fs::create_dir_all(ws.join(".opentide/schemas")).unwrap();
    std::fs::write(
        ws.join(".opentide/schemas/house-style.json"),
        r#"{"title": "House"}"#,
    )
    .unwrap();
    let server = server(&ws);
    assert_eq!(
        read(&server, "opentide://schemas/threat"),
        json!({"title": "House"})
    );
    let systems = read(&server, "opentide://templates/systems");
    assert!(systems["sentinel"].is_string(), "{systems}");
    assert!(systems.get("datadog").is_none(), "{systems}");
    let exports = read(&server, "opentide://index")["paths"]["tide"]["exports"].clone();
    assert!(
        Path::new(exports.as_str().unwrap()).ends_with("ws/out"),
        "{exports}"
    );
}

/// The object vocabularies hold each named object, with its values as they
/// are written, and each complete signal of an objective.
#[test]
fn an_object_vocabulary_keeps_named_objects_and_complete_signals() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    std::fs::write(
        ws.join("objects/threats/odd.yaml"),
        "name: Odd\nmetadata: {uuid: 00000000-0000-4000-8001-0000000000aa, schema: threat::1.0, \
         tlp: 3}\nactor:\n  aliases: [Fox, Owl]\nthreat: none\n",
    )
    .unwrap();
    std::fs::write(
        ws.join("objects/threats/nameless.yaml"),
        "metadata: {uuid: 00000000-0000-4000-8001-0000000000ab, schema: threat::1.0}\n",
    )
    .unwrap();
    std::fs::write(
        ws.join("objects/objectives/signals.yaml"),
        "name: Signals\nmetadata: {uuid: 00000000-0000-4000-8002-0000000000aa, schema: \
         objective::1.0}\nobjective:\n  priority: 2\n  signals:\n    - {name: no uuid}\n    \
         - {uuid: 00000000-0000-4000-8099-0000000000a1, name: ''}\n    \
         - {uuid: '', name: no id}\n    \
         - {uuid: 00000000-0000-4000-8099-0000000000a2, name: Whole}\n",
    )
    .unwrap();
    let server = server(&ws);
    let threats = read(&server, "opentide://vocabularies/threat")["entries"].clone();
    let odd = &threats["00000000-0000-4000-8001-0000000000aa"];
    assert_eq!(odd["extra"]["tlp"], 3, "{odd}");
    assert_eq!(odd["extra"]["aliases"], json!(["Fox", "Owl"]), "{odd}");
    assert_eq!(odd["description"], "", "{odd}");
    // The index lists the vocabulary's entry itself, before it is typed.
    let listed = &read(&server, "opentide://index")["vocabs"]["threat"]["entries"]["00000000-0000-4000-8001-0000000000aa"];
    assert_eq!(listed["description"], "", "{listed}");
    assert!(
        threats
            .get("00000000-0000-4000-8001-0000000000ab")
            .is_none(),
        "{threats}"
    );
    let entries = read(&server, "opentide://vocabularies/objective")["entries"].clone();
    let mut signals: Vec<&str> = entries
        .as_object()
        .unwrap()
        .values()
        .filter_map(|entry| entry["name"].as_str())
        .filter(|name| name.starts_with("Signals::"))
        .collect();
    signals.sort_unstable();
    assert_eq!(signals, ["Signals::Whole"]);
    assert_eq!(
        entries["00000000-0000-4000-8002-0000000000aa"]["extra"]["priority"], 2,
        "{entries}"
    );
}

/// `deployment_status` gives what the state file records per platform, the
/// block's tenants, and a note where a platform keeps no state.
#[test]
fn deployment_status_reports_recorded_ids_tenants_and_platforms_without_state() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    let text = text.replacen(
        "configurations:\n  sentinel:\n",
        "configurations:\n  harfanglab:\n    sigma: {condition: x}\n  graylog:\n    \
         tenants: [lab]\n  sentinel:\n",
        1,
    );
    std::fs::write(&path, text).unwrap();
    let states = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    let shard = states.join(format!("{SENTINEL_RULE}.json"));
    std::fs::write(
        &shard,
        format!(
            r#"{{"object_uuid": "{SENTINEL_RULE}", "platforms": {{"graylog": {{"lab": "65f0c0ffee0123456789abcd"}},
                "sentinel_one": {{"a": "1111111111111111111", "b": "2222222222222222222"}}}}, "schema": "deployment.state::1.0"}}"#
        ),
    )
    .unwrap();
    let server = server(&ws);
    let report = call(&server, "deployment_status", json!({"uuid": SENTINEL_RULE}));
    assert_eq!(
        report["platforms"]["graylog"],
        json!({"deployed": true, "rule_id": "65f0c0ffee0123456789abcd", "external_ids": {"lab": "65f0c0ffee0123456789abcd"},
               "tenants": ["lab"]}),
        "{report}"
    );
    // Recorded for a platform the rule has no block for: two tenants, so no
    // one rule id.
    assert_eq!(
        report["platforms"]["sentinel_one"],
        json!({"deployed": true, "rule_id": null, "external_ids": {"a": "1111111111111111111", "b": "2222222222222222222"},
               "tenants": []}),
        "{report}"
    );
    let sigma = &report["platforms"]["harfanglab"];
    assert_eq!(sigma["deployed"], false, "{sigma}");
    assert!(
        sigma["note"]
            .as_str()
            .unwrap()
            .starts_with("opentide records no deployment state for harfanglab: "),
        "{sigma}"
    );
    assert!(report.get("state_error").is_none(), "{report}");

    // A state file that cannot be read is reported beside the blocks.
    std::fs::write(&shard, "{not json").unwrap();
    let broken = call(&server, "deployment_status", json!({"uuid": SENTINEL_RULE}));
    assert_eq!(
        broken["state_error"]["code"], "deployment_state_shape",
        "{broken}"
    );
    assert!(
        broken["state_error"]["message"]
            .as_str()
            .unwrap()
            .contains(SENTINEL_RULE),
        "{broken}"
    );
    assert_eq!(broken["platforms"]["graylog"]["rule_id"], Value::Null);

    let unknown = call(
        &server,
        "deployment_status",
        json!({"uuid": "00000000-0000-4000-8003-00000000ffff"}),
    );
    assert_eq!(
        unknown,
        json!({"platforms": {}, "uuid": "00000000-0000-4000-8003-00000000ffff",
               "found": false})
    );
}

/// A valid rule's next steps preview a deploy only for a block that some
/// strategy deploys.
#[test]
fn a_valid_rule_offers_no_deploy_preview_for_a_block_nothing_deploys() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    let block = "    name: Sentinel KQL Rule\n    status: STAGING\n";
    assert!(text.contains(block), "{text}");
    let server = server(&ws);
    let previews = |server: &Server| {
        let report = call(server, "validate_rule", json!({"uuid": SENTINEL_RULE}));
        assert_eq!(report["valid"], true, "{report}");
        report["next_actions"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|action| action["tool"] == "deploy_rule")
            .count()
    };
    assert_eq!(previews(&server), 1);
    std::fs::write(
        &path,
        text.replace(block, "    name: Sentinel KQL Rule\n    status: DESIGN\n"),
    )
    .unwrap();
    assert_eq!(previews(&server), 0);
    // A rule with no platform block at all is valid, and has none to preview.
    let (bare, _) = text.split_once("configurations:\n").unwrap();
    std::fs::write(&path, bare).unwrap();
    assert_eq!(previews(&server), 0);
}

/// The context of a tool call made directly, in `cwd`.
fn tool_context<'a>(
    env: &'a Env,
    cwd: Option<&'a Path>,
    repo: Option<&'a str>,
) -> super::tools::Context<'a> {
    super::tools::Context {
        env,
        cwd,
        repo,
        version: "1.0.0",
        workspace_problem: None,
        interrupt: None,
    }
}

#[test]
fn a_deploy_of_no_rule_or_of_a_rule_without_a_block_says_so() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    std::fs::write(
        ws.join("objects/rules/bare.yaml"),
        "name: Bare\nmetadata: {uuid: 00000000-0000-4000-8003-0000000000ba, schema: rule::1.0}\n",
    )
    .unwrap();
    let server = server(&ws);
    let missing = "00000000-0000-4000-8003-00000000ffff";
    let refused = failed_call(&server, "deploy_rule", json!({"uuid": missing}));
    assert_eq!(
        refused,
        json!({"action": "error", "tenant": null, "rule_id": missing, "status": "not_found",
               "dry_run": true})
    );
    let bare = failed_call(
        &server,
        "deploy_rule",
        json!({"uuid": "00000000-0000-4000-8003-0000000000ba"}),
    );
    assert_eq!(
        bare["message"], "The rule has no platform block to deploy; pass platform",
        "{bare}"
    );
    assert_eq!(bare["platforms"], json!([]), "{bare}");
}

/// The dry run runs `deploy --dry-run` on the repository `--repo` names,
/// whatever the working directory; one that stops before its plan is a
/// failure that says so.
#[test]
fn a_dry_run_reads_the_named_repository_and_one_without_a_plan_fails() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let repo = ws.to_string_lossy().into_owned();
    let env = Env::default();
    let context = tool_context(&env, None, Some(&repo));
    let preview =
        super::deploy::deploy_rule(SENTINEL_RULE, Some("sentinel"), true, &context).unwrap();
    assert_eq!(
        preview.get("would_deploy"),
        Some(&crate::json::Json::Bool(true))
    );

    let interrupt = crate::app::Interrupt::default();
    interrupt.request();
    let stopped = super::tools::Context {
        interrupt: Some(&interrupt),
        ..context
    };
    let answer =
        super::deploy::deploy_rule(SENTINEL_RULE, Some("sentinel"), true, &stopped).unwrap();
    assert_eq!(
        answer.to_compact(),
        format!(
            r#"{{"action":"error","tenant":null,"rule_id":"{SENTINEL_RULE}","status":"failed","dry_run":true,"platform":"sentinel","message":"The dry run produced no plan (exit code 130)","error":"dry_run_failed"}}"#
        )
    );
}

/// A real deploy that ran to its end answers `deploy` with the command's own
/// message: here the removal of a rule the tenant no longer holds.
#[test]
fn a_real_deploy_that_succeeds_answers_with_its_message() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let tenant = runtime.block_on(wiremock::MockServer::start());
    for (method, status) in [("DELETE", 200), ("GET", 404)] {
        runtime.block_on(
            wiremock::Mock::given(wiremock::matchers::method(method))
                .respond_with(wiremock::ResponseTemplate::new(status).set_body_json(json!({})))
                .mount(&tenant),
        );
    }
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let config = ws.join(".opentide/configurations/platforms/elastic.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    let url = tenant.uri();
    text.push_str(&format!(
        "\n[[tenants]]\nname = \"lab\"\n[tenants.setup]\nurl = \"{url}\"\n\
         elasticsearch_url = \"{url}\"\napi_key = \"k\"\n"
    ));
    std::fs::write(&config, text).unwrap();
    let path = ws.join("objects/rules/rule-0009-elastic-kql.yaml");
    let rule = std::fs::read_to_string(&path).unwrap();
    std::fs::write(
        &path,
        rule.replace("    status: STAGING", "    status: REMOVED"),
    )
    .unwrap();
    let uuid = "00000000-0000-4000-8003-000000000009";
    let done = call(
        &server(&ws),
        "deploy_rule",
        json!({"uuid": uuid, "platform": "elastic", "dry_run": false}),
    );
    let message = done["message"].as_str().unwrap().to_owned();
    assert!(
        message.starts_with("Applied 1 rule to 1 tenant · 1 deleted · 0 failed"),
        "{done}"
    );
    assert_eq!(
        done,
        json!({"action": "deploy", "tenant": null, "rule_id": uuid, "status": "REMOVED",
               "dry_run": false, "platform": "elastic", "message": message})
    );
}

/// Without `live`, `run_query` sends nothing and shows the call that would,
/// with every choice the agent made.
#[test]
fn run_query_without_live_keeps_every_choice_in_the_call_it_shows() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let refused = failed_call(
        &server(&ws),
        "run_query",
        json!({"query": "", "platform": "elastic", "rule": "r-1",
               "language": "kuery", "index": "logs-a, logs-b"}),
    );
    let step = &refused["next_actions"][0];
    assert_eq!(
        step["arguments"],
        json!({"query": "", "platform": "elastic", "live": true,
               "rule": "r-1", "language": "kuery", "index": "logs-a, logs-b"}),
        "{refused}"
    );
    // The rule names the query: no text is added after the options.
    assert_eq!(
        step["command"],
        "opentide --json query --platform elastic --rule r-1 --language kuery \
         --index logs-a --index logs-b",
        "{refused}"
    );
}

/// A live call runs on the repository `--repo` names, not on the folder the
/// server started in.
#[test]
fn a_live_query_reads_the_named_repository() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    let elsewhere = scratch.path().join("elsewhere");
    std::fs::create_dir_all(&elsewhere).unwrap();
    let server = Server::new(
        Env::from_pairs(Vec::<(String, String)>::new()),
        Some(elsewhere),
        Some(ws.to_string_lossy().into_owned()),
        "1.0.0",
        None,
    );
    let answer = failed_call(
        &server,
        "run_query",
        json!({"query": "host.name: pc", "platform": "elastic", "live": true}),
    );
    assert_eq!(answer["tenants"], json!(["staging"]), "{answer}");
}

/// The offline check needs no workspace: none found, or one whose
/// configuration is refused for another reason than a parse error, still has
/// the query checked. A hint is a note.
#[test]
fn a_query_is_checked_offline_without_a_usable_workspace() {
    let scratch = tempfile::tempdir().unwrap();
    let empty = scratch.path().join("empty");
    std::fs::create_dir_all(&empty).unwrap();
    let retired = corpus(scratch.path());
    std::fs::write(retired.join(".opentide/configurations/global.toml"), "").unwrap();
    for folder in [&empty, &retired] {
        let checked = call(
            &server(folder),
            "validate_query",
            json!({"query": "powershell", "platform": "elastic", "language": "kuery"}),
        );
        assert_eq!(checked["valid"], true, "{folder:?}: {checked}");
        assert_eq!(
            checked["diagnostics"][0]["severity"], "note",
            "{folder:?}: {checked}"
        );
        assert_eq!(
            checked["diagnostics"][0]["code"], "kuery_free_text",
            "{folder:?}: {checked}"
        );
    }
}

/// The exclusion tools answer with why nothing can be said: an
/// `exclusions.toml` at fault, or a record of applied exclusions that does not
/// read.
#[test]
fn the_exclusion_tools_say_why_exclusions_cannot_be_judged() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = corpus(scratch.path());
    with_exclusion(&ws);
    let server = server(&ws);
    let records = ws.join(".opentide/states/exclusions");
    std::fs::create_dir_all(&records).unwrap();
    std::fs::write(records.join(format!("{SENTINEL_RULE}.json")), "{").unwrap();
    let document = |tool: &str, args: Value| {
        let Answer::Result(result) = server.call(tool, &arguments(args)) else {
            panic!("{tool}: not a result");
        };
        serde_json::from_str::<Value>(result["content"][0]["text"].as_str().unwrap()).unwrap()
    };
    let unread = document("list_exclusions", json!({}));
    assert_eq!(unread["code"], "exclusion_state_unreadable", "{unread}");
    let error = unread["error"].as_str().unwrap();
    assert!(
        error.starts_with(&format!(
            ".opentide/states/exclusions/{SENTINEL_RULE}.json does not read: "
        )),
        "{error}"
    );
    std::fs::write(
        ws.join(".opentide/configurations/exclusions.toml"),
        "[[exclusions]]\nname = \"no reason\"\n",
    )
    .unwrap();
    for (tool, args) in [
        ("list_exclusions", json!({})),
        (
            "explain_exclusions",
            json!({"rule": SENTINEL_RULE, "tenant": "lab"}),
        ),
    ] {
        let refused = document(tool, args);
        assert_eq!(refused["code"], "exclusion_invalid", "{tool}: {refused}");
        assert!(
            refused["error"]
                .as_str()
                .unwrap()
                .contains("exclusions.toml"),
            "{tool}: {refused}"
        );
    }
}
