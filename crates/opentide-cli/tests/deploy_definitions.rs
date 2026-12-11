//! `opentide deploy` of the workspace's `falco::1.0` definitions (falco-1.0,
//! "Deploy to Sysdig", RFC 0029, #3457) through the command line, against a
//! stand-in Sysdig tenant (wiremock): the order of a tenant's run (definitions
//! before the rules that name them, deletes after), the state each leaves, a
//! failed definition holding back its rules, `--prune` leaving a rule's
//! retirement alone, and `--retire-definitions`. The connector's own rules
//! (what each request is, what each answer means) are `opentide-connectors`'
//! `sysdig_definitions` tests.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::env::Env;
use opentide_cli::json::Json;
use serde_json::{Value, json};
use wiremock::{Mock, MockServer, ResponseTemplate};

const TOKEN: &str = "sysdig-stand-in-token-0123";
const LIST: &str = "00000000-0000-4000-8003-000000000201";
const APPEND: &str = "00000000-0000-4000-8003-000000000202";
const RULE: &str = "00000000-0000-4000-8099-000000000203";

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Runs `opentide <argv>` in `ws`: the exit code, stdout and stderr.
fn cli(ws: &Path, argv: &[&str]) -> (i32, String, String) {
    use opentide_cli::logging::Sink;
    use opentide_cli::{Host, run as run_cli};
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = argv.iter().map(|arg| (*arg).to_owned()).collect();
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([("SYSDIG_SECURE_API_TOKEN".to_owned(), TOKEN.to_owned())]),
    );
    let code = run_cli(&argv, &env, &host, &mut out, &mut err);
    let text = String::from_utf8(stderr.0.lock().unwrap().clone()).unwrap();
    (code, String::from_utf8(out).unwrap(), text)
}

/// The stand-in tenant: macros, lists and rules by id, as the live one
/// answers them (RFC 0029, F10 to F16), and the faults a test arms.
#[derive(Clone, Default)]
struct Tenant(Arc<Mutex<Held>>);

#[derive(Default)]
struct Held {
    entries: BTreeMap<(String, i64), Value>,
    rules: BTreeMap<i64, Value>,
    next: i64,
    /// Method, path, status.
    faults: Vec<(String, String, u16)>,
}

impl Tenant {
    fn new() -> Self {
        let tenant = Self::default();
        tenant.0.lock().unwrap().next = 7000;
        tenant
    }

    fn fail(&self, method: &str, path: &str, status: u16) {
        self.0
            .lock()
            .unwrap()
            .faults
            .push((method.to_owned(), path.to_owned(), status));
    }

    fn hold(&self, kind: &str, id: i64, name: &str, append: bool, content: Value) {
        let key = if kind == "macro" {
            "condition"
        } else {
            "items"
        };
        self.0.lock().unwrap().entries.insert(
            (kind.to_owned(), id),
            json!({"id": id, "name": name, "append": append, "origin": "Secure UI",
                   "version": 1, key: content}),
        );
    }

    fn ids(&self, kind: &str) -> Vec<i64> {
        self.0
            .lock()
            .unwrap()
            .entries
            .keys()
            .filter(|(held, _)| held == kind)
            .map(|(_, id)| *id)
            .collect()
    }
}

impl wiremock::Respond for Tenant {
    fn respond(&self, request: &wiremock::Request) -> ResponseTemplate {
        let mut held = self.0.lock().unwrap();
        let verb = request.method.as_str().to_owned();
        let path = request.url.path().to_owned();
        if let Some(at) = held
            .faults
            .iter()
            .position(|(method, route, _)| *method == verb && *route == path)
        {
            let (_, _, status) = held.faults.remove(at);
            return ResponseTemplate::new(status).set_body_json(json!({"message": "refused"}));
        }
        let ok = |body: Value| ResponseTemplate::new(200).set_body_json(body);
        let gone = || ResponseTemplate::new(404).set_body_json(json!({"message": "not found"}));
        if verb == "POST" && path == "/api/secure/rules" {
            let id = held.next;
            held.next += 1;
            let mut rule: Value = request.body_json().unwrap();
            rule["id"] = id.into();
            rule["version"] = 1.into();
            held.rules.insert(id, rule.clone());
            return ok(rule);
        }
        if let Some(id) = path
            .strip_prefix("/api/secure/rules/")
            .and_then(|id| id.parse::<i64>().ok())
        {
            return match (verb.as_str(), held.rules.get(&id).cloned()) {
                ("GET", Some(rule)) => ok(rule),
                ("DELETE", Some(_)) => {
                    held.rules.remove(&id);
                    ResponseTemplate::new(204)
                }
                _ => gone(),
            };
        }
        let kind = if path.starts_with("/api/secure/falco/macros") {
            "macro"
        } else if path.starts_with("/api/secure/falco/lists") {
            "list"
        } else {
            return gone();
        };
        let rest = path
            .trim_start_matches("/api/secure/falco/macros")
            .trim_start_matches("/api/secure/falco/lists")
            .trim_start_matches('/')
            .to_owned();
        if verb == "GET" && rest == "groups" {
            let name = request
                .url
                .query_pairs()
                .find(|(key, _)| key == "name")
                .map(|(_, value)| value.into_owned())
                .unwrap_or_default();
            let named: Vec<Value> = held
                .entries
                .iter()
                .filter(|((held, _), entry)| held == kind && entry["name"] == name.as_str())
                .map(|(_, entry)| entry.clone())
                .collect();
            return ok(Value::Array(named));
        }
        if verb == "POST" && rest.is_empty() {
            let id = held.next;
            held.next += 1;
            let mut entry: Value = request.body_json().unwrap();
            entry["id"] = id.into();
            entry["version"] = 1.into();
            entry["origin"] = "Secure UI".into();
            held.entries.insert((kind.to_owned(), id), entry.clone());
            return ok(entry);
        }
        let Ok(id) = rest.parse::<i64>() else {
            return gone();
        };
        let key = (kind.to_owned(), id);
        let Some(entry) = held.entries.get(&key).cloned() else {
            return gone();
        };
        match verb.as_str() {
            "GET" => ok(entry),
            "PUT" => {
                let mut taken: Value = request.body_json().unwrap();
                taken["version"] = (entry["version"].as_i64().unwrap() + 1).into();
                taken["origin"] = entry["origin"].clone();
                held.entries.insert(key, taken.clone());
                ok(taken)
            }
            "DELETE" => {
                held.entries.remove(&key);
                ResponseTemplate::new(204)
            }
            _ => gone(),
        }
    }
}

/// A definition file.
fn definition(uuid: &str, falco: &str, status: &str) -> String {
    format!(
        "name: A definition\nmetadata:\n  uuid: {uuid}\n  schema: falco::1.0\n  version: 1\n  \
         created: '2026-12-11'\n  modified: '2026-12-11'\n  tlp: clear\n  author: SecOps\n\
         description: Why.\nfalco:\n{falco}configurations:\n  sysdig:\n    enabled: true\n    \
         status: {status}\n"
    )
}

/// A tuning rule that names `ci_runners`: it joins no policy, so it needs
/// only the rule's own create.
fn tuning_rule() -> String {
    format!(
        "name: Tune the shell rule\nmetadata:\n  uuid: {RULE}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Tunes it.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    \
         schema: platform::sysdig::1.0\n    status: PRODUCTION\n    append_to_rule: Terminal shell in container\n    \
         condition: and not proc.name in (ci_runners)\n"
    )
}

/// A workspace with one Sysdig tenant, `files` of the definitions folder and
/// `rules` of the rules folder.
fn workspace(url: &str, files: &[(&str, String)], rules: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sysdig.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n[[tenants]]\nname = \"eu3\"\n\
             [tenants.setup]\nurl = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
        ),
    )
    .unwrap();
    for (folder, items) in [
        ("objects/falco-definitions", files),
        ("objects/rules", rules),
    ] {
        std::fs::create_dir_all(dir.path().join(folder)).unwrap();
        for (name, text) in items {
            std::fs::write(dir.path().join(folder).join(name), text).unwrap();
        }
    }
    dir
}

fn serve(tenant: &Tenant) -> (tokio::runtime::Runtime, MockServer) {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(
        Mock::given(wiremock::matchers::any())
            .respond_with(tenant.clone())
            .mount(&server),
    );
    (rt, server)
}

fn sent(rt: &tokio::runtime::Runtime, server: &MockServer) -> Vec<String> {
    rt.block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

fn shard(ws: &Path, uuid: &str) -> Option<Value> {
    let text = std::fs::read_to_string(
        ws.join(".opentide/states/deployment")
            .join(format!("{uuid}.json")),
    )
    .ok()?;
    Some(serde_json::from_str(&text).unwrap())
}

const RUN: [&str; 8] = [
    "deploy",
    "--platform",
    "sysdig",
    "--strategy",
    "PREVIEW",
    "--strategy",
    "RELEASE",
    "--all",
];

fn json_run(ws: &Path, extra: &[&str]) -> (i32, Json, String) {
    let mut argv = vec!["--json"];
    argv.extend(RUN);
    argv.extend(extra);
    let (code, out, err) = cli(ws, &argv);
    (
        code,
        Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}")),
        err,
    )
}

fn rows<'a>(document: &'a Json, key: &str) -> Vec<&'a Json> {
    match document.get(key) {
        Some(Json::Array(rows)) => rows.iter().collect(),
        _ => Vec::new(),
    }
}

fn text<'a>(row: &'a Json, key: &str) -> &'a str {
    row.get(key).and_then(Json::as_str).unwrap_or_default()
}

#[test]
fn a_definition_is_deployed_before_the_rule_that_names_it_and_recorded_in_state() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        &[(
            "ci.yaml",
            definition(
                LIST,
                "  list: ci_runners\n  items: [gitlab-runner]\n",
                "PRODUCTION",
            ),
        )],
        &[("shell.yaml", tuning_rule())],
    );
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let requests = sent(&rt, &server);
    let at = |needle: &str| requests.iter().position(|line| line == needle).unwrap();
    assert!(
        at("POST /api/secure/falco/lists") < at("POST /api/secure/rules"),
        "{requests:?}"
    );
    assert_eq!(tenant.ids("list"), [7000]);
    // The binding, in the definition's own shard.
    assert_eq!(
        shard(ws.path(), LIST).unwrap()["platforms"]["sysdig"]["eu3"],
        json!({"id": "7000", "name": "ci_runners", "kind": "list", "append": false, "version": 1})
    );
    // One row per definition and tenant, in `results` and in `changes`.
    let results = rows(&document, "results");
    let row = results.iter().find(|row| text(row, "id") == LIST).unwrap();
    assert_eq!(text(row, "action"), "create");
    assert_eq!(text(row, "name"), "ci_runners");
    assert_eq!(text(row, "kind"), "list");
    assert_eq!(row.get("append"), Some(&Json::Bool(false)));
    assert_eq!(text(row, "external_id"), "7000");
    let changes = rows(&document, "changes");
    let change = changes
        .iter()
        .find(|row| text(row, "uuid") == LIST)
        .unwrap();
    assert_eq!(text(change, "action"), "create");
    assert_eq!(text(change, "kind"), "list");
}

#[test]
fn a_second_deploy_writes_nothing() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        &[(
            "ci.yaml",
            definition(
                LIST,
                "  list: ci_runners\n  items: [gitlab-runner]\n",
                "PRODUCTION",
            ),
        )],
        &[],
    );
    assert_eq!(json_run(ws.path(), &[]).0, 0);
    let before = sent(&rt, &server).len();
    let (code, document, _) = json_run(ws.path(), &[]);
    assert_eq!(code, 0);
    let later: Vec<String> = sent(&rt, &server).split_off(before);
    assert_eq!(later, ["GET /api/secure/falco/lists/7000"]);
    let results = rows(&document, "results");
    let row = results.iter().find(|row| text(row, "id") == LIST).unwrap();
    assert_eq!(text(row, "action"), "unchanged");
}

#[test]
fn a_failed_definition_holds_back_the_rules_that_name_it() {
    let tenant = Tenant::new();
    tenant.fail("POST", "/api/secure/falco/lists", 400);
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        &[(
            "ci.yaml",
            definition(
                LIST,
                "  list: ci_runners\n  items: [gitlab-runner]\n",
                "PRODUCTION",
            ),
        )],
        &[("shell.yaml", tuning_rule())],
    );
    let (code, document, _) = json_run(ws.path(), &[]);
    assert_eq!(code, 1);
    assert!(
        !sent(&rt, &server)
            .iter()
            .any(|line| line == "POST /api/secure/rules"),
        "the rule is not sent"
    );
    let results = rows(&document, "results");
    let definition = results.iter().find(|row| text(row, "id") == LIST).unwrap();
    assert_eq!(text(definition, "status"), "failed");
    assert!(text(definition, "error").starts_with("sysdig_falco_failed:"));
    let rule = results.iter().find(|row| text(row, "id") == RULE).unwrap();
    assert_eq!(text(rule, "status"), "failed");
    assert!(text(rule, "error").contains("sysdig_falco_failed"));
    assert!(shard(ws.path(), LIST).is_none());
}

#[test]
fn an_append_to_delete_goes_after_the_rules_and_a_base_stays_retirable() {
    let tenant = Tenant::new();
    tenant.hold(
        "macro",
        11,
        "hook",
        false,
        json!({"condition": "(never_true)"}),
    );
    tenant.hold("macro", 12, "hook", true, json!({"condition": "or a"}));
    tenant.hold("list", 13, "gone_list", false, json!({"items": ["x"]}));
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        &[
            (
                "a.yaml",
                definition(
                    APPEND,
                    "  macro: hook\n  append: true\n  condition: or a\n",
                    "REMOVED",
                ),
            ),
            (
                "b.yaml",
                definition(LIST, "  list: gone_list\n  items: [x]\n", "REMOVED"),
            ),
        ],
        &[("shell.yaml", tuning_rule())],
    );
    for (uuid, id, name, kind, append) in [
        (APPEND, "12", "hook", "macro", true),
        (LIST, "13", "gone_list", "list", false),
    ] {
        let states = ws.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&states).unwrap();
        std::fs::write(
            states.join(format!("{uuid}.json")),
            serde_json::to_string(&json!({
                "object_uuid": uuid, "schema": "deployment.state::1.0",
                "platforms": {"sysdig": {"eu3": {"id": id, "name": name, "kind": kind,
                                                   "append": append, "version": 1}}}
            }))
            .unwrap(),
        )
        .unwrap();
    }
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let requests = sent(&rt, &server);
    let at = |needle: &str| requests.iter().position(|line| line == needle).unwrap();
    assert!(
        at("POST /api/secure/rules") < at("DELETE /api/secure/falco/macros/12"),
        "{requests:?}"
    );
    assert_eq!(tenant.ids("macro"), [11], "the append went");
    assert_eq!(tenant.ids("list"), [13], "the base stays");
    assert!(shard(ws.path(), APPEND).is_none());
    assert!(shard(ws.path(), LIST).is_some(), "its binding is kept");
    let results = rows(&document, "results");
    let base = results.iter().find(|row| text(row, "id") == LIST).unwrap();
    assert_eq!(text(base, "action"), "retirable");
    assert_eq!(base.get("referrers"), Some(&Json::Array(Vec::new())));
}

#[test]
fn prune_deletes_an_orphan_append_and_never_the_rule_of_that_id() {
    let tenant = Tenant::new();
    tenant.hold(
        "macro",
        11,
        "hook",
        false,
        json!({"condition": "(never_true)"}),
    );
    tenant.hold("macro", 7001, "hook", true, json!({"condition": "or a"}));
    let (rt, server) = serve(&tenant);
    // A rule 7001 exists too: a retirement that read the definition's shard
    // as a rule's would delete it.
    tenant
        .0
        .lock()
        .unwrap()
        .rules
        .insert(7001, json!({"id": 7001, "name": "Other"}));
    let ws = workspace(&server.uri(), &[], &[("shell.yaml", tuning_rule())]);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{APPEND}.json")),
        serde_json::to_string(&json!({
            "object_uuid": APPEND, "schema": "deployment.state::1.0",
            "platforms": {"sysdig": {"eu3": {"id": "7001", "name": "hook", "kind": "macro",
                                               "append": true, "version": 1}}}
        }))
        .unwrap(),
    )
    .unwrap();
    let (code, document, err) = json_run(ws.path(), &["--prune"]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let requests = sent(&rt, &server);
    assert!(
        requests.contains(&"DELETE /api/secure/falco/macros/7001".to_owned()),
        "{requests:?}"
    );
    assert!(
        !requests.contains(&"DELETE /api/secure/rules/7001".to_owned()),
        "a definition's shard is not a rule's: {requests:?}"
    );
    assert!(tenant.0.lock().unwrap().rules.contains_key(&7001));
    assert!(shard(ws.path(), APPEND).is_none());
    // Without --prune the orphan is only reported.
    let tenant = Tenant::new();
    tenant.hold(
        "macro",
        11,
        "hook",
        false,
        json!({"condition": "(never_true)"}),
    );
    tenant.hold("macro", 7001, "hook", true, json!({"condition": "or a"}));
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), &[], &[("shell.yaml", tuning_rule())]);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{APPEND}.json")),
        serde_json::to_string(&json!({
            "object_uuid": APPEND, "schema": "deployment.state::1.0",
            "platforms": {"sysdig": {"eu3": {"id": "7001", "name": "hook", "kind": "macro",
                                               "append": true, "version": 1}}}
        }))
        .unwrap(),
    )
    .unwrap();
    let (code, document, _) = json_run(ws.path(), &[]);
    assert_eq!(code, 0);
    assert!(
        !sent(&rt, &server)
            .iter()
            .any(|line| line.starts_with("DELETE"))
    );
    let retirable = rows(&document, "retirable");
    assert_eq!(retirable.len(), 1, "{document:?}");
    assert_eq!(text(retirable[0], "action"), "delete");
    assert_eq!(text(retirable[0], "kind"), "macro");
}

#[test]
fn retire_definitions_needs_an_unnarrowed_release_run() {
    let ws = workspace("https://sysdig.invalid", &[], &[]);
    for argv in [
        vec![
            "deploy",
            "--strategy",
            "PREVIEW",
            "--retire-definitions",
            "--all",
        ],
        vec![
            "deploy",
            "--strategy",
            "RELEASE",
            "--retire-definitions",
            "--uuid",
            RULE,
        ],
    ] {
        let (code, _, err) = cli(ws.path(), &argv);
        assert_eq!(code, 2, "{argv:?}: {err}");
    }
}

#[test]
fn a_base_is_retired_only_with_a_snapshot_and_nothing_naming_it() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "gone_list", false, json!({"items": ["x"]}));
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        &[(
            "b.yaml",
            definition(LIST, "  list: gone_list\n  items: [x]\n", "REMOVED"),
        )],
        &[],
    );
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{LIST}.json")),
        serde_json::to_string(&json!({
            "object_uuid": LIST, "schema": "deployment.state::1.0",
            "platforms": {"sysdig": {"eu3": {"id": "13", "name": "gone_list", "kind": "list",
                                               "append": false, "version": 1}}}
        }))
        .unwrap(),
    )
    .unwrap();
    // No committed snapshot: refused, nothing sent.
    let (code, document, _) = json_run(ws.path(), &["--retire-definitions"]);
    assert_eq!(code, 1, "{document:?}");
    let results = rows(&document, "results");
    let row = results.iter().find(|row| text(row, "id") == LIST).unwrap();
    assert!(
        text(row, "error").starts_with("sysdig_falco_unverified:"),
        "{row:?}"
    );
    assert!(
        !sent(&rt, &server)
            .iter()
            .any(|line| line.starts_with("DELETE"))
    );
    // With a snapshot that names nothing: retired.
    let folder = ws.path().join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&folder).unwrap();
    for (file, body) in [
        (
            "meta.json",
            r#"{"taken":"2026-12-11T00:00:00Z","tenant":"eu3","url":"https://sysdig.invalid"}"#,
        ),
        ("policies.json", "[]"),
        ("rules.json", "[]"),
        ("macros.json", "[]"),
        (
            "lists.json",
            r#"[{"appends":[],"ids":[13],"items":["x"],"managed":[],"name":"gone_list"}]"#,
        ),
    ] {
        std::fs::write(folder.join(file), body).unwrap();
    }
    let (code, document, err) = json_run(ws.path(), &["--retire-definitions"]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    assert!(tenant.ids("list").is_empty());
    assert!(shard(ws.path(), LIST).is_none());
    let results = rows(&document, "results");
    let row = results.iter().find(|row| text(row, "id") == LIST).unwrap();
    assert_eq!(text(row, "action"), "retire");
}

#[test]
fn the_dry_run_shows_one_row_per_definition_and_tenant_and_sends_nothing() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        &[
            (
                "a.yaml",
                definition(
                    APPEND,
                    "  macro: hook\n  append: true\n  condition: or a\n",
                    "PRODUCTION",
                ),
            ),
            (
                "b.yaml",
                definition(LIST, "  list: ci_runners\n  items: [x]\n", "PRODUCTION"),
            ),
        ],
        &[],
    );
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--all",
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let document = Json::parse(&out).unwrap();
    let changes = rows(&document, "changes");
    assert_eq!(changes.len(), 2, "{document:?}");
    let list = changes
        .iter()
        .find(|row| text(row, "uuid") == LIST)
        .unwrap();
    assert_eq!(text(list, "action"), "create");
    assert_eq!(text(list, "kind"), "list");
    assert_eq!(list.get("append"), Some(&Json::Bool(false)));
    let append = changes
        .iter()
        .find(|row| text(row, "uuid") == APPEND)
        .unwrap();
    assert_eq!(append.get("append"), Some(&Json::Bool(true)));
    assert!(sent(&rt, &server).is_empty(), "a dry run sends nothing");
}
