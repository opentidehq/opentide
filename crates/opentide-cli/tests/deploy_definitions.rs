//! `opentide deploy` of the Falco macros and lists of `platforms/sysdig.toml`
//! (sysdig-falco-1.0, RFC 0029, #3457, #3560) through the command line, against a
//! stand-in Sysdig tenant (wiremock): the order of a tenant's run (entries
//! before the rules that name them, deletes after), the state file each run
//! leaves, an entry that fails holding back its rules, a narrowed run that
//! writes only what its rules name and deletes nothing, a file that breaks a
//! constraint, and `--retire-definitions`. The connector's own rules (what
//! each request is, what each answer means) are `opentide-connectors`'
//! `sysdig_definitions` tests.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use cli::Cli;
use isolate::git;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::json::Json;
use serde_json::{Value, json};
use wiremock::{Mock, MockServer, ResponseTemplate};

const TOKEN: &str = "sysdig-stand-in-token-0123";
const RULE: &str = "00000000-0000-4000-8099-000000000203";

/// Runs `opentide <argv>` in `ws`: the exit code, stdout and stderr.
fn cli(ws: &Path, argv: &[&str]) -> (i32, String, String) {
    cli_in(ws, argv, &[])
}

/// [`cli`] with *extra* variables, as CI sets them.
fn cli_in(ws: &Path, argv: &[&str], extra: &[(&str, &str)]) -> (i32, String, String) {
    let ran = Cli::at(ws)
        .env("SYSDIG_SECURE_API_TOKEN", TOKEN)
        .envs(extra)
        .run(argv);
    (
        ran.code,
        output_schema::checked_stdout(ran.stdout),
        ran.stderr,
    )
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

impl Held {
    /// A rule created: the body sent, with the next id and version 1.
    fn create_rule(&mut self, request: &wiremock::Request) -> Value {
        let id = self.next;
        self.next += 1;
        let mut rule: Value = request.body_json().unwrap();
        rule["id"] = id.into();
        rule["version"] = 1.into();
        self.rules.insert(id, rule.clone());
        rule
    }

    /// The answer to *verb* on the rule *id*; an update raises its version.
    fn rule(&mut self, verb: &str, id: i64, request: &wiremock::Request) -> ResponseTemplate {
        let Some(rule) = self.rules.get(&id).cloned() else {
            return ResponseTemplate::new(404).set_body_json(json!({"message": "not found"}));
        };
        match verb {
            "GET" => ResponseTemplate::new(200).set_body_json(rule),
            "PUT" => {
                let mut taken: Value = request.body_json().unwrap();
                taken["version"] = (rule["version"].as_i64().unwrap() + 1).into();
                self.rules.insert(id, taken.clone());
                ResponseTemplate::new(200).set_body_json(taken)
            }
            "DELETE" => {
                self.rules.remove(&id);
                ResponseTemplate::new(204)
            }
            _ => ResponseTemplate::new(405).set_body_json(json!({"message": "no such call"})),
        }
    }

    /// Whether a rule the tenant holds names the macro (Sysdig then refuses
    /// to delete it).
    fn names_macro(&self, name: &str) -> bool {
        self.rules
            .values()
            .any(|rule| rule.to_string().contains(name))
    }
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
            return ok(held.create_rule(request));
        }
        if verb == "GET" && path == "/api/secure/rules/groups" {
            return ok(named_rules(&held.rules, request));
        }
        if let Some(id) = path
            .strip_prefix("/api/secure/rules/")
            .and_then(|id| id.parse::<i64>().ok())
        {
            return held.rule(&verb, id, request);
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
                if kind == "macro" && held.names_macro(entry["name"].as_str().unwrap()) {
                    return ResponseTemplate::new(400).set_body_json(json!({
                        "message": "Undefined macro used in filter"
                    }));
                }
                held.entries.remove(&key);
                ResponseTemplate::new(204)
            }
            _ => gone(),
        }
    }
}

/// `sysdig.toml`'s list `ci_runners` on tenant `eu3`.
const CI_RUNNERS: &str =
    "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\"]\nitems = [\"gitlab-runner\"]\n";

/// A `sysdig.toml` that breaks a constraint: `and` is a Falco keyword, so it
/// is no `falco_definition_name`.
const BROKEN_FILE: &str = "[[lists]]\nname = \"and\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n";

/// A tuning rule that names `ci_runners`: it joins no policy, so it needs
/// only the rule's own create.
fn tuning_rule(status: &str) -> String {
    format!(
        "name: Tune the shell rule\nmetadata:\n  uuid: {RULE}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Tunes it.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    \
         schema: platform::sysdig::1.0\n    status: {status}\n    append_to_rule: Terminal shell in container\n    \
         condition: and not proc.name in (ci_runners)\n"
    )
}

/// Where `sysdig.toml`'s `[[macros]]` and `[[lists]]` start, in the files
/// these tests write.
const ENTRIES: &str = "\n# The Falco entries.\n";

/// A workspace with one Sysdig tenant, `eu3`, the `[[macros]]` and
/// `[[lists]]` `falco` of its `sysdig.toml`, and `rules` of the rules folder.
fn workspace(url: &str, falco: &str, rules: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sysdig.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n[[tenants]]\nname = \"eu3\"\n\
             [tenants.setup]\nurl = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n{ENTRIES}{falco}"
        ),
    )
    .unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    for (name, text) in rules {
        std::fs::write(dir.path().join("objects/rules").join(name), text).unwrap();
    }
    dir
}

/// Replaces the `[[macros]]` and `[[lists]]` of the workspace's
/// `sysdig.toml` with `falco`.
fn set_entries(ws: &Path, falco: &str) {
    let path = ws.join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    let (tenants, _) = text.split_once(ENTRIES).unwrap();
    std::fs::write(&path, format!("{tenants}{ENTRIES}{falco}")).unwrap();
}

/// The tenant's state file as the workspace holds it.
fn state(ws: &Path) -> Option<Value> {
    let text = std::fs::read_to_string(ws.join(".opentide/states/sysdig-falco/eu3.json")).ok()?;
    Some(serde_json::from_str(&text).unwrap())
}

/// Records *entries* as the tenant's state file.
fn record(ws: &Path, entries: &[Value]) {
    let folder = ws.join(".opentide/states/sysdig-falco");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(
        folder.join("eu3.json"),
        serde_json::to_string_pretty(&json!({
            "entries": entries, "schema": "sysdig.falco.state::1.0", "tenant": "eu3"
        }))
        .unwrap(),
    )
    .unwrap();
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

/// The answer to the rule-name lookup a rule with no binding sends before
/// its create (sysdig-1.1, Pull-request staging): the rules of that name.
fn named_rules(rules: &BTreeMap<i64, Value>, request: &wiremock::Request) -> Value {
    let name = request
        .url
        .query_pairs()
        .find(|(key, _)| key == "name")
        .map(|(_, value)| value.into_owned())
        .unwrap_or_default();
    Value::Array(
        rules
            .values()
            .filter(|rule| rule["name"] == name.as_str())
            .cloned()
            .collect(),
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

fn at(requests: &[String], needle: &str) -> usize {
    requests
        .iter()
        .position(|line| line == needle)
        .unwrap_or_else(|| panic!("{needle} not in {requests:?}"))
}

#[test]
fn an_entry_is_deployed_before_the_rule_that_names_it_and_recorded_in_the_state_file() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let requests = sent(&rt, &server);
    assert!(
        at(&requests, "POST /api/secure/falco/lists") < at(&requests, "POST /api/secure/rules"),
        "{requests:?}"
    );
    assert_eq!(tenant.ids("list"), [7000]);
    // The id and version, in the tenant's own state file, canonical.
    assert_eq!(
        std::fs::read_to_string(ws.path().join(".opentide/states/sysdig-falco/eu3.json")).unwrap(),
        "{\n  \"entries\": [\n    {\n      \"append\": false,\n      \"id\": \"7000\",\n      \"kind\": \"list\",\n      \"name\": \"ci_runners\",\n      \"version\": 1\n    }\n  ],\n  \"schema\": \"sysdig.falco.state::1.0\",\n  \"tenant\": \"eu3\"\n}\n"
    );
    // One row per entry and tenant, in `results` and in `changes`.
    let results = rows(&document, "results");
    let row = results
        .iter()
        .find(|row| text(row, "name") == "ci_runners")
        .unwrap();
    assert_eq!(text(row, "action"), "create");
    assert_eq!(text(row, "kind"), "list");
    assert_eq!(row.get("append"), Some(&Json::Bool(false)));
    assert_eq!(text(row, "external_id"), "7000");
    let changes = rows(&document, "changes");
    let change = changes
        .iter()
        .find(|row| text(row, "name") == "ci_runners")
        .unwrap();
    assert_eq!(text(change, "action"), "create");
    assert_eq!(text(change, "kind"), "list");
}

#[test]
fn a_second_deploy_writes_nothing() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), CI_RUNNERS, &[]);
    assert_eq!(json_run(ws.path(), &[]).0, 0);
    let before = sent(&rt, &server).len();
    let (code, document, _) = json_run(ws.path(), &[]);
    assert_eq!(code, 0);
    let later: Vec<String> = sent(&rt, &server).split_off(before);
    assert_eq!(later, ["GET /api/secure/falco/lists/7000"]);
    let results = rows(&document, "results");
    let row = results
        .iter()
        .find(|row| text(row, "name") == "ci_runners")
        .unwrap();
    assert_eq!(text(row, "action"), "unchanged");
}

#[test]
fn an_entry_that_fails_holds_back_the_rules_that_name_it() {
    let tenant = Tenant::new();
    tenant.fail("POST", "/api/secure/falco/lists", 400);
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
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
    let entry = results
        .iter()
        .find(|row| text(row, "name") == "ci_runners")
        .unwrap();
    assert_eq!(text(entry, "status"), "failed");
    assert!(text(entry, "error").starts_with("sysdig_falco_failed:"));
    let rule = results.iter().find(|row| text(row, "id") == RULE).unwrap();
    assert_eq!(text(rule, "status"), "failed");
    assert!(text(rule, "error").contains("sysdig_falco_failed"));
    assert!(state(ws.path()).is_none());
}

#[test]
fn what_left_the_file_goes_after_the_rules_an_append_deleted_and_a_base_retirable() {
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
        CI_RUNNERS,
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "13", "kind": "list", "name": "gone_list", "version": 1}),
            json!({"append": true, "id": "12", "kind": "macro", "name": "hook", "version": 1}),
        ],
    );
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let requests = sent(&rt, &server);
    assert!(
        at(&requests, "POST /api/secure/rules")
            < at(&requests, "DELETE /api/secure/falco/macros/12"),
        "{requests:?}"
    );
    assert_eq!(tenant.ids("macro"), [11], "the append went");
    assert_eq!(tenant.ids("list"), [13, 7000], "the base stays");
    // Its state entry is kept, the append's is removed, the new one recorded.
    let held = state(ws.path()).unwrap();
    let names: Vec<&str> = held["entries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["ci_runners", "gone_list"]);
    let results = rows(&document, "results");
    let base = results
        .iter()
        .find(|row| text(row, "name") == "gone_list")
        .unwrap();
    assert_eq!(text(base, "action"), "retirable");
    assert_eq!(base.get("referrers"), Some(&Json::Array(Vec::new())));
    let append = results
        .iter()
        .find(|row| text(row, "name") == "hook")
        .unwrap();
    assert_eq!(text(append, "action"), "delete");
    assert_eq!(append.get("retired"), Some(&Json::Bool(true)));
}

#[test]
fn a_narrowed_run_writes_only_what_its_rules_name_and_deletes_nothing() {
    let tenant = Tenant::new();
    tenant.hold("macro", 12, "hook", true, json!({"condition": "or a"}));
    let (rt, server) = serve(&tenant);
    let file = format!(
        "{CI_RUNNERS}\n[[lists]]\nname = \"unrelated\"\ntenants = [\"eu3\"]\nitems = [\"y\"]\n"
    );
    let ws = workspace(
        &server.uri(),
        &file,
        &[("shell.yaml", tuning_rule("STAGING"))],
    );
    record(
        ws.path(),
        &[json!({"append": true, "id": "12", "kind": "macro", "name": "hook", "version": 1})],
    );
    // A PREVIEW run is narrowed: it writes the list its rule names, not the
    // other, and deletes no append.
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--all",
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let requests = sent(&rt, &server);
    assert_eq!(
        requests
            .iter()
            .filter(|line| line.starts_with("POST /api/secure/falco"))
            .count(),
        1,
        "{requests:?}"
    );
    assert_eq!(tenant.ids("list"), [7000]);
    assert!(
        !requests.iter().any(|line| line.starts_with("DELETE")),
        "{requests:?}"
    );
    let held = state(ws.path()).unwrap();
    assert_eq!(
        held["entries"].as_array().unwrap().len(),
        2,
        "the append stays recorded"
    );
}

#[test]
fn a_file_that_breaks_a_constraint_stops_every_send_for_sysdig() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        BROKEN_FILE,
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    let (code, out, _) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--all",
        ],
    );
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("falco_definition_name"), "{out}");
    assert!(
        sent(&rt, &server).is_empty(),
        "nothing is sent while the file stands"
    );
    // A dry run says so too.
    let (code, out, _) = cli(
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
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("falco_definition_name"), "{out}");
}

/// A workspace that still has the `platforms/sysdig-falco.toml` 1.3.0 read
/// sends nothing for Sysdig, a dry run included, and the file is not read:
/// its list is no row (#3560).
#[test]
fn a_workspace_that_still_has_sysdig_falco_toml_sends_nothing_for_sysdig() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/sysdig-falco.toml"),
        "[[lists]]\nname = \"only_there\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n",
    )
    .unwrap();
    for dry in [false, true] {
        let mut argv = vec!["--json", "deploy"];
        if dry {
            argv.push("--dry-run");
        }
        argv.extend(["--platform", "sysdig", "--strategy", "RELEASE", "--all"]);
        let (code, out, _) = cli(ws.path(), &argv);
        assert_ne!(code, 0, "{out}");
        assert!(out.contains("sysdig_falco_file_moved"), "{out}");
        assert!(!out.contains("only_there"), "{out}");
    }
    assert!(
        sent(&rt, &server).is_empty(),
        "nothing is sent while the file stands"
    );
    assert!(state(ws.path()).is_none());
}

#[test]
fn retire_definitions_needs_an_unnarrowed_release_run() {
    let ws = workspace("https://sysdig.invalid", "", &[]);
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
fn a_base_that_left_the_file_is_retired_only_with_a_snapshot_and_nothing_naming_it() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "gone_list", false, json!({"items": ["x"]}));
    tenant.hold("list", 14, "gone_list", true, json!({"items": ["z"]}));
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), CI_RUNNERS, &[]);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "13", "kind": "list", "name": "gone_list", "version": 1}),
            json!({"append": true, "id": "14", "kind": "list", "name": "gone_list", "version": 1}),
        ],
    );
    // No committed snapshot: refused, nothing deleted.
    let (code, document, _) = json_run(ws.path(), &["--retire-definitions"]);
    assert_eq!(code, 1, "{document:?}");
    let results = rows(&document, "results");
    let row = results
        .iter()
        .find(|row| {
            text(row, "name") == "gone_list" && row.get("append") == Some(&Json::Bool(false))
        })
        .unwrap();
    assert!(
        text(row, "error").starts_with("sysdig_falco_unverified:"),
        "{row:?}"
    );
    assert!(tenant.ids("list").contains(&13));
    // With a snapshot that names nothing: the base goes, its append with it,
    // and both state entries.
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
            r#"[{"appends":[14],"ids":[13,14],"items":["x","z"],"managed":[],"name":"gone_list"}]"#,
        ),
    ] {
        std::fs::write(folder.join(file), body).unwrap();
    }
    let (code, document, err) = json_run(ws.path(), &["--retire-definitions"]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let requests = sent(&rt, &server);
    // The append was deleted first, the base after; the base's read found
    // none that is not the state file's.
    assert!(
        at(&requests, "DELETE /api/secure/falco/lists/14")
            < at(&requests, "DELETE /api/secure/falco/lists/13")
    );
    assert!(!tenant.ids("list").contains(&13));
    let held = state(ws.path()).unwrap();
    assert_eq!(held["entries"].as_array().unwrap().len(), 1, "{held}");
    let results = rows(&document, "results");
    assert!(results.iter().any(|row| text(row, "action") == "retire"));
}

#[test]
fn the_dry_run_shows_one_row_per_entry_and_tenant_and_sends_nothing() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let file = format!(
        "{CI_RUNNERS}\n[[macros]]\nname = \"hook\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"or a\"\n"
    );
    let ws = workspace(&server.uri(), &file, &[]);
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
        .find(|row| text(row, "name") == "ci_runners")
        .unwrap();
    assert_eq!(text(list, "action"), "create");
    assert_eq!(text(list, "kind"), "list");
    assert_eq!(list.get("append"), Some(&Json::Bool(false)));
    let append = changes
        .iter()
        .find(|row| text(row, "name") == "hook")
        .unwrap();
    assert_eq!(append.get("append"), Some(&Json::Bool(true)));
    assert!(sent(&rt, &server).is_empty(), "a dry run sends nothing");
}

/// A rule that names `ci_runners` and binds to policies 102 and 103.
fn policy_rule(status: &str) -> String {
    format!(
        "name: Watch the runners\nmetadata:\n  uuid: {RULE}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Watches them.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    \
         schema: platform::sysdig::1.0\n    status: {status}\n    \
         condition: proc.name in (ci_runners)\n    policies: [102, 103]\n"
    )
}

/// Commits a snapshot of tenant `eu3` that lists *policies* (`(id, name)`).
fn snapshot_of_policies(ws: &Path, policies: &[(i64, &str)]) {
    let folder = ws.join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&folder).unwrap();
    let listed: Vec<Value> = policies
        .iter()
        .map(|(id, name)| {
            json!({"enabled": true, "id": id, "managed": false, "name": name, "type": "falco"})
        })
        .collect();
    for (file, body) in [
        (
            "meta.json",
            r#"{"taken":"2026-12-11T00:00:00Z","tenant":"eu3","url":"https://sysdig.invalid"}"#
                .to_owned(),
        ),
        ("policies.json", serde_json::to_string(&listed).unwrap()),
        ("rules.json", "[]".to_owned()),
        ("macros.json", "[]".to_owned()),
        ("lists.json", "[]".to_owned()),
    ] {
        std::fs::write(folder.join(file), body).unwrap();
    }
}

/// #3548: a tenant's definitions are listed before its rules, the order a
/// real run sends them, in `--json` `changes` and in the human plan; a rule's
/// row says which policies it would join and leave (`policies`, sysdig-1.1's
/// `join`, `leave` and `unrecorded`), and the human plan names them from the
/// snapshot where it knows them.
#[test]
fn the_dry_run_lists_definitions_before_rules_and_the_policies_a_rule_binds_to() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("watch.yaml", policy_rule("PRODUCTION"))],
    );
    snapshot_of_policies(ws.path(), &[(102, "Runtime Policy"), (103, "Other")]);
    let argv = [
        "deploy",
        "--dry-run",
        "--platform",
        "sysdig",
        "--strategy",
        "RELEASE",
        "--all",
    ];
    let (code, out, err) = cli(ws.path(), &[&["--json"][..], &argv[..]].concat());
    assert_eq!(code, 0, "{out}\n{err}");
    let document = Json::parse(&out).unwrap();
    let changes = rows(&document, "changes");
    let names: Vec<&str> = changes.iter().map(|row| text(row, "name")).collect();
    assert_eq!(names, ["ci_runners", "Watch the runners"], "{document:?}");
    assert_eq!(changes[0].get("policies"), None, "{document:?}");
    let policies =
        |row: &Json, key: &str| -> Json { row.get("policies").unwrap().get(key).cloned().unwrap() };
    let ids = |ids: &[i64]| Json::Array(ids.iter().map(|id| Json::Int(*id)).collect());
    // A new rule joins both of its policies, and the tenant alone can say
    // which others hold it.
    assert_eq!(
        policies(changes[1], "join"),
        ids(&[102, 103]),
        "{document:?}"
    );
    assert_eq!(policies(changes[1], "leave"), ids(&[]));
    assert_eq!(policies(changes[1], "unrecorded"), ids(&[]));
    assert_eq!(policies(changes[1], "unresolved"), ids(&[]));
    let (code, plan, err) = cli(ws.path(), &argv);
    assert_eq!(code, 0, "{plan}\n{err}");
    let (list, rule) = (
        plan.find("ci_runners").unwrap(),
        plan.find("Watch the runners").unwrap(),
    );
    assert!(list < rule, "{plan}");
    assert!(
        plan.contains("joins 102 (Runtime Policy), 103 (Other)"),
        "{plan}"
    );
    // Deployed before into 101 and 102: it joins 103 and leaves 101.
    let shards = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(
        shards.join(format!("{RULE}.json")),
        format!(
            "{{\"object_uuid\": \"{RULE}\", \"platforms\": {{\"sysdig\": {{\"eu3\": \
             {{\"id\": \"41\", \"name\": \"Watch the runners\", \"policies\": [101, 102]}}}}}}, \
             \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let (code, out, err) = cli(ws.path(), &[&["--json"][..], &argv[..]].concat());
    assert_eq!(code, 0, "{out}\n{err}");
    let document = Json::parse(&out).unwrap();
    let changes = rows(&document, "changes");
    assert_eq!(text(changes[1], "action"), "update");
    assert_eq!(policies(changes[1], "join"), ids(&[103]), "{document:?}");
    assert_eq!(policies(changes[1], "leave"), ids(&[101]));
    let (_, plan, _) = cli(ws.path(), &argv);
    assert!(plan.contains("joins 103 (Other) · leaves 101"), "{plan}");
    assert!(sent(&rt, &server).is_empty(), "a dry run sends nothing");
}

/// Records rule `RULE` as deployed to `eu3` as rule 41 into *policies*.
fn bind_rule(ws: &Path, policies: &str) {
    let shards = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(
        shards.join(format!("{RULE}.json")),
        format!(
            "{{\"object_uuid\": \"{RULE}\", \"platforms\": {{\"sysdig\": {{\"eu3\": \
             {{\"id\": \"41\", \"name\": \"Watch the runners\", \"policies\": {policies}}}}}}}, \
             \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
}

/// The `policies` member of the one rule row of a dry run of *ws*, as
/// (join, leave, unrecorded, unresolved) ids.
fn plan_policies(ws: &Path, strategy: &str) -> [Vec<i64>; 4] {
    let (code, out, err) = cli(
        ws,
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            "sysdig",
            "--strategy",
            strategy,
            "--all",
            "--keep-deprecated",
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let document = Json::parse(&out).unwrap();
    let rule = rows(&document, "changes")
        .into_iter()
        .find(|row| row.get("kind").is_none() && text(row, "uuid") == RULE)
        .unwrap_or_else(|| panic!("{out}"))
        .clone();
    let policies = rule.get("policies").unwrap_or_else(|| panic!("{out}"));
    ["join", "leave", "unrecorded", "unresolved"].map(|key| {
        let Some(Json::Array(ids)) = policies.get(key) else {
            panic!("no {key} in {out}")
        };
        ids.iter().filter_map(Json::as_i64).collect()
    })
}

/// #3548, sysdig-1.1 Disable: a rule to disable joins none and leaves every
/// policy recorded or named, a tuning moves none, and a rule that names none
/// of its own leaves the tenant's listed policies unresolved without the
/// tenant's snapshot (the dry run reads no tenant, so it does not name them
/// as joins).
#[test]
fn the_dry_run_plans_a_disable_a_tuning_and_policies_resolved_at_deploy() {
    let v = |ids: &[i64]| ids.to_vec();
    let tenant = Tenant::new();
    let (_rt, server) = serve(&tenant);
    // A rule to disable, recorded in 101 and 102 and naming 102 and 103.
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("w.yaml", policy_rule("DISABLED"))],
    );
    bind_rule(ws.path(), "[101, 102]");
    assert_eq!(
        plan_policies(ws.path(), "RELEASE"),
        [v(&[]), v(&[101, 102, 103]), v(&[]), v(&[])]
    );
    // A tuning moves none, whatever the binding records.
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("t.yaml", tuning_rule("PRODUCTION"))],
    );
    assert_eq!(
        plan_policies(ws.path(), "RELEASE"),
        [v(&[]), v(&[]), v(&[]), v(&[])]
    );
    // No policies of its own and no snapshot: the tenant's listed policies are
    // picked by type at deploy; the one the binding records stays out of
    // `leave`.
    let rule = policy_rule("PRODUCTION").replace("    policies: [102, 103]\n", "");
    let ws = workspace(&server.uri(), CI_RUNNERS, &[("w.yaml", rule)]);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str("[[tenants.setup.policies]]\nid = 7\n[[tenants.setup.policies]]\nid = 8\n");
    std::fs::write(&config, text).unwrap();
    bind_rule(ws.path(), "[7, 55]");
    assert_eq!(
        plan_policies(ws.path(), "RELEASE"),
        [v(&[]), v(&[55]), v(&[]), v(&[7, 8])]
    );
}

#[test]
fn a_create_in_ci_that_cannot_keep_its_id_is_refused_before_any_request() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), CI_RUNNERS, &[]);
    // A pull request run: only the production job commits the state files.
    let (code, out, _) = cli_in(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--all",
        ],
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    );
    assert_eq!(code, 1, "{out}");
    let document = Json::parse(&out).unwrap();
    let results = rows(&document, "results");
    let row = results
        .iter()
        .find(|row| text(row, "name") == "ci_runners")
        .unwrap();
    assert!(
        text(row, "error").starts_with("deployment_state_unpersisted:"),
        "{row:?}"
    );
    assert!(
        sent(&rt, &server).is_empty(),
        "refused before any vendor call"
    );
    assert!(state(ws.path()).is_none());
    // The same run passes where the pipeline commits the state itself.
    let (code, out, _) = cli_in(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--all",
            "--persist-state-externally",
        ],
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    );
    assert_eq!(code, 0, "{out}");
    assert_eq!(tenant.ids("list"), [7000]);
}

/// [`tuning_rule`] with the list on its own line of a `|` block: the name
/// starts a line of the condition.
fn multi_line_rule(status: &str, name: &str) -> String {
    tuning_rule(status).replace(
        "    condition: and not proc.name in (ci_runners)\n",
        &format!("    condition: |-\n      and not proc.name in (\n      {name})\n"),
    )
}

/// A committed snapshot of tenant `eu3` that holds *lists* (raw JSON).
fn snapshot(ws: &Path, lists: &str) {
    let folder = ws.join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&folder).unwrap();
    for (file, body) in [
        (
            "meta.json",
            r#"{"taken":"2026-12-11T00:00:00Z","tenant":"eu3","url":"https://sysdig.invalid"}"#,
        ),
        ("policies.json", "[]"),
        ("rules.json", "[]"),
        ("macros.json", "[]"),
        ("lists.json", lists),
    ] {
        std::fs::write(folder.join(file), body).unwrap();
    }
}

#[test]
fn a_name_at_the_start_of_a_line_of_a_rule_condition_holds_back_the_rule() {
    let tenant = Tenant::new();
    tenant.fail("POST", "/api/secure/falco/lists", 400);
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("shell.yaml", multi_line_rule("PRODUCTION", "ci_runners"))],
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
    let rule = results.iter().find(|row| text(row, "id") == RULE).unwrap();
    assert!(
        text(rule, "error").contains("sysdig_falco_failed"),
        "{rule:?}"
    );
}

#[test]
fn a_narrowed_run_writes_the_entry_a_rule_names_at_the_start_of_a_line() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let file = format!(
        "{CI_RUNNERS}\n[[lists]]\nname = \"unrelated\"\ntenants = [\"eu3\"]\nitems = [\"y\"]\n"
    );
    let ws = workspace(
        &server.uri(),
        &file,
        &[("shell.yaml", multi_line_rule("STAGING", "ci_runners"))],
    );
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--all",
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let requests = sent(&rt, &server);
    assert!(
        at(&requests, "POST /api/secure/falco/lists") < at(&requests, "POST /api/secure/rules"),
        "{requests:?}"
    );
    assert_eq!(tenant.ids("list"), [7000], "only the named list");
}

#[test]
fn a_rule_that_names_a_base_at_the_start_of_a_line_keeps_it_from_being_retired() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "ci_runners", false, json!({"items": ["x"]}));
    let (rt, server) = serve(&tenant);
    // The file no longer holds the list; the rule still names it.
    let ws = workspace(
        &server.uri(),
        "",
        &[("shell.yaml", multi_line_rule("PRODUCTION", "ci_runners"))],
    );
    record(
        ws.path(),
        &[json!({"append": false, "id": "13", "kind": "list", "name": "ci_runners", "version": 1})],
    );
    snapshot(
        ws.path(),
        r#"[{"appends":[],"ids":[13],"items":["x"],"managed":[],"name":"ci_runners"}]"#,
    );
    let (code, document, _) = json_run(ws.path(), &["--retire-definitions"]);
    let requests = sent(&rt, &server);
    assert!(
        !requests
            .iter()
            .any(|line| line.starts_with("DELETE /api/secure/falco")),
        "{requests:?}"
    );
    assert!(tenant.ids("list").contains(&13));
    let results = rows(&document, "results");
    let row = results
        .iter()
        .find(|row| text(row, "name") == "ci_runners" && text(row, "kind") == "list")
        .unwrap();
    assert!(
        text(row, "error").starts_with("sysdig_falco_in_use"),
        "{row:?}"
    );
    assert_eq!(code, 1);
}

#[test]
fn a_production_run_without_all_does_not_count_recorded_entries_as_bulk() {
    recorded_entries_are_no_bulk(false);
}

#[test]
fn a_dry_run_without_all_shows_no_bulk_warning_for_recorded_entries() {
    recorded_entries_are_no_bulk(true);
}

fn recorded_entries_are_no_bulk(dry: bool) {
    let tenant = Tenant::new();
    let mut file = String::new();
    let mut recorded = Vec::new();
    for at in 0..60 {
        let id = 100 + at;
        let name = format!("list_{at}");
        file.push_str(&format!(
            "[[lists]]\nname = \"{name}\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n"
        ));
        tenant.hold("list", id, &name, false, json!({"items": ["x"]}));
        recorded.push(
            json!({"append": false, "id": id.to_string(), "kind": "list",
                             "name": name, "version": 1}),
        );
    }
    let (_rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), &file, &[]);
    recorded.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
    record(ws.path(), &recorded);
    // Without `--all` deploy reads the changed rule files, which needs a
    // checkout.
    for args in [
        &["init", "-q"][..],
        &["add", "-A"],
        &["commit", "-q", "-m", "x"],
    ] {
        isolate::git(ws.path(), args);
    }
    let mut argv = vec![
        "--json",
        "deploy",
        "--platform",
        "sysdig",
        "--strategy",
        "RELEASE",
    ];
    if dry {
        argv.push("--dry-run");
    }
    let (code, out, err) = cli(ws.path(), &argv);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(!out.contains("deploy_bulk_refused"), "{out}");
    assert!(!out.contains("a real deploy would stop"), "{out}");
    assert!(!out.contains("\"bulk\""), "{out}");
}

#[test]
fn a_state_file_out_of_shape_is_refused_and_nothing_is_sent() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    let folder = ws.path().join(".opentide/states/sysdig-falco");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("eu3.json"), "{ not json").unwrap();
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
        ],
    );
    assert_ne!(code, 0, "{out}\n{err}");
    assert!(out.contains("deployment_state_shape"), "{out}");
    assert!(sent(&rt, &server).is_empty(), "nothing is sent");
}

#[test]
fn a_base_with_an_append_in_the_file_is_not_retired_and_its_append_is_not_blamed() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "gone", false, json!({"items": ["x"]}));
    tenant.hold("list", 14, "gone", true, json!({"items": ["z"]}));
    let (_rt, server) = serve(&tenant);
    let file = "[[lists]]\nname = \"gone\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\nenabled = false\n\
                [[lists]]\nname = \"gone\"\ntenants = [\"eu3\"]\nitems = [\"z\"]\nappend = true\n";
    let ws = workspace(&server.uri(), file, &[]);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "13", "kind": "list", "name": "gone", "version": 1}),
            json!({"append": true, "id": "14", "kind": "list", "name": "gone", "version": 1}),
        ],
    );
    snapshot(
        ws.path(),
        r#"[{"appends":[14],"ids":[13,14],"items":["x","z"],"managed":[],"name":"gone"}]"#,
    );
    let (_, document, _) = json_run(ws.path(), &["--retire-definitions"]);
    let results = rows(&document, "results");
    let append = results
        .iter()
        .find(|row| text(row, "name") == "gone" && row.get("append") == Some(&Json::Bool(true)))
        .unwrap();
    assert_ne!(text(append, "status"), "failed", "{append:?}");
    let base = results
        .iter()
        .find(|row| text(row, "name") == "gone" && row.get("append") == Some(&Json::Bool(false)))
        .unwrap();
    assert!(
        text(base, "error").starts_with("sysdig_falco_in_use"),
        "{base:?}"
    );
    assert!(tenant.ids("list").contains(&13));
}

#[test]
fn retiring_a_base_drops_the_state_entries_of_appends_that_stayed_recorded() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "gone", false, json!({"items": ["x"]}));
    tenant.hold("list", 14, "gone", true, json!({"items": ["z"]}));
    // The append's own delete is refused, so its state entry stays; the base
    // then goes, and Sysdig takes the append with it.
    tenant.fail("DELETE", "/api/secure/falco/lists/14", 400);
    let (_rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), CI_RUNNERS, &[]);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "13", "kind": "list", "name": "gone", "version": 1}),
            json!({"append": true, "id": "14", "kind": "list", "name": "gone", "version": 1}),
        ],
    );
    snapshot(
        ws.path(),
        r#"[{"appends":[14],"ids":[13,14],"items":["x","z"],"managed":[],"name":"gone"}]"#,
    );
    let (_, document, err) = json_run(ws.path(), &["--retire-definitions"]);
    let held = state(ws.path()).unwrap();
    let names: Vec<(&str, bool)> = held["entries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            (
                entry["name"].as_str().unwrap(),
                entry["append"].as_bool().unwrap(),
            )
        })
        .collect();
    assert!(!tenant.ids("list").contains(&13), "{document:?}\n{err}");
    assert_eq!(names, [("ci_runners", false)], "{held}");
}

#[test]
fn a_dry_run_narrowed_by_uuid_or_file_plans_no_removal() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "gone_list", false, json!({"items": ["x"]}));
    let (_rt, server) = serve(&tenant);
    for narrow in [["--uuid", RULE], ["--file", "objects/rules/shell.yaml"]] {
        let ws = workspace(
            &server.uri(),
            CI_RUNNERS,
            &[("shell.yaml", tuning_rule("PRODUCTION"))],
        );
        record(
            ws.path(),
            &[
                json!({"append": false, "id": "13", "kind": "list", "name": "gone_list", "version": 1}),
            ],
        );
        let (code, out, err) = cli(
            ws.path(),
            &[
                "--json",
                "deploy",
                "--strategy",
                "RELEASE",
                "--dry-run",
                narrow[0],
                narrow[1],
            ],
        );
        assert_eq!(code, 0, "{narrow:?}: {out}\n{err}");
        assert!(
            !out.contains("gone_list"),
            "{narrow:?}: a narrowed run plans no removal: {out}"
        );
    }
}

#[test]
fn a_failed_rule_leaves_every_base_in_place_with_one_retire_skipped_warning() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "gone_a", false, json!({"items": ["x"]}));
    tenant.hold("list", 14, "gone_b", false, json!({"items": ["y"]}));
    tenant.fail("POST", "/api/secure/rules", 400);
    let (_rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "13", "kind": "list", "name": "gone_a", "version": 1}),
            json!({"append": false, "id": "14", "kind": "list", "name": "gone_b", "version": 1}),
        ],
    );
    snapshot(
        ws.path(),
        r#"[{"appends":[],"ids":[13],"items":["x"],"managed":[],"name":"gone_a"},{"appends":[],"ids":[14],"items":["y"],"managed":[],"name":"gone_b"}]"#,
    );
    let (_, _, err) = json_run(ws.path(), &["--retire-definitions"]);
    assert_eq!(
        err.matches("sysdig_falco_retire_skipped").count(),
        1,
        "{err}"
    );
    assert!(tenant.ids("list").contains(&13) && tenant.ids("list").contains(&14));
}

#[test]
fn a_real_run_narrowed_by_uuid_or_file_deletes_and_retires_nothing() {
    for narrow in [["--uuid", RULE], ["--file", "objects/rules/shell.yaml"]] {
        let tenant = Tenant::new();
        tenant.hold("list", 13, "gone_list", false, json!({"items": ["x"]}));
        tenant.hold("macro", 12, "hook", true, json!({"condition": "or a"}));
        let (rt, server) = serve(&tenant);
        let ws = workspace(
            &server.uri(),
            CI_RUNNERS,
            &[("shell.yaml", tuning_rule("PRODUCTION"))],
        );
        record(
            ws.path(),
            &[
                json!({"append": false, "id": "13", "kind": "list", "name": "gone_list", "version": 1}),
                json!({"append": true, "id": "12", "kind": "macro", "name": "hook", "version": 1}),
            ],
        );
        let (code, out, err) = cli(
            ws.path(),
            &[
                "--json",
                "deploy",
                "--platform",
                "sysdig",
                "--strategy",
                "RELEASE",
                narrow[0],
                narrow[1],
            ],
        );
        assert_eq!(code, 0, "{narrow:?}: {out}\n{err}");
        let requests = sent(&rt, &server);
        assert!(
            !requests.iter().any(|line| line.starts_with("DELETE")),
            "{narrow:?}: {requests:?}"
        );
        assert_eq!(
            state(ws.path()).unwrap()["entries"]
                .as_array()
                .unwrap()
                .len(),
            3
        );
    }
}

#[test]
fn a_create_whose_state_is_hidden_by_gitignore_is_refused_as_ignored_before_any_request() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), CI_RUNNERS, &[]);
    std::fs::write(ws.path().join(".gitignore"), ".opentide/states/\n").unwrap();
    let (code, out, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 1, "{out:?}\n{err}");
    let results = rows(&out, "results");
    let row = results
        .iter()
        .find(|row| text(row, "name") == "ci_runners")
        .unwrap();
    let error = text(row, "error");
    assert!(
        error.contains("deployment_state_ignored") || error.contains("ignore"),
        "{error}"
    );
    assert!(!error.contains("in this CI run"), "{error}");
    assert!(
        sent(&rt, &server)
            .iter()
            .all(|line| !line.starts_with("POST"))
    );
}

#[test]
fn a_retirable_base_keeps_the_state_of_an_append_whose_delete_failed() {
    let tenant = Tenant::new();
    tenant.hold("list", 13, "gone", false, json!({"items": ["x"]}));
    tenant.hold("list", 14, "gone", true, json!({"items": ["z"]}));
    tenant.fail("DELETE", "/api/secure/falco/lists/14", 400);
    let (_rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), CI_RUNNERS, &[]);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "13", "kind": "list", "name": "gone", "version": 1}),
            json!({"append": true, "id": "14", "kind": "list", "name": "gone", "version": 1}),
        ],
    );
    // No `--retire-definitions`: the base is only reported retirable, and the
    // append whose delete the tenant refused stays recorded with it.
    let (_, document, _) = json_run(ws.path(), &[]);
    let results = rows(&document, "results");
    let base = results
        .iter()
        .find(|row| text(row, "name") == "gone" && row.get("append") == Some(&Json::Bool(false)))
        .unwrap();
    assert_eq!(text(base, "action"), "retirable", "{base:?}");
    let held = state(ws.path()).unwrap();
    let kept: Vec<(&str, bool)> = held["entries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            (
                entry["name"].as_str().unwrap(),
                entry["append"].as_bool().unwrap(),
            )
        })
        .collect();
    assert!(
        kept.contains(&("gone", true)) && kept.contains(&("gone", false)),
        "{held}"
    );
}

#[test]
fn a_tenant_the_run_does_not_open_gets_no_definition_request_and_the_other_gets_its_own() {
    let (one, other) = (Tenant::new(), Tenant::new());
    let ((rt_one, server_one), (rt_other, server_other)) = (serve(&one), serve(&other));
    let file = "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\", \"us2\"]\nitems = [\"gitlab-runner\"]\n";
    let ws = workspace(&server_one.uri(), file, &[]);
    // `us2` is deployed by `PREVIEW` runs only; this is a `RELEASE` run.
    std::fs::write(
        ws.path().join(".opentide/configurations/platforms/sysdig.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n\
             [[tenants]]\nname = \"eu3\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\nurl = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\n\
             [[tenants]]\nname = \"us2\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nurl = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n{ENTRIES}{file}",
            server_one.uri(),
            server_other.uri()
        ),
    )
    .unwrap();
    let dry = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--all",
            "--dry-run",
        ],
    );
    assert_eq!(dry.0, 0, "{}\n{}", dry.1, dry.2);
    assert!(dry.1.contains("eu3") && !dry.1.contains("us2"), "{}", dry.1);
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--all",
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(
        sent(&rt_one, &server_one)
            .iter()
            .any(|line| line == "POST /api/secure/falco/lists")
    );
    assert!(
        sent(&rt_other, &server_other).is_empty(),
        "no request reaches us2"
    );
    assert_eq!(one.ids("list"), [7000]);
    assert!(other.ids("list").is_empty());
}

/// The macro `ci_shell_noise`, which names the list `ci_runners`, and the
/// rule that names the macro.
const NOISE: &str = "[[macros]]\nname = \"ci_shell_noise\"\ntenants = [\"eu3\"]\n\
                     condition = \"proc.name in (ci_runners)\"\n";

/// A committed snapshot of tenant `eu3` that holds the macro and the list
/// as the first deploy left them (ids 7001 and 7000).
fn noise_snapshot(ws: &Path) {
    let folder = ws.join(".opentide/catalogs/sysdig/eu3");
    std::fs::create_dir_all(&folder).unwrap();
    for (file, body) in [
        (
            "meta.json",
            r#"{"taken":"2026-12-11T00:00:00Z","tenant":"eu3","url":"https://sysdig.invalid"}"#,
        ),
        ("policies.json", "[]"),
        ("rules.json", "[]"),
        (
            "macros.json",
            r#"[{"appends":[],"condition":"proc.name in (ci_runners)","ids":[7001],"name":"ci_shell_noise"}]"#,
        ),
        (
            "lists.json",
            r#"[{"appends":[],"ids":[7000],"items":["gitlab-runner"],"managed":[],"name":"ci_runners"}]"#,
        ),
    ] {
        std::fs::write(folder.join(file), body).unwrap();
    }
}

/// #3547: a list, a macro that names it and a rule that names the macro are
/// retired in one run: the rule first, then the macro, then the list, though
/// the snapshot, taken before the run, shows the rule's macro naming the list.
#[test]
fn a_rule_and_the_definitions_it_depends_on_are_retired_in_one_run_in_dependency_order() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let both = format!("{CI_RUNNERS}\n{NOISE}");
    let rule = tuning_rule("PRODUCTION").replace("(ci_runners)", "(ci_shell_noise)");
    let ws = workspace(&server.uri(), &both, &[("shell.yaml", rule.clone())]);
    // The first deploy creates the list, the macro and the rule.
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    assert_eq!(tenant.ids("list"), [7000]);
    assert_eq!(tenant.ids("macro"), [7001]);
    let shard = ws
        .path()
        .join(format!(".opentide/states/deployment/{RULE}.json"));
    assert!(shard.exists());
    // The rule's file and both entries go; one inert rule stays, so the run
    // reads a rule at all.
    std::fs::remove_file(ws.path().join("objects/rules/shell.yaml")).unwrap();
    let inert = tuning_rule("DESIGN")
        .replace(RULE, "00000000-0000-4000-8099-000000000204")
        .replace("(ci_runners)", "(bash)");
    std::fs::write(ws.path().join("objects/rules/inert.yaml"), inert).unwrap();
    set_entries(ws.path(), "");
    noise_snapshot(ws.path());
    let (code, document, err) = json_run(ws.path(), &["--prune", "--retire-definitions"]);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let requests = sent(&rt, &server);
    let rule_gone = at(&requests, "DELETE /api/secure/rules/7002");
    let macro_gone = at(&requests, "DELETE /api/secure/falco/macros/7001");
    let list_gone = at(&requests, "DELETE /api/secure/falco/lists/7000");
    assert!(
        rule_gone < macro_gone && macro_gone < list_gone,
        "{requests:?}"
    );
    assert!(tenant.ids("list").is_empty() && tenant.ids("macro").is_empty());
    assert!(!shard.exists());
    assert!(state(ws.path()).is_none_or(|held| held["entries"].as_array().unwrap().is_empty()));
    let retired: Vec<&str> = rows(&document, "results")
        .into_iter()
        .filter(|row| text(row, "action") == "retire")
        .map(|row| text(row, "name"))
        .collect();
    assert_eq!(retired, ["ci_shell_noise", "ci_runners"], "{document:?}");
}

/// A rule that names no policy and is no tuning, so it joins the tenant's
/// listed policies by type.
fn joining_rule() -> String {
    format!(
        "name: Shell in a container\nmetadata:\n  uuid: {RULE}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Alerts.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    \
         schema: platform::sysdig::1.1\n    status: PRODUCTION\n    condition: spawned_process and container\n"
    )
}

/// sysdig-1.1, Policy resolution (#3531): a tenant that lists no policy has
/// none for a rule to join; the rule's row leads its error with the code
/// (`sysdig_policy_required: …`), as the connector's own codes do, so a
/// script keys on it, and nothing is written for it.
#[test]
fn a_rule_that_joins_no_policy_leads_its_error_with_the_code() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), "", &[("shell.yaml", joining_rule())]);
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 1, "{document:?}\n{err}");
    let failed: Vec<&str> = rows(&document, "results")
        .into_iter()
        .map(|row| text(row, "error"))
        .filter(|error| !error.is_empty())
        .collect();
    assert_eq!(failed.len(), 1, "{document:?}");
    assert!(
        failed[0].starts_with(&format!(
            "Rule {RULE} (Shell in a container): sysdig_policy_required: "
        )),
        "{}",
        failed[0]
    );
    assert!(
        !sent(&rt, &server)
            .iter()
            .any(|line| line == "POST /api/secure/rules"),
        "no rule is written for it"
    );
}

// ------------------------------------------------------------- drift fix

/// `opentide drift fix` toward the tenant (drift 1.4, "Toward the tenant"):
/// a deploy narrowed to the entries drift found, by their key on the tenant.
#[test]
fn drift_fix_deploys_only_the_definition_that_drifted_and_a_dry_run_sends_nothing() {
    let tenant = Tenant::new();
    // `ci_runners` was edited on the tenant; `unrelated` is as the file has it.
    tenant.hold(
        "list",
        7001,
        "ci_runners",
        false,
        json!({"items": ["gitlab-runner", "jenkins-agent"]}),
    );
    tenant.hold("list", 7002, "unrelated", false, json!({"items": ["y"]}));
    let (rt, server) = serve(&tenant);
    let file = format!(
        "{CI_RUNNERS}\n[[lists]]\nname = \"unrelated\"\ntenants = [\"eu3\"]\nitems = [\"y\"]\n"
    );
    let ws = workspace(&server.uri(), &file, &[]);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "7001", "kind": "list", "name": "ci_runners", "version": 1}),
            json!({"append": false, "id": "7002", "kind": "list", "name": "unrelated", "version": 1}),
        ],
    );
    let fix = [
        "--json",
        "drift",
        "fix",
        "--to",
        "tenant",
        "--platform",
        "sysdig",
    ];
    // A dry run reads, plans and writes nothing.
    let (code, out, err) = cli(ws.path(), &fix);
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
    assert_eq!(code, 0, "{out}\n{err}");
    assert_eq!(text(&document, "status"), "planned", "{out}");
    let requests = sent(&rt, &server);
    assert!(
        requests.iter().all(|line| line.starts_with("GET ")),
        "a dry run only reads: {requests:?}"
    );
    // The fix: one PUT, to the entry that drifted.
    let mut yes = fix.to_vec();
    yes.push("--yes");
    let (code, out, err) = cli(ws.path(), &yes);
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
    assert_eq!(code, 0, "{out}\n{err}");
    assert_eq!(text(&document, "status"), "passed", "{out}");
    let requests = sent(&rt, &server);
    let writes: Vec<&String> = requests
        .iter()
        .filter(|line| !line.starts_with("GET "))
        .collect();
    assert_eq!(writes, ["PUT /api/secure/falco/lists/7001"], "{requests:?}");
    let fixes = rows(&document, "fixes");
    assert_eq!(fixes.len(), 1, "{out}");
    assert_eq!(text(fixes[0], "kind"), "sysdig_falco_definition");
    assert_eq!(text(fixes[0], "result"), "applied");
    assert_eq!(text(fixes[0], "action"), "deploy");
    let deploy = rows(fixes[0], "deploy");
    assert_eq!(text(deploy[0], "id"), "list/ci_runners");
    // The tenant holds what the file says again, and a second comparison finds
    // nothing to fix.
    let (code, out, err) = cli(ws.path(), &["--json", "drift", "--platform", "sysdig"]);
    assert_eq!(code, 0, "{out}\n{err}");
}

/// A Datadog rule of the workspaces below.
const DATADOG_RULE: &str = "00000000-0000-4000-8099-000000000204";

/// The Datadog block of a rule, under `configurations:`.
const DATADOG_BLOCK: &str = "  datadog:\n    schema: platform::datadog::1.0\n    status: PRODUCTION\n    \
     queries:\n      - query: source:cloudtrail @evt.name:ConsoleLogin\n    \
     cases:\n      - condition: a > 5\n";

/// A rule deployed to Datadog alone.
fn datadog_rule() -> String {
    format!(
        "name: Watch the sign-ins\nmetadata:\n  uuid: {DATADOG_RULE}\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
         description: Watches them.\nconfigurations:\n{DATADOG_BLOCK}"
    )
}

/// Adds a Datadog platform to *ws* whose one tenant is named `eu3`, as the
/// Sysdig one is. Its keys are variables the runs below never set, so a real
/// run fails the tenant before it sends anything.
fn add_datadog(ws: &Path) {
    std::fs::write(
        ws.join(".opentide/configurations/platforms/datadog.toml"),
        "[platform]\nenabled = true\nname = \"Datadog Cloud SIEM\"\n\n[[tenants]]\nname = \"eu3\"\n\
         [tenants.setup]\nsite = \"datadoghq.eu\"\napi_key = \"$DATADOG_EU3_API_KEY\"\n\
         app_key = \"$DATADOG_EU3_APP_KEY\"\n",
    )
    .unwrap();
}

/// Only a Sysdig rule's row carries `policies`: the Datadog row of a rule
/// deployed to both, on a Datadog tenant named as the Sysdig one, has none.
#[test]
fn only_the_sysdig_row_of_a_rule_on_two_platforms_says_its_policies() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let rule = policy_rule("PRODUCTION").replace(
        "configurations:\n",
        &format!("configurations:\n{DATADOG_BLOCK}"),
    );
    let ws = workspace(&server.uri(), CI_RUNNERS, &[("watch.yaml", rule)]);
    add_datadog(ws.path());
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--strategy",
            "RELEASE",
            "--all",
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let document = Json::parse(&out).unwrap();
    let changes = rows(&document, "changes");
    let rule_row = |platform: &str| {
        changes
            .iter()
            .find(|row| text(row, "platform") == platform && text(row, "uuid") == RULE)
            .copied()
            .unwrap_or_else(|| panic!("no {platform} row in {out}"))
    };
    assert_eq!(rule_row("datadog").get("policies"), None, "{out}");
    let join = rule_row("sysdig")
        .get("policies")
        .and_then(|policies| policies.get("join"))
        .cloned();
    assert_eq!(
        join,
        Some(Json::Array(vec![Json::Int(102), Json::Int(103)])),
        "{out}"
    );
    assert!(sent(&rt, &server).is_empty(), "a dry run sends nothing");
}

/// The entries that left `sysdig.toml` go in Sysdig's own step, once, after
/// its rules: another platform of the run, before it, takes none of them.
#[test]
fn what_left_the_file_goes_in_sysdigs_step_alone() {
    let tenant = Tenant::new();
    tenant.hold("macro", 12, "hook", true, json!({"condition": "or a"}));
    let (rt, server) = serve(&tenant);
    // The Datadog rule's file comes first, and its platform with it.
    let ws = workspace(
        &server.uri(),
        CI_RUNNERS,
        &[
            ("a-datadog.yaml", datadog_rule()),
            ("shell.yaml", tuning_rule("PRODUCTION")),
        ],
    );
    add_datadog(ws.path());
    record(
        ws.path(),
        &[json!({"append": true, "id": "12", "kind": "macro", "name": "hook", "version": 1})],
    );
    let (code, out, err) = cli(
        ws.path(),
        &["--json", "deploy", "--strategy", "RELEASE", "--all"],
    );
    // Datadog's tenant has no keys: it fails, and the run with it.
    assert_eq!(code, 1, "{out}\n{err}");
    let document = Json::parse(&out).unwrap();
    let platforms: Vec<&str> = rows(&document, "results")
        .iter()
        .map(|row| text(row, "platform"))
        .collect();
    assert_eq!(platforms.first(), Some(&"datadog"), "{out}");
    let requests = sent(&rt, &server);
    let deletes = requests
        .iter()
        .filter(|line| *line == "DELETE /api/secure/falco/macros/12")
        .count();
    assert_eq!(deletes, 1, "{requests:?}");
    assert!(
        at(&requests, "POST /api/secure/rules")
            < at(&requests, "DELETE /api/secure/falco/macros/12"),
        "{requests:?}"
    );
    assert_eq!(tenant.ids("macro"), Vec::<i64>::new(), "the append went");
}

/// A run narrowed to rules that sends none to Sysdig has no entries to send
/// and does not read `sysdig.toml` (#3915): a broken file is not what it
/// reports, and the dry run says what the real run does. With `--platform
/// sysdig` both skip the platform for want of rules.
#[test]
fn a_narrowed_run_with_no_sysdig_rule_does_not_read_a_broken_file_as_entries() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        BROKEN_FILE,
        &[
            ("a-datadog.yaml", datadog_rule()),
            ("shell.yaml", tuning_rule("PRODUCTION")),
        ],
    );
    add_datadog(ws.path());
    for dry in [false, true] {
        let mut argv = vec!["--json", "deploy"];
        if dry {
            argv.push("--dry-run");
        }
        argv.extend([
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--uuid",
            DATADOG_RULE,
        ]);
        let (code, out, err) = cli(ws.path(), &argv);
        assert_eq!(code, 0, "dry run {dry}: {out}\n{err}");
        let document = Json::parse(&out).unwrap();
        assert_eq!(text(&document, "status"), "skipped", "dry run {dry}: {out}");
        assert_eq!(
            text(&document, "message"),
            "No rules to deploy for this platform",
            "dry run {dry}"
        );
        assert!(!out.contains("falco_definition_name"), "{out}");
    }
    assert!(sent(&rt, &server).is_empty(), "nothing is sent");
}

/// Without `--platform`, a run narrowed to a Datadog rule plans and sends
/// that rule alone, the dry run as the real run: a broken `sysdig.toml`, which
/// no rule of the run reaches, refuses neither (#3915).
#[test]
fn a_broken_file_does_not_refuse_a_run_narrowed_to_another_platforms_rule() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        BROKEN_FILE,
        &[
            ("a-datadog.yaml", datadog_rule()),
            ("shell.yaml", tuning_rule("PRODUCTION")),
        ],
    );
    add_datadog(ws.path());
    let argv = [
        "--json",
        "deploy",
        "--strategy",
        "RELEASE",
        "--uuid",
        DATADOG_RULE,
    ];
    // The real run gets as far as the Datadog tenant, whose keys are unset.
    let (code, out, err) = cli(ws.path(), &argv);
    assert!(!out.contains("falco_definition_name"), "{out}\n{err}");
    let run = Json::parse(&out).unwrap();
    let platforms: Vec<&str> = rows(&run, "results")
        .iter()
        .map(|row| text(row, "platform"))
        .collect();
    assert_eq!(platforms, ["datadog"], "{out}");
    assert_eq!(code, 1, "the Datadog tenant has no keys: {out}");
    let (code, out, err) = cli(
        ws.path(),
        &[&argv[..2], &["--dry-run"], &argv[2..]].concat(),
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let plan = Json::parse(&out).unwrap();
    assert_eq!(text(&plan, "status"), "completed", "{out}");
    let changes = rows(&plan, "changes");
    assert_eq!(changes.len(), 1, "{out}");
    assert_eq!(text(changes[0], "uuid"), DATADOG_RULE, "{out}");
    assert_eq!(text(changes[0], "platform"), "datadog", "{out}");
    assert!(sent(&rt, &server).is_empty(), "nothing is sent");
}

/// A full run for another platform does not read `sysdig.toml` either, the
/// dry run as the real run: a broken file refuses neither.
#[test]
fn a_broken_file_does_not_refuse_a_full_run_for_another_platform() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        BROKEN_FILE,
        &[
            ("a-datadog.yaml", datadog_rule()),
            ("shell.yaml", tuning_rule("PRODUCTION")),
        ],
    );
    add_datadog(ws.path());
    let argv = [
        "--json",
        "deploy",
        "--platform",
        "datadog",
        "--strategy",
        "RELEASE",
        "--all",
    ];
    // The real run gets as far as the Datadog tenant, whose keys are unset.
    let (code, out, err) = cli(ws.path(), &argv);
    assert!(!out.contains("falco_definition_name"), "{out}\n{err}");
    assert_eq!(code, 1, "the Datadog tenant has no keys: {out}");
    let (code, out, err) = cli(
        ws.path(),
        &[&argv[..2], &["--dry-run"], &argv[2..]].concat(),
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let plan = Json::parse(&out).unwrap();
    let changes = rows(&plan, "changes");
    assert_eq!(changes.len(), 1, "{out}");
    assert_eq!(text(changes[0], "uuid"), DATADOG_RULE, "{out}");
    assert!(sent(&rt, &server).is_empty(), "nothing is sent");
}

/// The `[[macros]]` entry of the ownership tests, and its condition.
const OWNED: &str =
    "[[macros]]\nname = \"noisy_shell\"\ncondition = \"proc.name = bash\"\ntenants = [\"eu3\"]\n";
const OWNED_CONDITION: &str = "proc.name = bash";
const INFLIGHT: &str = ".opentide/inflight/sysdig-falco/eu3.json";

/// The inflight record that lists `noisy_shell` as id 7 at version 1, staged
/// by change 41, written as the tenant's record; its text.
fn inflight(ws: &Path) -> String {
    let text = serde_json::to_string_pretty(&json!({
        "entries": [{
            "append": false,
            "changes": [{
                "number": 41,
                "platform": "github",
                "recorded_at": "2026-12-21T10:15:00+00:00",
                "url": "https://github.com/o/r/pull/41",
            }],
            "id": "7",
            "kind": "macro",
            "name": "noisy_shell",
            "version": 1,
        }],
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": "eu3",
    }))
    .unwrap();
    std::fs::create_dir_all(ws.join(INFLIGHT).parent().unwrap()).unwrap();
    std::fs::write(ws.join(INFLIGHT), &text).unwrap();
    text
}

/// The tenant holds `noisy_shell` as macro *id* with *condition*.
fn holding(id: i64, condition: &str) -> Tenant {
    let tenant = Tenant::new();
    tenant.hold(
        "macro",
        id,
        "noisy_shell",
        false,
        json!({"condition": condition}),
    );
    tenant
}

/// The requests that write: everything but the reads.
fn writes(rt: &tokio::runtime::Runtime, server: &MockServer) -> Vec<String> {
    sent(rt, server)
        .into_iter()
        .filter(|line| !line.starts_with("GET "))
        .collect()
}

/// The `error` of the `noisy_shell` row.
fn owned_error(document: &Json) -> String {
    let row = rows(document, "results")
        .into_iter()
        .find(|row| text(row, "name") == "noisy_shell")
        .unwrap_or_else(|| panic!("{}", document.to_compact()));
    text(row, "error").to_owned()
}

/// deployment-state 1.33: a production run updates an entry the inflight
/// record lists, by the record's id, records it in the state file, and leaves
/// the record as it was.
#[test]
fn a_record_owned_entry_is_updated_by_the_records_id_and_written_into_the_state_file() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let record = inflight(ws.path());
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["id"], "7", "{recorded}");
    assert_eq!(recorded["entries"][0]["version"], 2, "{recorded}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// An owned entry the tenant already holds as the file has it gets no write,
/// and is still written into the state file.
#[test]
fn a_record_owned_entry_that_is_unchanged_is_still_written_into_the_state_file() {
    let tenant = holding(7, OWNED_CONDITION);
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let record = inflight(ws.path());
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert!(
        writes(&rt, &server).is_empty(),
        "{:?}",
        writes(&rt, &server)
    );
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["id"], "7", "{recorded}");
    assert_eq!(recorded["entries"][0]["name"], "noisy_shell", "{recorded}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// An entry whose changes the forge reports all closed, whose key the run's
/// file defines for the tenant, is the one retire handed to production
/// (sysdig-falco 1.4): production binds it by the record's id, updates it to
/// the file's content and writes it into the state file; the record is left
/// for the next retire.
#[test]
fn a_closed_record_entry_the_file_defines_is_handed_to_production() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let record = inflight(ws.path());
    std::fs::write(
        ws.path().join("states.json"),
        r#"{"github": {"41": "closed"}}"#,
    )
    .unwrap();
    let (code, document, err) = json_run(ws.path(), &["--change-states", "states.json"]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["id"], "7", "{recorded}");
    assert_eq!(recorded["entries"][0]["name"], "noisy_shell", "{recorded}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// An entry handed to production is still checked by its id: the tenant's
/// entry under the record's id now has another name, so nothing is written,
/// the run fails, and the error names the inflight record, not the state
/// file (deployment-state 1.40).
#[test]
fn a_handed_entry_whose_id_holds_another_name_is_refused() {
    let tenant = Tenant::new();
    tenant.hold(
        "macro",
        7,
        "renamed_by_hand",
        false,
        json!({"condition": "proc.name = sh"}),
    );
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let record = inflight(ws.path());
    std::fs::write(
        ws.path().join("states.json"),
        r#"{"github": {"41": "closed"}}"#,
    )
    .unwrap();
    let (code, document, err) = json_run(ws.path(), &["--change-states", "states.json"]);
    assert_ne!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), Vec::<String>::new());
    let error = owned_error(&document);
    assert!(error.contains("'renamed_by_hand'"), "{error}");
    assert!(
        error.contains("the inflight record names this id"),
        "{error}"
    );
    assert!(!error.contains("the state file does not name"), "{error}");
    assert!(state(ws.path()).is_none());
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// An entry whose changes the forge reports all closed, whose key the run's
/// file does not define, is not the workspace's: a full run that retires
/// definitions neither binds nor retires it, and writes nothing of it.
#[test]
fn a_closed_record_entry_the_file_does_not_define_is_not_productions() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let other =
        "[[macros]]\nname = \"other\"\ncondition = \"proc.name = x\"\ntenants = [\"eu3\"]\n";
    let ws = workspace(&server.uri(), other, &[]);
    let record = inflight(ws.path());
    std::fs::write(
        ws.path().join("states.json"),
        r#"{"github": {"41": "closed"}}"#,
    )
    .unwrap();
    let (code, document, err) = json_run(
        ws.path(),
        &["--change-states", "states.json", "--retire-definitions"],
    );
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let out = document.to_compact();
    assert!(!out.contains("noisy_shell"), "{out}");
    assert_eq!(writes(&rt, &server), ["POST /api/secure/falco/macros"]);
    let recorded = state(ws.path()).unwrap();
    assert_eq!(
        recorded["entries"].as_array().unwrap().len(),
        1,
        "{recorded}"
    );
    assert_eq!(recorded["entries"][0]["name"], "other", "{recorded}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// The record binds by id: the name under another id, the recorded one gone,
/// is someone else's.
#[test]
fn a_record_owned_name_under_another_id_is_refused_as_name_taken() {
    let tenant = holding(8, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    inflight(ws.path());
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let error = owned_error(&document);
    assert!(error.starts_with("sysdig_falco_name_taken:"), "{error}");
    assert!(sent(&rt, &server).contains(&"GET /api/secure/falco/macros/7".to_owned()));
    assert!(
        writes(&rt, &server).is_empty(),
        "{:?}",
        writes(&rt, &server)
    );
    assert!(state(ws.path()).is_none());
}

/// A pull request's run binds the entry its record names (sysdig-falco 1.3,
/// "Pull-request staging"), whatever the change: one whose CI metadata names
/// no change updates it by the record's id, and writes neither the state
/// file nor the record, which it could not list itself in.
#[test]
fn a_pull_request_run_that_names_no_change_updates_the_recorded_entry_and_writes_nothing() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let record = inflight(ws.path());
    let mut argv = vec!["--json"];
    argv.extend(RUN);
    let (code, out, err) = cli_in(
        ws.path(),
        &argv,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    assert!(state(ws.path()).is_none());
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// A tenant that accepts no `RELEASE` run has no production: its record
/// makes nothing owned.
#[test]
fn a_preview_only_tenant_does_not_own_an_entry_by_the_record() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&config).unwrap().replace(
        "name = \"eu3\"\n[tenants.setup]",
        "name = \"eu3\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]",
    );
    std::fs::write(&config, text).unwrap();
    inflight(ws.path());
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let error = owned_error(&document);
    assert!(error.starts_with("sysdig_falco_name_taken:"), "{error}");
    assert!(
        writes(&rt, &server).is_empty(),
        "{:?}",
        writes(&rt, &server)
    );
    assert!(state(ws.path()).is_none());
}

/// A record that does not parse leaves the tenant's ownership unknown: the
/// run is refused before any request.
#[test]
fn a_record_out_of_shape_is_refused_and_nothing_is_sent() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    inflight(ws.path());
    std::fs::write(ws.path().join(INFLIGHT), "{").unwrap();
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_ne!(code, 0, "{}\n{err}", document.to_compact());
    let out = document.to_compact();
    assert!(out.contains("deployment_state_shape"), "{out}");
    // The record is named under the workspace, with `/` on every OS.
    assert!(
        out.contains(" .opentide/inflight/sysdig-falco/eu3.json ")
            || out.contains("\".opentide/inflight/sysdig-falco/eu3.json "),
        "{out}"
    );
    assert!(sent(&rt, &server).is_empty(), "nothing is sent");
    assert!(state(ws.path()).is_none());
}

/// The dry run's `noisy_shell` row of `changes`.
fn planned(document: &Json) -> &Json {
    rows(document, "changes")
        .into_iter()
        .find(|row| text(row, "name") == "noisy_shell")
        .unwrap_or_else(|| panic!("{}", document.to_compact()))
}

/// The dry run plans an entry the record owns as the real run sends it: an
/// update by the record's id, not a create, and it reads nothing.
#[test]
fn a_dry_run_plans_a_record_owned_entry_as_an_update() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let record = inflight(ws.path());
    let (code, document, err) = json_run(ws.path(), &["--dry-run"]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let row = planned(&document);
    assert_eq!(text(row, "action"), "update", "{}", row.to_compact());
    assert!(sent(&rt, &server).is_empty(), "a dry run sends nothing");
    assert!(state(ws.path()).is_none());
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// A pull request's dry run reads the record as its run does: the entry it
/// names is an update, not a create. A run that records nowhere (a push
/// without `RELEASE`) does not read it, and plans the create.
#[test]
fn a_pull_request_dry_run_plans_a_recorded_entry_as_an_update() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    inflight(ws.path());
    let mut argv = vec!["--json"];
    argv.extend(RUN);
    argv.push("--dry-run");
    let (_, out, err) = cli_in(
        ws.path(),
        &argv,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    );
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
    let row = planned(&document);
    assert_eq!(text(row, "action"), "update", "{}", row.to_compact());
    assert!(sent(&rt, &server).is_empty(), "a dry run sends nothing");
}

/// A record that does not read refuses the dry run as it refuses the run.
#[test]
fn a_dry_run_refuses_a_record_out_of_shape() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    inflight(ws.path());
    std::fs::write(ws.path().join(INFLIGHT), "{").unwrap();
    let (code, document, err) = json_run(ws.path(), &["--dry-run"]);
    assert_ne!(code, 0, "{}\n{err}", document.to_compact());
    assert!(
        document.to_compact().contains("deployment_state_shape"),
        "{}",
        document.to_compact()
    );
    assert!(sent(&rt, &server).is_empty());
}

/// The state file wins over the record for the same entry: the state binds
/// `noisy_shell` as id 7, a stale open change's record lists id 8, and the
/// update goes to 7.
#[test]
fn the_state_file_wins_over_a_stale_record_for_the_same_entry() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "7", "kind": "macro", "name": "noisy_shell", "version": 1}),
        ],
    );
    let text = inflight(ws.path()).replace("\"id\": \"7\"", "\"id\": \"8\"");
    std::fs::write(ws.path().join(INFLIGHT), text).unwrap();
    let (code, document, err) = json_run(ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["id"], "7", "{recorded}");
}

/// An owned entry is checked against the record's version, as a recorded one
/// is against the state file's: the tenant holds `noisy_shell` at version 3,
/// above the record's 1, so the update says the entry was changed there.
#[test]
fn a_record_owned_entry_is_checked_against_the_records_version() {
    let tenant = holding(7, "proc.name = sh");
    tenant
        .0
        .lock()
        .unwrap()
        .entries
        .get_mut(&("macro".to_owned(), 7))
        .unwrap()["version"] = 3.into();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    inflight(ws.path());
    let (code, document, err) = json_run(ws.path(), &[]);
    let out = document.to_compact();
    assert!(
        out.contains("sysdig_falco_changed") || err.contains("sysdig_falco_changed"),
        "{code}\n{out}\n{err}"
    );
    assert!(sent(&rt, &server).contains(&"GET /api/secure/falco/macros/7".to_owned()));
}

/// The `(id, action)` of each row of a document's `changes`.
fn planned_rows(document: &Json) -> Vec<(String, String)> {
    rows(document, "changes")
        .into_iter()
        .map(|row| (text(row, "id").to_owned(), text(row, "action").to_owned()))
        .collect()
}

/// #4359: a `RELEASE` push's dry run folds the name-keyed records before it
/// plans, so a macro a merged pull request created and `sysdig.toml` no
/// longer defines is in the state file the plan reads: `retirable`, or with
/// `--retire-definitions` a `retire`, as the push's deploy plans it. With
/// the change still open, the record keeps it and nothing is planned for
/// it. The dry run writes nothing and sends nothing.
#[test]
fn a_release_push_dry_run_retires_a_merged_entry_the_file_dropped_as_the_deploy_plans() {
    let push = [("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")];
    for (answer, retire, expected) in [
        ("merged", false, "retirable"),
        ("merged", true, "retire"),
        ("open", false, ""),
        ("open", true, ""),
    ] {
        let run = |dry: bool| {
            let tenant = holding(7, OWNED_CONDITION);
            let (rt, server) = serve(&tenant);
            let ws = workspace(&server.uri(), CI_RUNNERS, &[]);
            let record = inflight(ws.path());
            let states = ws.path().join("states.json");
            std::fs::write(&states, format!(r#"{{"github": {{"41": "{answer}"}}}}"#)).unwrap();
            let mut argv = vec!["--json"];
            argv.extend(RUN);
            argv.extend(["--change-states", states.to_str().unwrap()]);
            if dry {
                argv.push("--dry-run");
            }
            if retire {
                argv.push("--retire-definitions");
            }
            let (_, out, err) = cli_in(ws.path(), &argv, &push);
            let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
            if dry {
                // Nothing written or sent: the record as it was, no state file.
                assert_eq!(
                    std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
                    record
                );
                assert!(state(ws.path()).is_none(), "{:?}", state(ws.path()));
                assert!(
                    writes(&rt, &server).is_empty(),
                    "{:?}",
                    writes(&rt, &server)
                );
            }
            let noisy: Vec<String> = planned_rows(&document)
                .into_iter()
                .filter(|(id, _)| id.contains("noisy_shell"))
                .map(|(_, action)| action)
                .collect();
            (noisy, document, err)
        };
        let expected: Vec<String> = [expected]
            .into_iter()
            .filter(|action| !action.is_empty())
            .map(str::to_owned)
            .collect();
        let (dry, document, err) = run(true);
        assert_eq!(
            dry,
            expected,
            "{answer} {retire}: {}\n{err}",
            document.to_compact()
        );
        let (deployed, document, err) = run(false);
        assert_eq!(
            deployed,
            dry,
            "{answer} {retire}: {}\n{err}",
            document.to_compact()
        );
    }
}

/// The environment of a GitHub pull request run whose event file, written in
/// *dir*, names pull request *number*: it records in the inflight records.
fn pull_request(dir: &Path, number: u64) -> Vec<(String, String)> {
    let event = dir.join(format!("event-{number}.json"));
    std::fs::write(
        &event,
        format!(
            "{{\"pull_request\": {{\"number\": {number}, \"html_url\": \
             \"https://github.com/o/r/pull/{number}\"}}}}"
        ),
    )
    .unwrap();
    vec![
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
        (
            "GITHUB_EVENT_PATH".to_owned(),
            event.to_str().unwrap().to_owned(),
        ),
    ]
}

/// [`RUN`] as pull request *number*'s run, with *extra* arguments: its exit
/// code, its `--json` document and its standard error.
fn pull_request_run(ws: &Path, number: u64, extra: &[&str]) -> (i32, Json, String) {
    let events = tempfile::tempdir().unwrap();
    let env = pull_request(events.path(), number);
    let pairs: Vec<(&str, &str)> = env
        .iter()
        .map(|(name, value)| (name.as_str(), value.as_str()))
        .collect();
    let mut argv = vec!["--json"];
    argv.extend(RUN);
    argv.extend(extra);
    let (code, out, err) = cli_in(ws, &argv, &pairs);
    (
        code,
        Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}")),
        err,
    )
}

/// The tenant's Falco inflight record, parsed, if there is one.
fn falco_record(ws: &Path) -> Option<Value> {
    let text = std::fs::read_to_string(ws.join(INFLIGHT)).ok()?;
    Some(serde_json::from_str(&text).unwrap())
}

/// The numbers of the changes that hold the record's entry `noisy_shell`.
fn holders(record: &Value) -> Vec<u64> {
    record["entries"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == "noisy_shell")
        .unwrap()["changes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|change| change["number"].as_u64().unwrap())
        .collect()
}

/// sysdig-falco 1.3, "Pull-request staging": a pull request's create is
/// recorded in the tenant's inflight record with the change, never in the
/// state file.
#[test]
fn a_pull_request_run_creates_an_entry_and_records_it_with_its_change() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["POST /api/secure/falco/macros"]);
    assert!(state(ws.path()).is_none(), "a pull request writes no state");
    let record = falco_record(ws.path()).unwrap();
    let entry = &record["entries"][0];
    assert_eq!(entry["id"], "7000", "{record}");
    assert_eq!(entry["kind"], "macro", "{record}");
    assert_eq!(entry["append"], false, "{record}");
    assert_eq!(entry["version"], 1, "{record}");
    assert_eq!(holders(&record), [42]);
    let change = &entry["changes"][0];
    assert_eq!(change["url"], "https://github.com/o/r/pull/42");
    assert!(change.get("version").is_none(), "{record}");
    let row = rows(&document, "results")
        .into_iter()
        .find(|row| text(row, "name") == "noisy_shell")
        .unwrap();
    assert_eq!(text(row, "external_id"), "7000", "{}", row.to_compact());
}

/// A rerun, or another change, finds the entry by the record's id, logs
/// `sysdig_falco_entry_adopted` without raising the warning exit, updates
/// it, and lists itself as a holder; the state file is never written.
#[test]
fn a_pull_request_run_binds_the_entry_its_record_names_and_lists_its_change() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    inflight(ws.path());
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    assert!(
        !sent(&rt, &server)
            .iter()
            .any(|line| line.contains("groups?name=")),
        "a bound entry is read by its id, not looked up"
    );
    assert!(err.contains("sysdig_falco_entry_adopted"), "{err}");
    assert!(state(ws.path()).is_none());
    let record = falco_record(ws.path()).unwrap();
    assert_eq!(holders(&record), [41, 42]);
    assert_eq!(record["entries"][0]["id"], "7");
    assert_eq!(record["entries"][0]["version"], 2, "{record}");
    // Unchanged on the next run: still bound, still listed once.
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    assert_eq!(holders(&falco_record(ws.path()).unwrap()), [41, 42]);
}

/// An entry whose recorded id the tenant no longer holds is created again:
/// the run logs `sysdig_falco_recreated`, and never that it adopted
/// the entry.
#[test]
fn a_pull_request_run_whose_recorded_entry_is_gone_creates_it_and_adopts_nothing() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    inflight(ws.path());
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["POST /api/secure/falco/macros"]);
    assert!(err.contains("sysdig_falco_recreated"), "{err}");
    assert!(!err.contains("sysdig_falco_entry_adopted"), "{err}");
    let record = falco_record(ws.path()).unwrap();
    assert_eq!(record["entries"][0]["id"], "7000", "{record}");
    assert_eq!(holders(&record), [41, 42]);
}

/// The record binds a tenant that only pull requests reach, too: there it is
/// the tenant's state.
#[test]
fn a_pull_request_run_binds_the_record_of_a_preview_only_tenant() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&config).unwrap().replace(
        "name = \"eu3\"\n[tenants.setup]",
        "name = \"eu3\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]",
    );
    std::fs::write(&config, text).unwrap();
    inflight(ws.path());
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    assert_eq!(holders(&falco_record(ws.path()).unwrap()), [41, 42]);
}

/// The state file wins over the record for the same key: the pull request
/// updates the state file's id, and the record is left as it was.
#[test]
fn in_a_pull_request_the_state_file_wins_over_the_record() {
    let tenant = holding(7, "proc.name = sh");
    tenant.hold(
        "macro",
        8,
        "other",
        false,
        json!({"condition": "proc.name = sh"}),
    );
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "7", "kind": "macro", "name": "noisy_shell", "version": 1}),
        ],
    );
    let text = inflight(ws.path()).replace("\"7\"", "\"8\"");
    std::fs::write(ws.path().join(INFLIGHT), &text).unwrap();
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    assert!(!err.contains("sysdig_falco_entry_adopted"), "{err}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        text
    );
}

/// An entry of the key that neither file names is never taken over: it stays
/// `sysdig_falco_name_taken`, and the message says what to do
/// (sysdig-falco 1.3, "A fork, or a run that cannot publish the record").
#[test]
fn a_pull_request_never_adopts_an_unrecorded_entry_and_says_what_to_do() {
    let tenant = holding(9, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let error = owned_error(&document);
    assert!(error.starts_with("sysdig_falco_name_taken:"), "{error}");
    assert!(error.contains("tenant 'eu3'"), "{error}");
    assert!(error.contains("Rerun from a branch"), "{error}");
    assert!(
        writes(&rt, &server).is_empty(),
        "{:?}",
        writes(&rt, &server)
    );
    assert!(falco_record(ws.path()).is_none());
    assert!(state(ws.path()).is_none());
}

/// A pull request's lookup has the staging outcomes: two bases of the name
/// are `sysdig_falco_entry_duplicated`, and nothing is written.
#[test]
fn a_pull_request_over_two_bases_of_the_name_is_duplicated() {
    let tenant = holding(9, "proc.name = sh");
    tenant.hold(
        "macro",
        10,
        "noisy_shell",
        false,
        json!({"condition": "proc.name = sh"}),
    );
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let error = owned_error(&document);
    assert!(
        error.starts_with("sysdig_falco_entry_duplicated:"),
        "{error}"
    );
    assert!(error.contains("ids 9, 10"), "{error}");
    assert!(writes(&rt, &server).is_empty());
    assert!(falco_record(ws.path()).is_none());
}

/// A create the record cannot take after Sysdig made the entry is reported
/// with the id, as `deployment_state_write_failed`: here the id Sysdig
/// answers is one the record holds under `duplicates`.
#[test]
fn a_record_that_cannot_take_a_created_entry_reports_its_id() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let held = serde_json::to_string_pretty(&json!({
        "duplicates": [{"append": false, "id": "7000", "kind": "list", "name": "elsewhere"}],
        "entries": [],
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": "eu3",
    }))
    .unwrap();
    std::fs::create_dir_all(ws.path().join(INFLIGHT).parent().unwrap()).unwrap();
    std::fs::write(ws.path().join(INFLIGHT), &held).unwrap();
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["POST /api/secure/falco/macros"]);
    let error = owned_error(&document);
    assert!(
        error.starts_with("deployment_state_write_failed:"),
        "{error}"
    );
    assert!(error.contains("(id 7000)"), "{error}");
    assert!(error.contains("tenant eu3"), "{error}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        held
    );
    assert!(state(ws.path()).is_none());
}

/// deployment-state "Drift": on a tenant that only pull requests reach, the
/// Falco inflight record is the tenant's state, read as a pull-request run
/// reads it: the entry it records is compared by its id, not
/// `not_deployed`. A tenant that accepts `RELEASE` keeps its state in the
/// state file alone.
#[test]
fn on_a_preview_only_tenant_drift_reads_the_entry_the_inflight_record_holds() {
    for (preview_only, read) in [(true, true), (false, false)] {
        let tenant = holding(7, OWNED_CONDITION);
        let (rt, server) = serve(&tenant);
        let ws = workspace(&server.uri(), OWNED, &[]);
        if preview_only {
            let config = ws
                .path()
                .join(".opentide/configurations/platforms/sysdig.toml");
            let text = std::fs::read_to_string(&config).unwrap().replace(
                "name = \"eu3\"\n[tenants.setup]",
                "name = \"eu3\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]",
            );
            std::fs::write(&config, text).unwrap();
        }
        let record = inflight(ws.path());
        let (code, out, err) = cli(
            ws.path(),
            &[
                "--json",
                "drift",
                "--platform",
                "sysdig",
                "--kind",
                "sysdig_falco_definition",
            ],
        );
        let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
        let states: Vec<&str> = rows(&document, "findings")
            .into_iter()
            .map(|row| text(row, "state"))
            .collect();
        let reads = sent(&rt, &server);
        if read {
            assert_eq!(code, 0, "{out}\n{err}");
            assert!(states.is_empty(), "{out}");
            assert!(
                reads
                    .iter()
                    .any(|line| line == "GET /api/secure/falco/macros/7"),
                "{reads:?}"
            );
        } else {
            assert_eq!(states, ["not_deployed"], "{out}");
            assert!(
                !reads.iter().any(|line| line.contains("/macros/7")),
                "{reads:?}"
            );
        }
        assert!(state(ws.path()).is_none());
        assert_eq!(
            std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
            record
        );
    }
}

/// A run that neither persists state nor records in the inflight record (a
/// push run without `RELEASE`) creates a base, which its next run finds by
/// name, but never an append: nothing would find that copy again, and each
/// run would add another (#4571's review, S2).
#[test]
fn a_push_run_that_records_nowhere_refuses_an_append_create_but_not_a_base() {
    let tenant = Tenant::new();
    tenant.hold("macro", 5, "hook", false, json!({"condition": "a"}));
    let (rt, server) = serve(&tenant);
    let file = format!(
        "{CI_RUNNERS}\n[[macros]]\nname = \"hook\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"or b\"\n"
    );
    // A rule the PREVIEW run deploys, so that it opens the tenant at all.
    let staged = tuning_rule("STAGING").replace("(ci_runners)", "(ci_runners) and not hook");
    let ws = workspace(&server.uri(), &file, &[("staged.yaml", staged)]);
    let (code, out, err) = cli_in(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--all",
        ],
        &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")],
    );
    assert_eq!(code, 1, "{out}\n{err}");
    let document = Json::parse(&out).unwrap();
    let results = rows(&document, "results");
    let hook = results
        .iter()
        .find(|row| text(row, "name") == "hook")
        .unwrap();
    let error = text(hook, "error");
    assert!(
        error.starts_with("deployment_state_unpersisted:"),
        "{error}"
    );
    assert!(
        error.contains("Sysdig Falco append on tenant \"eu3\" in this CI run cannot be kept"),
        "{error}"
    );
    assert_eq!(
        writes(&rt, &server),
        ["POST /api/secure/falco/lists"],
        "the base is created, the append is not"
    );
    assert!(state(ws.path()).is_none());
    assert!(!ws.path().join(INFLIGHT).exists());
}

/// #4571's review, S1: on a `PREVIEW`-only tenant, an entry only the
/// inflight record binds is a pull request's staging copy. `drift` compares
/// it and marks it `inflight_record_staged`; `drift fix --to tenant` only
/// reports it, since a deploy that reads the state file alone would create a
/// second copy.
#[test]
fn drift_fix_only_reports_an_entry_the_inflight_record_alone_binds() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let toml = std::fs::read_to_string(&config).unwrap().replace(
        "name = \"eu3\"\n[tenants.setup]",
        "name = \"eu3\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]",
    );
    std::fs::write(&config, toml).unwrap();
    let record = inflight(ws.path());
    let kind = ["--kind", "sysdig_falco_definition"];
    let (code, out, err) = cli(
        ws.path(),
        &[&["--json", "drift", "--platform", "sysdig"][..], &kind].concat(),
    );
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
    assert_eq!(code, 1, "{out}\n{err}");
    let findings = rows(&document, "findings");
    assert_eq!(findings.len(), 1, "{out}");
    assert_eq!(text(findings[0], "state"), "drifted", "{out}");
    assert!(out.contains("inflight_record_staged"), "{out}");
    let (code, out, err) = cli(
        ws.path(),
        &[
            &[
                "--json",
                "drift",
                "fix",
                "--to",
                "tenant",
                "--yes",
                "--platform",
                "sysdig",
            ][..],
            &kind,
        ]
        .concat(),
    );
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
    assert_ne!(code, 0, "{out}\n{err}");
    let fixes = rows(&document, "fixes");
    assert_eq!(fixes.len(), 1, "{out}");
    assert_eq!(text(fixes[0], "result"), "reported", "{out}");
    assert_eq!(
        text(fixes[0], "reason_code"),
        "held_by_inflight_record",
        "{out}"
    );
    assert!(
        writes(&rt, &server).is_empty(),
        "{:?}",
        writes(&rt, &server)
    );
    assert!(state(ws.path()).is_none());
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// An update of the entry the record binds that Sysdig refuses lists no
/// change: the run holds nothing it did not write (#4571's review).
#[test]
fn a_pull_request_run_whose_update_fails_does_not_list_its_change() {
    let tenant = holding(7, "proc.name = sh");
    tenant.fail("PUT", "/api/secure/falco/macros/7", 400);
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), OWNED, &[]);
    let record = inflight(ws.path());
    let (code, document, err) = pull_request_run(ws.path(), 42, &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["PUT /api/secure/falco/macros/7"]);
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
    assert!(state(ws.path()).is_none());
}

/// An inflight record that does not read on one `PREVIEW`-only tenant makes
/// that tenant's definitions `unreadable`, not every tenant's (#4571's
/// review): `lab` is compared as usual.
#[test]
fn an_unreadable_inflight_record_is_its_own_tenants_alone_in_drift() {
    let tenant = holding(7, OWNED_CONDITION);
    let (_rt, server) = serve(&tenant);
    let both = OWNED.replace("tenants = [\"eu3\"]", "tenants = [\"eu3\", \"lab\"]");
    let ws = workspace(&server.uri(), &both, &[]);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let url = server.uri();
    let toml = std::fs::read_to_string(&config)
        .unwrap()
        .replace(
            "name = \"eu3\"\n[tenants.setup]",
            "name = \"eu3\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]",
        )
        .replace(
            ENTRIES,
            &format!(
                "\n[[tenants]]\nname = \"lab\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
                 url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n{ENTRIES}"
            ),
        );
    std::fs::write(&config, toml).unwrap();
    std::fs::create_dir_all(ws.path().join(INFLIGHT).parent().unwrap()).unwrap();
    std::fs::write(ws.path().join(INFLIGHT), "{").unwrap();
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "drift",
            "--platform",
            "sysdig",
            "--kind",
            "sysdig_falco_definition",
        ],
    );
    assert_eq!(code, 1, "{out}\n{err}");
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
    let findings: Vec<(&str, &str)> = rows(&document, "findings")
        .into_iter()
        .map(|row| (text(row, "tenant"), text(row, "state")))
        .collect();
    assert_eq!(
        findings,
        [("eu3", "unreadable"), ("lab", "not_deployed")],
        "{out}"
    );
}

/// The arguments of a run of *strategies*, with *extra*.
fn argv_of<'a>(strategies: &[&'a str], extra: &[&'a str]) -> Vec<&'a str> {
    let mut argv = vec!["--json", "deploy", "--platform", "sysdig", "--all"];
    for strategy in strategies {
        argv.extend(["--strategy", strategy]);
    }
    argv.extend(extra);
    argv
}

/// The run of *argv* in *ws*, as pull request *number*'s or, with none, as
/// the push that merges it.
fn ci_run(ws: &Path, number: Option<u64>, argv: &[&str]) -> (i32, Json, String) {
    let events = tempfile::tempdir().unwrap();
    let env = match number {
        Some(number) => pull_request(events.path(), number),
        None => vec![
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ],
    };
    let pairs: Vec<(&str, &str)> = env
        .iter()
        .map(|(name, value)| (name.as_str(), value.as_str()))
        .collect();
    let (code, out, err) = cli_in(ws, argv, &pairs);
    (
        code,
        Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}")),
        err,
    )
}

/// `sysdig.toml` with production's tenant `eu3` (`RELEASE`) and `stage`
/// (`PREVIEW`) at *url*, `stage` with *token*, and the entries *falco*.
fn two_tenants(ws: &Path, url: &str, token: &str, falco: &str) {
    std::fs::write(
        ws.join(".opentide/configurations/platforms/sysdig.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n\
             [[tenants]]\nname = \"eu3\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\n\
             url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\n\
             [[tenants]]\nname = \"stage\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
             url = \"{url}\"\napi_token = \"{token}\"\n{ENTRIES}{falco}"
        ),
    )
    .unwrap();
}

/// `sysdig.toml`'s `ci_runners` on both tenants, with *item*.
fn shared_runners(item: &str) -> String {
    format!(
        "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\", \"stage\"]\nitems = [\"{item}\"]\n"
    )
}

/// The JSON file *path* of the workspace.
fn json_file(ws: &Path, path: &str) -> Value {
    let text = std::fs::read_to_string(ws.join(path)).unwrap_or_else(|_| panic!("no {path}"));
    serde_json::from_str(&text).unwrap()
}

const SAME_TOKEN: &str = "$SYSDIG_SECURE_API_TOKEN";

/// The rule's shard and its inflight id record.
fn rule_files() -> (String, String) {
    (
        format!(".opentide/states/deployment/{RULE}.json"),
        format!(".opentide/inflight/deployment/{RULE}.json"),
    )
}

/// deployment-state 1.46, "What left the file stays for production" (#4632):
/// a pull request that removes an append, and with `--retire-definitions` a
/// base, from a tenant that accepts `RELEASE` sends nothing for them; its dry
/// run says the same; the push after the merge deletes them.
#[test]
fn a_pull_request_leaves_what_left_the_file_to_the_production_run() {
    let tenant = holding(7, OWNED_CONDITION);
    tenant.hold(
        "macro",
        8,
        "added_to",
        true,
        json!({"condition": "or proc.name = sh"}),
    );
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), "", &[]);
    let entries = [
        json!({"append": true, "id": "8", "kind": "macro", "name": "added_to", "version": 1}),
        json!({"append": false, "id": "7", "kind": "macro", "name": "noisy_shell", "version": 1}),
    ];
    record(ws.path(), &entries);
    let before = state(ws.path());
    let both = ["PREVIEW", "RELEASE"];
    let retire = "--retire-definitions";
    let (code, document, err) =
        ci_run(ws.path(), Some(42), &argv_of(&both, &["--dry-run", retire]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let kept: Vec<(&str, bool)> = rows(&document, "changes")
        .into_iter()
        .map(|row| {
            (
                text(row, "name"),
                row.get("kept") == Some(&Json::Bool(true)),
            )
        })
        .collect();
    assert_eq!(kept.len(), 2, "{}", document.to_compact());
    assert!(
        kept.contains(&("noisy_shell", true)) && kept.contains(&("added_to", true)),
        "{kept:?}"
    );
    for (extra, names) in [
        (vec![], vec!["added_to"]),
        (vec![retire], vec!["added_to", "noisy_shell"]),
    ] {
        let (code, document, err) = ci_run(ws.path(), Some(42), &argv_of(&both, &extra));
        assert!(
            writes(&rt, &server).is_empty(),
            "{:?}",
            writes(&rt, &server)
        );
        assert_eq!(state(ws.path()), before);
        // What stays is shown kept, so the bulk guard does not count it.
        assert!(
            rows(&document, "changes")
                .iter()
                .all(|row| text(row, "action") == "retirable"
                    || row.get("kept") == Some(&Json::Bool(true))),
            "{}",
            document.to_compact()
        );
        for name in names {
            let row = rows(&document, "results")
                .into_iter()
                .find(|row| text(row, "name") == name)
                .unwrap_or_else(|| panic!("{name}: {}\n{err}", document.to_compact()));
            assert_eq!(text(row, "status"), "skipped", "{}", row.to_compact());
        }
        assert!(err.contains("deployment_state_shard_kept"), "{code} {err}");
    }
    // The push that merges it deletes the append.
    let (code, document, err) = ci_run(ws.path(), None, &argv_of(&both, &[]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(writes(&rt, &server), ["DELETE /api/secure/falco/macros/8"]);
}

/// The guard reads the backend, not the tenant's strategies alone: an append
/// that left the file of a `PREVIEW`-only tenant stays while a `RELEASE`
/// tenant is, or may be, of its backend, and is deleted on a backend of its
/// own.
#[test]
fn an_append_of_a_preview_tenant_goes_only_where_production_does_not_reach() {
    for (token, own_url, deleted) in [
        (SAME_TOKEN, false, false),
        ("$UNSET_TOKEN_NAME", false, false),
        (SAME_TOKEN, true, true),
    ] {
        let tenant = Tenant::new();
        tenant.hold(
            "macro",
            8,
            "added_to",
            true,
            json!({"condition": "or proc.name = sh"}),
        );
        let (rt, server) = serve(&tenant);
        let ws = workspace(&server.uri(), "", &[]);
        two_tenants(ws.path(), &server.uri(), token, "");
        if own_url {
            let config = ws
                .path()
                .join(".opentide/configurations/platforms/sysdig.toml");
            let text = std::fs::read_to_string(&config).unwrap().replacen(
                &format!("url = \"{}\"", server.uri()),
                "url = \"https://production.invalid\"",
                1,
            );
            std::fs::write(&config, text).unwrap();
        }
        let states = ws.path().join(".opentide/states/sysdig-falco");
        std::fs::create_dir_all(&states).unwrap();
        std::fs::write(
            states.join("stage.json"),
            json!({"entries": [{"append": true, "id": "8", "kind": "macro",
                    "name": "added_to", "version": 1}],
                   "schema": "sysdig.falco.state::1.0", "tenant": "stage"})
            .to_string(),
        )
        .unwrap();
        let mut extra = vec![("SYSDIG_SECURE_API_TOKEN", TOKEN)];
        if token != SAME_TOKEN {
            extra.push(("UNSET_TOKEN_NAME", "another-token-0123"));
        }
        let events = tempfile::tempdir().unwrap();
        let env = pull_request(events.path(), 42);
        extra.extend(
            env.iter()
                .map(|(name, value)| (name.as_str(), value.as_str())),
        );
        let (_, out, err) = cli_in(ws.path(), &argv_of(&["PREVIEW", "RELEASE"], &[]), &extra);
        let sent = writes(&rt, &server);
        assert_eq!(
            sent == ["DELETE /api/secure/falco/macros/8"],
            deleted,
            "{token} {own_url}: {sent:?}\n{out}\n{err}"
        );
        assert!(deleted || sent.is_empty(), "{sent:?}");
    }
}

/// #4633, a pull request through a `PREVIEW`-only tenant of production's
/// backend: the list and the tuning production deployed carry no marker, so
/// production's state file and shard bind them. Both are updated in place and
/// recorded for the staging tenant; production's files stay as they are.
#[test]
fn a_pull_request_updates_productions_list_and_tuning_through_the_staging_tenant() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        "",
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    two_tenants(ws.path(), &server.uri(), SAME_TOKEN, &shared_runners("a"));
    let (code, document, err) = ci_run(ws.path(), None, &argv_of(&["RELEASE"], &[]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let created = writes(&rt, &server);
    assert_eq!(
        created,
        ["POST /api/secure/falco/lists", "POST /api/secure/rules"]
    );
    let (shard, id_record) = rule_files();
    let production = (state(ws.path()), json_file(ws.path(), &shard));

    two_tenants(ws.path(), &server.uri(), SAME_TOKEN, &shared_runners("b"));
    std::fs::write(
        ws.path().join("objects/rules/shell.yaml"),
        tuning_rule("STAGING").replace("and not proc.name", "and evt.num > 0 and not proc.name"),
    )
    .unwrap();
    for run in 0..2 {
        let (code, document, err) = ci_run(ws.path(), Some(42), &argv_of(&["PREVIEW"], &[]));
        assert_eq!(code, 0, "run {run}: {}\n{err}", document.to_compact());
        assert_eq!(
            writes(&rt, &server)[2..],
            [
                "PUT /api/secure/falco/lists/7000",
                "PUT /api/secure/rules/7001"
            ],
            "run {run}: {err}"
        );
    }
    assert_eq!(production, (state(ws.path()), json_file(ws.path(), &shard)));
    let record = json_file(ws.path(), ".opentide/inflight/sysdig-falco/stage.json");
    assert_eq!(record["entries"][0]["id"], "7000", "{record}");
    let record = json_file(ws.path(), &id_record);
    assert_eq!(
        record["platforms"]["sysdig"]["stage"]["id"], "7001",
        "{record}"
    );
}

/// #4633, the other way: what a pull request created through the staging
/// tenant, the push that merges it takes over by the records, writes into
/// production's state file and shard, and creates nothing a second time.
#[test]
fn production_takes_over_the_list_and_tuning_the_staging_tenant_recorded() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), "", &[("shell.yaml", tuning_rule("STAGING"))]);
    two_tenants(ws.path(), &server.uri(), SAME_TOKEN, &shared_runners("a"));
    let (code, document, err) = ci_run(ws.path(), Some(42), &argv_of(&["PREVIEW"], &[]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let created = writes(&rt, &server);
    assert_eq!(
        created,
        ["POST /api/secure/falco/lists", "POST /api/secure/rules"]
    );
    std::fs::write(
        ws.path().join("objects/rules/shell.yaml"),
        tuning_rule("PRODUCTION"),
    )
    .unwrap();
    std::fs::write(
        ws.path().join("states.json"),
        r#"{"github": {"42": "merged"}}"#,
    )
    .unwrap();
    let (code, document, err) = ci_run(
        ws.path(),
        None,
        &argv_of(&["RELEASE"], &["--change-states", "states.json"]),
    );
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert!(
        writes(&rt, &server)
            .iter()
            .all(|line| !line.starts_with("DELETE"))
    );
    assert_eq!(
        writes(&rt, &server)
            .iter()
            .filter(|line| line.starts_with("POST"))
            .count(),
        2
    );
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["id"], "7000", "{recorded}");
    let shard = json_file(ws.path(), &rule_files().0);
    assert_eq!(shard["platforms"]["sysdig"]["eu3"]["id"], "7001", "{shard}");
    assert_eq!(
        shard["platforms"]["sysdig"]["eu3"]["tuning"], true,
        "{shard}"
    );
}

/// Where the setup does not show the two tenants to be one backend, nothing
/// is taken: the entry could be another organization's.
#[test]
fn nothing_is_taken_from_a_tenant_that_only_may_reach_the_same_backend() {
    let tenant = holding(7, "proc.name = sh");
    let (rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), "", &[]);
    let entry = OWNED.replace("[\"eu3\"]", "[\"stage\"]");
    two_tenants(ws.path(), &server.uri(), "$STAGE_TOKEN", &entry);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "7", "kind": "macro", "name": "noisy_shell", "version": 1}),
        ],
    );
    let events = tempfile::tempdir().unwrap();
    let env = pull_request(events.path(), 42);
    let mut extra = vec![("STAGE_TOKEN", "another-token-0123")];
    extra.extend(
        env.iter()
            .map(|(name, value)| (name.as_str(), value.as_str())),
    );
    let (code, out, err) = cli_in(ws.path(), &argv_of(&["PREVIEW", "RELEASE"], &[]), &extra);
    assert_ne!(code, 0, "{out}\n{err}");
    assert!(
        writes(&rt, &server).is_empty(),
        "{:?}",
        writes(&rt, &server)
    );
    assert!(out.contains("sysdig_falco_name_taken"), "{out}\n{err}");
}

/// A workspace after pull request 42 staged `shell.yaml`'s tuning (and
/// `ci_runners`) through `stage`, with production's status set in the file.
fn staged_tuning(url: &str) -> tempfile::TempDir {
    let ws = workspace(url, "", &[("shell.yaml", tuning_rule("STAGING"))]);
    two_tenants(ws.path(), url, SAME_TOKEN, &shared_runners("a"));
    let (code, document, err) = ci_run(ws.path(), Some(42), &argv_of(&["PREVIEW"], &[]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    set_rule(ws.path(), &tuning_rule("PRODUCTION"));
    ws
}

fn set_rule(ws: &Path, text: &str) {
    std::fs::write(ws.join("objects/rules/shell.yaml"), text).unwrap();
}

/// The rule's id in *file* on *tenant*.
fn rule_id_in(ws: &Path, file: &str, tenant: &str) -> Value {
    json_file(ws, file)["platforms"]["sysdig"][tenant]["id"].clone()
}

/// The cleanup may run before production deploys, and then lists the tuning
/// under the record's `duplicates` on the staging tenant: production still
/// takes it.
#[test]
fn production_takes_a_tuning_the_staging_record_lists_as_a_duplicate() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = staged_tuning(&server.uri());
    let (_, id_record) = rule_files();
    let mut record = json_file(ws.path(), &id_record);
    let binding = record["platforms"]["sysdig"]["stage"].take();
    record["platforms"] = json!({});
    record["duplicates"] = json!({"sysdig": {"stage": [binding]}});
    record["changes"] = json!({});
    std::fs::write(ws.path().join(&id_record), record.to_string()).unwrap();
    let (code, document, err) = ci_run(ws.path(), None, &argv_of(&["RELEASE"], &[]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let posts = writes(&rt, &server);
    assert_eq!(
        posts.iter().filter(|line| line.starts_with("POST")).count(),
        2,
        "{posts:?}"
    );
    assert_eq!(rule_id_in(ws.path(), &rule_files().0, "eu3"), "7001");
}

/// A tuning carries no marker, so only a file that names it as a tuning gives
/// it to another tenant of the backend (deployment-state 1.46, "Tenants of one
/// backend"). A staging record that binds the id and name as a custom rule's
/// does not: the production run does not take the tuning over.
#[test]
fn production_takes_no_tuning_the_staging_record_binds_as_a_custom_rule() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = staged_tuning(&server.uri());
    let (shard, id_record) = rule_files();
    let mut record = json_file(ws.path(), &id_record);
    // Without `tuning` the record binds a custom rule.
    let binding = record["platforms"]["sysdig"]["stage"].as_object_mut();
    assert_eq!(binding.unwrap().remove("tuning"), Some(json!(true)));
    std::fs::write(ws.path().join(&id_record), record.to_string()).unwrap();
    let staged = writes(&rt, &server).len();
    let (code, document, err) = ci_run(ws.path(), None, &argv_of(&["RELEASE"], &[]));
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let said = document.to_compact();
    assert!(said.contains("sysdig_rule_name_taken"), "{said}\n{err}");
    let written = writes(&rt, &server).split_off(staged);
    assert!(
        !written
            .iter()
            .any(|line| line.contains("/api/secure/rules")),
        "{written:?}"
    );
    assert!(!ws.path().join(shard).exists(), "{said}");
}

/// A rule the default branch turns off takes nothing from an open pull
/// request's record: its staged tuning stays.
#[test]
fn a_disabled_or_deleted_rule_does_not_remove_the_staged_tuning() {
    for status in ["DISABLED", "REMOVED"] {
        let tenant = Tenant::new();
        let (rt, server) = serve(&tenant);
        let ws = staged_tuning(&server.uri());
        set_rule(ws.path(), &tuning_rule(status));
        let argv = [
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "RELEASE",
            "--uuid",
            RULE,
        ];
        let (code, document, err) = ci_run(ws.path(), None, &argv);
        assert_ne!(code, 2, "{status}: {}", document.to_compact());
        assert!(
            !writes(&rt, &server)
                .iter()
                .any(|line| line.starts_with("DELETE")),
            "{status}: {}\n{err}",
            document.to_compact()
        );
        assert!(tenant.0.lock().unwrap().rules.contains_key(&7001));
    }
}

/// A pull request that changes which rule a tuning tunes: staging creates
/// the tuning of the other rule and keeps production's; after the merge
/// production takes the new one and deletes its own former one.
#[test]
fn production_finishes_a_retargeted_tuning_the_staging_tenant_created() {
    let tenant = Tenant::new();
    let (rt, server) = serve(&tenant);
    let ws = workspace(
        &server.uri(),
        "",
        &[("shell.yaml", tuning_rule("PRODUCTION"))],
    );
    two_tenants(ws.path(), &server.uri(), SAME_TOKEN, &shared_runners("a"));
    let (code, document, err) = ci_run(ws.path(), None, &argv_of(&["RELEASE"], &[]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let other = |status: &str| {
        tuning_rule(status).replace("Terminal shell in container", "Write below etc")
    };
    set_rule(ws.path(), &other("STAGING"));
    let (code, document, err) = ci_run(ws.path(), Some(42), &argv_of(&["PREVIEW"], &[]));
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let held = || -> Vec<i64> { tenant.0.lock().unwrap().rules.keys().copied().collect() };
    assert_eq!(held(), [7001, 7002]);
    set_rule(ws.path(), &other("PRODUCTION"));
    let (code, document, err) = ci_run(ws.path(), None, &argv_of(&["RELEASE"], &[]));
    assert_eq!(
        code,
        0,
        "{}\n{err}\n{:?}",
        document.to_compact(),
        writes(&rt, &server)
    );
    assert_eq!(held(), [7002]);
    assert_eq!(rule_id_in(ws.path(), &rule_files().0, "eu3"), "7002");
}

/// Production's state names an entry the tenant lost: the pull request
/// creates it once, and its reruns, then production, go by the new one, a
/// base as an append.
#[test]
fn a_lost_entry_is_created_once_through_the_staging_tenant() {
    for append in [false, true] {
        let tenant = Tenant::new();
        tenant.hold(
            "macro",
            5,
            "noisy_shell",
            !append,
            json!({"condition": "or proc.name = zsh"}),
        );
        let (rt, server) = serve(&tenant);
        let file =
            format!("{OWNED}append = {append}\n").replace("[\"eu3\"]", "[\"eu3\", \"stage\"]");
        // An append's condition starts with `or`.
        let file = if append {
            file.replace("\"proc.name", "\"or proc.name")
        } else {
            file
        };
        let text = tuning_rule("STAGING").replace("not proc.name in (ci_runners)", "noisy_shell");
        let ws = workspace(&server.uri(), "", &[("shell.yaml", text.clone())]);
        two_tenants(ws.path(), &server.uri(), SAME_TOKEN, &file);
        record(
            ws.path(),
            &[
                json!({"append": append, "id": "8", "kind": "macro", "name": "noisy_shell", "version": 1}),
            ],
        );
        let creates = || {
            writes(&rt, &server)
                .iter()
                .filter(|line| *line == "POST /api/secure/falco/macros")
                .count()
        };
        for run in 0..3 {
            let (code, document, err) = ci_run(ws.path(), Some(42), &argv_of(&["PREVIEW"], &[]));
            assert_eq!(code, 0, "{append} {run}: {}\n{err}", document.to_compact());
            assert_eq!(creates(), 1, "{append} {run}");
        }
        set_rule(ws.path(), &text.replace("STAGING", "PRODUCTION"));
        let (code, document, err) = ci_run(ws.path(), None, &argv_of(&["RELEASE"], &[]));
        assert_eq!(code, 0, "{append}: {}\n{err}", document.to_compact());
        assert_eq!(creates(), 1, "{append}");
        assert_eq!(tenant.ids("macro"), [5, 7000]);
        assert_eq!(state(ws.path()).unwrap()["entries"][0]["id"], "7000");
    }
}

/// Drift compares production's entry on production's tenant alone: the
/// staging tenant, which only binds it through production's state file, does
/// not report it a second time.
#[test]
fn drift_reports_an_entry_two_tenants_share_once() {
    let tenant = holding(7, "proc.name = sh");
    let (_rt, server) = serve(&tenant);
    let ws = workspace(&server.uri(), "", &[]);
    let entry = OWNED.replace("[\"eu3\"]", "[\"eu3\", \"stage\"]");
    two_tenants(ws.path(), &server.uri(), SAME_TOKEN, &entry);
    record(
        ws.path(),
        &[
            json!({"append": false, "id": "7", "kind": "macro", "name": "noisy_shell", "version": 1}),
        ],
    );
    let (_, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "drift",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
        ],
    );
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}"));
    let tenants: Vec<&str> = rows(&document, "findings")
        .into_iter()
        .map(|row| text(row, "tenant"))
        .collect();
    assert_eq!(tenants, ["eu3"], "{out}\n{err}");
}

/// Both workspaces' state files name a list and an append: a full run of the
/// one whose file dropped them neither retires nor deletes them from the
/// backend the other has them on (#6106).
#[test]
fn an_entry_another_workspaces_state_names_is_neither_retired_nor_deleted() {
    let held = [
        json!({"append": false, "id": "13", "kind": "list", "name": "gone_list", "version": 1}),
        json!({"append": true, "id": "14", "kind": "list", "name": "gone_list", "version": 1}),
    ];
    for (theirs, shared) in [(true, true), (false, false)] {
        let tenant = Tenant::new();
        tenant.hold("list", 13, "gone_list", false, json!({"items": ["x"]}));
        tenant.hold("list", 14, "gone_list", true, json!({"items": ["z"]}));
        let (rt, server) = serve(&tenant);
        let top = tempfile::tempdir().unwrap();
        let (a, b) = (top.path().join("a"), top.path().join("b"));
        for dir in [&a, &b] {
            let made = workspace(&server.uri(), CI_RUNNERS, &[]);
            std::fs::rename(made.path(), dir).unwrap();
        }
        record(&a, &held);
        if theirs {
            record(&b, &held);
        }
        git(top.path(), &["init", "-q", "-b", "main"]);
        git(top.path(), &["add", "-A"]);
        git(top.path(), &["commit", "-q", "-m", "two workspaces"]);
        snapshot_of_gone_list(&a);
        let (code, document, err) = json_run(&a, &["--retire-definitions"]);
        assert_eq!(code, 0, "{document:?}\n{err}");
        let deletes: Vec<String> = sent(&rt, &server)
            .into_iter()
            .filter(|request| request.starts_with("DELETE "))
            .collect();
        assert_eq!(deletes.is_empty(), shared, "{deletes:?}");
        assert_eq!(tenant.ids("list").contains(&13), shared);
        assert_eq!(tenant.ids("list").contains(&14), shared);
        assert_eq!(
            document
                .to_compact()
                .contains("the deployment state of the workspace b/ of the repository names it"),
            shared,
            "{}",
            document.to_compact()
        );
    }
}

/// The committed snapshot that names `gone_list` nowhere but in itself.
fn snapshot_of_gone_list(ws: &Path) {
    let folder = ws.join(".opentide/catalogs/sysdig/eu3");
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
            r#"[{"appends":[14],"ids":[13,14],"items":["x","z"],"managed":[],"name":"gone_list"}]"#,
        ),
    ] {
        std::fs::write(folder.join(file), body).unwrap();
    }
}
