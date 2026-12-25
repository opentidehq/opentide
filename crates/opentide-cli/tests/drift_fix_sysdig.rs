//! `opentide drift fix --to repository` for Sysdig, end to end through the
//! command: a Falco list and a policy name the stand-in tenant (wiremock)
//! holds otherwise than the repository says are written back to
//! `platforms/sysdig.toml` (the list's `items`, the policy table's `name`
//! label), the rest of the file and its comments untouched; and a rule deploy
//! that would send an entry the run leaves unresolved does not start.
//!
//! Every answer here is synthetic, written from the shapes the connector
//! reads (`tests/fixtures/drift/sysdig`), none recorded from a tenant.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use cli::Cli;

use std::path::Path;

use opentide_cli::json::Json;
use serde_json::{Value, json};
use wiremock::{Mock, MockServer, ResponseTemplate};

const TOKEN: &str = "sysdig-stand-in-token-0123";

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

fn sent(rt: &tokio::runtime::Runtime, server: &MockServer) -> Vec<String> {
    rt.block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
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

const LIST_ID: i64 = 5120;
const POLICY_ID: i64 = 7;
const TUNE: &str = "00000000-0000-4000-8099-000000000310";

/// A workspace with one Sysdig tenant, the list `ci_runners` (recorded as
/// 5120) and a policy table labelled "Managed detections", with a comment
/// above each to see it kept, and a tuning rule that names the list.
fn drift_workspace(url: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sysdig.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n[[tenants]]\nname = \"eu3\"\n\
             [tenants.setup]\nurl = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\n\
             # The policy opentide's detections join.\n[[tenants.setup.policies]]\nid = {POLICY_ID}\n\
             name = \"Managed detections\"\n\n# The runners CI uses.\n[[lists]]\nname = \"ci_runners\"\n\
             tenants = [\"eu3\"]\nitems = [\"gitlab-runner\"]\n"
        ),
    )
    .unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    std::fs::write(
        dir.path().join("objects/rules/shell.yaml"),
        format!(
            "name: Tune the shell rule\nmetadata:\n  uuid: {TUNE}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Tunes it.\n\
             response:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    \
             schema: platform::sysdig::1.0\n    status: PRODUCTION\n    \
             append_to_rule: Terminal shell in container\n    \
             condition: and not proc.name in (ci_runners)\n"
        ),
    )
    .unwrap();
    record(
        dir.path(),
        &[
            json!({"append": false, "id": LIST_ID.to_string(), "kind": "list", "name": "ci_runners", "version": 3}),
        ],
    );
    dir
}

/// A tenant that answers the list and the policy as the test holds them.
fn tenant_holding(items: &[&str], policy_name: &str) -> (tokio::runtime::Runtime, MockServer) {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(async {
        Mock::given(method("GET"))
            .and(path(format!("/api/secure/falco/lists/{LIST_ID}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!({
                "id": LIST_ID, "name": "ci_runners", "append": false, "origin": "Secure UI",
                "version": 3, "items": {"items": items}
            })))
            .mount(&server)
            .await;
        Mock::given(method("GET"))
            .and(path(format!("/api/v2/policies/{POLICY_ID}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!({
                "id": POLICY_ID, "name": policy_name, "type": "falco", "ruleNames": []
            })))
            .mount(&server)
            .await;
    });
    (rt, server)
}

fn fix_rows(document: &Json) -> Vec<&Json> {
    match document.get("fixes") {
        Some(Json::Array(rows)) => rows.iter().collect(),
        _ => Vec::new(),
    }
}

fn row_of<'a>(rows: &[&'a Json], kind: &str) -> &'a Json {
    rows.iter()
        .find(|row| text(row, "kind") == kind)
        .unwrap_or_else(|| panic!("no {kind} row in {rows:?}"))
}

fn text<'a>(row: &'a Json, key: &str) -> &'a str {
    row.get(key).and_then(Json::as_str).unwrap_or_default()
}

/// The `fixes` array as pretty JSON text, in the command's own order.
fn fixes_text(document: &Json) -> String {
    Json::Array(fix_rows(document).into_iter().cloned().collect()).to_pretty(2)
}

/// The Falco list *name*'s row.
fn list_row<'a>(rows: &[&'a Json], name: &str) -> &'a Json {
    rows.iter()
        .find(|row| {
            text(row, "kind") == "sysdig_falco_definition"
                && row
                    .get("key")
                    .and_then(|key| key.get("name"))
                    .and_then(Json::as_str)
                    == Some(name)
        })
        .unwrap_or_else(|| panic!("no list {name} in {rows:?}"))
}

const FIX: [&str; 5] = ["--json", "drift", "fix", "--platform", "sysdig"];

fn run_fix(ws: &Path, extra: &[&str]) -> (i32, Json, String) {
    let mut argv: Vec<&str> = FIX.to_vec();
    argv.extend(extra);
    let (code, out, err) = cli(ws, &argv);
    (
        code,
        Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}")),
        err,
    )
}

#[test]
fn a_falco_list_and_a_policy_name_are_written_back_to_sysdig_toml_and_nothing_else_changes() {
    let (rt, server) = tenant_holding(&["gitlab-runner", "buildkite-agent"], "Renamed by hand");
    let ws = drift_workspace(&server.uri());
    let file = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let before = std::fs::read_to_string(&file).unwrap();
    let kinds = [
        "--to",
        "repository",
        "--kind",
        "sysdig_falco_definition",
        "--kind",
        "sysdig_policy_name",
    ];
    // A dry run plans both and writes nothing.
    let (code, document, err) = run_fix(ws.path(), &kinds);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let dry_rows = fixes_text(&document);
    let rows = fix_rows(&document);
    for kind in ["sysdig_falco_definition", "sysdig_policy_name"] {
        let row = row_of(&rows, kind);
        assert_eq!(text(row, "result"), "planned", "{row:?}");
        assert_eq!(text(row, "direction"), "repository");
        assert_eq!(text(row, "action"), "write_back");
    }
    assert_eq!(std::fs::read_to_string(&file).unwrap(), before);
    // --yes writes them.
    let mut yes = kinds.to_vec();
    yes.push("--yes");
    let (code, document, err) = run_fix(ws.path(), &yes);
    assert_eq!(code, 0, "{document:?}\n{err}");
    let rows = fix_rows(&document);
    for kind in ["sysdig_falco_definition", "sysdig_policy_name"] {
        assert_eq!(text(row_of(&rows, kind), "result"), "applied");
    }
    // The dry run showed what `--yes` then did, row for row.
    let applied = fixes_text(&document);
    assert_eq!(dry_rows.replace("planned", "applied"), applied);
    insta::assert_snapshot!("an_applied_write_back_to_sysdig_toml", applied);
    let after = std::fs::read_to_string(&file).unwrap();
    let expected = before
        .replace(
            "items = [\"gitlab-runner\"]",
            "items = [\"gitlab-runner\", \"buildkite-agent\"]",
        )
        .replace("Managed detections", "Renamed by hand");
    assert_eq!(after, expected, "only the two values change, comments kept");
    // The tenant was only read.
    let requests = sent(&rt, &server);
    assert!(
        requests.iter().all(|line| line.starts_with("GET ")),
        "{requests:?}"
    );
}

#[test]
fn a_rule_deploy_that_would_send_an_unresolved_entry_does_not_start_even_under_only_tenant() {
    use wiremock::matchers::{method, path};
    let (rt, server) = tenant_holding(&["gitlab-runner", "buildkite-agent"], "Managed detections");
    let ws = drift_workspace(&server.uri());
    // The rule is deployed (id 4242) and the tenant holds another version of
    // it; the list drifted too. The policy sends the list to the repository
    // and the rule to the tenant.
    std::fs::create_dir_all(ws.path().join(".opentide/states/deployment")).unwrap();
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/deployment/{TUNE}.json")),
        serde_json::to_string_pretty(&json!({
            "object_uuid": TUNE,
            "platforms": {"sysdig": {"eu3": {"id": "4242", "name": "Netcat Spawned", "policies": [7]}}},
            "schema": "deployment.state::1.0"
        }))
        .unwrap(),
    )
    .unwrap();
    std::fs::write(
        ws.path().join(".opentide/configurations/drift.toml"),
        "[[policy]]\nkind = \"sysdig_falco_definition\"\ndirection = \"repository\"\n\n\
         [[policy]]\nkind = \"rule\"\ndirection = \"tenant\"\n",
    )
    .unwrap();
    let held = serde_json::from_str::<Value>(
        &std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../opentide-connectors/tests/fixtures/drift/sysdig/held/as_sysdig_answers.json",
        ))
        .unwrap(),
    )
    .unwrap();
    rt.block_on(
        Mock::given(method("GET"))
            .and(path("/api/secure/rules/4242"))
            .respond_with(ResponseTemplate::new(200).set_body_json(held["rule"].clone()))
            .mount(&server),
    );
    let (code, document, err) = run_fix(
        ws.path(),
        &[
            "--only",
            "tenant",
            "--kind",
            "rule",
            "--kind",
            "sysdig_falco_definition",
            "--kind",
            "sysdig_policy_membership",
            "--yes",
        ],
    );
    assert_eq!(code, 1, "{document:?}\n{err}");
    let rows = fix_rows(&document);
    let list = row_of(&rows, "sysdig_falco_definition");
    assert_eq!(text(list, "result"), "excluded");
    let rule = row_of(&rows, "rule");
    // The deploy of the rule would send the list its plan names, which the
    // run leaves to the repository: it does not start.
    assert_eq!(text(rule, "result"), "not_attempted", "{rule:?}");
    assert_eq!(text(rule, "reason_code"), "definition_unresolved");
    assert_eq!(
        document
            .get("failure")
            .and_then(|f| f.get("code"))
            .and_then(Json::as_str),
        Some("drift_unresolved")
    );
    // Nothing was sent to the tenant but reads.
    let requests = sent(&rt, &server);
    assert!(
        requests.iter().all(|line| line.starts_with("GET ")),
        "{requests:?}"
    );
    // `--kind rule` alone leaves the entries it would send out of the
    // comparison: refused, not guessed at.
    let (_, document, err) = run_fix(ws.path(), &["--only", "tenant", "--kind", "rule", "--yes"]);
    let rows = fix_rows(&document);
    let rule = row_of(&rows, "rule");
    assert_eq!(text(rule, "result"), "not_attempted", "{document:?}\n{err}");
    assert_eq!(text(rule, "reason_code"), "not_compared");
    let requests = sent(&rt, &server);
    assert!(
        requests.iter().all(|line| line.starts_with("GET ")),
        "{requests:?}"
    );
}

/// The rule is deployed (id 4242) and held otherwise, the policy answers, and
/// the tenant takes the rule's and the list's writes; the drift policy sends
/// lists to the repository and the rule to the tenant.
fn deployed_rule(ws: &Path, rt: &tokio::runtime::Runtime, server: &MockServer) {
    use wiremock::matchers::{method, path};
    // The rule is deployed (id 4242) and held otherwise; the list drifted. The
    // list goes to the repository, the rule to the tenant: the rule's deploy
    // sends the list it names, which must be the list as just written back.
    std::fs::create_dir_all(ws.join(".opentide/states/deployment")).unwrap();
    std::fs::write(
        ws.join(format!(".opentide/states/deployment/{TUNE}.json")),
        serde_json::to_string_pretty(&json!({
            "object_uuid": TUNE,
            "platforms": {"sysdig": {"eu3": {"id": "4242", "name": "Netcat Spawned", "policies": [7]}}},
            "schema": "deployment.state::1.0"
        }))
        .unwrap(),
    )
    .unwrap();
    std::fs::write(
        ws.join(".opentide/configurations/drift.toml"),
        "[[policy]]\nkind = \"sysdig_falco_definition\"\ndirection = \"repository\"\n\n\
         [[policy]]\nkind = \"rule\"\ndirection = \"tenant\"\n",
    )
    .unwrap();
    let held = serde_json::from_str::<Value>(
        &std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../opentide-connectors/tests/fixtures/drift/sysdig/held/as_sysdig_answers.json",
        ))
        .unwrap(),
    )
    .unwrap();
    rt.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/secure/rules/4242"))
            .respond_with(ResponseTemplate::new(200).set_body_json(held["rule"].clone()))
            .mount(server)
            .await;
        // The bound rule becomes a tuning, a replacement: no custom tuning
        // holds the name yet.
        Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!([])))
            .mount(server)
            .await;
        Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!([
                {"id": POLICY_ID, "name": "Managed detections", "type": "falco",
                 "ruleNames": ["Netcat Spawned"]}
            ])))
            .mount(server)
            .await;
        Mock::given(method("PUT"))
            .and(path("/api/secure/rules/4242"))
            .respond_with(ResponseTemplate::new(200).set_body_json(held["rule"].clone()))
            .mount(server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(ResponseTemplate::new(200).set_body_json(held["rule"].clone()))
            .mount(server)
            .await;
        Mock::given(method("PUT"))
            .and(path(format!("/api/secure/falco/lists/{LIST_ID}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!({
                "id": LIST_ID, "name": "ci_runners", "append": false, "version": 4,
                "items": {"items": ["gitlab-runner", "buildkite-agent"]}
            })))
            .mount(server)
            .await;
    });
}

#[test]
fn a_deploy_sends_the_entry_as_the_write_back_left_it() {
    let (rt, server) = tenant_holding(&["gitlab-runner", "buildkite-agent"], "Managed detections");
    let ws = drift_workspace(&server.uri());
    deployed_rule(ws.path(), &rt, &server);
    let (code, document, err) = run_fix(ws.path(), &["--yes"]);
    let toml = std::fs::read_to_string(
        ws.path()
            .join(".opentide/configurations/platforms/sysdig.toml"),
    )
    .unwrap();
    assert!(
        toml.contains("\"buildkite-agent\""),
        "written back first: {toml}"
    );
    let rows = fix_rows(&document);
    assert_eq!(
        text(row_of(&rows, "sysdig_falco_definition"), "result"),
        "applied"
    );
    // The rule's deploy started (its entry is written back whole) and read
    // the list as the write-back left it: the tenant already holds that, so
    // no list is sent; a deploy before the write would have sent the old
    // items over what the tenant holds.
    let requests = sent(&rt, &server);
    assert!(
        requests.iter().any(|line| line == "POST /api/secure/rules"),
        "the rule's deploy did not start: {requests:?}\n{document:?}\n{err}"
    );
    assert!(
        !requests
            .iter()
            .any(|line| line.starts_with("PUT /api/secure/falco/lists")),
        "a list was sent over what the tenant holds: {requests:?}"
    );
    assert!(code == 0 || code == 1, "{code}");
}

#[test]
fn a_dry_run_plans_the_deploys_on_the_workspace_the_write_back_leaves() {
    // The list drifted to name `aux_list`, which the file holds and the tenant
    // does not: once the write-back is made the rule's deploy would send it,
    // so the deploy does not start. On the workspace as it is on disk the
    // rule names nothing else, and a dry run reading it would call the deploy
    // planned, where `--yes` does not start it.
    let (rt, server) = tenant_holding(&["gitlab-runner", "aux_list"], "Managed detections");
    let ws = drift_workspace(&server.uri());
    let file = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let mut toml = std::fs::read_to_string(&file).unwrap();
    toml.push_str("\n[[lists]]\nname = \"aux_list\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n");
    std::fs::write(&file, toml).unwrap();
    deployed_rule(ws.path(), &rt, &server);
    let (_, dry, err) = run_fix(ws.path(), &[]);
    let dry_rows = fix_rows(&dry);
    let dry_rule = row_of(&dry_rows, "rule");
    let dry_list = list_row(&dry_rows, "ci_runners");
    assert_eq!(text(dry_list, "result"), "planned", "{dry_list:?}\n{err}");
    assert_eq!(text(dry_rule, "result"), "not_attempted", "{dry:?}\n{err}");
    let (_, yes, err) = run_fix(ws.path(), &["--yes"]);
    let yes_rows = fix_rows(&yes);
    let yes_rule = row_of(&yes_rows, "rule");
    assert_eq!(text(yes_rule, "result"), "not_attempted", "{yes:?}\n{err}");
    assert_eq!(
        text(dry_rule, "reason_code"),
        text(yes_rule, "reason_code"),
        "the dry run's rows are the run's"
    );
    assert_eq!(text(list_row(&yes_rows, "ci_runners"), "result"), "applied");
    // The rule was never sent.
    let requests = sent(&rt, &server);
    assert!(
        !requests
            .iter()
            .any(|line| line.starts_with("POST ") || line.starts_with("PUT /api/secure/rules")),
        "{requests:?}"
    );
}

#[test]
fn a_definition_left_on_the_tenant_names_the_full_run_that_deletes_it() {
    use wiremock::matchers::{method, path};
    let (rt, server) = tenant_holding(&["gitlab-runner"], "Managed detections");
    let ws = drift_workspace(&server.uri());
    // The state records an append that `sysdig.toml` no longer holds, and the
    // tenant still has it.
    record(
        ws.path(),
        &[
            json!({"append": false, "id": LIST_ID.to_string(), "kind": "list", "name": "ci_runners", "version": 3}),
            json!({"append": true, "id": "5121", "kind": "list", "name": "shell_binaries", "version": 1}),
        ],
    );
    rt.block_on(
        Mock::given(method("GET"))
            .and(path("/api/secure/falco/lists/5121"))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!({
                "id": 5121, "name": "shell_binaries", "append": true, "origin": "Secure UI",
                "version": 1, "items": {"items": ["zsh"]}
            })))
            .mount(&server),
    );
    let (_, document, err) = run_fix(
        ws.path(),
        &["--to", "tenant", "--kind", "sysdig_falco_definition"],
    );
    let rows = fix_rows(&document);
    let row = list_row(&rows, "shell_binaries");
    assert_eq!(text(row, "result"), "reported", "{row:?}\n{err}");
    assert_eq!(text(row, "reason_code"), "full_run_needed");
    let next: Vec<&str> = document
        .get("next_actions")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .filter_map(|action| action.get("command").and_then(Json::as_str))
        .collect();
    // The command keeps the run's `--json`.
    assert_eq!(
        next,
        ["opentide --json deploy --strategy RELEASE --dry-run"]
    );
}
