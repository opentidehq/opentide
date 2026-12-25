//! A platform plugin's `deploy` (UC-4.5b, #835): the built-in platforms'
//! deploy, with strategies, the dry run's plan and deployment state. A
//! plugin host made here stands in for the Python binding's: its one plugin,
//! `acme`, records each request its `Deployer` receives and answers as the
//! sample plugin's tenant would (`tests/fixtures/plugin_platform/`, which
//! `tests/test_platforms/test_plugin_hook.py` runs through the binding).

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken fixture is a failure"
)]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/replay.rs"]
mod replay;
use cli::Cli;

use std::path::{Path, PathBuf};
use std::sync::Mutex;

use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployOutcome, DeployRequest, Deployer, LiveCheck, LiveValidator,
    Operation, Platform, QueryRequest, TenantContext,
};
use opentide_connectors::plugin::{PluginError, PluginHost};
use serde_json::{Value, json};

const RULE: &str = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a01";
/// The rule the setup-tables test deploys, a copy of [`RULE`].
const ROUTED: &str = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a07";
/// The rule the fake platform creates without answering an id.
const SILENT: &str = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a03";
/// A rule whose plugin answers another operation (severity 7).
const ANSWERED: &str = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a09";

/// What the plugin was sent: the operation and the request's body.
static SENT: Mutex<Vec<(Operation, String, Value)>> = Mutex::new(Vec::new());

/// A tenant's setup table, as `Tenant::table` gives it.
type Table = Vec<(String, String)>;

/// Each tenant's `routing` setup table, as the plugin's deploy and live
/// check received it.
static TABLES: Mutex<Vec<(&'static str, Table)>> = Mutex::new(Vec::new());

struct Acme;

impl LiveValidator for Acme {
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        TABLES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(("validate", cx.tenant.table("routing").to_vec()));
        Box::pin(async move {
            // The sample tenant's answers: a query it refuses, one it finds
            // fault with, and every other one valid.
            if request.text.contains("refused") {
                return Err(ConnectorError::Refused {
                    platform: "acme".into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    status: Some(400),
                    message: "Acme refused the query".into(),
                    detail: Some("unknown field x".into()),
                });
            }
            let errors = if request.text.contains("faulty") {
                vec!["unbalanced quote".to_owned()]
            } else {
                Vec::new()
            };
            Ok(LiveCheck {
                result: None,
                errors,
                warnings: Vec::new(),
            })
        })
    }
}

impl Deployer for Acme {
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        TABLES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(("deploy", cx.tenant.table("routing").to_vec()));
        opentide_connectors::connector::deploying(async move {
            let body: Value = serde_json::from_slice(&request.body).unwrap();
            SENT.lock()
                .unwrap()
                .push((request.operation, request.rule_id.clone(), body.clone()));
            if body["configuration"]["severity"] == json!(8) {
                return Err(ConnectorError::Authentication {
                    platform: "acme".into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    status: Some(401),
                    message: "Acme refused the token".into(),
                    detail: None,
                });
            }
            if body["configuration"]["severity"] == json!(9) {
                return Err(ConnectorError::Refused {
                    platform: "acme".into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    status: Some(422),
                    message: "Acme answered 422".into(),
                    detail: Some("severity 9 is out of range".into()),
                });
            }
            if body["configuration"]["severity"] == json!(6) {
                return Err(ConnectorError::Crashed {
                    platform: "acme".into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    message: "acme's deploy raised KeyError".into(),
                });
            }
            // A host of its own may raise what the Python binding does not.
            if body["configuration"]["severity"] == json!(5) {
                return Err(ConnectorError::Timeout {
                    platform: "acme".into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    address: "http://127.0.0.1:9".into(),
                    seconds: 30,
                });
            }
            if body["configuration"]["severity"] == json!(7) {
                // Answers another operation, and no id.
                return Ok(DeployOutcome::new(None, Operation::Update));
            }
            let remote_id = match request.operation {
                Operation::Create if request.rule_id == SILENT => None,
                Operation::Create => Some("acme-rule-17".to_owned()),
                Operation::Update | Operation::Disable => body["remote_id"]
                    .as_str()
                    .map(|id| format!("{id}-again"))
                    .filter(|_| body["configuration"]["severity"] == json!(4)),
                Operation::Delete => None,
            };
            Ok(DeployOutcome::new(
                remote_id.or_else(|| body["remote_id"].as_str().map(str::to_owned)),
                request.operation,
            ))
        })
    }
}

impl Platform for Acme {
    fn id(&self) -> &'static str {
        "acme"
    }
    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self)
    }
    fn is_plugin(&self) -> bool {
        true
    }
}

struct Plugins;

impl PluginHost for Plugins {
    fn platforms(&self) -> Vec<Result<Box<dyn Platform>, PluginError>> {
        vec![Ok(Box::new(Acme))]
    }
}

/// The tide corpus with the sample plugin's platform enabled and its rules.
fn workspace() -> (tempfile::TempDir, PathBuf) {
    opentide_cli::plugins::set_host(Box::new(Plugins));
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    replay::fixture("tide-corpus", &ws);
    let sample = replay::repo().join("tests/fixtures/plugin_platform/workspace");
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::copy(sample.join("acme.toml"), platforms.join("acme.toml")).unwrap();
    let rules = ws.join("objects/rules");
    std::fs::copy(
        sample.join("rule-acme-process.yaml"),
        rules.join("rule-acme-process.yaml"),
    )
    .unwrap();
    (scratch, ws)
}

fn rule_file(ws: &Path) -> PathBuf {
    ws.join("objects/rules/rule-acme-process.yaml")
}

/// Rewrites the sample rule's file: *find* replaced by *replace*.
fn edit(ws: &Path, find: &str, replace: &str) {
    let path = rule_file(ws);
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains(find), "{find} is not in the rule");
    std::fs::write(&path, text.replace(find, replace)).unwrap();
}

fn shard(ws: &Path, uuid: &str) -> PathBuf {
    ws.join(format!(".opentide/states/deployment/{uuid}.json"))
}

/// `opentide --json <words>` from *cwd*: the exit code and the document.
fn opentide(cwd: &Path, words: &[&str]) -> (i32, Value) {
    opentide_with(cwd, words, &[])
}

/// [`opentide`] with the CI variables *place* set.
fn opentide_with(cwd: &Path, words: &[&str], place: &[(&str, &str)]) -> (i32, Value) {
    let cli = Cli::at(cwd)
        .home()
        .env("ACME_URL", "http://127.0.0.1:9")
        .env("ACME_TOKEN", "acme-test-token");
    let cli = place
        .iter()
        .fold(cli, |cli, (name, value)| cli.env(name, *value));
    let ran = cli.run(&[&["--json"], words].concat());
    (ran.code, ran.json())
}

/// What the plugin received since the last call, for the sample rule.
fn sent(uuid: &str) -> Vec<(Operation, Value)> {
    let mut all = SENT.lock().unwrap();
    let mine: Vec<(Operation, Value)> = all
        .iter()
        .filter(|(_, rule_id, _)| rule_id == uuid)
        .map(|(operation, _, body)| (*operation, body.clone()))
        .collect();
    all.retain(|(_, rule_id, _)| rule_id != uuid);
    mine
}

fn deploy(ws: &Path, strategy: &str) -> (i32, Value) {
    opentide(
        ws,
        &[
            "deploy",
            "--platform",
            "acme",
            "--strategy",
            strategy,
            "--file",
            rule_file(ws).to_str().unwrap(),
        ],
    )
}

#[test]
fn a_plugin_deploy_creates_updates_disables_and_deletes_from_deployment_state() {
    let (_scratch, ws) = workspace();

    // No state: a create, whose id is recorded.
    let (code, document) = deploy(&ws, "PREVIEW");
    assert_eq!(code, 0, "{document}");
    let [(operation, body)] = &sent(RULE)[..] else {
        panic!("one request: {document}");
    };
    assert_eq!(*operation, Operation::Create);
    assert_eq!(body["rule"]["name"], "Acme Suspicious Shell");
    assert_eq!(body["configuration"]["severity"], 3);
    assert!(body.get("remote_id").is_none(), "{body}");
    assert_eq!(document["results"][0]["status"], "deployed", "{document}");
    assert_eq!(document["changes"][0]["action"], "create", "{document}");
    let state: Value = serde_json::from_slice(&std::fs::read(shard(&ws, RULE)).unwrap()).unwrap();
    assert_eq!(state["platforms"], json!({"acme": {"lab": "acme-rule-17"}}));

    // The id in state: an update of it; the dry run plans the same.
    let (code, plan) = opentide(
        &ws,
        &[
            "deploy",
            "--platform",
            "acme",
            "--strategy",
            "PREVIEW",
            "--all",
            "--dry-run",
        ],
    );
    assert_eq!(code, 0, "{plan}");
    assert_eq!(plan["changes"][0]["action"], "update", "{plan}");
    assert_eq!(plan["plan"], json!({"acme": [RULE]}), "{plan}");
    assert!(sent(RULE).is_empty(), "a dry run sends nothing");
    let (code, document) = deploy(&ws, "PREVIEW");
    assert_eq!(code, 0, "{document}");
    let [(operation, body)] = &sent(RULE)[..] else {
        panic!("one request: {document}");
    };
    assert_eq!(*operation, Operation::Update);
    assert_eq!(body["remote_id"], "acme-rule-17");

    // A strategy that does not deploy the status sends nothing.
    let (code, document) = deploy(&ws, "RELEASE");
    assert_eq!(code, 0, "{document}");
    assert!(sent(RULE).is_empty(), "{document}");

    // An update the plugin answers with another id: the state follows.
    edit(&ws, "severity: 3", "severity: 4");
    let (code, document) = deploy(&ws, "PREVIEW");
    assert_eq!(code, 0, "{document}");
    assert_eq!(sent(RULE).len(), 1);
    let state: Value = serde_json::from_slice(&std::fs::read(shard(&ws, RULE)).unwrap()).unwrap();
    assert_eq!(
        state["platforms"],
        json!({"acme": {"lab": "acme-rule-17-again"}})
    );
    edit(&ws, "severity: 4", "severity: 3");

    // A disabled status: a disable of the stored id, by a RELEASE run (the
    // run that retires rules).
    edit(
        &ws,
        "status: STAGING\n    query",
        "status: DISABLED\n    query",
    );
    let (code, document) = deploy(&ws, "RELEASE");
    assert_eq!(code, 0, "{document}");
    let [(operation, body)] = &sent(RULE)[..] else {
        panic!("one request: {document}");
    };
    assert_eq!(*operation, Operation::Disable);
    assert_eq!(body["remote_id"], "acme-rule-17-again");

    // A removed status: a delete, and the id is forgotten.
    edit(
        &ws,
        "status: DISABLED\n    query",
        "status: REMOVED\n    query",
    );
    let (code, document) = deploy(&ws, "RELEASE");
    assert_eq!(code, 0, "{document}");
    let [(operation, _)] = &sent(RULE)[..] else {
        panic!("one request: {document}");
    };
    assert_eq!(*operation, Operation::Delete);
    assert!(!shard(&ws, RULE).exists(), "the empty shard is removed");

    // Nothing known any more: nothing to delete, a warning.
    let (code, document) = deploy(&ws, "RELEASE");
    assert_eq!(code, 0, "{document}");
    assert!(sent(RULE).is_empty(), "{document}");
    assert_eq!(document["results"][0]["status"], "skipped", "{document}");
}

/// A plugin never adopts by marker, so a removal that nothing binds has no
/// rule to keep for the production run: a pull request's dry run does not
/// plan it as kept, as it does a built-in's marked rule.
#[test]
fn a_pull_requests_dry_run_keeps_no_unbound_plugin_removal_for_its_marker() {
    let (_scratch, ws) = workspace();
    edit(
        &ws,
        "status: STAGING\n    query",
        "status: REMOVED\n    query",
    );
    let (code, plan) = opentide_with(
        &ws,
        &[
            "deploy",
            "--platform",
            "acme",
            "--strategy",
            "RELEASE",
            "--file",
            rule_file(&ws).to_str().unwrap(),
            "--dry-run",
        ],
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    );
    assert_eq!(code, 0, "{plan}");
    let row = &plan["changes"][0];
    assert_eq!(row["action"], "delete", "{plan}");
    assert!(row.get("kept").is_none(), "{plan}");
    assert!(!plan.to_string().contains("by its marker"), "{plan}");
    assert!(sent(RULE).is_empty(), "a dry run sends nothing");
}

#[test]
fn a_plugin_create_without_an_id_or_refused_fails_the_run() {
    let (_scratch, ws) = workspace();
    edit(&ws, RULE, SILENT);
    let (code, document) = deploy(&ws, "PREVIEW");
    assert_eq!(code, 1, "{document}");
    assert_eq!(sent(SILENT).len(), 1);
    let error = document["results"][0]["error"].as_str().unwrap();
    assert!(error.contains("returned no remote_id"), "{error}");
    assert!(!shard(&ws, SILENT).exists());

    edit(&ws, "severity: 3", "severity: 9");
    let (code, document) = deploy(&ws, "PREVIEW");
    assert_eq!(code, 1, "{document}");
    assert_eq!(sent(SILENT).len(), 1);
    assert_eq!(document["results"][0]["status"], "failed", "{document}");
    let error = document["results"][0]["error"].as_str().unwrap();
    assert_eq!(
        error,
        "PlatformRefused: Acme answered 422: severity 9 is out of range"
    );
}

/// Deployment state follows the operation the deploy asked for, not the one
/// a plugin answers with: a create answered as an update with no id is still
/// a create that gave none.
#[test]
fn a_plugin_that_answers_another_operation_does_not_change_what_state_does() {
    let (_scratch, ws) = workspace();
    edit(&ws, RULE, ANSWERED);
    edit(&ws, "severity: 3", "severity: 7");
    let (code, document) = deploy(&ws, "PREVIEW");
    assert_eq!(code, 1, "{document}");
    let error = document["results"][0]["error"].as_str().unwrap();
    assert!(error.contains("returned no remote_id"), "{error}");
    assert!(!shard(&ws, ANSWERED).exists());
}

/// A plugin sends its own requests, so the command line cannot count what
/// reached the tenant: once the plugin was called for a rule, a failure of
/// the tenant is that rule's, never one "before any rule" (#1701). Here the
/// first rule is refused, the second's call is refused the token, and only
/// the third is `not attempted`.
#[test]
fn a_plugin_tenant_failure_after_a_rule_was_sent_fails_its_rule() {
    let (_scratch, ws) = workspace();
    let rules = ws.join("objects/rules");
    let original = std::fs::read_to_string(rule_file(&ws)).unwrap();
    let mut files = Vec::new();
    for (n, severity) in [(1, 9), (2, 8), (3, 3)] {
        let uuid = format!("7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a1{n}");
        let file = rules.join(format!("rule-acme-{n}.yaml"));
        std::fs::write(
            &file,
            original
                .replace(RULE, &uuid)
                .replace("Acme Suspicious Shell", &format!("Acme rule {n}"))
                .replace("severity: 3", &format!("severity: {severity}")),
        )
        .unwrap();
        files.push(file.to_str().unwrap().to_owned());
    }
    let mut words = vec!["deploy", "--platform", "acme", "--strategy", "PREVIEW"];
    for file in &files {
        words.extend(["--file", file.as_str()]);
    }
    let (code, document) = opentide(&ws, &words);
    assert_eq!(code, 1, "{document}");
    let status = |n: u8| {
        let uuid = format!("7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a1{n}");
        document["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == json!(uuid))
            .map(|row| row["status"].as_str().unwrap().to_owned())
            .unwrap_or_else(|| panic!("no row for {uuid}: {document}"))
    };
    assert_eq!(
        [status(1), status(2), status(3)],
        ["failed", "failed", "not_attempted"],
        "{document}"
    );
    assert_eq!(sent("7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a11").len(), 1);
    assert_eq!(sent("7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a12").len(), 1);
    assert!(sent("7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a13").is_empty());
    // The tenant's failure names the rule it came on, not the tenant alone.
    let failures = document["failures"].as_array().unwrap();
    assert!(
        failures.iter().any(|failure| {
            failure["id"] == json!("7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a12")
                && failure["error"]
                    .as_str()
                    .is_some_and(|error| error.contains("PlatformAuthenticationError"))
        }),
        "{document}"
    );
    assert!(
        failures.iter().all(|failure| failure.get("id").is_some()),
        "no tenant-only failure: {document}"
    );
}

/// A plugin whose very first call is refused the token: the call was made,
/// so the rule is `failed`, not `not attempted` (its request may have
/// reached the tenant).
#[test]
fn a_plugin_first_rule_refused_the_token_stays_failed() {
    let (_scratch, ws) = workspace();
    let uuid = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a21";
    edit(&ws, RULE, uuid);
    edit(&ws, "severity: 3", "severity: 8");
    let (code, document) = deploy(&ws, "PREVIEW");
    assert_eq!(code, 1, "{document}");
    assert_eq!(sent(uuid).len(), 1);
    assert_eq!(document["results"][0]["status"], "failed", "{document}");
    assert_eq!(document["failures"][0]["id"], uuid, "{document}");
}

#[test]
fn a_plugin_deploy_needs_a_strategy() {
    let (_scratch, ws) = workspace();
    let (code, document) = opentide(&ws, &["deploy", "--platform", "acme", "--all"]);
    assert_eq!(code, 2, "{document}");
    assert_eq!(document["failure"]["code"], "usage_missing_option");
}

/// A plugin tenant's setup tables reach the plugin's connector, in its
/// deploy and its live check (a review of #1654: the command line dropped
/// every nested `[tenants.setup.<table>]` before it built the tenant).
#[test]
fn a_plugin_tenants_setup_tables_reach_its_deploy_and_live_check() {
    let (_scratch, ws) = workspace();
    let platform = ws.join(".opentide/configurations/platforms/acme.toml");
    let mut text = std::fs::read_to_string(&platform).unwrap();
    text.push_str("[tenants.setup.routing]\nqueue = \"soc-tier-2\"\n");
    std::fs::write(&platform, text).unwrap();
    let routing = vec![("queue".to_owned(), "soc-tier-2".to_owned())];
    // A rule of its own, so the other tests' `sent(RULE)` never sees it.
    let routed = ws.join("objects/rules/rule-acme-routed.yaml");
    let text = std::fs::read_to_string(rule_file(&ws)).unwrap();
    assert_eq!(text.matches(RULE).count(), 1);
    std::fs::write(&routed, text.replace(RULE, ROUTED)).unwrap();
    let (code, document) = opentide(
        &ws,
        &[
            "deploy",
            "--platform",
            "acme",
            "--strategy",
            "PREVIEW",
            "--file",
            routed.to_str().unwrap(),
        ],
    );
    assert_eq!(code, 0, "{document}");
    assert_eq!(sent(ROUTED).len(), 1, "{document}");
    let (code, document) = opentide(&ws, &["validate", "query", "--platform", "acme", "--live"]);
    assert_eq!(code, 0, "{document}");
    // Copied out, so a failed assertion poisons no lock the other tests use.
    let tables = TABLES.lock().unwrap().clone();
    for step in ["deploy", "validate"] {
        assert!(
            tables.contains(&(step, routing.clone())),
            "{step}: {tables:?}"
        );
    }
}

#[test]
fn a_plugin_live_check_on_a_configuration_that_does_not_parse_is_config_parse() {
    // #1659: the plugin's validate read the configuration and said
    // `command_failed`, with no place.
    let (_scratch, ws) = workspace();
    let platform = ws.join(".opentide/configurations/platforms/acme.toml");
    std::fs::write(&platform, "[platform\n").unwrap();
    let (code, document) = opentide(&ws, &["validate", "query", "--platform", "acme", "--live"]);
    assert_eq!(code, 1, "{document}");
    assert_eq!(document["failure"]["code"], "config_parse", "{document}");
    assert!(
        document["message"]
            .as_str()
            .unwrap()
            .contains("acme.toml:1:"),
        "{document}"
    );
    assert_eq!(
        document["diagnostics"][0]["code"], "config_parse",
        "{document}"
    );
}

/// A rule file beside the sample's, for rule `uuid` of *severity*.
fn another_rule(ws: &Path, uuid: &str, severity: u8) -> String {
    let file = ws.join(format!("objects/rules/rule-acme-{severity}.yaml"));
    let text = std::fs::read_to_string(rule_file(ws))
        .unwrap()
        .replace(RULE, uuid)
        .replace(
            "Acme Suspicious Shell",
            &format!("Acme severity {severity}"),
        )
        .replace("severity: 3", &format!("severity: {severity}"));
    std::fs::write(&file, text).unwrap();
    file.to_str().unwrap().to_owned()
}

/// What a plugin's failure reads as on its rule: a crash as `PluginError`,
/// anything else in the connector's own words.
#[test]
fn a_plugin_that_crashes_or_times_out_says_so_on_its_rule() {
    for (severity, uuid, says) in [
        (
            6,
            "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a31",
            "PluginError: acme's deploy raised KeyError",
        ),
        (
            5,
            "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a32",
            "sent no complete answer within 30s",
        ),
    ] {
        let (_scratch, ws) = workspace();
        let file = another_rule(&ws, uuid, severity);
        let words = [
            "deploy",
            "--platform",
            "acme",
            "--strategy",
            "PREVIEW",
            "--file",
            &file,
        ];
        let (code, document) = opentide(&ws, &words);
        assert_eq!(code, 1, "{document}");
        assert_eq!(sent(uuid).len(), 1);
        let row = &document["results"][0];
        assert_eq!(row["status"], "failed", "{document}");
        let error = row["error"].as_str().unwrap();
        assert!(error.contains(says), "{error}");
        assert_eq!(error.starts_with("PluginError: "), severity == 6, "{error}");
    }
}

/// A plugin tenant whose token is not set is not connected to: the plugin is
/// never called for it, its rule is not attempted, and the next tenant goes.
#[test]
fn a_plugin_tenant_with_no_token_is_never_called_and_the_next_one_goes() {
    let (_scratch, ws) = workspace();
    let uuid = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a33";
    edit(&ws, RULE, uuid);
    let platform = ws.join(".opentide/configurations/platforms/acme.toml");
    let mut text = std::fs::read_to_string(&platform).unwrap();
    text.push_str(
        "\n[[tenants]]\nname = \"spare\"\n[tenants.setup]\nurl = \"$ACME_URL\"\n\
         token = \"$ACME_SPARE_TOKEN\"\n",
    );
    std::fs::write(&platform, text).unwrap();
    let ran = Cli::at(&ws)
        .home()
        .env("ACME_URL", "http://127.0.0.1:9")
        .env("ACME_SPARE_TOKEN", "acme-test-token")
        .run(&[
            "--json",
            "deploy",
            "--platform",
            "acme",
            "--strategy",
            "PREVIEW",
            "--all",
        ]);
    let document = ran.json();
    assert_eq!(ran.code, 1, "{document}");
    assert_eq!(sent(uuid).len(), 1, "{document}");
    let status = |tenant: &str| {
        document["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == json!(uuid) && row["tenant"] == tenant)
            .map(|row| row["status"].as_str().unwrap().to_owned())
            .unwrap_or_else(|| panic!("no row for {tenant}: {document}"))
    };
    assert_eq!(status("lab"), "not_attempted", "{document}");
    assert_eq!(status("spare"), "deployed", "{document}");
    assert!(document.to_string().contains("ACME_TOKEN"), "{document}");
}

/// A copy of the sample rule with its own UUID, *name* and *query* line.
fn copy_rule(ws: &Path, n: u8, name: &str, query: &str) -> (String, PathBuf) {
    let uuid = format!("7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a4{n}");
    let text = std::fs::read_to_string(rule_file(ws)).unwrap();
    let line = "query: process where name == \"cmd.exe\"";
    assert!(text.contains(line), "the sample rule has its query");
    let file = ws.join(format!("objects/rules/rule-acme-copy-{n}.yaml"));
    std::fs::write(
        &file,
        text.replace(RULE, &uuid)
            .replace("Acme Suspicious Shell", name)
            .replace(line, query),
    )
    .unwrap();
    (uuid, file)
}

/// `validate query --live --platform acme` with `words`.
fn live(ws: &Path, words: &[&str]) -> (i32, Value) {
    let mut argv = vec!["validate", "query", "--platform", "acme", "--live"];
    argv.extend(words);
    opentide(ws, &argv)
}

/// Every rule with a query is checked: one the tenant refuses and one it
/// finds fault with fail the run, which names the first of them.
#[test]
fn a_plugin_live_check_reports_what_the_tenant_refused_and_found() {
    let (_scratch, ws) = workspace();
    copy_rule(&ws, 1, "Faulty", "query: faulty");
    copy_rule(&ws, 2, "Refused", "query: refused");
    // A block without a query has nothing to check.
    copy_rule(&ws, 3, "Silent", "note: none");
    let (code, document) = live(&ws, &[]);
    assert_eq!(code, 1, "{document}");
    let mut checked: Vec<(&str, &str, bool, Value)> = document["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            (
                row["name"].as_str().unwrap(),
                row["tenant"].as_str().unwrap(),
                row["valid"].as_bool().unwrap(),
                row["errors"].clone(),
            )
        })
        .collect();
    checked.sort_by_key(|row| row.0);
    assert_eq!(
        checked,
        [
            ("Acme Suspicious Shell", "lab", true, json!([])),
            ("Faulty", "lab", false, json!(["unbalanced quote"])),
            (
                "Refused",
                "lab",
                false,
                json!(["Acme refused the query: unknown field x"])
            ),
        ]
    );
    assert_eq!(document["valid"], false, "{document}");
    assert_eq!(document["failure"]["code"], "command_failed");
    // The words between the count and the tenant are #5418's to fix.
    let message = document["message"].as_str().unwrap();
    assert!(message.starts_with("2 of 3 "), "{message}");
    assert!(
        message.ends_with(" failed on acme: Faulty on tenant lab: unbalanced quote"),
        "{message}"
    );
}

/// A tenant whose credentials are unset cannot be asked: each rule's check
/// fails with why.
#[test]
fn a_plugin_live_check_on_a_tenant_that_cannot_be_opened_fails_each_rule() {
    let (_scratch, ws) = workspace();
    let ran = Cli::at(&ws)
        .home()
        .env("ACME_URL", "http://127.0.0.1:9")
        .run(&[
            "--json",
            "validate",
            "query",
            "--platform",
            "acme",
            "--live",
        ]);
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    let document = ran.json();
    assert_eq!(
        document["results"][0]["errors"],
        json!([
            "acme tenant 'lab' setup: token names the environment variable ACME_TOKEN, \
             which is unset"
        ]),
        "{document}"
    );
}

/// `--uuid` and `--file` check the rules they name and no other.
#[test]
fn a_plugin_live_check_takes_only_the_rules_selected() {
    let (_scratch, ws) = workspace();
    let (uuid, _) = copy_rule(&ws, 1, "By uuid", "query: ok");
    let (_, file) = copy_rule(&ws, 2, "By file", "query: ok");
    copy_rule(&ws, 3, "Left out", "query: faulty");
    let (code, document) = live(&ws, &["--uuid", &uuid, "--file", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{document}");
    let mut names: Vec<&str> = document["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row["name"].as_str().unwrap())
        .collect();
    names.sort_unstable();
    assert_eq!(names, ["By file", "By uuid"]);
    assert_eq!(document["message"], "2 queries valid on 1 acme tenant");
}

/// `query` on a plugin reads the tenant's setup first, then runs through the
/// plugin's runner; a rule's query is the plugin's to read.
#[test]
fn a_plugin_query_needs_its_credentials_and_its_runner_and_takes_no_rule() {
    let (_scratch, ws) = workspace();
    let query = ["--json", "query", "--platform", "acme", "x"];
    let ran = Cli::at(&ws)
        .home()
        .env("ACME_URL", "http://127.0.0.1:9")
        .run(&query);
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert_eq!(
        ran.json()["results"][0]["error"],
        "acme tenant 'lab' setup: token names the environment variable ACME_TOKEN, which is \
         unset"
    );
    // This plugin has no query runner.
    let (code, document) = opentide(&ws, &query[1..]);
    assert_eq!(code, 1, "{document}");
    assert_eq!(
        document["results"][0]["error"], "acme has no query runner",
        "{document}"
    );
    let (code, document) = opentide(&ws, &["query", "--platform", "acme", "--rule", RULE]);
    assert_eq!(code, 2, "{document}");
    assert_eq!(document["failure"]["argument"], "--rule", "{document}");
    assert!(
        document["failure"]["message"]
            .as_str()
            .unwrap()
            .contains("acme is a platform plugin"),
        "{document}"
    );
}
