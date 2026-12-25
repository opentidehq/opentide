//! Google Security Operations through the CLI flow: `deploy` and
//! `validate query --live` against a stand-in instance (wiremock) that
//! answers the Chronicle API. The access token is taken on the stand-in too,
//! from a deterministic `authorized_user` Application Default Credentials
//! document, so no real credential is used. The connector's own tests hold
//! each request body to the 0.28.0 fixtures; these hold the CLI's handling:
//! a created rule's id recorded in deployment state, a refusal failing the
//! rule, unreadable credentials failing the tenant, and the live check's
//! diagnostics and warnings in the result.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::Buffer;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::{self, Lines, Sent};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::commands::validate_live::{self, Live};
use opentide_cli::commands::validate_query::Args as QueryArgs;
use opentide_cli::env::Env;
use opentide_cli::json::{Json, Object};
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use wiremock::matchers::{method, path, query_param, query_param_is_missing};
use wiremock::{Mock, MockServer, ResponseTemplate};

const PROJECT: &str = "acme-secops";
const LOCATION: &str = "eu";
const INSTANCE: &str = "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6";
const RULE_ID: &str = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1";
const UUID: &str = "00000000-0000-4000-8003-000000000061";

fn resource() -> String {
    format!("projects/{PROJECT}/locations/{LOCATION}/instances/{INSTANCE}")
}

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap()
}

/// The 0.28.0 fixture rule, `process`, its status `status`.
fn process_rule(status: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml");
    std::fs::read_to_string(path)
        .unwrap()
        .replace("status: STAGING", &format!("status: {status}"))
}

/// A workspace whose one Google SecOps tenant, `secops-eu`, is the stand-in
/// at `endpoint`, with the fixture rule; and the environment whose
/// Application Default Credentials take their token there.
fn workspace(endpoint: &str, status: &str) -> (tempfile::TempDir, Env) {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("google_secops.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"secops-eu\"\nstrategies = \
             [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nssl = false\nproject = \
             \"{PROJECT}\"\nlocation = \"{LOCATION}\"\ninstance = \"{INSTANCE}\"\nendpoint = \
             \"{endpoint}\"\ndeletion = \"archive\"\n"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(rules.join("process.yaml"), process_rule(status)).unwrap();
    let adc = dir.path().join("adc.json");
    std::fs::write(
        &adc,
        format!(
            r#"{{"type": "authorized_user", "client_id": "cid", "client_secret": "cs",
                "refresh_token": "rt", "token_uri": "{endpoint}/token"}}"#
        ),
    )
    .unwrap();
    let env = Env::from_pairs([(
        "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
        adc.to_str().unwrap().to_owned(),
    )]);
    (dir, env)
}

async fn mount_token(server: &MockServer) {
    Mock::given(method("POST"))
        .and(path("/token"))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"access_token": "ya29.test", "expires_in": 3600}),
            ),
        )
        .mount(server)
        .await;
}

/// The instance's rules, listed for the lookup by opentide marker (#4233)
/// a rule with no recorded id makes before its create: none carries it.
async fn mount_listing(server: &MockServer) {
    Mock::given(method("GET"))
        .and(path(format!("/v1/{}/rules", resource())))
        .and(query_param("view", "FULL"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"rules": []})))
        .expect(1)
        .mount(server)
        .await;
}

async fn mount_verify(server: &MockServer, answer: serde_json::Value) {
    Mock::given(method("POST"))
        .and(path(format!("/v1/{}:verifyRuleText", resource())))
        .respond_with(ResponseTemplate::new(200).set_body_json(answer))
        .mount(server)
        .await;
}

/// Runs `deploy --platform google_secops --all` in `ws` with `env`.
fn deploy(ws: &Path, env: &Env) -> (Sent, String) {
    let buffer = Buffer::default();
    let args = deploy_send::Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("google_secops".to_owned()),
        keep_deprecated: Some(true),
        ..deploy_send::Args::default()
    };
    let never = || false;
    // The registry holds the run's environment: its Application Default
    // Credentials are Google SecOps's.
    let registry = opentide_connectors::builtin_with(
        &opentide_connectors::Environment::from_pairs(env.iter()),
    );
    let sent = deploy_send::run(
        &args,
        &deploy_send::Context {
            repo: Some(ws.to_str().unwrap()),
            env,
            cwd: ws,
            proxy: None,
            interrupted: &never,
            now: jiff::Timestamp::from_second(1_800_000_000).unwrap(),
            registry: &registry,
            lines: Lines {
                sink: Arc::new(Mutex::new(buffer.clone())),
                console: Console {
                    colour: Colour::None,
                    width: None,
                },
                silent: false,
                quiet: false,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        },
    );
    let stderr = buffer.text();
    (sent, stderr)
}

/// Runs `validate query --live --platform google_secops` in `ws` with `env`.
fn live(ws: &Path, env: &Env) -> Live {
    let args = QueryArgs {
        platform: Some("google_secops".to_owned()),
        live: true,
        ..QueryArgs::default()
    };
    let never = || false;
    validate_live::run(
        &args,
        &validate_live::Context {
            repo: Some(ws.to_str().unwrap()),
            env,
            cwd: ws,
            proxy: None,
            interrupted: &never,
            now: jiff::Timestamp::from_second(1_800_000_000).unwrap(),
            registry: &opentide_connectors::builtin(),
            debug: false,
        },
    )
}

fn value<'a>(result: &'a Object, key: &str) -> &'a Json {
    result
        .get(key)
        .unwrap_or_else(|| panic!("no {key} in {result:?}"))
}

/// Each result row's `status` and `error`.
fn rows(sent: &Sent) -> Vec<(String, Option<String>)> {
    let Json::Array(results) = value(&sent.result.data, "results") else {
        panic!("no results")
    };
    results
        .iter()
        .map(|row| {
            (
                row.get("status").and_then(Json::as_str).unwrap().to_owned(),
                row.get("error").and_then(Json::as_str).map(str::to_owned),
            )
        })
        .collect()
}

#[test]
fn a_created_rule_records_its_id_in_deployment_state() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        mount_listing(&server).await;
        mount_verify(
            &server,
            serde_json::json!({"success": true, "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]}),
        )
        .await;
        Mock::given(method("POST"))
            .and(path(format!("/v1/{}/rules", resource())))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"name": format!("{}/rules/{RULE_ID}", resource())}),
            ))
            .expect(1)
            .mount(&server)
            .await;
        Mock::given(method("PATCH"))
            .and(path(format!("/v1/{}/rules/{RULE_ID}/deployment", resource())))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .expect(1)
            .mount(&server)
            .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let (sent, stderr) = deploy(ws.path(), &env);
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)], "{stderr}");
    assert_eq!(sent.result.status, Status::Completed);
    let shard = std::fs::read_to_string(
        opentide_cli::commands::deploy_state::state_dir(ws.path()).join(format!("{UUID}.json")),
    )
    .unwrap();
    assert!(shard.contains(RULE_ID), "{shard}");
    runtime.block_on(server.verify());
}

/// A rule created, then refused its run state: its id is still recorded
/// (the next deploy repairs the run state), and the rule fails with
/// `google_secops_deployment_failed`. The run state sent is the PREVIEW
/// one: no alerting.
#[test]
fn a_created_rule_whose_run_state_fails_is_recorded_and_fails() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        mount_listing(&server).await;
        mount_verify(
            &server,
            serde_json::json!({"success": true, "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]}),
        )
        .await;
        Mock::given(method("POST"))
            .and(path(format!("/v1/{}/rules", resource())))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"name": format!("{}/rules/{RULE_ID}", resource())}),
            ))
            .expect(1)
            .mount(&server)
            .await;
        Mock::given(method("PATCH"))
            .and(path(format!("/v1/{}/rules/{RULE_ID}/deployment", resource())))
            .respond_with(ResponseTemplate::new(400).set_body_json(serde_json::json!({
                "error": {"code": 400, "status": "FAILED_PRECONDITION", "message": "quota"}
            })))
            .expect(1)
            .mount(&server)
            .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let (sent, stderr) = deploy(ws.path(), &env);
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed", "{stderr}");
    assert!(
        rows[0]
            .1
            .as_deref()
            .unwrap_or_default()
            .starts_with("google_secops_deployment_failed: "),
        "{rows:?}"
    );
    let shard = std::fs::read_to_string(
        opentide_cli::commands::deploy_state::state_dir(ws.path()).join(format!("{UUID}.json")),
    )
    .unwrap();
    assert!(shard.contains(RULE_ID), "{shard}");
    let received = runtime.block_on(server.received_requests()).unwrap();
    let patched: Vec<serde_json::Value> = received
        .iter()
        .filter(|request| request.method.as_str() == "PATCH")
        .map(|request| serde_json::from_slice(&request.body).unwrap())
        .collect();
    assert_eq!(
        patched[0]["alerting"],
        serde_json::json!(false),
        "{patched:?}"
    );
    runtime.block_on(server.verify());
}

/// #3484: a rule created, then its run state refused by credentials the
/// instance no longer takes: the tenant fails, and the created id is
/// recorded all the same, so the next deploy updates the rule instead of
/// creating it again.
#[test]
fn a_tenant_failure_after_the_create_records_the_created_id() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        mount_listing(&server).await;
        mount_verify(
            &server,
            serde_json::json!({"success": true, "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]}),
        )
        .await;
        Mock::given(method("POST"))
            .and(path(format!("/v1/{}/rules", resource())))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"name": format!("{}/rules/{RULE_ID}", resource())}),
            ))
            .expect(1)
            .mount(&server)
            .await;
        Mock::given(method("PATCH"))
            .and(path(format!("/v1/{}/rules/{RULE_ID}/deployment", resource())))
            .respond_with(ResponseTemplate::new(403).set_body_json(serde_json::json!({
                "error": {"code": 403, "status": "PERMISSION_DENIED", "message": "caller lacks chronicle.rules"}
            })))
            .expect(1)
            .mount(&server)
            .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let (sent, stderr) = deploy(ws.path(), &env);
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed", "{stderr}");
    assert!(
        rows[0]
            .1
            .as_deref()
            .unwrap_or_default()
            .contains("google_secops_tenant_unauthorized"),
        "{rows:?} {stderr}"
    );
    let shard = std::fs::read_to_string(
        opentide_cli::commands::deploy_state::state_dir(ws.path()).join(format!("{UUID}.json")),
    )
    .unwrap();
    assert!(shard.contains(RULE_ID), "{shard}");
    runtime.block_on(server.verify());
}

/// A rule to disable whose new text Google refuses, then that turns out to
/// be gone (its scope update answers 404), is looked up by its marker all the
/// same (#4345). None carrying it, there is nothing to disable: the rule is
/// skipped, its text's failure moot, and its id forgotten. A rule list that
/// fails fails the rule, and keeps its id.
#[test]
fn a_rule_to_disable_that_is_gone_is_looked_up_whatever_its_text() {
    let none = ResponseTemplate::new(200).set_body_json(serde_json::json!({"rules": []}));
    disables_a_lost_rule(none, "skipped", "so there is nothing to disable", false);
    let refused = ResponseTemplate::new(400).set_body_json(serde_json::json!({
        "error": {"code": 400, "status": "INVALID_ARGUMENT", "message": "no list"}
    }));
    disables_a_lost_rule(refused, "failed", "google_secops_rule_lookup_failed", true);
}

/// Disables a recorded rule whose text does not compile and which its last
/// update finds gone, over a rule list answering *list*: its row is *row*
/// and says *reason*, and its id is *kept* or not.
fn disables_a_lost_rule(list: ResponseTemplate, row: &str, reason: &str, kept: bool) {
    let runtime = runtime();
    let rule = format!("/v1/{}/rules/{RULE_ID}", resource());
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        let diagnostic = serde_json::json!({"message": "bad field", "severity": "ERROR"});
        mount_verify(
            &server,
            serde_json::json!({"compilationDiagnostics": [diagnostic]}),
        )
        .await;
        Mock::given(method("GET"))
            .and(path(rule.clone()))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"name": rule.trim_start_matches("/v1/"), "text": "rule old {}"}),
            ))
            .mount(&server)
            .await;
        Mock::given(method("GET"))
            .and(path(format!("{rule}/deployment")))
            .respond_with(
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"enabled": true, "alerting": true})),
            )
            .mount(&server)
            .await;
        Mock::given(method("PATCH"))
            .and(path(rule.clone()))
            .respond_with(ResponseTemplate::new(404).set_body_json(serde_json::json!({
                "error": {"code": 404, "status": "NOT_FOUND", "message": "gone"}
            })))
            .expect(1)
            .mount(&server)
            .await;
        Mock::given(method("GET"))
            .and(path(format!("/v1/{}/rules", resource())))
            .respond_with(list)
            .expect(1)
            .mount(&server)
            .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "DISABLED");
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/google_secops.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str("data_access_scope = \"soc\"\n");
    std::fs::write(&config, text).unwrap();
    let states = opentide_cli::commands::deploy_state::state_dir(ws.path());
    std::fs::create_dir_all(&states).unwrap();
    let shard = states.join(format!("{UUID}.json"));
    std::fs::write(
        &shard,
        format!(
            "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"google_secops\": \
             {{\"secops-eu\": \"{RULE_ID}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let (sent, stderr) = deploy(ws.path(), &env);
    runtime.block_on(server.verify());
    let rows = rows(&sent);
    assert_eq!(rows[0].0, row, "{stderr}");
    let said = format!("{rows:?}\n{stderr}");
    assert!(said.contains(reason), "{said}");
    assert!(!said.contains("google_secops_verify_failed"), "{said}");
    assert_eq!(shard.exists(), kept, "{said}");
}

/// #3849: a `REMOVED` rule whose binding names a rule Google no longer has
/// (its deployment's read answers `NOT_FOUND`, and the instance's rule list
/// answers without it) is `skipped`, `already gone from the tenant`, counted
/// under no `delete`, and its binding forgotten. A rule list that fails (an
/// instance that does not exist answers `NOT_FOUND` too), or a `404` that is
/// not Google's (a proxy's page), fails the rule and keeps it.
#[test]
fn a_removed_rule_google_no_longer_has_is_skipped_and_forgotten() {
    let deployment = format!("/v1/{}/rules/{RULE_ID}/deployment", resource());
    let not_found = |message: String| {
        ResponseTemplate::new(404).set_body_json(serde_json::json!({
            "error": {"code": 404, "status": "NOT_FOUND", "message": message}
        }))
    };
    let listed = ResponseTemplate::new(200).set_body_json(serde_json::json!({"rules": []}));
    for (reply, list, status, reason, deleted) in [
        // Google's `NOT_FOUND`, and the instance's rule list without the
        // rule: gone.
        (
            not_found(format!("rule {RULE_ID} not found")),
            Some(listed),
            "skipped",
            Some("already gone from the tenant"),
            true,
        ),
        // `NOT_FOUND`, and a rule list that answers `NOT_FOUND` too (an
        // instance that does not exist): not confirmed, the rule fails.
        (
            not_found(format!("rule {RULE_ID} not found")),
            Some(not_found("instance not found".to_owned())),
            "failed",
            None,
            false,
        ),
        // Not Google's: no list is read.
        (
            ResponseTemplate::new(404).set_body_string("<html>Not Found</html>"),
            None,
            "failed",
            None,
            false,
        ),
    ] {
        let runtime = runtime();
        let server = runtime.block_on(async {
            let server = MockServer::start().await;
            mount_token(&server).await;
            Mock::given(method("GET"))
                .and(path(deployment.clone()))
                .respond_with(reply)
                .expect(1)
                .mount(&server)
                .await;
            let reads = u64::from(list.is_some());
            // A rule confirmed gone is looked up by its marker (row 3b),
            // over the listing's own read: none carries it.
            Mock::given(method("GET"))
                .and(path(format!("/v1/{}/rules", resource())))
                .and(query_param("view", "FULL"))
                .respond_with(
                    ResponseTemplate::new(200).set_body_json(serde_json::json!({"rules": []})),
                )
                .expect(u64::from(deleted))
                .mount(&server)
                .await;
            Mock::given(method("GET"))
                .and(path(format!("/v1/{}/rules", resource())))
                .and(query_param_is_missing("view"))
                .respond_with(list.unwrap_or_else(|| ResponseTemplate::new(500)))
                .expect(reads)
                .mount(&server)
                .await;
            Mock::given(method("PATCH"))
                .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
                .expect(0)
                .mount(&server)
                .await;
            server
        });
        let (ws, env) = workspace(&server.uri(), "REMOVED");
        let states = opentide_cli::commands::deploy_state::state_dir(ws.path());
        std::fs::create_dir_all(&states).unwrap();
        let shard = states.join(format!("{UUID}.json"));
        std::fs::write(
            &shard,
            format!(
                "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"google_secops\": \
                 {{\"secops-eu\": \"{RULE_ID}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
            ),
        )
        .unwrap();
        let (sent, stderr) = deploy(ws.path(), &env);
        runtime.block_on(server.verify());
        let Json::Array(results) = value(&sent.result.data, "results") else {
            panic!("no results")
        };
        assert_eq!(
            results[0].get("status").and_then(Json::as_str),
            Some(status),
            "{stderr}"
        );
        assert_eq!(results[0].get("reason").and_then(Json::as_str), reason);
        let summary = &sent.result.summary;
        assert_eq!(summary.get("delete"), Some(&Json::Int(0)), "{summary:?}");
        assert_eq!(
            summary.get("skipped"),
            Some(&Json::Int(i64::from(deleted))),
            "{summary:?}"
        );
        assert_eq!(shard.exists(), !deleted, "{status}");
    }
}

#[test]
fn a_rule_google_refuses_fails_with_the_compile_error() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        mount_listing(&server).await;
        mount_verify(
            &server,
            serde_json::json!({"compilationDiagnostics": [{
                "message": "unknown field", "severity": "ERROR",
                "position": {"startLine": 11, "startColumn": 9}
            }]}),
        )
        .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let (sent, stderr) = deploy(ws.path(), &env);
    let found = rows(&sent);
    assert_eq!(found.len(), 1, "{stderr}");
    assert_eq!(found[0].0, "failed", "{stderr}");
    assert!(
        found[0].1.as_deref().unwrap().contains("unknown field"),
        "{found:?}"
    );
}

#[test]
fn unreadable_credentials_fail_the_tenant() {
    let (ws, _) = workspace("http://127.0.0.1:9", "STAGING");
    let env = Env::from_pairs([(
        "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
        ws.path().join("missing.json").to_str().unwrap().to_owned(),
    )]);
    let (sent, stderr) = deploy(ws.path(), &env);
    assert_eq!(sent.result.status, Status::Failed, "{stderr}");
    assert_ne!(sent.result.exit, ExitCode::Success);
}

#[test]
fn the_live_check_reports_googles_errors_and_warnings() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        mount_verify(
            &server,
            serde_json::json!({"compilationDiagnostics": [
                {"message": "unknown field", "severity": "ERROR",
                 "position": {"startLine": 11, "startColumn": 9}},
                {"message": "slow regex", "severity": "WARNING",
                 "position": {"startLine": 12, "startColumn": 9}}
            ]}),
        )
        .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let found = live(ws.path(), &env);
    assert_eq!(found.result.status, Status::Failed);
    // Each diagnostic is logged on its rule; the result counts them.
    assert_eq!(
        found.result_json().get("error"),
        Some(&Json::str(
            "Queries rejected on google_secops · 1 checked on 1 tenant"
        ))
    );
    assert_eq!(
        found.result.warnings,
        ["Query validation reported warnings for google_secops"]
    );

    // An instance that compiles the rule passes it.
    let runtime = self::runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        mount_verify(
            &server,
            serde_json::json!({"success": true, "allowedRunFrequencies": ["LIVE"]}),
        )
        .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let found = live(ws.path(), &env);
    assert_eq!(found.result.status, Status::Passed, "{:?}", found.result);
}

#[test]
fn the_live_check_fails_every_rule_when_credentials_cannot_be_read() {
    let (ws, _) = workspace("http://127.0.0.1:9", "STAGING");
    let env = Env::from_pairs([(
        "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
        ws.path().join("missing.json").to_str().unwrap().to_owned(),
    )]);
    let found = live(ws.path(), &env);
    assert_eq!(found.result.status, Status::Failed, "{:?}", found.result);
}

/// A tenant that signs in, then refuses the token on the first rule's
/// create (a 401; its `verifyRuleText` check writes nothing) has taken
/// nothing: each rule is not attempted, naming the tenant, and Google SecOps
/// is not deployed (#1701).
#[test]
fn a_tenant_refusing_the_token_on_a_rule_stops_and_is_not_deployed() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        mount_listing(&server).await;
        mount_verify(
            &server,
            serde_json::json!({"success": true, "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]}),
        )
        .await;
        Mock::given(method("POST"))
            .and(path(format!("/v1/{}/rules", resource())))
            .respond_with(ResponseTemplate::new(401))
            .expect(1)
            .mount(&server)
            .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let second = process_rule("STAGING")
        .replace(UUID, "00000000-0000-4000-8099-000000000221")
        .replacen("name: ", "name: Second ", 1);
    std::fs::write(ws.path().join("objects/rules/second.yaml"), second).unwrap();
    let (sent, stderr) = deploy(ws.path(), &env);
    runtime.block_on(server.verify());
    assert_eq!(
        value(&sent.result.data, "deployed"),
        &Json::Array(Vec::new()),
        "{stderr}"
    );
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["not_attempted", "not_attempted"], "{stderr}");
    let Json::Array(results) = value(&sent.result.data, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[1].get("reason").and_then(Json::as_str),
        Some("not attempted: tenant secops-eu failed")
    );
}

/// A workspace whose Application Default Credentials name a token endpoint
/// nothing listens on (the discard port): the tenant's instance is the
/// stand-in, but the sign-in never reaches Google.
fn workspace_with_unreachable_token_endpoint(endpoint: &str) -> (tempfile::TempDir, Env) {
    let (ws, _) = workspace(endpoint, "STAGING");
    let adc = ws.path().join("adc.json");
    std::fs::write(
        &adc,
        r#"{"type": "authorized_user", "client_id": "cid", "client_secret": "cs",
            "refresh_token": "rt", "token_uri": "http://127.0.0.1:9/token"}"#,
    )
    .unwrap();
    let env = Env::from_pairs([(
        "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
        adc.to_str().unwrap().to_owned(),
    )]);
    (ws, env)
}

/// A token endpoint that cannot be reached is the network's failure, not
/// the credentials': the live check names the tenant unreachable
/// (`tenant_unreachable`, "Cannot reach ..."), never `unauthorized` or a
/// refused credential (#1658, D5).
#[test]
fn the_live_check_reports_an_unreachable_token_endpoint_as_unreachable() {
    let runtime = runtime();
    let server = runtime.block_on(MockServer::start());
    let (ws, env) = workspace_with_unreachable_token_endpoint(&server.uri());
    let found = live(ws.path(), &env);
    assert_eq!(found.result.status, Status::Failed, "{:?}", found.result);
    assert_eq!(
        found.result.failure.code.as_deref(),
        Some("tenant_unreachable"),
        "{:?}",
        found.result
    );
    let message = found.result_json().get("message").cloned();
    let Some(Json::Str(message)) = message else {
        panic!("no message in {:?}", found.result_json())
    };
    assert!(
        message.starts_with("Cannot reach google_secops tenant 'secops-eu' at http://127.0.0.1:9"),
        "{message}"
    );
    // The instance itself was never asked.
    assert!(
        runtime
            .block_on(server.received_requests())
            .unwrap()
            .is_empty()
    );
}

/// The same for `deploy`: the tenant is unreachable, its rule is not
/// attempted, and the failure is the network's, not "unauthorized".
#[test]
fn deploy_reports_an_unreachable_token_endpoint_as_unreachable() {
    let runtime = runtime();
    let server = runtime.block_on(MockServer::start());
    let (ws, env) = workspace_with_unreachable_token_endpoint(&server.uri());
    let (sent, stderr) = deploy(ws.path(), &env);
    assert_eq!(sent.result.status, Status::Failed, "{stderr}");
    assert_eq!(sent.result.exit, ExitCode::Failure, "{stderr}");
    let Json::Array(failures) = value(&sent.result.data, "failures") else {
        panic!("no failures")
    };
    assert_eq!(failures.len(), 1, "{failures:?}");
    let error = failures[0].get("error").and_then(Json::as_str).unwrap();
    assert!(
        error.starts_with("Cannot reach google_secops tenant 'secops-eu' at http://127.0.0.1:9"),
        "{error}"
    );
    assert_eq!(
        rows(&sent)
            .into_iter()
            .map(|(status, _)| status)
            .collect::<Vec<_>>(),
        ["not_attempted"],
        "{stderr}"
    );
    assert!(
        runtime
            .block_on(server.received_requests())
            .unwrap()
            .is_empty()
    );
}

/// `tracing` caches in each callsite whether any subscriber wants it, and the
/// tests of this file run in one process under `cargo test`: a callsite first
/// hit with no subscriber can be cached as "never", and the capturing test then
/// misses that event. A global subscriber that takes everything and discards it
/// prevents that.
fn keep_callsites_enabled() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let sink: Sink = Arc::new(Mutex::new(std::io::sink()));
        let layer = LogLayer::new(
            Config {
                debug: false,
                quiet: true,
                json_lines: true,
                colour: Colour::None,
            },
            sink,
            Redactor::new(Vec::new(), Vec::new()),
            String::new,
        );
        // An `Err` means a global subscriber is already installed.
        tracing::subscriber::set_global_default(subscriber(layer)).ok();
    });
}

/// What `work` returns, and the events it logs.
fn logged<T>(work: impl FnOnce() -> T) -> (T, Vec<serde_json::Value>) {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;
    keep_callsites_enabled();
    let buffer = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(buffer.clone()));
    let layer = LogLayer::new(
        Config {
            debug: true,
            quiet: false,
            json_lines: true,
            colour: Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        String::new,
    );
    let out = tracing::subscriber::with_default(subscriber(layer), work);
    let events = buffer
        .text()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    (out, events)
}

/// A tenant that refuses the token on a rule's check is not sent the next.
#[test]
fn the_live_check_stops_at_a_tenant_that_refuses_the_token() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        Mock::given(method("POST"))
            .and(path(format!("/v1/{}:verifyRuleText", resource())))
            .respond_with(ResponseTemplate::new(401))
            .expect(1)
            .mount(&server)
            .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let second = process_rule("STAGING")
        .replace(UUID, "00000000-0000-4000-8099-000000000221")
        .replacen("name: ", "name: Second ", 1);
    std::fs::write(ws.path().join("objects/rules/second.yaml"), second).unwrap();
    let (found, events) = logged(|| live(ws.path(), &env));
    runtime.block_on(server.verify());
    assert_eq!(found.result.exit, ExitCode::Failure);
    assert_eq!(
        found.result.failure.code.as_deref(),
        Some("authentication_failed"),
        "{:?}",
        found.result
    );
    let report = found.result.clone().report("validate query");
    let message = report.outcome.message;
    assert!(
        message.starts_with("google_secops tenant 'secops-eu'"),
        "{message}"
    );
    assert!(found.result.data.get("rejected").is_none());
    let sending: Vec<&serde_json::Value> = events
        .iter()
        .filter(|event| event["event"] == "validating_query")
        .collect();
    assert_eq!(sending.len(), 1, "{events:?}");
    assert_eq!(
        sending[0]["rule_name"],
        "Office application spawns encoded PowerShell"
    );
    assert_eq!(sending[0]["uuid"], UUID);
    assert_eq!(sending[0]["tenant"], "secops-eu");
}

/// A rule whose YARA-L cannot be written is rejected with the reason and
/// never sent; the rule after it is still checked.
#[test]
fn a_rule_that_cannot_be_assembled_is_rejected_and_the_rest_are_checked() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        mount_token(&server).await;
        Mock::given(method("POST"))
            .and(path(format!("/v1/{}:verifyRuleText", resource())))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"success": true, "allowedRunFrequencies": ["LIVE"]}),
            ))
            .expect(1)
            .mount(&server)
            .await;
        server
    });
    let (ws, env) = workspace(&server.uri(), "STAGING");
    let text = process_rule("STAGING");
    let (before, rest) = text.split_once("    events: |\n").unwrap();
    let (_, after) = rest.split_once("    outcome: |\n").unwrap();
    let broken = format!("{before}    outcome: |\n{after}")
        .replace(UUID, "00000000-0000-4000-8099-000000000222")
        .replacen("name: ", "name: Second ", 1);
    std::fs::write(ws.path().join("objects/rules/broken.yaml"), broken).unwrap();
    let found = live(ws.path(), &env);
    runtime.block_on(server.verify());
    assert_eq!(found.result.exit, ExitCode::Failure);
    assert_eq!(
        found.result.failure.code.as_deref(),
        Some("query_rejected"),
        "{:?}",
        found.result
    );
    let Json::Array(rejected) = value(&found.result.data, "rejected") else {
        panic!("{:?}", found.result)
    };
    assert_eq!(rejected.len(), 1);
    assert_eq!(
        rejected[0].get("name").and_then(Json::as_str),
        Some("Second Office application spawns encoded PowerShell")
    );
    assert_eq!(
        rejected[0].get("tenant").and_then(Json::as_str),
        Some("secops-eu")
    );
    let reason = rejected[0].get("message").and_then(Json::as_str).unwrap();
    assert!(reason.contains("events"), "{reason}");
}
