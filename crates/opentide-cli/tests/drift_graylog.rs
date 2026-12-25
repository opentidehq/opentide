//! `opentide drift` of a Graylog rule through the CLI flow, over a stand-in
//! tenant (wiremock) that answers as Graylog 6.3 and 7.1 do: the workspace's
//! rule is planned by the dry run (which compiles for the newest version, as no
//! server is asked), compiled again for the version the tenant reports, as a
//! deploy compiles it, and read back by the real auditor (#3994).
//!
//! The held definitions are what `opentide deploy` leaves on a tenant of that
//! version (`tests/fixtures/graylog/rule-graylog-filter-1.1.*.create.api.json`),
//! with the members Graylog writes itself; the stand-in is synthetic, not a
//! recorded tenant.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use serde_json::{Value, json};
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

const UUID: &str = "00000000-0000-4000-8003-000000000061";
const DEFINITION: &str = "65f0c0ffee0123456789ab01";
const SYSMON: &str = "65f0c0ffee0123456789abcd";

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap()
}

/// A workspace with one Graylog tenant at `url`, one rule (an Informational
/// filter with an ATT&CK technique: every field that depends on the version
/// differs between 6.3 and 7.2) and its deployment state.
fn workspace(url: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("graylog.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"soc\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nssl = true\n\
             url = \"{url}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = [\"sysmon\"]\n\
             [tenants.setup.stream_ids]\nsysmon = \"{SYSMON}\"\n"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/graylog/rule-graylog-filter-1.1.yaml"),
        rules.join("mshta.yaml"),
    )
    .unwrap();
    let states = dir.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{UUID}.json")),
        serde_json::to_string_pretty(&json!({
            "object_uuid": UUID,
            "platforms": {"graylog": {"soc": DEFINITION}},
            "schema": "deployment.state::1.0",
        }))
        .unwrap(),
    )
    .unwrap();
    dir
}

/// What `fixture` (a compiled create request) leaves on the tenant: its
/// definition (the `entity` of a 7.x request, the body of a 6.x one) with
/// what Graylog writes itself. 6.3 answers `tags: null`, as it keeps none.
fn held(fixture: &str, server_fields: Value) -> Value {
    let text = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/graylog")
            .join(fixture),
    )
    .unwrap();
    let request: Value = serde_json::from_str(&text).unwrap();
    let body = &request["body"];
    let mut definition = body.get("entity").unwrap_or(body).clone();
    let object = definition.as_object_mut().unwrap();
    object.remove("share_request");
    object.extend(server_fields.as_object().unwrap().clone());
    object.insert("id".into(), json!(DEFINITION));
    object.insert("state".into(), json!("ENABLED"));
    object.insert("updated_at".into(), json!("2026-01-03T00:00:00.000Z"));
    definition
}

/// A tenant of `version` that holds `definition`.
fn tenant(
    runtime: &tokio::runtime::Runtime,
    version: &str,
    definition: Option<Value>,
) -> MockServer {
    runtime.block_on(async {
        let server = MockServer::start().await;
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!({"version": version})))
            .mount(&server)
            .await;
        let route = format!("/api/events/definitions/{DEFINITION}");
        match definition {
            Some(definition) => {
                Mock::given(method("GET"))
                    .and(path(route))
                    .respond_with(ResponseTemplate::new(200).set_body_json(definition))
                    .mount(&server)
                    .await;
            }
            None => {
                Mock::given(method("GET"))
                    .and(path(route))
                    .respond_with(ResponseTemplate::new(404).set_body_json(
                        json!({"type": "ApiError", "message": format!("Couldn't find event definition <{DEFINITION}>")}),
                    ))
                    .mount(&server)
                    .await;
            }
        }
        server
    })
}

fn drift(ws: &Path) -> opentide_cli::commands::Report {
    let env = Env::from_pairs([("GRAYLOG_TOKEN", "glpat-secret-token")]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    run_with(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &opentide_connectors::builtin(),
    )
}

/// The state of the one rule, and the paths of its differences.
fn verdict(report: &opentide_cli::commands::Report) -> (String, Vec<String>) {
    let findings = report.outcome.data["findings"].as_array().unwrap();
    let Some(row) = findings.first() else {
        return ("in_sync".to_owned(), Vec::new());
    };
    let paths = row
        .get("differences")
        .and_then(|differences| differences.as_array())
        .map(|differences| {
            differences
                .iter()
                .map(|difference| difference.get("path").unwrap().as_str().unwrap().to_owned())
                .collect()
        })
        .unwrap_or_default();
    (
        row.get("state").unwrap().as_str().unwrap().to_owned(),
        paths,
    )
}

/// What Graylog 6.3.5 leaves after `opentide deploy`: the 6.3 request, whose
/// priority is Low (Informational is 7.1's), whose ATT&CK ids are in the
/// description and an event field, and which has no `tags`, `tactics_techniques`
/// or `event_summary_template` (answered `null`).
fn held_6_3() -> Value {
    held(
        "rule-graylog-filter-1.1.6.3.create.api.json",
        json!({"tags": null, "storage": [], "scheduler": {"is_scheduled": true}}),
    )
}

/// The same rule on Graylog 7.1.12: the wrapped request's entity (Informational
/// is a priority of its own from 7.1; tags come with 7.2).
fn held_7_1() -> Value {
    held(
        "rule-graylog-filter-1.1.7.1.create.api.json",
        json!({"storage": [], "scheduler": {"is_scheduled": true}}),
    )
}

#[test]
fn a_rule_deployed_to_graylog_6_3_is_in_sync() {
    let runtime = runtime();
    let server = tenant(&runtime, "6.3.5+4a1b2c3", Some(held_6_3()));
    let ws = workspace(&server.uri());
    let report = drift(ws.path());
    assert_eq!(verdict(&report), ("in_sync".to_owned(), Vec::new()));
    assert_eq!(report.outcome.status, Status::Passed);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
}

#[test]
fn a_rule_deployed_to_graylog_7_1_is_in_sync() {
    let runtime = runtime();
    let server = tenant(&runtime, "7.1.12+4a1b2c3", Some(held_7_1()));
    let ws = workspace(&server.uri());
    let report = drift(ws.path());
    assert_eq!(verdict(&report), ("in_sync".to_owned(), Vec::new()));
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
}

/// The 6.3 definition is compared with what a 6.3 deploy sends: an edit is
/// drift, and is named by its own path, not by the members 6.3 never takes.
#[test]
fn a_rule_edited_on_graylog_6_3_is_drifted_in_the_field_edited_alone() {
    let runtime = runtime();
    let mut edited = held_6_3();
    edited["priority"] = json!(4);
    let server = tenant(&runtime, "6.3.5+4a1b2c3", Some(edited));
    let ws = workspace(&server.uri());
    let report = drift(ws.path());
    assert_eq!(
        verdict(&report),
        ("drifted".to_owned(), vec!["priority".to_owned()])
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
}

/// A version the tenant does not answer is not guessed: the rule is not read.
#[test]
fn a_tenant_that_does_not_answer_its_version_is_not_reached() {
    let runtime = runtime();
    let server = runtime.block_on(async {
        let server = MockServer::start().await;
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(ResponseTemplate::new(503))
            .mount(&server)
            .await;
        server
    });
    let ws = workspace(&server.uri());
    let report = drift(ws.path());
    assert_eq!(verdict(&report).0, "not_reached");
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    let requested = runtime.block_on(server.received_requests()).unwrap();
    assert!(
        requested
            .iter()
            .all(|request| request.url.path() == "/api/"),
        "{requested:?}"
    );
}
