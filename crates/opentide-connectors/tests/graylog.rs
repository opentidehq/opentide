//! Graylog against a stand-in server: the deploy sequence
//! (`GET /api/`, the query check, then create, update, unschedule or
//! delete), the failure table, the live check and the message search. The
//! cases are 0.28.0's `tests/test_platforms/test_graylog_{deployer,runner}.py`;
//! the recorded cassette comes with the golden cases.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::graylog::{self as compile, CompiledDefinition, Version};
use opentide_compile::{Json, Owned, Rule};
use opentide_connectors::connector::{
    CodedError, Operation, QueryRequest, QueryRunner, TenantContext, TimeWindow,
};
use opentide_connectors::connector::{
    DeployError, DeployRequest, DeployScope, Deployer, LiveValidator, TenantState,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::graylog::{
    Action, Graylog, IdChange, RuleDeploy, RuleOutcome, Warning, deploy_rule, http_defaults,
};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Tenant};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_json, body_partial_json, method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

const TOKEN: &str = "GRAYLOG_TOKEN";
const SECRET: &str = "graylog-test-token-only";
const DEFINITION_ID: &str = "65f1c0de2a3b4c5d6e7f8091";
const STREAM_ID: &str = "65f0c0ffee0123456789abcd";

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixture(name: &str) -> String {
    std::fs::read_to_string(repo().join("tests/fixtures/graylog").join(name)).unwrap()
}

/// A server, on a runtime the test keeps.
fn server() -> (tokio::runtime::Runtime, MockServer) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(MockServer::start());
    (runtime, server)
}

/// The fixture tenant, pointed at `url`.
fn tenant(url: &str) -> (Tenant, HttpClient) {
    tenant_with(url, &http_defaults())
}

/// The fixture tenant, pointed at `url`, reached with `settings`.
fn tenant_with(url: &str, settings: &opentide_connectors::HttpSettings) -> (Tenant, HttpClient) {
    tenant_streams(url, settings, "[\"sysmon\"]")
}

/// The fixture tenant whose default `streams` is the TOML value `streams`.
fn tenant_streams(
    url: &str,
    settings: &opentide_connectors::HttpSettings,
    streams: &str,
) -> (Tenant, HttpClient) {
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        r#"
ssl = true
url = "{url}"
token = "${TOKEN}"
streams = {streams}
tags = ["managed-by-opentide"]

[stream_ids]
sysmon = "{STREAM_ID}"

[notification_ids]
soc-slack = "65f0c0ffee0123456789abcf"
"#
    ))
    .unwrap();
    let env = Environment::from_pairs([(TOKEN.to_owned(), SECRET.to_owned())]);
    let tenant = Tenant::from_setup(
        "graylog",
        "graylog-prod",
        &setup,
        &env,
        Resolve::Required,
        settings,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    (tenant, http)
}

/// The aggregation fixture compiled for `version`, offline (its aliases are
/// the tenant's, resolved by the compiler's own test).
fn compiled(version: Version) -> CompiledDefinition {
    let text = fixture("rule-graylog-aggregation-1.0.yaml");
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", text.clone());
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let uuid = "00000000-0000-4000-8003-000000000060";
    let object = index.get("rule", uuid).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    compile::compile_definition(&cx, &rule, version, None, None).unwrap()
}

/// The definition the requests carry.
fn definition(version: Version) -> CompiledDefinition {
    compiled(version)
}

fn step(action: Action, disable: bool, version: Version) -> RuleDeploy {
    RuleDeploy {
        action,
        compiled: definition(version),
        disable,
        recreate_refusal: None,
    }
}

/// Runs one deploy against `server`.
fn deploy(
    runtime: &tokio::runtime::Runtime,
    server: &MockServer,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, CodedError> {
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    runtime.block_on(deploy_rule(cx, rule))
}

fn ok_verdict() -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(serde_json::json!({"status": "OK"}))
}

async fn mount_validate(server: &MockServer, template: ResponseTemplate) {
    Mock::given(method("POST"))
        .and(path("/api/search/validate"))
        .respond_with(template)
        .mount(server)
        .await;
}

#[test]
fn a_create_checks_the_query_then_records_the_id() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .and(query_param("schedule", "true"))
            .respond_with(
                ResponseTemplate::new(201).set_body_json(serde_json::json!({"id": DEFINITION_ID})),
            )
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(Action::Create, false, Version(7, 2, 0)),
    )
    .unwrap();
    assert_eq!(outcome.state, IdChange::Record(DEFINITION_ID.to_owned()));
    assert_eq!(
        outcome.event,
        Some(("graylog_definition_created", DEFINITION_ID.to_owned()))
    );
    assert!(outcome.failure.is_none() && outcome.warnings.is_empty());
    // The query check came first, with the definition's query and window.
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(requests[0].url.path(), "/api/search/validate");
    let body: serde_json::Value = requests[0].body_json().unwrap();
    assert_eq!(
        body["timerange"],
        serde_json::json!({"type": "relative", "range": 900})
    );
    assert_eq!(requests[0].headers["X-Requested-By"], "opentide");
    // HTTP Basic <token>:token.
    let authorization = requests[0].headers["Authorization"].to_str().unwrap();
    assert_eq!(
        authorization,
        format!("Basic {}", basic(&format!("{SECRET}:token")))
    );
    assert_eq!(requests[1].url.path(), "/api/events/definitions");
}

/// The notification the fixture rule names (`soc-slack`).
const NOTIFICATION_ID: &str = "65f0c0ffee0123456789abcf";

/// `rule` notifying `NOTIFICATION_ID`: the fixture is compiled offline, with no
/// tenant to resolve the alias `soc-slack`.
fn notifying(mut rule: RuleDeploy) -> RuleDeploy {
    rule.compiled.definition.put(
        "notifications".to_owned(),
        Json::parse(&format!(r#"[{{"notification_id": "{NOTIFICATION_ID}"}}]"#)).unwrap(),
    );
    rule
}

/// Mounts the `GET` of the fixture's notification, answered `answer`.
async fn mount_notification(server: &MockServer, answer: ResponseTemplate) {
    Mock::given(method("GET"))
        .and(path(format!("/api/events/notifications/{NOTIFICATION_ID}")))
        .respond_with(answer)
        .mount(server)
        .await;
}

/// Graylog saves a definition that notifies an id it does not hold (#4019): a
/// create or an update asks first, and refuses it as Graylog's 400 would,
/// naming `notifications`, with nothing written.
#[test]
fn a_notification_graylog_does_not_hold_refuses_a_create_and_an_update_before_any_write() {
    for action in [Action::Create, Action::Update(DEFINITION_ID.to_owned())] {
        let (runtime, server) = server();
        runtime.block_on(async {
            mount_validate(&server, ok_verdict()).await;
            mount_read(&server, held()).await;
            mount_notification(
                &server,
                ResponseTemplate::new(404).set_body_json(serde_json::json!({
                    "type": "ApiError",
                    "message": format!("Notification {NOTIFICATION_ID} doesn't exist"),
                })),
            )
            .await;
        });
        let outcome = deploy(
            &runtime,
            &server,
            &notifying(step(action.clone(), false, Version(7, 2, 0))),
        )
        .unwrap();
        let failure = outcome.failure.unwrap();
        assert_eq!(failure.code, "graylog_definition_invalid", "{action:?}");
        assert!(failure.reason.starts_with("notifications: "), "{failure:?}");
        assert!(failure.reason.contains(NOTIFICATION_ID), "{failure:?}");
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(outcome.event, None);
        let requests = runtime.block_on(server.received_requests()).unwrap();
        assert!(
            requests
                .iter()
                .all(|request| request.method.as_str() == "GET"
                    || request.url.path() == "/api/search/validate"),
            "nothing is written: {requests:?}"
        );
    }
}

/// A notification Graylog holds, one it will not let the token read (403), a
/// route's 404 and a 5xx are not "missing": the deploy goes on, and Graylog
/// decides. A notification that could not be read is never skipped silently
/// (#4019): the outcome warns `graylog_notification_unchecked`, naming the id
/// and the status (and, for a 403, the permission). A DISABLEMENT asks nothing.
#[test]
fn only_graylogs_own_missing_answer_stops_a_create_and_an_unread_one_warns() {
    for (answer, status) in [
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": NOTIFICATION_ID})),
            None,
        ),
        (
            ResponseTemplate::new(403)
                .set_body_json(serde_json::json!({"message": "Not authorized"})),
            Some(403),
        ),
        (
            ResponseTemplate::new(404)
                .set_body_json(serde_json::json!({"message": "HTTP 404 Not Found"})),
            Some(404),
        ),
        (
            ResponseTemplate::new(500)
                .set_body_json(serde_json::json!({"message": "Internal error"})),
            Some(500),
        ),
    ] {
        let (runtime, server) = server();
        runtime.block_on(async {
            mount_validate(&server, ok_verdict()).await;
            mount_notification(&server, answer).await;
            Mock::given(method("POST"))
                .and(path("/api/events/definitions"))
                .respond_with(
                    ResponseTemplate::new(201)
                        .set_body_json(serde_json::json!({"id": DEFINITION_ID})),
                )
                .mount(&server)
                .await;
        });
        let outcome = deploy(
            &runtime,
            &server,
            &notifying(step(Action::Create, false, Version(7, 2, 0))),
        )
        .unwrap();
        assert!(outcome.failure.is_none(), "{:?}", outcome.failure);
        assert_eq!(outcome.state, IdChange::Record(DEFINITION_ID.to_owned()));
        // It was asked, once.
        let asked = runtime
            .block_on(server.received_requests())
            .unwrap()
            .iter()
            .filter(|request| request.url.path().starts_with("/api/events/notifications"))
            .count();
        assert_eq!(asked, 1);
        let unchecked: Vec<&Warning> = outcome
            .warnings
            .iter()
            .filter(|warning| warning.event == "graylog_notification_unchecked")
            .collect();
        let Some(status) = status else {
            assert!(unchecked.is_empty(), "a held notification: {unchecked:?}");
            continue;
        };
        assert_eq!(unchecked.len(), 1, "HTTP {status}: {:?}", outcome.warnings);
        let detail = &unchecked[0].detail;
        assert!(detail.contains(NOTIFICATION_ID), "{detail}");
        assert!(detail.contains(&format!("HTTP {status}")), "{detail}");
        assert!(detail.contains("will not check"), "{detail}");
        assert_eq!(
            detail.contains("the token lacks `eventnotifications:read`"),
            status == 403,
            "only a 403 says the token lacks the permission: {detail}"
        );
    }
    // A DISABLEMENT asks nothing (the notification may be gone since).
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_read(&server, held()).await;
        Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
            .and(query_param("schedule", "false"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &notifying(step(
            Action::Update(DEFINITION_ID.to_owned()),
            true,
            Version(7, 2, 0),
        )),
    )
    .unwrap();
    assert!(outcome.failure.is_none(), "{:?}", outcome.failure);
    assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert!(
        requests
            .iter()
            .all(|request| !request.url.path().starts_with("/api/events/notifications")),
        "{requests:?}"
    );
}

/// Two notifications, one the token cannot read and one Graylog does not hold:
/// the rule still fails on the missing one (its `graylog_definition_invalid`
/// names only it), and the unread one is warned of by id, not skipped.
#[test]
fn a_missing_notification_fails_the_rule_beside_an_unread_one_that_warns() {
    const UNREAD: &str = "65f0c0ffee0123456789abd0";
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_notification(
            &server,
            ResponseTemplate::new(404).set_body_json(serde_json::json!({
                "message": format!("Notification {NOTIFICATION_ID} doesn't exist"),
            })),
        )
        .await;
        Mock::given(method("GET"))
            .and(path(format!("/api/events/notifications/{UNREAD}")))
            .respond_with(
                ResponseTemplate::new(403)
                    .set_body_json(serde_json::json!({"message": "Not authorized"})),
            )
            .mount(&server)
            .await;
    });
    let mut rule = step(Action::Create, false, Version(7, 2, 0));
    rule.compiled.definition.put(
        "notifications".to_owned(),
        Json::parse(&format!(
            r#"[{{"notification_id": "{NOTIFICATION_ID}"}}, {{"notification_id": "{UNREAD}"}}]"#
        ))
        .unwrap(),
    );
    let outcome = deploy(&runtime, &server, &rule).unwrap();
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, "graylog_definition_invalid");
    assert!(failure.reason.contains(NOTIFICATION_ID), "{failure:?}");
    assert!(!failure.reason.contains(UNREAD), "{failure:?}");
    let [warning] = outcome.warnings.as_slice() else {
        panic!("one warning expected: {:?}", outcome.warnings);
    };
    assert_eq!(warning.event, "graylog_notification_unchecked");
    assert!(warning.detail.contains(UNREAD), "{warning:?}");
    assert!(!warning.detail.contains(NOTIFICATION_ID), "{warning:?}");
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn a_create_that_answers_no_id_is_unconfirmed() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(ResponseTemplate::new(200).set_body_string("<html>saved</html>"))
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(Action::Create, false, Version(7, 2, 0)),
    )
    .unwrap();
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, "graylog_create_unconfirmed");
    assert!(
        failure.reason.contains("answered no 24-hex id"),
        "{failure:?}"
    );
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn a_create_that_gets_no_answer_is_unconfirmed_and_not_sent_again() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(ResponseTemplate::new(200).set_delay(std::time::Duration::from_secs(5)))
            .mount(&server)
            .await;
    });
    let settings = opentide_connectors::HttpSettings {
        timeout: std::time::Duration::from_millis(300),
        ..http_defaults()
    };
    let (tenant, http) = tenant_with(&server.uri(), &settings);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let rule = step(Action::Create, false, Version(7, 2, 0));
    // A rule's failure, not the tenant's: the next rule is still deployed.
    let outcome = runtime.block_on(deploy_rule(cx, &rule)).unwrap();
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, "graylog_create_unconfirmed");
    assert!(failure.reason.contains("got no answer"), "{failure:?}");
    assert!(failure.detail.is_some());
    assert_eq!(outcome.state, IdChange::Keep);
    let creates = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.url.path() == "/api/events/definitions")
        .count();
    assert_eq!(creates, 1);
}

#[test]
fn a_refused_query_saves_nothing() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(
            &server,
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "status": "ERROR",
                "explanations": [{
                    "error_type": "QUERY_PARSING_ERROR",
                    "error_title": "Cannot parse query",
                    "error_message": "incomplete query",
                    "begin_line": 1,
                    "begin_column": 9,
                }],
            })),
        )
        .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(Action::Create, false, Version(7, 2, 0)),
    )
    .unwrap();
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, "graylog_query_invalid");
    assert_eq!(
        failure.reason,
        "Graylog refuses the query, so nothing is saved: Cannot parse query: incomplete query \
         (line 1, column 9)"
    );
    // Nothing was saved.
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(requests.len(), 1);
}

#[test]
fn a_warning_verdict_saves_and_warns() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(
            &server,
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "status": "WARNING",
                "explanations": [{"error_type": "UNKNOWN_FIELD", "error_message": "no such field"}],
            })),
        )
        .await;
        mount_read(&server, held()).await;
        Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
            .and(query_param("schedule", "true"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Update(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert!(outcome.failure.is_none());
    assert_eq!(outcome.warnings.len(), 1);
    assert_eq!(outcome.warnings[0].event, "graylog_unknown_field");
    assert_eq!(
        outcome.event,
        Some(("graylog_definition_updated", DEFINITION_ID.to_owned()))
    );
    // The update sends the whole definition with its id.
    let requests = runtime.block_on(server.received_requests()).unwrap();
    // after the query check and the read of the definition's scope
    assert_eq!(requests[2].method.as_str(), "PUT");
    let body: serde_json::Value = requests[2].body_json().unwrap();
    assert_eq!(body["id"], DEFINITION_ID);
    assert_eq!(body["_scope"], "DEFAULT");
}

#[test]
fn a_disablement_skips_the_query_check_and_unschedules() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_read(&server, held()).await;
        Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
            .and(query_param("schedule", "false"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Update(DEFINITION_ID.to_owned()),
            true,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert!(outcome.failure.is_none());
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(requests.len(), 2, "no query check on a disablement");
    assert_eq!(requests[0].method.as_str(), "GET");
    assert_eq!(requests[1].method.as_str(), "PUT");
}

#[test]
fn an_update_of_a_definition_graylog_lost_creates_it_again() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_read(&server, gone()).await;
        Mock::given(method("PUT"))
            .respond_with(
                ResponseTemplate::new(404)
                    .set_body_json(serde_json::json!({"message": "Event definition not found"})),
            )
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(
                ResponseTemplate::new(201).set_body_json(serde_json::json!({"id": DEFINITION_ID})),
            )
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Update(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert_eq!(outcome.warnings[0].event, "graylog_definition_recreated");
    assert_eq!(outcome.state, IdChange::Record(DEFINITION_ID.to_owned()));
}

/// The definition is lost between the read and the update: the update's 404
/// creates it again as well.
#[test]
fn an_update_that_meets_a_lost_definition_creates_it_again() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_read(&server, held()).await;
        Mock::given(method("PUT"))
            .respond_with(
                ResponseTemplate::new(404)
                    .set_body_json(serde_json::json!({"message": "Event definition not found"})),
            )
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(
                ResponseTemplate::new(201).set_body_json(serde_json::json!({"id": DEFINITION_ID})),
            )
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Update(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert_eq!(outcome.warnings[0].event, "graylog_definition_recreated");
    assert_eq!(outcome.state, IdChange::Record(DEFINITION_ID.to_owned()));
}

#[test]
fn a_definition_graylog_lost_under_a_disablement_is_forgotten() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_read(&server, gone()).await;
        Mock::given(method("PUT"))
            .respond_with(ResponseTemplate::new(404).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Update(DEFINITION_ID.to_owned()),
            true,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert_eq!(outcome.warnings[0].event, "graylog_definition_missing");
    assert_eq!(outcome.state, IdChange::Forget);
}

#[test]
fn a_recreate_deployment_state_refuses_is_not_created() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_read(&server, gone()).await;
        Mock::given(method("PUT"))
            .respond_with(ResponseTemplate::new(404).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let mut rule = step(
        Action::Update(DEFINITION_ID.to_owned()),
        false,
        Version(7, 2, 0),
    );
    rule.recreate_refusal = Some("deployment_state_ignored: the shard is ignored".to_owned());
    let outcome = deploy(&runtime, &server, &rule).unwrap();
    assert_eq!(
        outcome.failure.unwrap().reason,
        "deployment_state_ignored: the shard is ignored"
    );
    assert_eq!(outcome.state, IdChange::Keep);
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert!(
        requests
            .iter()
            .all(|request| request.method.as_str() != "POST"
                || request.url.path() == "/api/search/validate"),
        "nothing was created"
    );
}

/// The definition the tenant holds, as a `GET` of it answers.
fn held() -> ResponseTemplate {
    ResponseTemplate::new(200)
        .set_body_json(serde_json::json!({"id": DEFINITION_ID, "title": "Held"}))
}

/// Mounts the `GET` of the definition, answered `answer`.
async fn mount_read(server: &MockServer, answer: ResponseTemplate) {
    Mock::given(method("GET"))
        .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
        .respond_with(answer)
        .mount(server)
        .await;
}

/// What Graylog answers the `GET` of a definition it does not have
/// (`EventDefinitionsResource.get`: `NotFoundException("Event definition
/// <id> doesn't exist")`).
fn gone() -> ResponseTemplate {
    ResponseTemplate::new(404).set_body_json(serde_json::json!({
        "type": "ApiError",
        "message": format!("Event definition <{DEFINITION_ID}> doesn't exist"),
    }))
}

#[test]
fn a_delete_forgets_the_id_and_asks_no_verdict() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_read(&server, held()).await;
        Mock::given(method("DELETE"))
            .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
            .respond_with(ResponseTemplate::new(204))
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Delete(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(
        outcome.event,
        Some(("graylog_definition_deleted", DEFINITION_ID.to_owned()))
    );
    let requests = runtime.block_on(server.received_requests()).unwrap();
    let sent: Vec<&str> = requests.iter().map(|r| r.method.as_str()).collect();
    assert_eq!(sent, ["GET", "DELETE"]);
}

/// Graylog answers the `DELETE` of an id it does not have with `204`, so a
/// delete reads the definition first (#3849): one Graylog says does not
/// exist is gone already (`RULE_GONE`), its id forgotten, and no `DELETE` is
/// sent.
#[test]
fn a_delete_of_a_definition_graylog_does_not_have_sends_nothing() {
    let (runtime, server) = server();
    runtime.block_on(mount_read(&server, gone()));
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Delete(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert!(outcome.failure.is_none(), "{:?}", outcome.failure);
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(
        outcome.event,
        Some((
            opentide_connectors::connector::RULE_GONE,
            DEFINITION_ID.to_owned()
        ))
    );
    let requests = runtime.block_on(server.received_requests()).unwrap();
    let sent: Vec<&str> = requests.iter().map(|r| r.method.as_str()).collect();
    assert_eq!(sent, ["GET"]);
}

/// A `404` that names no definition, or another one, is the route's (a wrong
/// address, a proxy): the delete fails, keeps the id and sends no `DELETE`.
/// So does a read refused otherwise.
#[test]
fn a_delete_whose_read_fails_keeps_the_id_and_deletes_nothing() {
    for (status, body) in [
        (
            404,
            serde_json::json!({"type": "ApiError", "message": "HTTP 404 Not Found"}),
        ),
        (
            404,
            serde_json::json!({
                "type": "ApiError",
                "message": "Event definition <65f1c0de2a3b4c5d6e7f0000> doesn't exist",
            }),
        ),
        (404, serde_json::json!({})),
        // A route's `404` that quotes the id, in its path.
        (
            404,
            serde_json::json!({
                "message": format!("no route GET /api/events/definitions/{DEFINITION_ID}"),
            }),
        ),
        (403, serde_json::json!({"message": "Not authorized"})),
        (500, serde_json::json!({"message": "Internal error"})),
        // Graylog's own words under another status are no missing
        // definition: the status is checked too.
        (
            500,
            serde_json::json!({
                "type": "ApiError",
                "message": format!("Event definition <{DEFINITION_ID}> doesn't exist"),
            }),
        ),
        (
            403,
            serde_json::json!({
                "type": "ApiError",
                "message": format!("Event definition <{DEFINITION_ID}> doesn't exist"),
            }),
        ),
    ] {
        let (runtime, server) = server();
        runtime.block_on(mount_read(
            &server,
            ResponseTemplate::new(status).set_body_json(body.clone()),
        ));
        let outcome = deploy(
            &runtime,
            &server,
            &step(
                Action::Delete(DEFINITION_ID.to_owned()),
                false,
                Version(7, 2, 0),
            ),
        )
        .unwrap();
        let failure = outcome.failure.unwrap();
        assert_eq!(failure.status, Some(status), "{body}");
        assert_eq!(outcome.state, IdChange::Keep, "{body}");
        assert_eq!(outcome.event, None, "{body}");
        let requests = runtime.block_on(server.received_requests()).unwrap();
        let sent: Vec<&str> = requests.iter().map(|r| r.method.as_str()).collect();
        assert_eq!(sent, ["GET"], "{body}");
    }
}

/// An update of a definition outside the default scope (Graylog's own) is
/// refused before it is sent: 6.3 would rewrite it, 7.x answers HTTP 500
/// "Entity scope cannot be modified." (#4021).
#[test]
fn an_update_of_a_definition_of_another_scope_is_refused_before_it_is_sent() {
    for scope in ["ILLUMINATE", "NON_DELETABLE_SYSTEM", "ARCHIVED"] {
        for disable in [false, true] {
            let (runtime, server) = server();
            runtime.block_on(async {
                mount_validate(&server, ok_verdict()).await;
                mount_read(
                    &server,
                    ResponseTemplate::new(200).set_body_json(serde_json::json!({
                        "id": DEFINITION_ID, "_scope": scope, "title": "Held",
                    })),
                )
                .await;
                Mock::given(method("PUT"))
                    .respond_with(ResponseTemplate::new(200))
                    .mount(&server)
                    .await;
            });
            let outcome = deploy(
                &runtime,
                &server,
                &step(
                    Action::Update(DEFINITION_ID.to_owned()),
                    disable,
                    Version(7, 2, 0),
                ),
            )
            .unwrap();
            let failure = outcome.failure.unwrap();
            assert_eq!(failure.code, "graylog_definition_immutable", "{scope}");
            assert!(failure.reason.contains(scope), "{failure:?}");
            assert_eq!(outcome.state, IdChange::Keep);
            assert_eq!(outcome.event, None);
            let requests = runtime.block_on(server.received_requests()).unwrap();
            assert!(
                requests
                    .iter()
                    .all(|request| request.method.as_str() != "PUT"),
                "nothing is written: {requests:?}"
            );
        }
    }
}

/// The default scope, or none named, is updated; a definition Graylog no
/// longer has is created again, and a `404` that is not Graylog's own is the
/// rule's failure (a route that is not there is no lost definition).
#[test]
fn an_update_reads_the_scope_and_goes_on_for_the_default() {
    for held in [
        serde_json::json!({"id": DEFINITION_ID, "_scope": "DEFAULT"}),
        serde_json::json!({"id": DEFINITION_ID}),
        serde_json::json!({"id": DEFINITION_ID, "_scope": null}),
    ] {
        let (runtime, server) = server();
        runtime.block_on(async {
            mount_validate(&server, ok_verdict()).await;
            mount_read(
                &server,
                ResponseTemplate::new(200).set_body_json(held.clone()),
            )
            .await;
            Mock::given(method("PUT"))
                .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
                .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
                .mount(&server)
                .await;
        });
        let outcome = deploy(
            &runtime,
            &server,
            &step(
                Action::Update(DEFINITION_ID.to_owned()),
                false,
                Version(7, 2, 0),
            ),
        )
        .unwrap();
        assert!(outcome.failure.is_none(), "{held}: {:?}", outcome.failure);
        assert_eq!(
            outcome.event,
            Some(("graylog_definition_updated", DEFINITION_ID.to_owned()))
        );
    }
    // A route's 404 is not a lost definition.
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_read(
            &server,
            ResponseTemplate::new(404)
                .set_body_json(serde_json::json!({"message": "HTTP 404 Not Found"})),
        )
        .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Update(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    assert_eq!(outcome.failure.unwrap().status, Some(404));
}

#[test]
fn the_failure_table_names_each_refusal() {
    for (status, body, code) in [
        (
            400,
            serde_json::json!({"message": "Immutable entity cannot be modified"}),
            "graylog_definition_immutable",
        ),
        // 7.x's answer to an update of a definition outside the default scope (#4021).
        (
            500,
            serde_json::json!({"message": "Entity scope cannot be modified."}),
            "graylog_definition_immutable",
        ),
        (
            403,
            serde_json::json!({"message": "Not authorized"}),
            "graylog_forbidden",
        ),
        (
            400,
            serde_json::json!({"errors": {"config.query": ["cannot be blank"]}}),
            "graylog_definition_invalid",
        ),
        (
            500,
            serde_json::json!({"message": "Internal error"}),
            "graylog_request_failed",
        ),
    ] {
        let (runtime, server) = server();
        runtime.block_on(async {
            mount_validate(&server, ok_verdict()).await;
            mount_read(&server, held()).await;
            Mock::given(method("PUT"))
                .respond_with(ResponseTemplate::new(status).set_body_json(body.clone()))
                .mount(&server)
                .await;
        });
        let outcome = deploy(
            &runtime,
            &server,
            &step(
                Action::Update(DEFINITION_ID.to_owned()),
                false,
                Version(7, 2, 0),
            ),
        )
        .unwrap();
        let failure = outcome.failure.unwrap();
        assert_eq!(failure.code, code, "HTTP {status}");
        assert_eq!(failure.status, Some(status));
    }
}

#[test]
fn a_delete_another_definition_depends_on_is_in_use() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_read(&server, held()).await;
        Mock::given(method("DELETE"))
            .respond_with(ResponseTemplate::new(409).set_body_json(
                serde_json::json!({"message": "The event definition is in use by a notification"}),
            ))
            .mount(&server)
            .await;
    });
    let outcome = deploy(
        &runtime,
        &server,
        &step(
            Action::Delete(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        ),
    )
    .unwrap();
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, "graylog_definition_in_use");
    assert!(
        failure
            .reason
            .starts_with("another definition depends on this one")
    );
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn a_refused_token_stops_the_tenant() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("POST"))
            .respond_with(ResponseTemplate::new(401).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let error = deploy(
        &runtime,
        &server,
        &step(Action::Create, false, Version(7, 2, 0)),
    )
    .unwrap_err();
    assert_eq!(error.code, Some("graylog_tenant_unauthorized"));
    assert!(
        matches!(*error.error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert!(
        error
            .error
            .text()
            .starts_with("graylog_tenant_unauthorized: "),
        "{error:?}"
    );
}

#[test]
fn the_version_is_read_once_and_bounded_below() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"version": "6.2.9+abc"})),
            )
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let client = opentide_connectors::graylog::Client::new(cx);
    let error = runtime.block_on(client.version()).unwrap_err();
    assert_eq!(error.code, Some("graylog_version_unsupported"));
    assert!(
        error
            .error
            .text()
            .starts_with("graylog_version_unsupported: "),
        "{error:?}"
    );
    assert!(error.error.text().contains("\"6.2.9+abc\""), "{error:?}");
}

#[test]
fn a_version_graylog_does_not_name_is_unsupported() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let client = opentide_connectors::graylog::Client::new(cx);
    let error = runtime.block_on(client.version()).unwrap_err();
    assert_eq!(error.code, Some("graylog_version_unsupported"));
    assert!(error.error.text().contains("no version"), "{error:?}");
}

fn window() -> TimeWindow {
    TimeWindow {
        start: "2026-10-26T08:00:00Z".parse().unwrap(),
        end: "2026-10-26T08:15:00Z".parse().unwrap(),
    }
}

#[test]
fn the_query_runner_searches_messages() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"version": "7.2.2"})),
            )
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/search/messages"))
            .and(body_json(serde_json::json!({
                "query": "EventID:1",
                "streams": [STREAM_ID],
                "timerange": {
                    "type": "absolute",
                    "from": "2026-10-26T08:00:00.000Z",
                    "to": "2026-10-26T08:15:00.000Z",
                },
                "size": 3,
                "sort": "timestamp",
                "sort_order": "desc",
            })))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "schema": [{"field": "timestamp", "type": "date"}, {"field": "source"}],
                "datarows": [
                    ["2026-10-26T08:10:00Z", "host-1"],
                    ["2026-10-26T08:09:00Z", "host-2"],
                    ["2026-10-26T08:08:00Z", "-"],
                ],
            })))
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let mut request = QueryRequest::new("EventID:1", "lucene", window());
    request.limit = 2;
    let outcome = runtime.block_on(Graylog::new().run(cx, &request)).unwrap();
    assert_eq!(outcome.rows.len(), 2);
    assert!(outcome.truncated);
    assert_eq!(outcome.language.as_deref(), Some("lucene"));
    assert_eq!(
        outcome
            .columns
            .iter()
            .map(|column| column.name.as_str())
            .collect::<Vec<_>>(),
        ["timestamp", "source"]
    );
    assert_eq!(outcome.rows[0]["source"], Json::Str("host-1".to_owned()));
}

/// A tenant's default `streams` written as one string is the one stream, as
/// compile reads it: the search names its id and never `[]`, which Graylog reads
/// as every stream (#3782). Both the search `opentide query` runs and the check
/// `validate query --live` sends.
#[test]
fn a_default_stream_written_as_one_string_is_searched_and_checked_as_one_stream() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"version": "7.2.2"})),
            )
            .mount(&server)
            .await;
        // only a request that names the stream is answered: `[]` is a 404
        Mock::given(method("POST"))
            .and(path("/api/search/messages"))
            .and(body_partial_json(
                serde_json::json!({"streams": [STREAM_ID]}),
            ))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "schema": [{"field": "timestamp", "type": "date"}],
                "datarows": [["2026-10-26T08:10:00Z"]],
            })))
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/search/validate"))
            .and(body_partial_json(
                serde_json::json!({"streams": [STREAM_ID]}),
            ))
            .respond_with(ok_verdict())
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant_streams(&server.uri(), &http_defaults(), "\"sysmon\"");
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = QueryRequest::new("EventID:1", "lucene", window());
    let outcome = runtime.block_on(Graylog::new().run(cx, &request)).unwrap();
    assert_eq!(outcome.rows.len(), 1);
    runtime
        .block_on(Graylog::new().validate(cx, &request))
        .unwrap();
    // the list and the string are the same setting
    assert_eq!(tenant.strings("streams"), ["sysmon"]);
}

/// A search only reads, so Graylog's 503 to it is sent again, and the next
/// answer is the search's (#3425).
#[test]
fn a_search_answered_503_is_sent_again() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"version": "7.1.12"})),
            )
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/search/messages"))
            .respond_with(ResponseTemplate::new(503))
            .up_to_n_times(1)
            .with_priority(1)
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/search/messages"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .with_priority(2)
            .mount(&server)
            .await;
    });
    let mut settings = http_defaults();
    settings.retry.base_delay = std::time::Duration::from_millis(1);
    let (tenant, http) = tenant_with(&server.uri(), &settings);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = QueryRequest::new("EventID:1", "lucene", window());
    let outcome = runtime.block_on(Graylog::new().run(cx, &request)).unwrap();
    assert!(outcome.rows.is_empty());
    let searches = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.url.path() == "/api/search/messages")
        .count();
    assert_eq!(searches, 2);
}

#[test]
fn before_7_2_a_search_asks_for_the_fields_the_query_names() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"version": "7.1.12"})),
            )
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/search/messages"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = QueryRequest::new("EventID:1 AND winlog.channel:Security", "lucene", window());
    let outcome = runtime.block_on(Graylog::new().run(cx, &request)).unwrap();
    assert!(outcome.rows.is_empty());
    let requests = runtime.block_on(server.received_requests()).unwrap();
    let body: serde_json::Value = requests[1].body_json().unwrap();
    assert_eq!(
        body["fields"],
        serde_json::json!([
            "timestamp",
            "source",
            "message",
            "EventID",
            "winlog.channel"
        ])
    );
}

#[test]
fn an_unknown_stream_alias_refuses_the_query() {
    let (runtime, server) = server();
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let mut request = QueryRequest::new("EventID:1", "lucene", window());
    request.index = vec!["nowhere".to_owned()];
    let error = runtime
        .block_on(Graylog::new().run(cx, &request))
        .unwrap_err();
    assert!(error.text().contains("graylog_alias_unknown"), "{error:?}");
    // A 24-hex index is a stream id already.
    request.index = vec![STREAM_ID.to_owned()];
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"version": "7.2.2"})),
            )
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    assert!(runtime.block_on(Graylog::new().run(cx, &request)).is_ok());
}

#[test]
fn the_live_check_asks_for_a_verdict_and_runs_no_search() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(
            &server,
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "status": "WARNING",
                "explanations": [{
                    "error_type": "UNKNOWN_FIELD",
                    "error_message": "unknown field",
                    "begin_line": 1,
                    "begin_column": 1,
                }],
            })),
        )
        .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = QueryRequest::new("EventID:1", "lucene", window());
    let check = runtime
        .block_on(Graylog::new().validate(cx, &request))
        .unwrap();
    assert!(check.errors.is_empty() && check.result.is_none());
    assert_eq!(
        check.warnings,
        ["graylog_unknown_field: UNKNOWN_FIELD: unknown field (line 1, column 1)".to_owned()]
    );
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(requests.len(), 1);
    let body: serde_json::Value = requests[0].body_json().unwrap();
    assert_eq!(
        body,
        serde_json::json!({
            "query": "EventID:1",
            "streams": [STREAM_ID],
            "timerange": {"type": "relative", "range": 900},
        })
    );
}

#[test]
fn the_live_check_fails_on_an_error_verdict() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(
            &server,
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "status": "ERROR",
                "explanations": [{"error_type": "QUERY_PARSING_ERROR", "error_message": "no"}],
            })),
        )
        .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = QueryRequest::new("EventID:1", "lucene", window());
    let error = runtime
        .block_on(Graylog::new().validate(cx, &request))
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

/// A query check only reads, so Graylog's 503 is sent again and the next
/// answer is the check's; a 503 on every send leaves it inconclusive, not
/// refused (#3425).
#[test]
fn the_live_check_sends_a_transient_answer_again() {
    let run = |answers: &[u16]| {
        let (runtime, server) = server();
        runtime.block_on(async {
            for (at, status) in answers.iter().enumerate() {
                let template = if *status == 200 {
                    ok_verdict()
                } else {
                    ResponseTemplate::new(*status)
                        .set_body_json(serde_json::json!({"message": "busy"}))
                };
                Mock::given(method("POST"))
                    .and(path("/api/search/validate"))
                    .respond_with(template)
                    .up_to_n_times(1)
                    .with_priority(u8::try_from(at + 1).unwrap())
                    .mount(&server)
                    .await;
            }
        });
        let mut settings = http_defaults();
        assert_eq!(
            settings.retry,
            opentide_connectors::retry::RetryPolicy::standard()
        );
        settings.retry.base_delay = std::time::Duration::from_millis(1);
        let (tenant, http) = tenant_with(&server.uri(), &settings);
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let request = QueryRequest::new("EventID:1", "lucene", window());
        let found = runtime.block_on(Graylog::new().validate(cx, &request));
        let sent = runtime.block_on(server.received_requests()).unwrap().len();
        (found, sent)
    };
    let (found, sent) = run(&[503, 200]);
    assert!(found.unwrap().errors.is_empty());
    assert_eq!(sent, 2);
    let (found, sent) = run(&[503, 503, 503, 503]);
    let error = found.unwrap_err();
    assert_eq!(
        error.text(),
        "Graylog answered HTTP 503 on graylog-prod: busy"
    );
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 503, .. }),
        "{error:?}"
    );
    assert_eq!(sent, 4);
}

/// Sends `body` through the platform's [`Deployer`] (`operation`, the id
/// `rule_id`) to a tenant whose `GET /api/` answers `system` (and whose token may not
/// read `/api/system`): the
/// outcome and the requests sent.
fn deploy_through_platform(
    system: ResponseTemplate,
    operation: Operation,
    rule_id: &str,
    body: Vec<u8>,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    Vec<wiremock::Request>,
) {
    deploy_through_platform_reading(system, held(), operation, rule_id, body)
}

/// [`deploy_through_platform`] where the `GET` of the definition answers
/// `read`.
fn deploy_through_platform_reading(
    system: ResponseTemplate,
    read: ResponseTemplate,
    operation: Operation,
    rule_id: &str,
    body: Vec<u8>,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    Vec<wiremock::Request>,
) {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(system)
            .mount(&server)
            .await;
        // The token has only the permissions deploy documents: the server's
        // overview (`system:read`) is refused (#4018).
        Mock::given(method("GET"))
            .and(path("/api/system"))
            .respond_with(
                ResponseTemplate::new(403)
                    .set_body_json(serde_json::json!({"message": "Not authorized"})),
            )
            .mount(&server)
            .await;
        mount_read(&server, read).await;
        mount_validate(&server, ok_verdict()).await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(
                ResponseTemplate::new(201).set_body_json(serde_json::json!({"id": DEFINITION_ID})),
            )
            .mount(&server)
            .await;
        Mock::given(method("DELETE"))
            .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
            .respond_with(ResponseTemplate::new(204))
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new(rule_id.to_owned(), operation, body);
    let outcome = runtime.block_on(Graylog::new().deploy(cx, &request));
    (
        outcome,
        runtime.block_on(server.received_requests()).unwrap(),
    )
}

fn version(text: &str) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(serde_json::json!({"version": text}))
}

/// Creates, through the platform's [`Deployer`], `compiled`'s create body on
/// a tenant that runs `server_version`.
fn create_on(
    compiled: &CompiledDefinition,
    server_version: &str,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    Vec<wiremock::Request>,
) {
    deploy_through_platform(
        version(server_version),
        Operation::Create,
        &compiled.uuid,
        serde_json::to_vec(&compile::create_body(compiled)).unwrap(),
    )
}

#[test]
fn the_platform_deploys_from_a_compiled_body() {
    let compiled = definition(Version(7, 2, 0));
    let (outcome, requests) = create_on(&compiled, "7.2.1+abc");
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(DEFINITION_ID));
    assert_eq!(outcome.operation, Operation::Create);
    assert_eq!(outcome.warnings, Vec::new(), "7.2.1 revokes tokens");
    // The version is read before any write, as `opentide deploy` reads it, from
    // the root: a token without `system:read` is refused `/api/system` (#4018).
    assert_eq!(requests[0].url.path(), "/api/");
    assert!(
        requests
            .iter()
            .all(|request| request.url.path() != "/api/system"),
        "{requests:?}"
    );
    let sent: serde_json::Value = requests[2].body_json().unwrap();
    assert_eq!(sent["entity"]["title"], serde_json::json!(compiled.title));
    assert!(sent["entity"].get("share_request").is_none(), "{sent}");
}

/// A body that fits the tenant's version goes in that version's shape: 6.3
/// takes the definition flat, 7.x wrapped.
#[test]
fn the_platform_creates_in_the_shape_of_the_tenants_version() {
    let compiled = definition(Version(6, 3, 0));
    let (outcome, requests) = create_on(&compiled, "6.3.12");
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(DEFINITION_ID));
    let sent: serde_json::Value = requests[2].body_json().unwrap();
    assert!(sent.get("entity").is_none(), "{sent}");
    assert_eq!(sent["title"], serde_json::json!(compiled.title));
    assert_eq!(sent["share_request"], serde_json::Value::Null);
    let (outcome, requests) = create_on(&compiled, "7.1.0");
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(DEFINITION_ID));
    // #1142: the version that does not revoke tokens is the outcome's
    // warning, as `opentide deploy` warns `graylog_version_vulnerable`.
    let codes: Vec<&str> = outcome.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["graylog_version_vulnerable"]);
    assert!(
        outcome.warnings[0]
            .message
            .starts_with("Graylog 7.1.0 does not revoke access tokens reliably ("),
        "{:?}",
        outcome.warnings[0]
    );
    let sent: serde_json::Value = requests[2].body_json().unwrap();
    assert_eq!(sent["entity"]["title"], serde_json::json!(compiled.title));
    assert!(sent["entity"].get("share_request").is_none(), "{sent}");
}

/// A body compiled for 7.2 whose tags 6.3 would drop is refused before any
/// write, naming the fields.
#[test]
fn the_platform_refuses_fields_the_tenants_version_does_not_take() {
    let mut compiled = definition(Version(7, 2, 0));
    compiled.definition.insert(
        "tags".into(),
        Json::Array(vec!["managed-by-opentide".into()]),
    );
    let (outcome, requests) = create_on(&compiled, "6.3.12");
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "graylog_field_unsupported_version");
    assert!(error.failure.message.contains("tags"), "{error:?}");
    assert_eq!(requests.len(), 1, "only the version is read");
}

/// A body `compile_definition` built for 7.2 (what `deploy_plan` holds) is
/// refused below 7.2 as it comes, without a field added by hand.
#[test]
fn the_platform_refuses_a_body_compiled_for_7_2_below_7_2() {
    let (outcome, requests) = create_on(&definition(Version(7, 2, 0)), "7.1.3");
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "graylog_field_unsupported_version");
    assert!(error.failure.message.contains("Graylog 7.1.3"), "{error:?}");
    assert_eq!(requests.len(), 1, "only the version is read");
}

/// A version opentide cannot deploy to stops the deploy before any write.
#[test]
fn the_platform_refuses_a_version_below_6_3_before_any_write() {
    let compiled = definition(Version(7, 2, 0));
    let (outcome, requests) = create_on(&compiled, "6.2.0");
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "graylog_version_unsupported");
    assert_eq!(requests.len(), 1, "only the version is read");
}

/// A token Graylog refuses on the version read stops the deploy.
#[test]
fn the_platform_stops_on_a_forbidden_token() {
    let compiled = definition(Version(7, 2, 0));
    let (outcome, requests) = deploy_through_platform(
        ResponseTemplate::new(403).set_body_json(serde_json::json!({"message": "forbidden"})),
        Operation::Create,
        &compiled.uuid,
        serde_json::to_vec(&compile::create_body(&compiled)).unwrap(),
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "graylog_forbidden");
    assert_eq!(error.failure.status, Some(403));
    assert!(error.failure.field("detail").is_some(), "{error:?}");
    assert_eq!(requests.len(), 1, "only the version is read");
}

/// A delete is sent with no body: `opentide deploy`'s needs none either.
/// It reads the definition first, then deletes it.
#[test]
fn the_platform_deletes_without_a_body() {
    let (outcome, requests) = deploy_through_platform(
        version("7.2.0"),
        Operation::Delete,
        DEFINITION_ID,
        Vec::new(),
    );
    let done = outcome.unwrap();
    assert_eq!(done.remote_id, None);
    assert!(!done.gone());
    let sent: Vec<&str> = requests.iter().map(|r| r.method.as_str()).collect();
    assert_eq!(sent, ["GET", "GET", "DELETE"]);
    assert_eq!(
        requests[1].url.path(),
        format!("/api/events/definitions/{DEFINITION_ID}")
    );
}

/// A REMOVED rule whose definition Graylog no longer has is gone already
/// (#3849): the deploy is a [`RULE_GONE`](opentide_connectors::connector::RULE_GONE),
/// not a delete, the id is forgotten, and no `DELETE` is sent.
#[test]
fn the_platform_reports_a_definition_graylog_does_not_have_as_gone() {
    let (outcome, requests) = deploy_through_platform_reading(
        version("7.2.0"),
        gone(),
        Operation::Delete,
        DEFINITION_ID,
        Vec::new(),
    );
    let done = outcome.unwrap();
    assert!(done.gone());
    assert_eq!(done.remote_id, None);
    let sent: Vec<&str> = requests.iter().map(|r| r.method.as_str()).collect();
    assert_eq!(sent, ["GET", "GET"]);
}

/// `text` in base64, as HTTP Basic sends it.
fn basic(text: &str) -> String {
    const ALPHABET: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let bytes = text.as_bytes();
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let mut block = [0_u8; 3];
        block[..chunk.len()].copy_from_slice(chunk);
        let packed = (u32::from(block[0]) << 16) | (u32::from(block[1]) << 8) | u32::from(block[2]);
        for index in 0..4 {
            if index <= chunk.len() {
                let position = (packed >> (18 - 6 * index)) & 0x3f;
                out.push(char::from(ALPHABET[position as usize]));
            } else {
                out.push('=');
            }
        }
    }
    out
}

/// `request` on a tenant whose version, 7.2.0, was read already, to a stand-in that
/// `mount` sets up: the outcome and the requests sent.
fn deploy_on_7_2(
    mount: impl FnOnce(&MockServer, &tokio::runtime::Runtime),
    request: &DeployRequest,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    Vec<wiremock::Request>,
) {
    let (runtime, server) = server();
    mount(&server, &runtime);
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    // The request carries the version a `begin` read, as the sender's do.
    let request = request
        .clone()
        .with_state(TenantState::of(Version(7, 2, 0)));
    let outcome = runtime.block_on(Graylog::new().deploy(cx, &request));
    (
        outcome,
        runtime.block_on(server.received_requests()).unwrap(),
    )
}

fn create_body_7_2() -> Vec<u8> {
    serde_json::to_vec(&compile::create_body(&definition(Version(7, 2, 0)))).unwrap()
}

/// A platform made for a version it was told reads none, and names what it
/// did: the created definition's id.
#[test]
fn the_platform_on_a_known_version_reads_none_and_names_the_definition_created() {
    let request = DeployRequest::new("rule", Operation::Create, create_body_7_2());
    let (outcome, requests) = deploy_on_7_2(
        |server, runtime| {
            runtime.block_on(async {
                mount_validate(server, ok_verdict()).await;
                Mock::given(method("POST"))
                    .and(path("/api/events/definitions"))
                    .respond_with(
                        ResponseTemplate::new(201)
                            .set_body_json(serde_json::json!({"id": DEFINITION_ID})),
                    )
                    .mount(server)
                    .await;
            });
        },
        &request,
    );
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(DEFINITION_ID));
    assert_eq!(outcome.events.len(), 1);
    assert_eq!(outcome.events[0].name, "graylog_definition_created");
    assert_eq!(
        outcome.events[0].fields,
        [("definition_id".to_owned(), DEFINITION_ID.to_owned())]
    );
    let paths: Vec<&str> = requests.iter().map(|r| r.url.path()).collect();
    assert_eq!(paths, ["/api/search/validate", "/api/events/definitions"]);
}

/// A tenant begun through the platform's deployer is read once: the state is
/// the version, and a rule deployed on a request that carries it asks no
/// version again (#1954), where the same request without it reads it first.
#[test]
fn a_begun_tenant_hands_its_version_to_the_deploys_that_follow() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(version("7.1.0"))
            .mount(&server)
            .await;
        mount_validate(&server, ok_verdict()).await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(
                ResponseTemplate::new(201).set_body_json(serde_json::json!({"id": DEFINITION_ID})),
            )
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = Graylog::new();
    let state = runtime.block_on(platform.begin(cx)).unwrap();
    assert_eq!(state.get::<Version>(), Some(&Version(7, 1, 0)));
    assert_eq!(TenantState::none().get::<Version>(), None);
    let body = serde_json::to_vec(&compile::create_body(&definition(Version(7, 1, 0)))).unwrap();
    for _ in 0..2 {
        let request =
            DeployRequest::new("rule", Operation::Create, body.clone()).with_state(state.clone());
        let outcome = runtime.block_on(platform.deploy(cx, &request)).unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(DEFINITION_ID));
    }
    let systems = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.url.path() == "/api/")
        .count();
    assert_eq!(systems, 1, "the version is read by `begin`, once");
}

/// A tenant whose version Graylog refuses is not begun: the failure is the
/// tenant's, with the read's code, and no rule is sent.
#[test]
fn a_tenant_whose_version_read_fails_is_not_begun() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                ResponseTemplate::new(403)
                    .set_body_json(serde_json::json!({"type": "ApiError", "message": "no"})),
            )
            .mount(&server)
            .await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let error = runtime.block_on(Graylog::new().begin(cx)).unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "graylog_forbidden");
    assert_eq!(
        runtime.block_on(server.received_requests()).unwrap().len(),
        1
    );
}

/// A rule Graylog refuses fails alone, with Graylog's code, status and
/// detail, and keeps the warnings raised before it.
#[test]
fn a_refused_update_keeps_its_code_status_and_the_warnings_before_it() {
    let request = DeployRequest::new(DEFINITION_ID, Operation::Update, create_body_7_2());
    let (outcome, _) = deploy_on_7_2(
        |server, runtime| {
            runtime.block_on(async {
                mount_validate(
                    server,
                    ResponseTemplate::new(200).set_body_json(serde_json::json!({
                        "status": "WARNING",
                        "explanations": [{"error_type": "UNKNOWN_FIELD", "error_message": "odd"}],
                    })),
                )
                .await;
                mount_read(server, held()).await;
                Mock::given(method("PUT"))
                    .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
                    .respond_with(
                        ResponseTemplate::new(400)
                            .set_body_json(serde_json::json!({"message": "bad config"})),
                    )
                    .mount(server)
                    .await;
            });
        },
        &request,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "graylog_request_failed");
    assert_eq!(error.failure.status, Some(400));
    assert_eq!(error.failure.field("tenant"), Some("graylog-prod"));
    assert!(error.failure.message.contains("bad config"), "{error:?}");
    let partial = error.partial.unwrap();
    assert_eq!(partial.remote_id, None);
    assert!(partial.events.is_empty());
    let codes: Vec<&str> = partial.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["graylog_unknown_field"]);
}

/// A definition the tenant lost is not created again under a recreate
/// refusal: the rule fails with the refusal's code, after the warning.
#[test]
fn a_lost_definition_is_not_created_again_under_a_refusal() {
    let request = DeployRequest::new(DEFINITION_ID, Operation::Update, create_body_7_2())
        .refusing_recreate(opentide_connectors::connector::DeployFailure::new(
            "deployment_state_ignored",
            "git ignores .opentide/states/deployment/",
        ));
    let (outcome, requests) = deploy_on_7_2(
        |server, runtime| {
            runtime.block_on(async {
                mount_validate(server, ok_verdict()).await;
                mount_read(server, gone()).await;
                Mock::given(method("PUT"))
                    .respond_with(ResponseTemplate::new(404))
                    .mount(server)
                    .await;
            });
        },
        &request,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "deployment_state_ignored");
    let codes: Vec<String> = error
        .partial
        .unwrap()
        .warnings
        .into_iter()
        .map(|w| w.code)
        .collect();
    assert_eq!(codes, ["graylog_definition_recreated"]);
    assert!(
        requests
            .iter()
            .all(|r| r.method.as_str() != "POST" || r.url.path() != "/api/events/definitions")
    );
}

/// A token Graylog refuses on a rule's request fails the tenant, with its
/// own code.
#[test]
fn a_refused_token_fails_the_tenant() {
    let request = DeployRequest::new("rule", Operation::Create, create_body_7_2());
    let (outcome, _) = deploy_on_7_2(
        |server, runtime| {
            runtime.block_on(mount_validate(server, ResponseTemplate::new(401)));
        },
        &request,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "graylog_tenant_unauthorized");
    assert!(matches!(
        error.into_connector(),
        ConnectorError::Authentication { .. }
    ));
}

/// What the platform sends is the compiled body itself, byte for byte: 6.3
/// flat with `share_request`, 7.x wrapped in `entity`; an update the bare
/// definition with its `id`.
#[test]
fn the_platform_sends_the_compiled_body_byte_for_byte() {
    for (version, server_version) in [(Version(6, 3, 0), "6.3.12"), (Version(7, 2, 0), "7.2.1")] {
        let compiled = definition(version);
        let (outcome, requests) = create_on(&compiled, server_version);
        outcome.unwrap();
        assert_eq!(
            requests[2].body,
            serde_json::to_vec(&compile::create_body(&compiled)).unwrap(),
            "{server_version}"
        );
    }
    let compiled = definition(Version(7, 2, 0));
    let request = DeployRequest::new(
        DEFINITION_ID,
        Operation::Update,
        serde_json::to_vec(&compile::create_body(&compiled)).unwrap(),
    );
    let (outcome, requests) = deploy_on_7_2(
        |server, runtime| {
            runtime.block_on(async {
                mount_validate(server, ok_verdict()).await;
                mount_read(server, held()).await;
                Mock::given(method("PUT"))
                    .respond_with(ResponseTemplate::new(200))
                    .mount(server)
                    .await;
            });
        },
        &request,
    );
    outcome.unwrap();
    // after the query check and the read of the definition's scope
    assert_eq!(
        requests[2].body,
        serde_json::to_vec(&compile::update_body(&compiled, DEFINITION_ID)).unwrap()
    );
}

/// A definition created again (the tenant lost it) whose create gets no
/// answer names the rule's own tag, never a block tag naming another rule.
#[test]
fn an_unconfirmed_create_names_the_rules_own_tag() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_read(&server, gone()).await;
        Mock::given(method("PUT"))
            .respond_with(ResponseTemplate::new(404))
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(ResponseTemplate::new(200).set_delay(std::time::Duration::from_secs(5)))
            .mount(&server)
            .await;
    });
    let settings = opentide_connectors::HttpSettings {
        timeout: std::time::Duration::from_millis(300),
        ..http_defaults()
    };
    let (tenant, http) = tenant_with(&server.uri(), &settings);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let mut compiled = definition(Version(7, 2, 0));
    let own = format!("opentide.{}", compiled.uuid);
    let Some(Json::Array(tags)) = compiled.definition.get("tags").cloned() else {
        panic!("no tags")
    };
    let decoy = "opentide.11111111-1111-4111-8111-111111111111";
    let tags: Vec<Json> = std::iter::once(Json::from(decoy)).chain(tags).collect();
    compiled.definition.insert("tags".into(), Json::Array(tags));
    let request = DeployRequest::new(
        DEFINITION_ID,
        Operation::Update,
        serde_json::to_vec(&compile::create_body(&compiled)).unwrap(),
    )
    .with_state(TenantState::of(Version(7, 2, 0)));
    let error = runtime
        .block_on(Graylog::new().deploy(cx, &request))
        .unwrap_err();
    assert_eq!(error.failure.code, "graylog_create_unconfirmed");
    assert!(
        error
            .failure
            .message
            .contains(&format!("the tag \"{own}\"")),
        "{error:?}"
    );
    assert!(!error.failure.message.contains(decoy), "{error:?}");
    assert!(error.failure.field("detail").is_some(), "{error:?}");
}
