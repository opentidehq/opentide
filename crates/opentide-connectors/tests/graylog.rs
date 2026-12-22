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
    Action, Client, Failure, Graylog, IdChange, LISTING_MAX_PAGES, LISTING_PAGE_SIZE, Listings,
    RuleDeploy, RuleOutcome, Warning, definitions_marked, deploy_rule, http_defaults, marked,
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

// ---------------------------------------------------------------------------
// The opentide marker: `marked` and `definitions_marked` (#4232).
// ---------------------------------------------------------------------------

const MARK_UUID: &str = "00000000-0000-4000-8003-000000000060";
const LISTING: &str = "/api/events/definitions/paginated";
const OTHER_UUID: &str = "00000000-0000-4000-8003-000000000061";
/// The oldest version that marks by tag, and the newest that does not.
const TAGGED: Version = Version(7, 2, 0);
const UNTAGGED: Version = Version(7, 1, 99);

fn definition_of(tags: &[String], description: &str) -> Json {
    Json::from(&serde_json::json!({"id": DEFINITION_ID, "tags": tags, "description": description}))
}

fn tagged(tag: &str) -> Json {
    definition_of(&[tag.to_owned()], "")
}

fn described(description: &str) -> Json {
    definition_of(&[], description)
}

#[test]
fn from_7_2_a_tag_of_the_uuid_marks_the_definition() {
    for version in [TAGGED, Version(7, 2, 2), Version(8, 0, 0)] {
        assert!(marked(
            &tagged(&format!("opentide.{MARK_UUID}")),
            MARK_UUID,
            version
        ));
        // Trimmed and case-insensitive, on either side.
        assert!(marked(
            &tagged(&format!("  OpenTide.{}  ", MARK_UUID.to_uppercase())),
            MARK_UUID,
            version
        ));
        assert!(marked(
            &tagged(&format!("opentide.{MARK_UUID}")),
            &MARK_UUID.to_uppercase(),
            version
        ));
        let among = definition_of(
            &[
                "managed-by-opentide".to_owned(),
                format!("opentide.{MARK_UUID}"),
            ],
            "",
        );
        assert!(marked(&among, MARK_UUID, version));
    }
}

#[test]
fn from_7_2_the_description_line_is_not_a_marker() {
    let line = format!("opentide: {MARK_UUID}");
    for description in [line.clone(), format!("Detects x.\n\n{line}")] {
        assert!(!marked(&described(&description), MARK_UUID, TAGGED));
        // The same definition is marked on the older server.
        assert!(marked(&described(&description), MARK_UUID, UNTAGGED));
    }
}

#[test]
fn before_7_2_the_last_description_paragraph_marks_the_definition() {
    let line = format!("opentide: {MARK_UUID}");
    for version in [Version(6, 3, 0), Version(7, 0, 0), UNTAGGED] {
        assert!(marked(&described(&line), MARK_UUID, version), "{version:?}");
        assert!(marked(
            &described(&format!("Detects x.\n\nATT&CK: T1059\n\n{line}")),
            MARK_UUID,
            version
        ));
        assert!(marked(
            &described(&format!("Detects x.\n\n  {line}\t\r\n")),
            MARK_UUID,
            version
        ));
        assert!(marked(&described(&line.to_uppercase()), MARK_UUID, version));
        assert!(marked(
            &described(&line),
            &MARK_UUID.to_uppercase(),
            version
        ));
    }
}

#[test]
fn before_7_2_only_the_last_paragraph_counts() {
    let line = format!("opentide: {MARK_UUID}");
    for text in [
        // First paragraph, not last.
        format!("{line}\n\nDetects x."),
        // A line inside the last paragraph.
        format!("Detects x.\n{line}"),
        format!("{line}\nDetects x."),
        // Not whole.
        format!("see {line}"),
        format!("{line} and more"),
        format!("{line}x"),
        format!("Detects x.\n\nopentide: {OTHER_UUID}"),
        format!("opentide:{MARK_UUID}"),
        // A trailing blank paragraph is the last paragraph.
        format!("Detects x.\n\n{line}\n\n"),
        // CRLF paragraphs are not `\n\n`: the whole text is one paragraph.
        format!("Detects x.\r\n\r\n{line}"),
        format!("rule {MARK_UUID} was written by hand"),
        format!("opentide.{MARK_UUID}"),
        String::new(),
    ] {
        assert!(!marked(&described(&text), MARK_UUID, UNTAGGED), "{text:?}");
    }
}

#[test]
fn before_7_2_a_tag_is_not_a_marker() {
    for version in [Version(6, 3, 0), UNTAGGED] {
        assert!(!marked(
            &tagged(&format!("opentide.{MARK_UUID}")),
            MARK_UUID,
            version
        ));
    }
}

#[test]
fn a_tag_that_is_not_whole_does_not_mark() {
    for tag in [
        format!("opentide.{MARK_UUID}x"),
        format!("opentide.{MARK_UUID}-1"),
        format!("xopentide.{MARK_UUID}"),
        format!("opentide.{OTHER_UUID}"),
        format!("opentide:{MARK_UUID}"),
        format!("opentide: {MARK_UUID}"),
        MARK_UUID.to_owned(),
        "opentide.".to_owned(),
    ] {
        assert!(!marked(&tagged(&tag), MARK_UUID, TAGGED), "tag {tag}");
    }
    // The uuid only in prose, on either arm.
    let prose = described(&format!("copied from {MARK_UUID}"));
    assert!(!marked(&prose, MARK_UUID, TAGGED));
    assert!(!marked(&prose, MARK_UUID, UNTAGGED));
}

#[test]
fn a_definition_without_an_id_or_an_empty_uuid_is_not_marked() {
    let tag = format!("opentide.{MARK_UUID}");
    let line = format!("opentide: {MARK_UUID}");
    let no_id = Json::from(&serde_json::json!({"tags": [tag], "description": line}));
    let blank_id = Json::from(&serde_json::json!({"id": " ", "tags": [tag], "description": line}));
    for version in [TAGGED, UNTAGGED] {
        assert!(!marked(&no_id, MARK_UUID, version));
        assert!(!marked(&blank_id, MARK_UUID, version));
        assert!(!marked(&Json::Null, MARK_UUID, version));
    }
    assert!(!marked(&tagged("opentide."), "", TAGGED));
    assert!(!marked(&described("opentide: "), "  ", UNTAGGED));
}

/// Ids `n` .. `n + count` as 24 hex digits.
fn ids(from: usize, count: usize) -> Vec<String> {
    (from..from + count).map(|n| format!("{n:024x}")).collect()
}

/// A page of definitions: the ids in `ids`, those in `marked_ids` tagged.
fn page_of(ids: &[String], marked_ids: &[&str]) -> Vec<serde_json::Value> {
    page_marked(ids, marked_ids, uuid_marker)
}

/// The tag marker (7.2 and later).
fn uuid_marker(uuid: &str) -> (Vec<String>, String) {
    (vec![format!("opentide.{uuid}")], "d".to_owned())
}

/// The description marker (before 7.2): the last paragraph.
fn paragraph_marker(uuid: &str) -> (Vec<String>, String) {
    (vec![], format!("Detects x.\n\nopentide: {uuid}"))
}

fn page_marked(
    ids: &[String],
    marked_ids: &[&str],
    marker: fn(&str) -> (Vec<String>, String),
) -> Vec<serde_json::Value> {
    ids.iter()
        .map(|id| {
            let (tags, description) = if marked_ids.contains(&id.as_str()) {
                marker(MARK_UUID)
            } else {
                (vec!["managed-by-opentide".to_owned()], "d".to_owned())
            };
            serde_json::json!({"id": id, "title": "t", "tags": tags, "description": description})
        })
        .collect()
}

async fn mount_listing(
    server: &MockServer,
    page: usize,
    items: &[serde_json::Value],
    total: Option<usize>,
) {
    mount_listing_at(server, page, items, total, true).await;
}

/// A page answered to the request with (`filtered`) or without the tag
/// filter, whichever the server's version asks for.
async fn mount_listing_at(
    server: &MockServer,
    page: usize,
    items: &[serde_json::Value],
    total: Option<usize>,
    filtered: bool,
) {
    let mut body = serde_json::json!({"event_definitions": items});
    if let Some(total) = total {
        body["pagination"] = serde_json::json!({
            "total": total, "count": items.len(), "page": page,
            "per_page": LISTING_PAGE_SIZE,
        });
    }
    let mock = Mock::given(method("GET"))
        .and(path(LISTING))
        .and(query_param("page", page.to_string()))
        .and(query_param("per_page", LISTING_PAGE_SIZE.to_string()));
    let mock = if filtered {
        mock.and(query_param("query", "tags:opentide"))
    } else {
        mock.and(wiremock::matchers::query_param_is_missing("query"))
    };
    mock.respond_with(ResponseTemplate::new(200).set_body_json(body))
        .mount(server)
        .await;
}

/// Looks for `uuid` once on a fresh `Listings`.
fn look(
    runtime: &tokio::runtime::Runtime,
    server: &MockServer,
    uuid: &str,
) -> Result<Vec<String>, Failure> {
    look_on(runtime, server, uuid, TAGGED)
}

/// Looks for `uuid` once on a fresh `Listings`, as a server of `version`.
fn look_on(
    runtime: &tokio::runtime::Runtime,
    server: &MockServer,
    uuid: &str,
    version: Version,
) -> Result<Vec<String>, Failure> {
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let client = Client::new(cx);
    runtime.block_on(definitions_marked(
        &client,
        &Listings::default(),
        uuid,
        version,
    ))
}

fn listing_requests(runtime: &tokio::runtime::Runtime, server: &MockServer) -> Vec<String> {
    runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| {
            request
                .url
                .query()
                .unwrap_or_default()
                .replace("&query=tags:opentide", "")
                .replace("&query=tags%3Aopentide", "")
        })
        .collect()
}

#[test]
fn one_marked_definition_is_found_by_its_id() {
    let (runtime, server) = server();
    let all = ids(1, 3);
    runtime.block_on(mount_listing(
        &server,
        1,
        &page_of(&all, &[&all[1]]),
        Some(3),
    ));
    let found = look(&runtime, &server, MARK_UUID).unwrap();
    assert_eq!(found, vec![all[1].clone()]);
    assert_eq!(
        listing_requests(&runtime, &server),
        vec![format!("page=1&per_page={LISTING_PAGE_SIZE}")]
    );
}

#[test]
fn two_marked_definitions_are_found_in_listing_order() {
    let (runtime, server) = server();
    let all = ids(1, 4);
    runtime.block_on(mount_listing(
        &server,
        1,
        &page_of(&all, &[&all[3], &all[0]]),
        Some(4),
    ));
    let found = look(&runtime, &server, MARK_UUID).unwrap();
    assert_eq!(found, vec![all[0].clone(), all[3].clone()]);
}

#[test]
fn from_7_2_the_listing_is_filtered_and_only_the_tag_is_found() {
    let (runtime, server) = server();
    let all = ids(1, 3);
    let items = vec![
        serde_json::json!({"id": all[0], "tags": [], "description": format!("x\n\nopentide: {MARK_UUID}")}),
        serde_json::json!({"id": all[1], "tags": [format!("opentide.{MARK_UUID}")]}),
        serde_json::json!({"id": all[2], "tags": ["opentide"], "description": MARK_UUID}),
    ];
    runtime.block_on(mount_listing(&server, 1, &items, Some(3)));
    assert_eq!(
        look_on(&runtime, &server, MARK_UUID, TAGGED).unwrap(),
        vec![all[1].clone()]
    );
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(
        requests[0].url.query(),
        Some(format!("page=1&per_page={LISTING_PAGE_SIZE}&query=tags:opentide").as_str())
    );
}

#[test]
fn before_7_2_the_listing_is_unfiltered_and_only_the_last_paragraph_is_found() {
    let (runtime, server) = server();
    let all = ids(1, 3);
    let items = vec![
        serde_json::json!({"id": all[0], "tags": [format!("opentide.{MARK_UUID}")], "description": "d"}),
        serde_json::json!({"id": all[1], "tags": [], "description": format!("x\n\nATT&CK: T1\n\nopentide: {MARK_UUID}")}),
        serde_json::json!({"id": all[2], "tags": [], "description": format!("opentide: {MARK_UUID}\n\nx")}),
    ];
    runtime.block_on(mount_listing_at(&server, 1, &items, Some(3), false));
    assert_eq!(
        look_on(&runtime, &server, MARK_UUID, UNTAGGED).unwrap(),
        vec![all[1].clone()]
    );
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(requests.len(), 1);
    assert_eq!(
        requests[0].url.query(),
        Some(format!("page=1&per_page={LISTING_PAGE_SIZE}").as_str())
    );
}

#[test]
fn a_description_marked_page_is_read_to_its_end_before_7_2() {
    let (runtime, server) = server();
    let first = ids(1, LISTING_PAGE_SIZE);
    let second = ids(1 + LISTING_PAGE_SIZE, 1);
    runtime.block_on(async {
        mount_listing_at(
            &server,
            1,
            &page_marked(&first, &[], paragraph_marker),
            None,
            false,
        )
        .await;
        mount_listing_at(
            &server,
            2,
            &page_marked(&second, &[&second[0]], paragraph_marker),
            None,
            false,
        )
        .await;
    });
    assert_eq!(
        look_on(&runtime, &server, MARK_UUID, Version(6, 3, 0)).unwrap(),
        vec![second[0].clone()]
    );
}

#[test]
fn a_count_below_the_page_size_ends_the_listing() {
    let (runtime, server) = server();
    let first = ids(1, LISTING_PAGE_SIZE);
    let items = page_of(&first, &[&first[7]]);
    runtime.block_on(
        Mock::given(method("GET"))
            .and(path(LISTING))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "event_definitions": items,
                "pagination": {"count": LISTING_PAGE_SIZE - 1, "page": 1, "per_page": LISTING_PAGE_SIZE},
            })))
            .mount(&server),
    );
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        vec![first[7].clone()]
    );
    assert_eq!(listing_requests(&runtime, &server).len(), 1);
}

#[test]
fn a_listing_is_kept_apart_for_each_side_of_7_2() {
    let (runtime, server) = server();
    let all = ids(1, 2);
    runtime.block_on(async {
        mount_listing(&server, 1, &page_of(&all, &[&all[0]]), Some(2)).await;
        mount_listing_at(
            &server,
            1,
            &page_marked(&all, &[&all[1]], paragraph_marker),
            Some(2),
            false,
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
    let client = Client::new(cx);
    let listings = Listings::default();
    let new = runtime
        .block_on(definitions_marked(&client, &listings, MARK_UUID, TAGGED))
        .unwrap();
    let old = runtime
        .block_on(definitions_marked(&client, &listings, MARK_UUID, UNTAGGED))
        .unwrap();
    assert_eq!((new, old), (vec![all[0].clone()], vec![all[1].clone()]));
}

#[test]
fn no_marked_definition_is_an_empty_list() {
    let (runtime, server) = server();
    let all = ids(1, 3);
    runtime.block_on(mount_listing(&server, 1, &page_of(&all, &[]), Some(3)));
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        Vec::<String>::new()
    );
    // An empty tenant too.
    let (runtime, server) = self::server();
    runtime.block_on(mount_listing(&server, 1, &[], Some(0)));
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        Vec::<String>::new()
    );
}

#[test]
fn a_substring_marker_is_not_returned() {
    let (runtime, server) = server();
    let all = ids(1, 4);
    let items = vec![
        serde_json::json!({"id": all[0], "tags": [format!("opentide.{MARK_UUID}x")]}),
        serde_json::json!({"id": all[1], "tags": [], "description": format!("see opentide: {MARK_UUID}")}),
        serde_json::json!({"id": all[2], "tags": [], "description": format!("copied from {MARK_UUID}")}),
        serde_json::json!({"id": all[3], "tags": [format!("opentide.{MARK_UUID}")]}),
    ];
    runtime.block_on(mount_listing(&server, 1, &items, Some(4)));
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        vec![all[3].clone()]
    );
}

#[test]
fn a_match_on_the_second_page_is_found() {
    let (runtime, server) = server();
    let first = ids(1, LISTING_PAGE_SIZE);
    let second = ids(1 + LISTING_PAGE_SIZE, 5);
    let total = LISTING_PAGE_SIZE + 5;
    runtime.block_on(async {
        mount_listing(&server, 1, &page_of(&first, &[]), Some(total)).await;
        mount_listing(&server, 2, &page_of(&second, &[&second[4]]), Some(total)).await;
    });
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        vec![second[4].clone()]
    );
    assert_eq!(
        listing_requests(&runtime, &server),
        vec![
            format!("page=1&per_page={LISTING_PAGE_SIZE}"),
            format!("page=2&per_page={LISTING_PAGE_SIZE}"),
        ]
    );
}

#[test]
fn a_last_page_of_exactly_the_page_size_ends_at_the_total() {
    let (runtime, server) = server();
    let first = ids(1, LISTING_PAGE_SIZE);
    let second = ids(1 + LISTING_PAGE_SIZE, LISTING_PAGE_SIZE);
    let total = 2 * LISTING_PAGE_SIZE;
    runtime.block_on(async {
        mount_listing(&server, 1, &page_of(&first, &[]), Some(total)).await;
        mount_listing(&server, 2, &page_of(&second, &[&second[99]]), Some(total)).await;
        // A third page must not be asked for: it would answer 500.
        Mock::given(method("GET"))
            .and(query_param("page", "3"))
            .respond_with(ResponseTemplate::new(500))
            .mount(&server)
            .await;
    });
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        vec![second[99].clone()]
    );
    assert_eq!(listing_requests(&runtime, &server).len(), 2);
}

#[test]
fn a_last_page_of_exactly_the_page_size_without_a_total_ends_at_the_empty_page() {
    let (runtime, server) = server();
    let first = ids(1, LISTING_PAGE_SIZE);
    runtime.block_on(async {
        mount_listing(&server, 1, &page_of(&first, &[&first[0]]), None).await;
        mount_listing(&server, 2, &[], None).await;
    });
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        vec![first[0].clone()]
    );
    assert_eq!(listing_requests(&runtime, &server).len(), 2);
}

#[test]
fn a_page_size_plus_one_definitions_take_two_pages_and_a_short_page_ends_them() {
    let (runtime, server) = server();
    let first = ids(1, LISTING_PAGE_SIZE);
    let second = ids(1 + LISTING_PAGE_SIZE, 1);
    // No total: the short second page is what ends the listing.
    runtime.block_on(async {
        mount_listing(&server, 1, &page_of(&first, &[]), None).await;
        mount_listing(&server, 2, &page_of(&second, &[&second[0]]), None).await;
        Mock::given(method("GET"))
            .and(query_param("page", "3"))
            .respond_with(ResponseTemplate::new(500))
            .mount(&server)
            .await;
    });
    assert_eq!(
        look(&runtime, &server, MARK_UUID).unwrap(),
        vec![second[0].clone()]
    );
    assert_eq!(listing_requests(&runtime, &server).len(), 2);
}

#[test]
fn a_page_below_the_page_size_ends_the_listing_whatever_the_total_says() {
    let (runtime, server) = server();
    let first = ids(1, LISTING_PAGE_SIZE - 1);
    runtime.block_on(mount_listing(
        &server,
        1,
        &page_of(&first, &[]),
        Some(10_000),
    ));
    assert!(look(&runtime, &server, MARK_UUID).unwrap().is_empty());
    assert_eq!(listing_requests(&runtime, &server).len(), 1);
}

#[test]
fn a_listing_longer_than_the_cap_is_an_error_not_a_truncation() {
    let (runtime, server) = server();
    let full = page_of(&ids(1, LISTING_PAGE_SIZE), &[]);
    let total = LISTING_PAGE_SIZE * LISTING_MAX_PAGES + 1;
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path(LISTING))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "event_definitions": full,
                "pagination": {"total": total, "count": LISTING_PAGE_SIZE, "page": 1, "per_page": LISTING_PAGE_SIZE},
            })))
            .mount(&server)
            .await;
    });
    let error = look(&runtime, &server, MARK_UUID).unwrap_err();
    let Failure::Rule(error) = error else {
        panic!("{error:?}");
    };
    assert!(error.message.contains("more than 5000"), "{error:?}");
    assert_eq!(listing_requests(&runtime, &server).len(), LISTING_MAX_PAGES);
}

#[test]
fn a_listing_that_ends_on_the_last_allowed_page_is_complete() {
    let (runtime, server) = server();
    let full = page_of(&ids(1, LISTING_PAGE_SIZE), &[]);
    let total = LISTING_PAGE_SIZE * LISTING_MAX_PAGES;
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path(LISTING))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "event_definitions": full,
                "pagination": {"total": total, "count": LISTING_PAGE_SIZE, "page": 1, "per_page": LISTING_PAGE_SIZE},
            })))
            .mount(&server)
            .await;
    });
    assert!(look(&runtime, &server, MARK_UUID).unwrap().is_empty());
    assert_eq!(listing_requests(&runtime, &server).len(), LISTING_MAX_PAGES);
}

#[test]
fn a_listing_answered_500_is_an_error_naming_the_status() {
    let (runtime, server) = server();
    runtime.block_on(
        Mock::given(method("GET"))
            .and(path(LISTING))
            .respond_with(
                ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "boom"})),
            )
            .mount(&server),
    );
    let Failure::Rule(error) = look(&runtime, &server, MARK_UUID).unwrap_err() else {
        panic!("a rule failure");
    };
    assert_eq!(error.status, 500);
    assert!(error.message.contains("boom"), "{error:?}");
}

#[test]
fn a_body_that_is_not_a_listing_is_an_error() {
    for body in [
        ResponseTemplate::new(200).set_body_string("<html>login</html>"),
        ResponseTemplate::new(200).set_body_json(serde_json::json!({"other": []})),
        ResponseTemplate::new(200).set_body_json(serde_json::json!({"event_definitions": "x"})),
        ResponseTemplate::new(200).set_body_json(serde_json::json!([])),
    ] {
        let (runtime, server) = server();
        runtime.block_on(
            Mock::given(method("GET"))
                .and(path(LISTING))
                .respond_with(body)
                .mount(&server),
        );
        let error = look(&runtime, &server, MARK_UUID).unwrap_err();
        assert!(matches!(error, Failure::Rule(_)), "{error:?}");
    }
}

#[test]
fn a_refused_token_is_the_tenants_failure() {
    let (runtime, server) = server();
    runtime.block_on(
        Mock::given(method("GET"))
            .and(path(LISTING))
            .respond_with(ResponseTemplate::new(401))
            .mount(&server),
    );
    assert!(matches!(
        look(&runtime, &server, MARK_UUID).unwrap_err(),
        Failure::Tenant(_)
    ));
}

#[test]
fn a_tenant_is_listed_once_for_two_lookups() {
    let (runtime, server) = server();
    let all = ids(1, 3);
    let other = "00000000-0000-4000-8003-000000000061";
    let mut items = page_of(&all, &[&all[0]]);
    items[2]["tags"] = serde_json::json!([format!("opentide.{other}")]);
    runtime.block_on(mount_listing(&server, 1, &items, Some(3)));
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let client = Client::new(cx);
    let listings = Listings::default();
    let first = runtime
        .block_on(definitions_marked(&client, &listings, MARK_UUID, TAGGED))
        .unwrap();
    let second = runtime
        .block_on(definitions_marked(&client, &listings, other, TAGGED))
        .unwrap();
    assert_eq!(first, vec![all[0].clone()]);
    assert_eq!(second, vec![all[2].clone()]);
    assert_eq!(listing_requests(&runtime, &server).len(), 1);
}

#[test]
fn a_failed_listing_is_not_kept() {
    let (runtime, server) = server();
    let all = ids(1, 2);
    runtime.block_on(
        Mock::given(method("GET"))
            .and(path(LISTING))
            .respond_with(ResponseTemplate::new(500))
            .up_to_n_times(1)
            .mount(&server),
    );
    runtime.block_on(mount_listing(
        &server,
        1,
        &page_of(&all, &[&all[1]]),
        Some(2),
    ));
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let client = Client::new(cx);
    let listings = Listings::default();
    assert!(
        runtime
            .block_on(definitions_marked(&client, &listings, MARK_UUID, TAGGED))
            .is_err()
    );
    let found = runtime
        .block_on(definitions_marked(&client, &listings, MARK_UUID, TAGGED))
        .unwrap();
    assert_eq!(found, vec![all[1].clone()]);
    assert_eq!(listing_requests(&runtime, &server).len(), 2);
}
