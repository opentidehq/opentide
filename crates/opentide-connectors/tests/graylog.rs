//! Graylog against a stand-in server: the deploy sequence
//! (`GET /api/`, the query check, then create, update, unschedule or
//! delete), the failure table, the live check and the message search. The
//! cases are 0.28.0's `tests/test_platforms/test_graylog_{deployer,runner}.py`.
//! The last three tests replay the recordings of `tests/cassettes/graylog/`,
//! taken from the Python client and runner as `client.py` beside them calls
//! them: the same calls must send the same requests and read the same answers.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use std::path::PathBuf;
use std::sync::Arc;

use cassette_support::{repo, window as recorded_window};
use opentide_cassette::Cassette;
use opentide_compile::graylog::{self as compile, CompiledDefinition, Version};
use opentide_compile::{Json, Owned, Rule};
use opentide_connectors::connector::{
    CodedError, Operation, QueryRequest, QueryRunner, TenantContext, TimeWindow,
};
use opentide_connectors::connector::{
    DeployError, DeployRequest, DeployScope, Deployer, LiveValidator, Retired, StagedDelete,
    TenantState,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::graylog::{
    Action, Client, Graylog, IdChange, RuleDeploy, RuleOutcome, Verdict, Warning, deploy_rule,
    http_defaults,
};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Tenant};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_json, body_partial_json, method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

const TOKEN: &str = "GRAYLOG_TOKEN";
const SECRET: &str = "graylog-test-token-only";
const DEFINITION_ID: &str = "65f1c0de2a3b4c5d6e7f8091";
const STREAM_ID: &str = "65f0c0ffee0123456789abcd";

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

/// A marked step (`opentide deploy` names every rule's uuid): a definition
/// gone is reported gone, for the deployer to look up.
fn step(action: Action, disable: bool, version: Version) -> RuleDeploy {
    RuleDeploy {
        action,
        compiled: definition(version),
        disable,
        recreate_refusal: None,
        marked: true,
    }
}

/// *rule*, as a request that names no uuid makes it (an SDK one): a
/// definition gone keeps the by-id answer.
fn unmarked(rule: RuleDeploy) -> RuleDeploy {
    RuleDeploy {
        marked: false,
        ..rule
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
fn an_update_of_a_definition_graylog_lost_is_reported_gone_and_writes_nothing() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_read(&server, gone()).await;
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
    assert!(outcome.gone);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.warnings, Vec::new());
    assert_eq!(outcome.failure, None);
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert!(!wrote(&requests));
}

// An SDK request that names no uuid keeps the by-id answer on a definition
// Graylog lost (development's tests, unmarked).

#[test]
fn an_unmarked_update_of_a_definition_graylog_lost_creates_it_again() {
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
        &unmarked(step(
            Action::Update(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        )),
    )
    .unwrap();
    assert!(!outcome.gone);
    assert_eq!(outcome.warnings[0].event, "graylog_definition_recreated");
    assert_eq!(outcome.state, IdChange::Record(DEFINITION_ID.to_owned()));
}

/// The definition is lost between the read and the update: the update's 404
/// creates it again as well.
#[test]
fn an_unmarked_update_that_meets_a_lost_definition_creates_it_again() {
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
        &unmarked(step(
            Action::Update(DEFINITION_ID.to_owned()),
            false,
            Version(7, 2, 0),
        )),
    )
    .unwrap();
    assert!(!outcome.gone);
    assert_eq!(outcome.warnings[0].event, "graylog_definition_recreated");
    assert_eq!(outcome.state, IdChange::Record(DEFINITION_ID.to_owned()));
}

#[test]
fn an_unmarked_definition_graylog_lost_under_a_disablement_is_forgotten() {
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
        &unmarked(step(
            Action::Update(DEFINITION_ID.to_owned()),
            true,
            Version(7, 2, 0),
        )),
    )
    .unwrap();
    assert!(!outcome.gone);
    assert_eq!(outcome.warnings[0].event, "graylog_definition_missing");
    assert_eq!(outcome.state, IdChange::Forget);
}

#[test]
fn an_unmarked_recreate_deployment_state_refuses_is_not_created() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        mount_read(&server, gone()).await;
        Mock::given(method("PUT"))
            .respond_with(ResponseTemplate::new(404).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let mut rule = unmarked(step(
        Action::Update(DEFINITION_ID.to_owned()),
        false,
        Version(7, 2, 0),
    ));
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

/// The definition is lost between the read and the update: the update's 404
/// is reported gone as well.
#[test]
fn an_update_that_meets_a_lost_definition_is_reported_gone() {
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
    assert!(outcome.gone);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.event, None);
}

#[test]
fn a_definition_graylog_lost_under_a_disablement_is_gone_and_its_id_forgotten() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_read(&server, gone()).await;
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
    assert!(outcome.gone);
    assert_eq!(outcome.state, IdChange::Forget);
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
            Action::Delete(permit(DEFINITION_ID)),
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
            Action::Delete(permit(DEFINITION_ID)),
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
                Action::Delete(permit(DEFINITION_ID)),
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
            Action::Delete(permit(DEFINITION_ID)),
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
            .respond_with(
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"schema": [], "datarows": []})),
            )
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
            .respond_with(
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"schema": [], "datarows": []})),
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
            .respond_with(
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"schema": [], "datarows": []})),
            )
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
/// refusal: the rule fails with the refusal's code, after the warning, and no
/// listing is read.
#[test]
fn a_lost_definition_is_not_created_again_under_a_refusal() {
    let request = DeployRequest::new(DEFINITION_ID, Operation::Update, create_body_7_2())
        .marked(UUID, Vec::new())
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
    // Nothing is created again, so nothing says it is, and the id is of a rule
    // the tenant no longer has.
    assert!(error.partial.is_none(), "{:?}", error.partial);
    assert_eq!(
        listings_read(&requests),
        0,
        "a refused recreate is not looked up"
    );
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
        // The lost definition is looked up by its marker first: none.
        mount_listing(&server, listing(&[])).await;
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
    // Where compile puts a block's own tag: after the marker, which is first.
    let mut tags = tags;
    tags.insert(1, Json::from(decoy));
    compiled.definition.insert("tags".into(), Json::Array(tags));
    let request = DeployRequest::new(
        DEFINITION_ID,
        Operation::Update,
        serde_json::to_vec(&compile::create_body(&compiled)).unwrap(),
    )
    .marked(compiled.uuid.clone(), Vec::new())
    .with_state(TenantState::of(Version(7, 2, 0)));
    let error = runtime
        .block_on(Graylog::new().deploy(cx, &request))
        .unwrap_err();
    assert_eq!(error.failure.code, "graylog_create_unconfirmed");
    assert!(
        error.failure.message.contains(&format!("the tag {own}")),
        "{error:?}"
    );
    assert!(
        error
            .failure
            .message
            .contains("finds it by that marker and adopts it"),
        "{error:?}"
    );
    assert!(!error.failure.message.contains("delete it"), "{error:?}");
    assert!(!error.failure.message.contains(decoy), "{error:?}");
    assert!(error.failure.field("detail").is_some(), "{error:?}");
}

// ---------------------------------------------------------------------------
// Adoption by marker (#4228, #4232): a rule with no recorded id is looked up
// in the tenant's definitions by its marker before anything is written.
// ---------------------------------------------------------------------------

/// The rule of the fixture, whose marker the definitions below carry.
const UUID: &str = "00000000-0000-4000-8003-000000000060";
/// Another rule's uuid.
const OTHER: &str = "00000000-0000-4000-8003-000000000061";
const LISTING: &str = "/api/events/definitions/paginated";
/// The read, before the listing, of an id no definition has: Graylog's own
/// `404` says the token may read every definition (#4472).
const UNKNOWN: &str = "/api/events/definitions/000000000000000000000000";
/// Definition ids of the tenant (24 hex digits).
const FIRST: &str = "65f1c0de2a3b4c5d6e7f0001";
const SECOND: &str = "65f1c0de2a3b4c5d6e7f0002";
const CREATED: &str = DEFINITION_ID;

type Done = Result<opentide_connectors::connector::DeployOutcome, DeployError>;

/// A definition as the paginated listing holds it.
fn listed(id: &str, tags: &[&str], description: &str) -> serde_json::Value {
    serde_json::json!({"id": id, "title": "A definition", "tags": tags, "description": description})
}

/// The definition the rule's marker is on, by its tag.
fn tagged(id: &str) -> serde_json::Value {
    listed(
        id,
        &[&format!("opentide.{UUID}"), "other"],
        "A description.",
    )
}

/// The definition the rule's marker is on, by its description line.
fn lined(id: &str) -> serde_json::Value {
    listed(
        id,
        &["other"],
        &format!("A description.\n\nopentide: {UUID}"),
    )
}

/// A page of the listing of a tenant of `total` definitions, with the members
/// Graylog answers ([`recorded_listing`]). The `total` at the top is `0`, as
/// 6.3.5 answers whatever it holds: only `pagination.total` counts them.
fn page_of(definitions: &[serde_json::Value], total: u64) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(serde_json::json!({
        "query": "",
        "pagination": {
            "total": total, "count": definitions.len(), "page": 1, "per_page": 100,
        },
        "total": 0,
        "sort": "title",
        "order": "asc",
        "elements": definitions,
        "attributes": [],
        "defaults": {"sort": {"id": "title", "direction": "ASC"}},
    }))
}

/// A listing of one page holding `definitions`.
fn listing(definitions: &[serde_json::Value]) -> ResponseTemplate {
    page_of(definitions, definitions.len() as u64)
}

/// What a Graylog of *release* answered to
/// `GET /api/events/definitions/paginated?page=1&per_page=100`, whole: the
/// definition that carries [`UUID`]'s marker, and Graylog's own.
fn recorded_listing(release: &str) -> serde_json::Value {
    let file = repo().join(format!(
        "crates/opentide-connectors/tests/fixtures/graylog/definitions-paginated-{release}.json"
    ));
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

/// Definitions that carry no marker, `from..from + count`.
fn plain(from: usize, count: usize) -> Vec<serde_json::Value> {
    (from..from + count)
        .map(|n| listed(&format!("65f1c0de2a3b4c5d{n:08x}"), &["plain"], "Nothing."))
        .collect()
}

/// Answers page `n` of a tenant of `total` plain definitions, `per_page` at a
/// time, as Graylog pages them.
struct Paged {
    total: usize,
}

impl wiremock::Respond for Paged {
    fn respond(&self, request: &wiremock::Request) -> ResponseTemplate {
        let page: usize = request
            .url
            .query_pairs()
            .find(|(name, _)| name == "page")
            .and_then(|(_, value)| value.parse().ok())
            .unwrap();
        let from = (page - 1) * 100;
        let count = self.total.saturating_sub(from).min(100);
        page_of(&plain(from, count), self.total as u64)
    }
}

/// What a Graylog of *release* answered to a token that reads no definition,
/// one that reads only some, and one that reads all, each a listing
/// (`page=1&per_page=100`) and a read of [`UNKNOWN`]. The tenant held the
/// definition that carries [`UUID`]'s marker, which the second token may not
/// read, one with no marker, which it may, and Graylog's own.
fn recorded_tokens(release: &str) -> Vec<serde_json::Value> {
    let file = repo().join(format!(
        "crates/opentide-connectors/tests/fixtures/graylog/tokens-{release}.json"
    ));
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

/// A recorded answer: its `status` and its `body`.
fn recorded(answer: &serde_json::Value) -> ResponseTemplate {
    let status = u16::try_from(answer["status"].as_u64().unwrap()).unwrap();
    ResponseTemplate::new(status).set_body_json(&answer["body"])
}

/// Mounts the answer to the read of [`UNKNOWN`].
async fn mount_unknown(server: &MockServer, template: ResponseTemplate) {
    Mock::given(method("GET"))
        .and(path(UNKNOWN))
        .respond_with(template)
        .mount(server)
        .await;
}

/// The token may read every definition: Graylog's own `404` for [`UNKNOWN`].
async fn mount_reads_all(server: &MockServer) {
    mount_unknown(
        server,
        ResponseTemplate::new(404).set_body_json(serde_json::json!({
            "type": "ApiError",
            "message": "Event definition <000000000000000000000000> doesn't exist",
        })),
    )
    .await;
}

/// Mounts the listing's page `number` (the only filter is its paging: a
/// request with a `query` matches no page), for a token that may read every
/// definition, unless [`mount_unknown`] answered otherwise first.
async fn mount_page(server: &MockServer, number: u32, template: ResponseTemplate) {
    mount_reads_all(server).await;
    Mock::given(method("GET"))
        .and(path(LISTING))
        .and(query_param("page", number.to_string()))
        .and(query_param("per_page", "100"))
        .and(wiremock::matchers::query_param_is_missing("query"))
        .respond_with(template)
        .mount(server)
        .await;
}

/// Mounts the listing's first page.
async fn mount_listing(server: &MockServer, template: ResponseTemplate) {
    mount_page(server, 1, template).await;
}

/// What a create, an update and a delete need beside the listing: the query
/// check, the definition's scope read, and the writes.
async fn mount_writes(server: &MockServer, id: &str) {
    mount_validate(server, ok_verdict()).await;
    Mock::given(method("POST"))
        .and(path("/api/events/definitions"))
        .respond_with(ResponseTemplate::new(201).set_body_json(serde_json::json!({"id": CREATED})))
        .mount(server)
        .await;
    Mock::given(method("GET"))
        .and(path(format!("/api/events/definitions/{id}")))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(serde_json::json!({"id": id, "title": "Held", "_scope": "DEFAULT"})),
        )
        .mount(server)
        .await;
    for target in [id, CREATED] {
        Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{target}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(server)
            .await;
        Mock::given(method("DELETE"))
            .and(path(format!("/api/events/definitions/{target}")))
            .respond_with(ResponseTemplate::new(204))
            .mount(server)
            .await;
    }
}

/// The request of the rule `uuid` that adopts: `operation` on the
/// definition compiled for `version`, named by its uuid.
fn adopting(uuid: &str, operation: Operation, version: Version) -> DeployRequest {
    let body = if operation == Operation::Delete {
        b"{}".to_vec()
    } else {
        serde_json::to_vec(&compile::create_body(&definition(version))).unwrap()
    };
    DeployRequest::new(uuid, operation, body)
        .adopting()
        .with_state(TenantState::of(version))
}

/// The paths (and queries) the stand-in received, in order.
fn seen(requests: &[wiremock::Request]) -> Vec<String> {
    requests
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

/// How many times the listing was read.
fn listings_read(requests: &[wiremock::Request]) -> usize {
    requests
        .iter()
        .filter(|request| request.url.path() == LISTING)
        .count()
}

/// How many times deploy asked whether the token reads every definition.
fn permission_reads(requests: &[wiremock::Request]) -> usize {
    requests
        .iter()
        .filter(|request| request.url.path() == UNKNOWN)
        .count()
}

/// Whether anything was written (anything but a `GET` or the query check).
fn wrote(requests: &[wiremock::Request]) -> bool {
    requests.iter().any(|request| {
        request.method.as_str() != "GET" && request.url.path() != "/api/search/validate"
    })
}

/// A stand-in that `mount` sets up, deployed to once through a platform of
/// its own: the outcome and the requests sent.
fn deployed(
    mount: impl FnOnce(&MockServer, &tokio::runtime::Runtime),
    request: &DeployRequest,
) -> (Done, Vec<wiremock::Request>) {
    let (runtime, server) = server();
    mount(&server, &runtime);
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let outcome = runtime.block_on(Graylog::new().deploy(cx, request));
    (
        outcome,
        runtime.block_on(server.received_requests()).unwrap(),
    )
}

/// [`deployed`] to a tenant that holds `definitions` (one page) and takes
/// the writes.
fn deployed_to(
    definitions: &[serde_json::Value],
    request: &DeployRequest,
) -> (Done, Vec<wiremock::Request>) {
    deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, listing(definitions)).await;
                mount_writes(server, FIRST).await;
                mount_writes(server, SECOND).await;
            });
        },
        request,
    )
}

fn event_field<'a>(
    event: &'a opentide_connectors::connector::DeployEvent,
    key: &str,
) -> Option<&'a str> {
    event
        .fields
        .iter()
        .find(|(name, _)| name == key)
        .map(|(_, value)| value.as_str())
}

fn event_names(outcome: &opentide_connectors::connector::DeployOutcome) -> Vec<&str> {
    outcome
        .events
        .iter()
        .map(|event| event.name.as_str())
        .collect()
}

/// One release of each shape, each past the access-token flaw
/// (`graylog_version_vulnerable`).
const VERSIONS: [Version; 4] = [
    Version(6, 3, 12),
    Version(7, 0, 16),
    Version(7, 1, 12),
    Version(7, 2, 2),
];

/// No definition carries the marker: the definition is created, with the
/// marker where the version puts it (the tag, first, from 7.2; the
/// description's last paragraph before), and its id recorded.
#[test]
fn a_rule_no_definition_marks_is_created_with_its_marker() {
    for version in VERSIONS {
        let request = adopting(UUID, Operation::Create, version);
        let (outcome, requests) = deployed_to(&plain(0, 3), &request);
        let outcome = outcome.unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(CREATED), "{version:?}");
        assert_eq!(event_names(&outcome), ["graylog_definition_created"]);
        assert_eq!(outcome.warnings, Vec::new(), "{version:?}");
        assert_eq!(
            seen(&requests),
            [
                format!("GET {UNKNOWN}"),
                format!("GET {LISTING}"),
                "POST /api/search/validate".to_owned(),
                "POST /api/events/definitions".to_owned()
            ],
            "{version:?}"
        );
        // The marker is in the body sent.
        let sent: serde_json::Value = serde_json::from_slice(&requests[3].body).unwrap();
        let entity = sent.get("entity").unwrap_or(&sent);
        if version >= Version(7, 2, 0) {
            assert_eq!(entity["tags"][0], format!("opentide.{UUID}"), "{version:?}");
        } else {
            assert!(
                entity["description"]
                    .as_str()
                    .unwrap()
                    .ends_with(&format!("\n\nopentide: {UUID}")),
                "{version:?}: {sent}"
            );
        }
    }
}

/// The listing is read page 1 of 100, unfiltered, whatever the version.
#[test]
fn the_listing_is_unfiltered_and_pages_of_100_from_1() {
    for version in VERSIONS {
        let request = adopting(UUID, Operation::Create, version);
        let (_, requests) = deployed_to(&[], &request);
        let query = requests[1].url.query().unwrap();
        assert_eq!(query, "page=1&per_page=100", "{version:?}");
        assert_eq!(requests[1].method.as_str(), "GET");
    }
}

/// One definition carries the marker: it is adopted, not created. Its scope
/// is read, the update goes to it, its id is recorded, and the log says so.
#[test]
fn one_definition_marked_by_its_tag_is_adopted_on_7_2() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let mut definitions = plain(0, 2);
    definitions.insert(1, tagged(FIRST));
    let (outcome, requests) = deployed_to(&definitions, &request);
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST));
    assert_eq!(
        event_names(&outcome),
        ["graylog_rule_adopted", "graylog_definition_updated"]
    );
    assert_eq!(event_field(&outcome.events[0], "rule_id"), Some(FIRST));
    assert_eq!(
        event_field(&outcome.events[1], "definition_id"),
        Some(FIRST)
    );
    assert_eq!(outcome.warnings, Vec::new(), "an adoption raises nothing");
    assert_eq!(
        seen(&requests),
        [
            format!("GET {UNKNOWN}"),
            format!("GET {LISTING}"),
            "POST /api/search/validate".to_owned(),
            format!("GET /api/events/definitions/{FIRST}"),
            format!("PUT /api/events/definitions/{FIRST}"),
        ]
    );
    assert_eq!(requests[4].url.query(), Some("schedule=true"));
    let compiled = definition(Version(7, 2, 2));
    assert_eq!(
        requests[4].body,
        serde_json::to_vec(&compile::update_body(&compiled, FIRST)).unwrap()
    );
}

/// The description's last line marks too, from 7.2: a definition written on
/// 7.1 and kept through the upgrade.
#[test]
fn one_definition_marked_by_its_description_line_is_adopted_on_7_2() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, requests) = deployed_to(&[lined(FIRST)], &request);
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST));
    assert_eq!(
        event_names(&outcome),
        ["graylog_rule_adopted", "graylog_definition_updated"]
    );
    assert!(
        !requests
            .iter()
            .any(|request| request.method.as_str() == "POST"
                && request.url.path() == "/api/events/definitions")
    );
}

/// Before 7.2 the description's last paragraph is the marker, on every
/// version without tags.
#[test]
fn one_definition_marked_by_its_description_is_adopted_before_7_2() {
    for version in [Version(6, 3, 5), Version(7, 0, 4), Version(7, 1, 9)] {
        let request = adopting(UUID, Operation::Create, version);
        let (outcome, requests) = deployed_to(&[lined(FIRST)], &request);
        let outcome = outcome.unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(FIRST), "{version:?}");
        assert_eq!(
            event_names(&outcome),
            ["graylog_rule_adopted", "graylog_definition_updated"],
            "{version:?}"
        );
        assert_eq!(requests.last().unwrap().method.as_str(), "PUT");
        assert_eq!(listings_read(&requests), 1);
    }
}

/// One definition holding both markers is one candidate.
#[test]
fn a_definition_holding_both_markers_is_one_candidate() {
    let both = listed(
        FIRST,
        &[&format!("opentide.{UUID}")],
        &format!("Text\n\nopentide: {UUID}"),
    );
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, _) = deployed_to(&[both], &request);
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(FIRST));
}

/// Two definitions carry the marker: the rule fails naming both, and nothing
/// is written.
#[test]
fn two_marked_definitions_fail_the_rule_and_write_nothing() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    for definitions in [
        vec![tagged(FIRST), tagged(SECOND)],
        // The tag on one, the description line on another: two candidates.
        vec![tagged(FIRST), lined(SECOND)],
        vec![lined(FIRST), lined(SECOND)],
    ] {
        let (outcome, requests) = deployed_to(&definitions, &request);
        let error = outcome.unwrap_err();
        assert_eq!(error.failure.code, "graylog_rule_duplicated");
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(
            error.failure.field("ids"),
            Some(format!("{FIRST},{SECOND}").as_str())
        );
        assert!(error.failure.message.contains(FIRST), "{error:?}");
        assert!(error.failure.message.contains(SECOND), "{error:?}");
        assert_eq!(
            seen(&requests),
            [format!("GET {UNKNOWN}"), format!("GET {LISTING}")]
        );
    }
}

/// Before 7.2 the description is the only marker: two description lines
/// duplicate, but a tag does not count.
#[test]
fn before_7_2_a_tag_is_no_marker_and_two_lines_duplicate() {
    let request = adopting(UUID, Operation::Create, Version(7, 1, 12));
    let (outcome, requests) = deployed_to(&[tagged(FIRST), lined(SECOND)], &request);
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(SECOND));
    assert!(wrote(&requests));
    let (outcome, _) = deployed_to(&[tagged(FIRST)], &request);
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED), "created");
    assert_eq!(event_names(&outcome), ["graylog_definition_created"]);
}

/// A marker that is not the rule's, exactly, is not a candidate: the rule is
/// created. The rule here has letters in its uuid, so that its case shows.
#[test]
fn a_marker_that_is_not_exactly_the_rules_is_not_adopted() {
    const MIXED: &str = "abcdef01-0000-4000-8003-00000000005a";
    let upper = MIXED.to_uppercase();
    let decoys = vec![
        // The case of the uuid.
        listed(
            "65f1c0de2a3b4c5d6e7f0010",
            &[&format!("opentide.{upper}")],
            "",
        ),
        listed(
            "65f1c0de2a3b4c5d6e7f0011",
            &[],
            &format!("opentide: {upper}"),
        ),
        // A longer uuid.
        listed(
            "65f1c0de2a3b4c5d6e7f0012",
            &[&format!("opentide.{MIXED}0")],
            "",
        ),
        listed(
            "65f1c0de2a3b4c5d6e7f0013",
            &[],
            &format!("opentide: {MIXED}0"),
        ),
        // A tag that only contains the marker.
        listed(
            "65f1c0de2a3b4c5d6e7f0014",
            &[&format!("x-opentide.{MIXED}")],
            "",
        ),
        listed(
            "65f1c0de2a3b4c5d6e7f0015",
            &[&format!("opentide.{MIXED}.v2")],
            "",
        ),
        listed(
            "65f1c0de2a3b4c5d6e7f0016",
            &[&format!("opentide.{MIXED} extra")],
            "",
        ),
        // The line is not the last.
        listed(
            "65f1c0de2a3b4c5d6e7f0017",
            &[],
            &format!("opentide: {MIXED}\n\nMore text."),
        ),
        // The line among other words, or in the title only.
        listed(
            "65f1c0de2a3b4c5d6e7f0018",
            &[],
            &format!("see opentide: {MIXED}"),
        ),
        listed(
            "65f1c0de2a3b4c5d6e7f0019",
            &[],
            &format!("opentide: {MIXED} (copy)"),
        ),
        serde_json::json!({"id": "65f1c0de2a3b4c5d6e7f001a", "title": format!("opentide: {MIXED}"),
            "tags": [], "description": ""}),
        // Another rule's.
        listed(
            "65f1c0de2a3b4c5d6e7f001b",
            &[&format!("opentide.{OTHER}")],
            &format!("opentide: {OTHER}"),
        ),
    ];
    for version in VERSIONS {
        let request = adopting(MIXED, Operation::Create, version);
        let (outcome, requests) = deployed_to(&decoys, &request);
        let outcome = outcome.unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(CREATED), "{version:?}");
        assert_eq!(event_names(&outcome), ["graylog_definition_created"]);
        assert_eq!(listings_read(&requests), 1);
        // The control: the exact marker, beside the decoys, is the one found.
        let mut with = decoys.clone();
        with.push(if version >= Version(7, 2, 0) {
            listed(FIRST, &[&format!("opentide.{MIXED}")], "")
        } else {
            listed(FIRST, &[], &format!("opentide: {MIXED}"))
        });
        let (outcome, _) = deployed_to(&with, &request);
        assert_eq!(
            outcome.unwrap().remote_id.as_deref(),
            Some(FIRST),
            "{version:?}"
        );
    }
}

/// A tag or a line padded with whitespace is the marker; a definition that
/// has no id is not a candidate.
#[test]
fn a_trimmed_marker_matches_and_an_entry_without_an_id_does_not() {
    let padded = listed(FIRST, &[&format!("  opentide.{UUID}\t")], "");
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, _) = deployed_to(&[padded], &request);
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(FIRST));
    let spaced = listed(
        FIRST,
        &[],
        &format!("Text.\r\n\r\n  opentide: {UUID}  \r\n"),
    );
    let (outcome, _) = deployed_to(&[spaced], &request);
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(FIRST));
    let idless = serde_json::json!({"tags": [format!("opentide.{UUID}")], "description": ""});
    let (outcome, _) = deployed_to(&[idless], &request);
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(CREATED));
}

/// The answers recorded from real servers are read as a whole listing: a rule
/// whose marker a definition carries adopts that definition, and a rule whose
/// marker none carries is created, never adopted (#4417: the listing was read
/// under another call's member, so every deploy to a real Graylog failed).
#[test]
fn the_listing_graylog_answers_is_read() {
    for (release, version) in [("6.3.5", Version(6, 3, 5)), ("7.2.2", Version(7, 2, 2))] {
        let answer = recorded_listing(release);
        let held = answer["elements"][0]["id"].as_str().unwrap().to_owned();
        for (uuid, id, last) in [
            (
                UUID,
                held.as_str(),
                format!("PUT /api/events/definitions/{held}"),
            ),
            (OTHER, CREATED, "POST /api/events/definitions".to_owned()),
        ] {
            let request = adopting(uuid, Operation::Create, version);
            let (outcome, requests) = deployed(
                |server, runtime| {
                    runtime.block_on(async {
                        mount_listing(
                            server,
                            ResponseTemplate::new(200).set_body_json(answer.clone()),
                        )
                        .await;
                        mount_writes(server, &held).await;
                    });
                },
                &request,
            );
            let outcome = outcome.unwrap();
            assert_eq!(
                outcome.remote_id.as_deref(),
                Some(id),
                "{release} {uuid}: {outcome:?}"
            );
            assert_eq!(listings_read(&requests), 1, "{release} {uuid}");
            assert_eq!(seen(&requests).last(), Some(&last), "{release} {uuid}");
        }
    }
}

/// Graylog lists only the definitions a token may read, and counts only those
/// in `pagination.total`: the answers recorded from real servers are a `200`
/// and a whole page for a token that may read none, or some. Neither is read
/// as "no definition carries the marker" (#4472: deploy created a second
/// copy): the rule fails, whatever its operation, and nothing is written or
/// even listed. The token that reads all adopts the marked definition, and
/// creates a rule no definition is marked with.
#[test]
fn a_token_that_may_not_read_every_definition_creates_nothing() {
    for (release, version) in [("6.3.5", Version(6, 3, 5)), ("7.2.2", Version(7, 2, 2))] {
        let tokens = recorded_tokens(release);
        assert_eq!(
            tokens
                .iter()
                .map(|token| (
                    token["token"].as_str().unwrap(),
                    token["listing"]["status"].as_u64().unwrap(),
                    token["listing"]["body"]["pagination"]["total"]
                        .as_u64()
                        .unwrap(),
                    token["missing_definition"]["status"].as_u64().unwrap(),
                ))
                .collect::<Vec<_>>(),
            [
                ("reads none", 200, 0, 403),
                ("reads only some", 200, 1, 403),
                ("reads all", 200, 3, 404),
            ],
            "{release}"
        );
        let held = tokens[2]["listing"]["body"]["elements"][0]["id"]
            .as_str()
            .unwrap()
            .to_owned();
        let deploy = |token: &serde_json::Value, uuid: &str, operation: Operation| {
            deployed(
                |server, runtime| {
                    runtime.block_on(async {
                        mount_unknown(server, recorded(&token["missing_definition"])).await;
                        mount_page(server, 1, recorded(&token["listing"])).await;
                        mount_writes(server, &held).await;
                    });
                },
                &adopting(uuid, operation, version),
            )
        };
        for token in &tokens[..2] {
            for operation in [Operation::Create, Operation::Disable, Operation::Delete] {
                let (outcome, requests) = deploy(token, UUID, operation);
                let what = format!("{release} {} {operation:?}", token["token"]);
                let error = outcome.unwrap_err();
                assert_eq!(
                    error.failure.code, "graylog_rule_lookup_failed",
                    "{what}: {error:?}"
                );
                assert_eq!(error.scope, DeployScope::Rule, "{what}");
                assert!(
                    error.failure.message.ends_with(
                        "GET /api/events/definitions/000000000000000000000000: HTTP 403: the \
                         token's user may not read every event definition \
                         (eventdefinitions:read), and Graylog leaves the ones it may not read \
                         out of its listing: Not authorized to access resource id \
                         <000000000000000000000000>"
                    ),
                    "{what}: {error:?}"
                );
                assert_eq!(seen(&requests), [format!("GET {UNKNOWN}")], "{what}");
            }
        }
        for (uuid, id) in [(UUID, held.as_str()), (OTHER, CREATED)] {
            let (outcome, _) = deploy(&tokens[2], uuid, Operation::Create);
            assert_eq!(
                outcome.unwrap().remote_id.as_deref(),
                Some(id),
                "{release} {uuid}"
            );
        }
    }
}

/// Only Graylog's own `404` for the id no definition has shows that the token
/// reads every definition: a route's `404` (a wrong address, a proxy), an
/// error and a `2xx` show nothing, so the rule fails and nothing is listed.
#[test]
fn an_answer_that_does_not_show_what_the_token_reads_fails_the_lookup() {
    let answers = [
        (
            ResponseTemplate::new(404).set_body_json(
                serde_json::json!({"type": "ApiError", "message": "HTTP 404 Not Found"}),
            ),
            "HTTP 404: HTTP 404 Not Found",
        ),
        (
            ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "down"})),
            "HTTP 500: down",
        ),
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!({})),
            "HTTP 200: an answer for an event definition that does not exist, so it does not \
             say what the token may read",
        ),
    ];
    for (answer, said) in answers {
        let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
        let (outcome, requests) = deployed(
            |server, runtime| {
                runtime.block_on(async {
                    mount_unknown(server, answer).await;
                    mount_page(server, 1, listing(&[])).await;
                    mount_writes(server, CREATED).await;
                });
            },
            &request,
        );
        let error = outcome.unwrap_err();
        assert_eq!(error.failure.code, "graylog_rule_lookup_failed", "{said}");
        assert!(
            error
                .failure
                .message
                .ends_with(&format!("{UNKNOWN}: {said}")),
            "{said}: {error:?}"
        );
        assert_eq!(seen(&requests), [format!("GET {UNKNOWN}")], "{said}");
    }
}

/// Every way the listing can fail is the rule's `graylog_rule_lookup_failed`,
/// and nothing is written.
#[test]
fn a_listing_that_fails_fails_the_rule_and_creates_nothing() {
    let paged = |template: ResponseTemplate| {
        move |server: &MockServer, runtime: &tokio::runtime::Runtime| {
            runtime.block_on(mount_listing(server, template));
        }
    };
    let failures: Vec<(&str, ResponseTemplate)> = vec![
        (
            "500",
            ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "down"})),
        ),
        (
            "403",
            ResponseTemplate::new(403).set_body_json(serde_json::json!({"message": "no"})),
        ),
        (
            "not json",
            ResponseTemplate::new(200).set_body_string("<html>"),
        ),
        (
            "not a page",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "total": 0, "pagination": {"total": 0}
            })),
        ),
        (
            "definitions not a list",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "total": 0, "pagination": {"total": 0}, "elements": {}
            })),
        ),
        (
            "no total",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "pagination": {"count": 1}, "elements": [tagged(FIRST)]
            })),
        ),
        (
            "only the total at the top",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "total": 0, "elements": [tagged(FIRST)]
            })),
        ),
        (
            "a total that is not a number",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "pagination": {"total": "1"}, "elements": [tagged(FIRST)]
            })),
        ),
        (
            "the page of the call without /paginated",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "total": 1, "count": 1, "page": 1, "per_page": 100,
                "pagination": {"total": 1},
                "event_definitions": [tagged(FIRST)]
            })),
        ),
        // Short of the total: the page has fewer than a page, and fewer
        // definitions than the total.
        ("short page", page_of(&plain(0, 3), 5)),
        ("empty page", page_of(&[], 5)),
        ("one short of a full page", page_of(&plain(0, 99), 150)),
    ];
    for (what, template) in failures {
        for version in [Version(6, 3, 5), Version(7, 2, 2)] {
            let request = adopting(UUID, Operation::Create, version);
            let (outcome, requests) = deployed(paged(template.clone()), &request);
            let error = outcome.unwrap_err();
            assert_eq!(
                error.failure.code, "graylog_rule_lookup_failed",
                "{what} {version:?}: {error:?}"
            );
            assert_eq!(error.scope, DeployScope::Rule, "{what}");
            assert!(
                error
                    .failure
                    .message
                    .to_lowercase()
                    .contains("nothing was written"),
                "{what}: {error:?}"
            );
            assert_eq!(
                seen(&requests),
                [format!("GET {UNKNOWN}"), format!("GET {LISTING}")],
                "{what}: only reads"
            );
        }
    }
}

/// A listing that fails for a delete or a disable fails the rule as well.
#[test]
fn a_failed_listing_fails_a_disable_and_a_delete() {
    for operation in [Operation::Disable, Operation::Delete] {
        let request = adopting(UUID, operation, Version(7, 2, 2));
        let (outcome, requests) = deployed(
            |server, runtime| {
                runtime.block_on(mount_listing(server, ResponseTemplate::new(500)));
            },
            &request,
        );
        let error = outcome.unwrap_err();
        assert_eq!(
            error.failure.code, "graylog_rule_lookup_failed",
            "{operation:?}"
        );
        assert!(!wrote(&requests));
    }
}

/// A refused token on the listing stops the tenant, as on any other call.
#[test]
fn a_listing_the_token_is_refused_stops_the_tenant() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(mount_listing(server, ResponseTemplate::new(401)));
        },
        &request,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "graylog_tenant_unauthorized");
    assert!(!wrote(&requests));
}

/// The listing ends when the definitions read reach the total, not on a
/// short page: a full page that reaches it ends it with no second request;
/// one more definition takes a second page.
#[test]
fn the_listing_ends_when_the_definitions_read_reach_the_total() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    // 100 definitions, total 100: one page.
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, page_of(&plain(0, 100), 100)).await;
                // A second page would answer a marker: it is never read.
                mount_page(server, 2, listing(&[tagged(FIRST)])).await;
                mount_writes(server, FIRST).await;
            });
        },
        &request,
    );
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(CREATED));
    assert_eq!(listings_read(&requests), 1);

    // 101 definitions, total 101: the marker on the second page is found.
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, page_of(&plain(0, 100), 101)).await;
                mount_page(server, 2, page_of(&[tagged(FIRST)], 101)).await;
                mount_writes(server, FIRST).await;
            });
        },
        &request,
    );
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(FIRST));
    assert_eq!(listings_read(&requests), 2);
    assert_eq!(requests[2].url.query(), Some("page=2&per_page=100"));
}

/// A tenant that changes while its listing pages: a definition deleted (the
/// total falls, and the marked one moved into the page already read) or
/// created (one definition is read twice, and one never) leaves fewer distinct
/// definitions than the largest total. The lookup fails: read as whole, it
/// would create a second copy of the one it missed.
#[test]
fn a_listing_that_moves_between_pages_is_not_whole() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let repeated = plain(99, 1);
    for (what, second) in [
        ("one deleted", page_of(&[], 100)),
        ("one read twice", page_of(&repeated, 101)),
        ("one created", page_of(&plain(99, 2), 102)),
    ] {
        let (outcome, requests) = deployed(
            |server, runtime| {
                runtime.block_on(async {
                    mount_listing(server, page_of(&plain(0, 100), 101)).await;
                    mount_page(server, 2, second).await;
                    mount_writes(server, FIRST).await;
                });
            },
            &request,
        );
        let error = outcome.unwrap_err();
        assert_eq!(
            error.failure.code, "graylog_rule_lookup_failed",
            "{what}: {error:?}"
        );
        assert_eq!(listings_read(&requests), 2, "{what}");
        assert!(!wrote(&requests), "{what}");
    }
}

/// A page past the total's end is not read, and a total of none ends on the
/// first page.
#[test]
fn an_empty_tenant_is_one_page() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, page_of(&[], 0)).await;
                mount_writes(server, FIRST).await;
            });
        },
        &request,
    );
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(CREATED));
    assert_eq!(listings_read(&requests), 1);
}

/// 50 pages are the most read: a tenant of 5,000 definitions is read to its
/// end, one of 5,001 fails after the 50th page, with no 51st request.
#[test]
fn the_listing_is_read_for_50_pages_and_no_more() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let paged = |total: usize| {
        move |server: &MockServer, runtime: &tokio::runtime::Runtime| {
            runtime.block_on(async {
                mount_reads_all(server).await;
                Mock::given(method("GET"))
                    .and(path(LISTING))
                    .respond_with(Paged { total })
                    .mount(server)
                    .await;
                mount_writes(server, FIRST).await;
            });
        }
    };
    let (outcome, requests) = deployed(paged(5000), &request);
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(CREATED));
    assert_eq!(listings_read(&requests), 50);
    assert_eq!(
        requests[50].url.query(),
        Some("page=50&per_page=100"),
        "the 50th page is the last"
    );

    let (outcome, requests) = deployed(paged(5001), &request);
    let error = outcome.unwrap_err();
    assert_eq!(
        error.failure.code, "graylog_rule_lookup_failed",
        "{error:?}"
    );
    assert!(error.failure.message.contains("5000"), "{error:?}");
    assert_eq!(listings_read(&requests), 50);
    assert!(!wrote(&requests));
}

/// A marker on the 50th page is found.
#[test]
fn a_marker_on_the_last_page_read_is_found() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                for number in 1..=49_u32 {
                    let from = (number as usize - 1) * 100;
                    mount_page(server, number, page_of(&plain(from, 100), 5000)).await;
                }
                let mut last = plain(4900, 99);
                last.push(tagged(FIRST));
                mount_page(server, 50, page_of(&last, 5000)).await;
                mount_writes(server, FIRST).await;
            });
        },
        &request,
    );
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some(FIRST));
    assert_eq!(listings_read(&requests), 50);
}

/// A recorded id names the definition: the tenant is not listed.
#[test]
fn a_recorded_id_reads_no_listing() {
    for version in [Version(6, 3, 5), Version(7, 2, 2)] {
        let body = serde_json::to_vec(&compile::create_body(&definition(version))).unwrap();
        let request = DeployRequest::new(FIRST, Operation::Update, body)
            .marked(UUID, Vec::new())
            .with_state(TenantState::of(version));
        let (outcome, requests) = deployed_to(&[tagged(SECOND)], &request);
        let outcome = outcome.unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(FIRST));
        assert_eq!(event_names(&outcome), ["graylog_definition_updated"]);
        assert_eq!(listings_read(&requests), 0, "{version:?}");
    }
    let request = DeployRequest::delete(FIRST).with_state(TenantState::of(Version(7, 2, 2)));
    let (outcome, requests) = deployed_to(&[], &request);
    assert!(outcome.is_ok());
    assert_eq!(listings_read(&requests), 0);
}

/// The tenant is listed once however many rules look for their marker, the
/// rules found and not found alike; a new run (`begin`) lists again.
#[test]
fn a_tenant_is_listed_once_for_two_rules_and_again_in_a_new_run() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(version("7.2.2"))
            .mount(&server)
            .await;
        mount_listing(
            &server,
            listing(&[
                tagged(FIRST),
                listed(SECOND, &[&format!("opentide.{OTHER}")], ""),
            ]),
        )
        .await;
        mount_writes(&server, FIRST).await;
        mount_writes(&server, SECOND).await;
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
    let one = adopting(UUID, Operation::Create, Version(7, 2, 2)).with_state(state.clone());
    let two = adopting(OTHER, Operation::Create, Version(7, 2, 2)).with_state(state.clone());
    let none = adopting(
        "00000000-0000-4000-8003-000000000099",
        Operation::Create,
        Version(7, 2, 2),
    )
    .with_state(state);
    let first = runtime.block_on(platform.deploy(cx, &one)).unwrap();
    let second = runtime.block_on(platform.deploy(cx, &two)).unwrap();
    let third = runtime.block_on(platform.deploy(cx, &none)).unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(FIRST));
    assert_eq!(second.remote_id.as_deref(), Some(SECOND));
    assert_eq!(third.remote_id.as_deref(), Some(CREATED));
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(listings_read(&requests), 1, "one listing for three rules");
    assert_eq!(permission_reads(&requests), 1, "and one permission read");

    // A new run forgets it.
    let state = runtime.block_on(platform.begin(cx)).unwrap();
    runtime
        .block_on(platform.deploy(cx, &one.with_state(state)))
        .unwrap();
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(listings_read(&requests), 2, "a run lists the tenant again");
    assert_eq!(permission_reads(&requests), 2, "and asks again");
}

/// Rules deployed at once wait for one listing and share it.
#[test]
fn rules_that_look_up_at_once_share_one_listing() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_listing(
            &server,
            listing(&[tagged(FIRST)]).set_delay(std::time::Duration::from_millis(300)),
        )
        .await;
        mount_writes(&server, FIRST).await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = Graylog::new();
    let one = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let two = adopting(OTHER, Operation::Create, Version(7, 2, 2));
    let (first, second) = runtime
        .block_on(async { tokio::join!(platform.deploy(cx, &one), platform.deploy(cx, &two)) });
    assert_eq!(first.unwrap().remote_id.as_deref(), Some(FIRST));
    assert_eq!(second.unwrap().remote_id.as_deref(), Some(CREATED));
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(listings_read(&requests), 1);
}

/// A listing that failed is not kept: the next rule lists again.
#[test]
fn a_failed_listing_is_not_kept() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path(LISTING))
            .respond_with(ResponseTemplate::new(500))
            .up_to_n_times(1)
            .mount(&server)
            .await;
        mount_listing(&server, listing(&[tagged(FIRST)])).await;
        mount_writes(&server, FIRST).await;
    });
    let (tenant, http) = tenant(&server.uri());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = Graylog::new();
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let error = runtime.block_on(platform.deploy(cx, &request)).unwrap_err();
    assert_eq!(error.failure.code, "graylog_rule_lookup_failed");
    let adopted = runtime.block_on(platform.deploy(cx, &request)).unwrap();
    assert_eq!(adopted.remote_id.as_deref(), Some(FIRST));
    let requests = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(listings_read(&requests), 2);
}

/// A disablement adopts the definition and unschedules it (no query check);
/// a deletion deletes it and forgets its id.
#[test]
fn an_adopted_definition_is_disabled_or_deleted() {
    let request = adopting(UUID, Operation::Disable, Version(7, 2, 2));
    let (outcome, requests) = deployed_to(&[tagged(FIRST)], &request);
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST));
    assert_eq!(
        event_names(&outcome),
        ["graylog_rule_adopted", "graylog_definition_updated"]
    );
    assert_eq!(
        seen(&requests),
        [
            format!("GET {UNKNOWN}"),
            format!("GET {LISTING}"),
            format!("GET /api/events/definitions/{FIRST}"),
            format!("PUT /api/events/definitions/{FIRST}"),
        ]
    );
    assert_eq!(requests[3].url.query(), Some("schedule=false"));

    let request = adopting(UUID, Operation::Delete, Version(7, 2, 2));
    let (outcome, requests) = deployed_to(&[tagged(FIRST)], &request);
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id, None, "a deleted rule has no id");
    assert_eq!(
        event_names(&outcome),
        ["graylog_rule_adopted", "graylog_definition_deleted"]
    );
    assert_eq!(
        event_field(&outcome.events[1], "definition_id"),
        Some(FIRST)
    );
    assert_eq!(
        seen(&requests),
        [
            format!("GET {UNKNOWN}"),
            format!("GET {LISTING}"),
            format!("GET /api/events/definitions/{FIRST}"),
            format!("DELETE /api/events/definitions/{FIRST}"),
        ]
    );
}

/// A disablement or a deletion of a rule no definition marks is the warning
/// `external_id_missing`, and nothing is written.
#[test]
fn a_disable_or_a_delete_that_finds_no_definition_writes_nothing() {
    for operation in [Operation::Disable, Operation::Delete] {
        let request = adopting(UUID, operation, Version(7, 2, 2));
        let (outcome, requests) = deployed_to(&plain(0, 2), &request);
        let error = outcome.unwrap_err();
        assert_eq!(error.failure.code, "external_id_missing", "{operation:?}");
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(
            seen(&requests),
            [format!("GET {UNKNOWN}"), format!("GET {LISTING}")]
        );
    }
}

/// An adopted definition of another scope than `DEFAULT` is Graylog's own:
/// it is never updated.
#[test]
fn an_adopted_definition_of_another_scope_is_immutable() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, listing(&[tagged(FIRST)])).await;
                mount_validate(server, ok_verdict()).await;
                mount_read(
                    server,
                    ResponseTemplate::new(200)
                        .set_body_json(serde_json::json!({"id": FIRST, "_scope": "ILLUMINATE"})),
                )
                .await;
                Mock::given(method("GET"))
                    .and(path(format!("/api/events/definitions/{FIRST}")))
                    .respond_with(
                        ResponseTemplate::new(200).set_body_json(
                            serde_json::json!({"id": FIRST, "_scope": "ILLUMINATE"}),
                        ),
                    )
                    .mount(server)
                    .await;
            });
        },
        &request,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "graylog_definition_immutable");
    assert!(!wrote(&requests));
    assert_eq!(listings_read(&requests), 1);
}

/// An update of an adopted definition that Graylog refuses fails the rule
/// and still records the id found.
#[test]
fn a_refused_update_of_an_adopted_definition_keeps_its_id_and_the_adoption() {
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
    let (outcome, _) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, listing(&[tagged(FIRST)])).await;
                mount_validate(server, ok_verdict()).await;
                Mock::given(method("GET"))
                    .and(path(format!("/api/events/definitions/{FIRST}")))
                    .respond_with(
                        ResponseTemplate::new(200)
                            .set_body_json(serde_json::json!({"id": FIRST, "_scope": "DEFAULT"})),
                    )
                    .mount(server)
                    .await;
                Mock::given(method("PUT"))
                    .respond_with(
                        ResponseTemplate::new(400)
                            .set_body_json(serde_json::json!({"errors": {"title": ["too long"]}})),
                    )
                    .mount(server)
                    .await;
            });
        },
        &request,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "graylog_definition_invalid");
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some(FIRST));
    assert_eq!(event_names(partial), ["graylog_rule_adopted"]);
}

// --- a recorded definition the tenant lost ---------------------------------------

/// A request that updates the recorded definition `FIRST`, compiled for
/// `version`.
fn updating(version: Version) -> DeployRequest {
    let body = serde_json::to_vec(&compile::create_body(&definition(version))).unwrap();
    DeployRequest::new(FIRST, Operation::Update, body)
        .marked(UUID, Vec::new())
        .with_state(TenantState::of(version))
}

/// `FIRST` answers Graylog's "doesn't exist"; the rest is mounted by
/// [`mount_writes`] for `SECOND`.
async fn mount_first_gone(server: &MockServer) {
    Mock::given(method("GET"))
        .and(path(format!("/api/events/definitions/{FIRST}")))
        .respond_with(ResponseTemplate::new(404).set_body_json(serde_json::json!({
            "type": "ApiError",
            "message": format!("Event definition <{FIRST}> doesn't exist"),
        })))
        .mount(server)
        .await;
}

/// The recorded definition is gone and the tenant holds none by its marker:
/// it is created again, with the warning that says so.
#[test]
fn a_lost_definition_no_marker_finds_is_created_again() {
    for version in VERSIONS {
        let (outcome, requests) = deployed(
            |server, runtime| {
                runtime.block_on(async {
                    mount_writes(server, SECOND).await;
                    mount_listing(server, listing(&plain(0, 2))).await;
                    mount_first_gone(server).await;
                });
            },
            &updating(version),
        );
        let outcome = outcome.unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(CREATED), "{version:?}");
        assert_eq!(event_names(&outcome), ["graylog_definition_created"]);
        let codes: Vec<(&str, bool)> = outcome
            .warnings
            .iter()
            .map(|warning| (warning.code.as_str(), warning.raised))
            .collect();
        assert_eq!(
            codes,
            [("graylog_definition_recreated", true)],
            "{version:?}"
        );
        assert_eq!(
            seen(&requests),
            [
                "POST /api/search/validate".to_owned(),
                format!("GET /api/events/definitions/{FIRST}"),
                format!("GET {UNKNOWN}"),
                format!("GET {LISTING}"),
                "POST /api/search/validate".to_owned(),
                "POST /api/events/definitions".to_owned(),
            ],
            "{version:?}"
        );
    }
}

/// The recorded definition is gone and one other carries the marker: it is
/// adopted, its id replaces the stale one, the adoption is a warning that
/// raises nothing, and the stale id is not a candidate.
#[test]
fn a_lost_definition_is_replaced_by_the_one_its_marker_finds() {
    for version in VERSIONS {
        let by = if version >= Version(7, 2, 0) {
            tagged(SECOND)
        } else {
            lined(SECOND)
        };
        let (outcome, requests) = deployed(
            |server, runtime| {
                runtime.block_on(async {
                    mount_writes(server, SECOND).await;
                    mount_listing(server, listing(&[by])).await;
                    mount_first_gone(server).await;
                });
            },
            &updating(version),
        );
        let outcome = outcome.unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(SECOND), "{version:?}");
        // The adoption is the seam's event: the CLI logs it at WARNING, and
        // the connector raises no warning for it.
        assert_eq!(
            event_names(&outcome),
            ["graylog_rule_adopted", "graylog_definition_updated"]
        );
        assert_eq!(event_field(&outcome.events[0], "rule_id"), Some(SECOND));
        assert_eq!(
            event_field(&outcome.events[1], "definition_id"),
            Some(SECOND)
        );
        assert_eq!(outcome.warnings, Vec::new(), "{version:?}");
        assert_eq!(
            seen(&requests),
            [
                "POST /api/search/validate".to_owned(),
                format!("GET /api/events/definitions/{FIRST}"),
                format!("GET {UNKNOWN}"),
                format!("GET {LISTING}"),
                "POST /api/search/validate".to_owned(),
                format!("GET /api/events/definitions/{SECOND}"),
                format!("PUT /api/events/definitions/{SECOND}"),
            ],
            "{version:?}"
        );
    }
}

/// #4507: Graylog answers that the recorded definition does not exist and
/// still lists it, marked or not: it is not known to be gone, so nothing is
/// written beside it, and its id is kept, under every strategy.
#[test]
fn a_definition_answered_404_that_is_still_listed_fails_the_lookup() {
    let version = Version(7, 2, 2);
    let mut unmarked = tagged(FIRST);
    unmarked["tags"] = serde_json::json!([]);
    for listed in [tagged(FIRST), unmarked] {
        for operation in [Operation::Update, Operation::Disable, Operation::Delete] {
            let mut request = updating(version);
            request.operation = operation;
            let (outcome, requests) = deployed(
                |server, runtime| {
                    runtime.block_on(async {
                        let held = listing(&[listed.clone(), tagged(SECOND)]);
                        mount_listing(server, held).await;
                        mount_writes(server, SECOND).await;
                        mount_first_gone(server).await;
                        Mock::given(method("DELETE"))
                            .and(path(format!("/api/events/definitions/{FIRST}")))
                            .respond_with(ResponseTemplate::new(404).set_body_json(
                                serde_json::json!({
                                    "type": "ApiError",
                                    "message": format!("Event definition <{FIRST}> doesn't exist"),
                                }),
                            ))
                            .mount(server)
                            .await;
                    });
                },
                &request,
            );
            let error = outcome.unwrap_err();
            assert_eq!(error.failure.code, "graylog_rule_lookup_failed");
            assert_eq!(error.failure.field("rule_id"), Some(FIRST));
            assert!(error.partial.is_none(), "{operation:?}");
            assert_eq!(listings_read(&requests), 1);
            assert_eq!(creates(&requests), 0);
            assert!(
                !seen(&requests)
                    .iter()
                    .any(|call| !call.starts_with("GET") && call.contains(SECOND)),
                "{operation:?}"
            );
        }
    }
}

/// The same when the read finds the definition and the `PUT` answers 404.
#[test]
fn an_update_that_meets_a_lost_definition_adopts_the_one_its_marker_finds() {
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_listing(server, listing(&[tagged(SECOND)])).await;
                Mock::given(method("GET"))
                    .and(path(format!("/api/events/definitions/{FIRST}")))
                    .respond_with(
                        ResponseTemplate::new(200)
                            .set_body_json(serde_json::json!({"id": FIRST, "_scope": "DEFAULT"})),
                    )
                    .mount(server)
                    .await;
                Mock::given(method("PUT"))
                    .and(path(format!("/api/events/definitions/{FIRST}")))
                    .respond_with(ResponseTemplate::new(404))
                    .mount(server)
                    .await;
            });
        },
        &updating(Version(7, 2, 2)),
    );
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(SECOND));
    assert_eq!(
        event_names(&outcome),
        ["graylog_rule_adopted", "graylog_definition_updated"]
    );
    assert_eq!(outcome.warnings, Vec::new());
    assert_eq!(
        seen(&requests).last().map(String::as_str),
        Some(format!("PUT /api/events/definitions/{SECOND}").as_str())
    );
}

/// Several carry the marker (the lost one excluded): the rule fails and
/// nothing is created.
#[test]
fn a_lost_definition_with_two_marked_others_is_duplicated() {
    let third = "65f1c0de2a3b4c5d6e7f0003";
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_listing(server, listing(&[tagged(SECOND), lined(third)])).await;
                mount_first_gone(server).await;
            });
        },
        &updating(Version(7, 2, 2)),
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "graylog_rule_duplicated");
    assert_eq!(
        error.failure.field("ids"),
        Some(format!("{SECOND},{third}").as_str())
    );
    assert!(!wrote(&requests));
}

/// A listing that fails creates nothing.
#[test]
fn a_lost_definition_whose_lookup_fails_is_not_created() {
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_listing(server, ResponseTemplate::new(500)).await;
                mount_first_gone(server).await;
            });
        },
        &updating(Version(7, 2, 2)),
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "graylog_rule_lookup_failed");
    assert!(!wrote(&requests));
}

/// The definition adopted in its place is gone too: the rule fails, with no
/// second lookup and no create.
#[test]
fn an_adopted_definition_that_is_gone_too_fails_the_rule() {
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_validate(server, ok_verdict()).await;
                mount_listing(server, listing(&[tagged(SECOND)])).await;
                mount_first_gone(server).await;
                Mock::given(method("GET"))
                    .and(path(format!("/api/events/definitions/{SECOND}")))
                    .respond_with(ResponseTemplate::new(404).set_body_json(serde_json::json!({
                        "message": format!("Event definition <{SECOND}> doesn't exist"),
                    })))
                    .mount(server)
                    .await;
                Mock::given(method("POST"))
                    .and(path("/api/events/definitions"))
                    .respond_with(
                        ResponseTemplate::new(201)
                            .set_body_json(serde_json::json!({"id": CREATED})),
                    )
                    .mount(server)
                    .await;
            });
        },
        &updating(Version(7, 2, 2)),
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "graylog_rule_lookup_failed");
    assert!(
        error
            .failure
            .message
            .contains("answered not found when it was sent there"),
        "{error:?}"
    );
    assert_eq!(error.failure.field("rule_id"), Some(SECOND));
    assert_eq!(listings_read(&requests), 1);
    assert!(!wrote(&requests));
}

/// A DISABLEMENT of a lost definition: the one its marker finds is disabled
/// in its place; none is `external_id_missing` and its id forgotten.
#[test]
fn a_lost_definition_under_a_disablement_adopts_or_is_forgotten() {
    let body = serde_json::to_vec(&compile::create_body(&definition(Version(7, 2, 2)))).unwrap();
    let request = DeployRequest::new(FIRST, Operation::Disable, body)
        .marked(UUID, Vec::new())
        .with_state(TenantState::of(Version(7, 2, 2)));
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_listing(server, listing(&[tagged(SECOND)])).await;
                mount_first_gone(server).await;
            });
        },
        &request,
    );
    let outcome = outcome.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(SECOND));
    let put = requests.last().unwrap();
    assert_eq!(put.method.as_str(), "PUT");
    assert_eq!(put.url.query(), Some("schedule=false"));

    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_listing(server, listing(&plain(0, 1))).await;
                mount_first_gone(server).await;
            });
        },
        &request,
    );
    // Nothing to disable: `external_id_missing`, the stale id forgotten.
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "external_id_missing");
    let partial = error.partial.unwrap();
    assert_eq!(partial.remote_id, None);
    let codes: Vec<&str> = partial.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["external_id_missing"]);
    assert!(!wrote(&requests));
}

/// A DELETION of a definition Graylog does not hold looks nothing up.
#[test]
fn a_deletion_of_a_lost_definition_looks_nothing_up() {
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, listing(&[tagged(SECOND)])).await;
                mount_first_gone(server).await;
            });
        },
        &DeployRequest::delete(FIRST).with_state(TenantState::of(Version(7, 2, 2))),
    );
    assert!(outcome.is_ok());
    assert_eq!(listings_read(&requests), 0);
    assert!(!wrote(&requests));
}

/// A lost definition deployment state would not take created again is not
/// looked up: the request's refusal is the rule's failure, as it was.
#[test]
fn a_lost_definition_under_a_refusal_is_not_looked_up() {
    let request = updating(Version(7, 2, 2)).refusing_recreate(
        opentide_connectors::connector::DeployFailure::new("deployment_state_ignored", "nope"),
    );
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_listing(server, listing(&[tagged(SECOND)])).await;
                mount_validate(server, ok_verdict()).await;
                mount_first_gone(server).await;
            });
        },
        &request,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "deployment_state_ignored");
    assert_eq!(listings_read(&requests), 0);
    assert!(!wrote(&requests));
}

/// A request that is no adoption and names no marker (a hand-built one, an
/// SDK one) keeps the by-id answer: the definition gone is created again
/// (`graylog_definition_recreated`) and its new id recorded, with no lookup.
#[test]
fn a_request_that_names_no_marker_creates_a_lost_definition_again_unlooked() {
    let mut compiled = definition(Version(7, 2, 2));
    compiled
        .definition
        .insert("tags".into(), Json::Array(Vec::new()));
    let body = serde_json::to_vec(&compile::create_body(&compiled)).unwrap();
    let request = DeployRequest::new(FIRST, Operation::Update, body)
        .with_state(TenantState::of(Version(7, 2, 2)));
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_first_gone(server).await;
            });
        },
        &request,
    );
    let done = outcome.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(CREATED));
    let codes: Vec<&str> = done.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["graylog_definition_recreated"]);
    assert_eq!(listings_read(&requests), 0);
}

/// A marked DELETION of a definition Graylog no longer holds looks it up by
/// its marker (row 3b): the copy found is deleted in its place, with no
/// `rule_gone` (#4345); none found is done, deleting nothing.
#[test]
fn a_marked_deletion_of_a_lost_definition_deletes_the_marked_copy() {
    let request = DeployRequest::delete(FIRST)
        .marked(UUID, Vec::new())
        .with_state(TenantState::of(Version(7, 2, 2)));
    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_listing(server, listing(&[tagged(SECOND)])).await;
                mount_first_gone(server).await;
            });
        },
        &request,
    );
    let done = outcome.unwrap();
    assert_eq!(
        event_names(&done),
        ["graylog_rule_adopted", "graylog_definition_deleted"]
    );
    let deleted = requests.last().unwrap();
    assert_eq!(deleted.method.as_str(), "DELETE");
    assert_eq!(
        deleted.url.path(),
        format!("/api/events/definitions/{SECOND}")
    );

    let (outcome, requests) = deployed(
        |server, runtime| {
            runtime.block_on(async {
                mount_writes(server, SECOND).await;
                mount_listing(server, listing(&plain(0, 1))).await;
                mount_first_gone(server).await;
            });
        },
        &request,
    );
    assert!(outcome.unwrap().gone());
    assert_eq!(listings_read(&requests), 1);
    assert!(!wrote(&requests));
}

/// Two adopting deploys of one rule on one platform in a run: the second
/// finds the definition the first created in the run's listing, and creates
/// no second copy.
#[test]
fn a_definition_created_by_an_adoption_is_found_by_the_next() {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(version("7.2.2"))
            .mount(&server)
            .await;
        mount_listing(&server, listing(&plain(0, 1))).await;
        mount_writes(&server, CREATED).await;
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
    let request = adopting(UUID, Operation::Create, Version(7, 2, 2)).with_state(state);
    let first = runtime.block_on(platform.deploy(cx, &request)).unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(CREATED));
    let second = runtime.block_on(platform.deploy(cx, &request)).unwrap();
    assert_eq!(second.remote_id.as_deref(), Some(CREATED));
    assert_eq!(event_names(&second)[0], "graylog_rule_adopted");
    let requests = runtime.block_on(server.received_requests()).unwrap();
    let creates = requests
        .iter()
        .filter(|r| r.method.as_str() == "POST" && r.url.path() == "/api/events/definitions")
        .count();
    assert_eq!(creates, 1);
    assert_eq!(listings_read(&requests), 1);
}

/// A create that gets no answer names its marker, the next run's way to the
/// definition, and no longer asks for it to be deleted by hand.
#[test]
fn an_unconfirmed_create_says_the_next_run_adopts_by_the_marker() {
    for (version, marker) in [
        (Version(7, 2, 2), format!("the tag opentide.{UUID}")),
        (
            Version(7, 1, 9),
            format!("the description line `opentide: {UUID}`"),
        ),
        (
            Version(6, 3, 5),
            format!("the description line `opentide: {UUID}`"),
        ),
    ] {
        let mut compiled = definition(version);
        compiled.uuid = UUID.to_owned();
        let failure = opentide_connectors::graylog::create_unconfirmed(&compiled, "timed out");
        assert_eq!(failure.code, "graylog_create_unconfirmed");
        assert!(
            failure.reason.contains(&marker),
            "{version:?}: {}",
            failure.reason
        );
        assert!(
            failure
                .reason
                .contains("the next deploy finds it by that marker and adopts it"),
            "{}",
            failure.reason
        );
        assert!(!failure.reason.contains("delete it"), "{}", failure.reason);
        assert!(
            !failure.reason.contains(".opentide/states"),
            "{}",
            failure.reason
        );
        assert_eq!(failure.detail.as_deref(), Some("timed out"));
    }
}

/// The creates the stand-in received.
fn creates(requests: &[wiremock::Request]) -> usize {
    requests
        .iter()
        .filter(|r| r.method.as_str() == "POST" && r.url.path() == "/api/events/definitions")
        .count()
}

/// A definition this run created, then deleted by its id or found gone by
/// an update, is taken out of the run's listing: a later lookup by marker
/// finds no copy and creates the definition again, rather than adopt one
/// that is no longer there.
#[test]
fn a_definition_deleted_or_found_gone_is_not_adopted_later_in_the_run() {
    for operation in [Operation::Delete, Operation::Update] {
        let (runtime, server) = server();
        runtime.block_on(async {
            Mock::given(method("GET"))
                .and(path("/api/"))
                .respond_with(version("7.2.2"))
                .mount(&server)
                .await;
            if operation == Operation::Update {
                Mock::given(method("GET"))
                    .and(path(format!("/api/events/definitions/{CREATED}")))
                    .respond_with(ResponseTemplate::new(404).set_body_json(serde_json::json!({
                        "type": "ApiError",
                        "message": format!("Event definition <{CREATED}> doesn't exist"),
                    })))
                    .with_priority(1)
                    .mount(&server)
                    .await;
            }
            // The first create makes CREATED, any after it SECOND.
            for (priority, id, times) in [(1, CREATED, Some(1)), (2, SECOND, None)] {
                let mock = Mock::given(method("POST"))
                    .and(path("/api/events/definitions"))
                    .respond_with(
                        ResponseTemplate::new(201).set_body_json(serde_json::json!({"id": id})),
                    )
                    .with_priority(priority);
                match times {
                    Some(times) => mock.up_to_n_times(times),
                    None => mock,
                }
                .mount(&server)
                .await;
            }
            mount_listing(&server, listing(&plain(0, 1))).await;
            mount_writes(&server, CREATED).await;
            mount_writes(&server, SECOND).await;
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
        let create = adopting(UUID, Operation::Create, Version(7, 2, 2)).with_state(state.clone());
        let first = runtime.block_on(platform.deploy(cx, &create)).unwrap();
        assert_eq!(first.remote_id.as_deref(), Some(CREATED));
        let body = if operation == Operation::Delete {
            b"{}".to_vec()
        } else {
            serde_json::to_vec(&compile::create_body(&definition(Version(7, 2, 2)))).unwrap()
        };
        let by_id = DeployRequest::new(CREATED, operation, body)
            .marked(UUID, Vec::new())
            .with_state(state);
        let second = runtime.block_on(platform.deploy(cx, &by_id)).unwrap();
        if operation == Operation::Delete {
            let third = runtime.block_on(platform.deploy(cx, &create)).unwrap();
            assert!(
                !event_names(&third).contains(&"graylog_rule_adopted"),
                "{:?}",
                event_names(&third)
            );
        } else {
            assert!(
                !event_names(&second).contains(&"graylog_rule_adopted"),
                "{:?}",
                event_names(&second)
            );
            // The definition created again is the one copy a later lookup
            // finds: the gone one is not counted beside it.
            let third = runtime.block_on(platform.deploy(cx, &create)).unwrap();
            assert_eq!(third.remote_id.as_deref(), Some(SECOND));
            assert_eq!(event_names(&third)[0], "graylog_rule_adopted");
        }
        let requests = runtime.block_on(server.received_requests()).unwrap();
        assert_eq!(creates(&requests), 2, "{operation:?}");
    }
}

// --- retiring a staging copy -----------------------------------------------

const OTHER_UUID: &str = "00000000-0000-4000-8003-000000000061";

/// The path of the fixture definition.
fn definition_path() -> String {
    format!("/api/events/definitions/{DEFINITION_ID}")
}

/// The read of the fixture definition, holding `tags` and `description`.
fn read_of(tags: &[&str], description: &str) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(listed(DEFINITION_ID, tags, description))
}

/// What one retirement did, and the requests it sent.
type Retirement = (Result<Retired, DeployError>, Vec<String>);

/// Retires `request` on a tenant of `server_version` whose definition read
/// answers `read` and whose `DELETE` answers `delete`; `deletes` is how many
/// `DELETE`s it must send.
fn retire(
    server_version: &str,
    read: ResponseTemplate,
    delete: ResponseTemplate,
    deletes: u64,
    request: &StagedDelete,
) -> Retirement {
    let (runtime, server) = server();
    runtime.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(version(server_version))
            .mount(&server)
            .await;
        mount_read(&server, read).await;
        Mock::given(method("DELETE"))
            .and(path(definition_path()))
            .respond_with(delete)
            .expect(deletes)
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
    let retired = runtime.block_on(Graylog::new().retire_staged(cx, request));
    let requests = runtime.block_on(server.received_requests()).unwrap();
    runtime.block_on(server.verify());
    (retired, seen(&requests))
}

fn no_content() -> ResponseTemplate {
    ResponseTemplate::new(204)
}

fn staged() -> StagedDelete {
    StagedDelete::new(DEFINITION_ID, UUID)
}

/// The requests of a retirement that checked the marker and deleted.
fn read_checked_deleted() -> [String; 3] {
    [
        format!("GET {}", definition_path()),
        "GET /api/".to_owned(),
        format!("DELETE {}", definition_path()),
    ]
}

#[test]
fn a_staged_copy_that_carries_its_marker_is_deleted() {
    let tag = format!("opentide.{UUID}");
    let line = format!("A description.\n\nopentide: {UUID}");
    for (server_version, tags, description) in [
        ("7.2.0", vec![tag.as_str(), "other"], "A description."),
        ("7.1.0", vec![], line.as_str()),
        ("7.2.0", vec!["other"], line.as_str()),
    ] {
        let (retired, sent) = retire(
            server_version,
            read_of(&tags, description),
            no_content(),
            1,
            &staged(),
        );
        assert_eq!(retired.unwrap(), Retired::Deleted, "{server_version}");
        assert_eq!(sent, read_checked_deleted(), "{server_version}");
    }
}

#[test]
fn a_staged_copy_without_its_marker_is_left() {
    let own = format!("opentide.{UUID}");
    let other = format!("opentide.{OTHER_UUID}");
    let other_line = format!("opentide: {OTHER_UUID}");
    let tag_text = format!("the tag opentide.{UUID}");
    let line_text = format!("the description line `opentide: {UUID}`");
    for (server_version, tags, description, marker) in [
        ("7.2.0", vec!["opentide"], "Nothing.", &tag_text),
        (
            "7.2.0",
            vec![other.as_str()],
            other_line.as_str(),
            &tag_text,
        ),
        // Before 7.2 a tag is no marker.
        ("7.1.0", vec![own.as_str()], "Nothing.", &line_text),
    ] {
        let (retired, sent) = retire(
            server_version,
            read_of(&tags, description),
            no_content(),
            0,
            &staged(),
        );
        assert_eq!(
            retired.unwrap(),
            Retired::Left(format!(
                "Graylog definition {DEFINITION_ID} does not carry the marker of its rule, {marker}"
            ))
        );
        assert_eq!(sent, read_checked_deleted()[..2]);
    }
}

#[test]
fn a_staged_copy_graylog_does_not_have_is_gone_and_not_deleted() {
    for request in [staged(), StagedDelete::displaced(DEFINITION_ID, UUID)] {
        let (retired, sent) = retire("7.2.0", gone(), no_content(), 0, &request);
        assert_eq!(retired.unwrap(), Retired::Gone);
        assert_eq!(sent, [format!("GET {}", definition_path())]);
    }
}

#[test]
fn a_staged_copy_whose_read_fails_is_not_deleted() {
    for (status, body, code) in [
        (
            404,
            serde_json::json!({"message": "HTTP 404 Not Found"}),
            "graylog_request_failed",
        ),
        (
            500,
            serde_json::json!({
                "message": format!("Event definition <{DEFINITION_ID}> doesn't exist"),
            }),
            "graylog_request_failed",
        ),
        (
            403,
            serde_json::json!({"message": "Not authorized"}),
            "graylog_forbidden",
        ),
        // A `2xx` that is not the definition asked for.
        (200, serde_json::json!({}), "graylog_request_failed"),
        (200, listed(FIRST, &[], ""), "graylog_request_failed"),
    ] {
        for request in [staged(), StagedDelete::displaced(DEFINITION_ID, UUID)] {
            let (retired, sent) = retire(
                "7.2.0",
                ResponseTemplate::new(status).set_body_json(body.clone()),
                no_content(),
                0,
                &request,
            );
            let error = retired.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule, "{status} {body}");
            assert_eq!(error.failure.code, code, "{status} {body}");
            assert_eq!(error.failure.status, Some(status), "{body}");
            assert_eq!(sent, [format!("GET {}", definition_path())], "{body}");
        }
    }
    let (retired, _) = retire(
        "7.2.0",
        ResponseTemplate::new(200).set_body_string("<html>"),
        no_content(),
        0,
        &staged(),
    );
    let error = retired.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "graylog_request_failed");
}

#[test]
fn a_displaced_copy_is_deleted_without_the_marker() {
    let (retired, sent) = retire(
        "7.2.0",
        read_of(&[], "Nothing."),
        no_content(),
        1,
        &StagedDelete::displaced(DEFINITION_ID, UUID),
    );
    assert_eq!(retired.unwrap(), Retired::Deleted);
    assert_eq!(
        sent,
        [
            format!("GET {}", definition_path()),
            format!("DELETE {}", definition_path())
        ]
    );
}

#[test]
fn a_refused_staging_delete_is_the_rules_failure_unless_the_copy_is_gone() {
    let tag = format!("opentide.{UUID}");
    let (retired, sent) = retire("7.2.0", read_of(&[&tag], ""), gone(), 1, &staged());
    assert_eq!(retired.unwrap(), Retired::Gone);
    assert_eq!(sent, read_checked_deleted());
    for (status, message, code) in [
        (404, "HTTP 404 Not Found", "graylog_request_failed"),
        (500, "Internal error", "graylog_request_failed"),
        (400, "the definition is in use", "graylog_definition_in_use"),
        // A refusal of one definition (a stream permission): never gone,
        // and the entry is kept.
        (403, "Not authorized to delete", "graylog_forbidden"),
    ] {
        let (retired, sent) = retire(
            "7.2.0",
            read_of(&[&tag], ""),
            ResponseTemplate::new(status).set_body_json(serde_json::json!({"message": message})),
            1,
            &staged(),
        );
        let error = retired.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status}");
        assert_eq!(error.failure.code, code, "{status}");
        assert_eq!(error.failure.status, Some(status));
        assert_eq!(sent, read_checked_deleted(), "{status}");
    }
}

/// The caller compares ids as exact strings, so no variant of an id is
/// normalised into one Graylog knows: each is left with nothing sent.
#[test]
fn a_staged_id_not_in_graylogs_own_form_is_left_with_nothing_sent() {
    for id in [
        String::new(),
        format!(" {DEFINITION_ID}"),
        format!("{DEFINITION_ID} "),
        format!("{DEFINITION_ID}\n"),
        DEFINITION_ID.to_uppercase(),
        format!("{DEFINITION_ID},{DEFINITION_ID}"),
        DEFINITION_ID.chars().skip(1).collect(),
        format!("{DEFINITION_ID}1"),
        DEFINITION_ID.replace('1', "g"),
        "../../system/users/admin".to_owned(),
    ] {
        for request in [
            StagedDelete::new(id.clone(), UUID),
            StagedDelete::displaced(id.clone(), UUID),
        ] {
            let (runtime, server) = server();
            runtime.block_on(async {
                for verb in ["GET", "DELETE"] {
                    Mock::given(method(verb))
                        .respond_with(no_content())
                        .expect(0)
                        .mount(&server)
                        .await;
                }
            });
            let (tenant, http) = tenant(&server.uri());
            let cancel = CancellationToken::new();
            let cx = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            let retired = runtime
                .block_on(Graylog::new().retire_staged(cx, &request))
                .unwrap();
            assert_eq!(
                retired,
                Retired::Left(format!(
                    "{id:?} is not a Graylog definition id (24 lower-case hex digits)"
                ))
            );
            runtime.block_on(server.verify());
        }
    }
}

/// A definition of another scope (Graylog's own) is never deleted, marked or
/// displaced; one that names the default scope is.
#[test]
fn a_staged_copy_of_another_scope_is_left() {
    let held = |scope: &str| {
        ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "id": DEFINITION_ID,
            "tags": [format!("opentide.{UUID}")],
            "_scope": scope,
        }))
    };
    for request in [staged(), StagedDelete::displaced(DEFINITION_ID, UUID)] {
        let (retired, sent) = retire("7.2.0", held("ILLUMINATE"), no_content(), 0, &request);
        assert_eq!(
            retired.unwrap(),
            Retired::Left(format!(
                "Graylog definition {DEFINITION_ID} is of scope ILLUMINATE, not the DEFAULT \
                 scope opentide writes"
            ))
        );
        assert_eq!(sent, [format!("GET {}", definition_path())]);
        let (retired, _) = retire("7.2.0", held("DEFAULT"), no_content(), 1, &request);
        assert_eq!(retired.unwrap(), Retired::Deleted);
    }
}

#[test]
fn a_refused_token_on_a_staging_retire_stops_the_tenant() {
    let refused = ResponseTemplate::new(401);
    let tag = format!("opentide.{UUID}");
    for (read, delete, deletes) in [
        (refused.clone(), no_content(), 0),
        (read_of(&[&tag], ""), refused, 1),
    ] {
        let (retired, _) = retire("7.2.0", read, delete, deletes, &staged());
        let error = retired.unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant);
        assert_eq!(error.failure.code, "graylog_tenant_unauthorized");
    }
    // A version that cannot be read deletes nothing.
    let (retired, _) = retire("6.2.0", read_of(&[&tag], ""), no_content(), 0, &staged());
    let error = retired.unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "graylog_version_unsupported");
}

/// A definition deleted, or found gone once the server is listed again, is not
/// adopted later in the run; one whose `DELETE` was refused is still counted.
#[test]
fn a_retired_definition_is_not_adopted_later_in_the_run() {
    for (read_is_gone, delete) in [(false, 204), (true, 204), (false, 500)] {
        let (runtime, server) = server();
        runtime.block_on(async {
            Mock::given(method("GET"))
                .and(path("/api/"))
                .respond_with(version("7.2.2"))
                .mount(&server)
                .await;
            Mock::given(method("GET"))
                .and(path(LISTING))
                .and(query_param("page", "1"))
                .and(wiremock::matchers::query_param_is_missing("query"))
                .respond_with(listing(&[tagged(DEFINITION_ID), tagged(FIRST)]))
                .up_to_n_times(1)
                .mount(&server)
                .await;
            mount_listing(&server, listing(&[tagged(FIRST)])).await;
            let read = if read_is_gone {
                gone()
            } else {
                read_of(&[&format!("opentide.{UUID}")], "")
            };
            mount_read(&server, read).await;
            Mock::given(method("DELETE"))
                .and(path(definition_path()))
                .respond_with(ResponseTemplate::new(delete))
                .mount(&server)
                .await;
            mount_writes(&server, FIRST).await;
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
        let adopt = adopting(UUID, Operation::Create, Version(7, 2, 2)).with_state(state);
        // Two marked definitions fill the run's listing.
        let duplicated = runtime.block_on(platform.deploy(cx, &adopt)).unwrap_err();
        assert_eq!(duplicated.failure.code, "graylog_rule_duplicated");
        let retired = runtime.block_on(platform.retire_staged(cx, &staged()));
        if delete == 500 {
            assert_eq!(retired.unwrap_err().scope, DeployScope::Rule);
            let still = runtime.block_on(platform.deploy(cx, &adopt)).unwrap_err();
            assert_eq!(still.failure.code, "graylog_rule_duplicated");
        } else {
            let expected = if read_is_gone {
                Retired::Gone
            } else {
                Retired::Deleted
            };
            assert_eq!(retired.unwrap(), expected);
            let adopted = runtime.block_on(platform.deploy(cx, &adopt)).unwrap();
            assert_eq!(adopted.remote_id.as_deref(), Some(FIRST));
        }
        let requests = runtime.block_on(server.received_requests()).unwrap();
        // One found gone has the server listed again (#4724).
        assert_eq!(listings_read(&requests), 1 + usize::from(read_is_gone));
    }
}

/// A setting the block stopped sending is cleared: the update is a `PUT` of
/// the compiled definition and its id, which replaces the definition, so
/// nothing the tenant held beside it is sent back.
#[test]
fn an_update_replaces_the_definition_and_sends_back_nothing_it_held() {
    let (runtime, server) = server();
    runtime.block_on(async {
        mount_validate(&server, ok_verdict()).await;
        let held = serde_json::json!({
            "id": DEFINITION_ID,
            "_scope": "DEFAULT",
            "console_only": "set in the console",
        });
        mount_read(&server, ResponseTemplate::new(200).set_body_json(held)).await;
        Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{DEFINITION_ID}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let rule = step(
        Action::Update(DEFINITION_ID.to_owned()),
        false,
        Version(7, 2, 0),
    );
    let outcome = deploy(&runtime, &server, &rule).unwrap();
    assert!(outcome.failure.is_none(), "{:?}", outcome.failure);
    let requests = runtime.block_on(server.received_requests()).unwrap();
    let put = requests
        .iter()
        .find(|request| request.method.as_str() == "PUT")
        .unwrap();
    let sent: serde_json::Value = serde_json::from_slice(&put.body).unwrap();
    let mut wanted: serde_json::Value =
        serde_json::from_str(&Json::Object(rule.compiled.definition.clone()).to_compact()).unwrap();
    wanted["id"] = DEFINITION_ID.into();
    assert_eq!(sent, wanted);
    assert_eq!(sent.get("console_only"), None);
}

// ---------------------------------------------------------------------------
// The recordings (`tests/cassettes/graylog/`, `client.py` beside them).
// ---------------------------------------------------------------------------

/// The query `client.py` records, the one its live check warns of and the one
/// Graylog refuses.
const RECORDED_QUERY: &str = r"EventID:1 AND image_lc:/.*\\powershell\.exe/";
const RECORDED_WARNING_QUERY: &str = "EventID:1 AND unknown_field:x";
const RECORDED_BROKEN_QUERY: &str = "EventID:1 AND (";
/// The title `client.py` gives its definitions.
const TITLE: &str = "Office application spawns obfuscated PowerShell";
/// The two tenants of the scenarios. The second stands for Graylog 6.3, but its
/// recording answers 7.2.2 (the recorder sent the stand-in its own address as
/// `Host`), so no 6.3 body shape is in these cassettes.
const RECORDED_TENANTS: [(&str, &str); 2] = [
    ("graylog-prod", "graylog-tenant.invalid"),
    ("graylog-old", "graylog-63.invalid"),
];
/// The ids the stand-in refuses, by the failure they stand for.
const MISSING_ID: &str = "65f1c0de2a3b4c5d6e7f0000";
const IMMUTABLE_ID: &str = "65f1c0de2a3b4c5d6e7ff0ff";
const IN_USE_ID: &str = "65f1c0de2a3b4c5d6einuse";

/// The recording of `scenario`, with the one header the connector adds to it:
/// `Content-Type: application/json` on a request with no body. The Python
/// client sent it with a body only, the connector on every request.
/// graylog-1.0 names it for bodies, and a `GET` or `DELETE` has none for it to
/// describe, so Graylog reads both alike. Everything else is as recorded.
fn recording(scenario: &str) -> Cassette {
    let cassette = cassette_support::cassette(scenario);
    let mut interactions = cassette.interactions;
    for request in interactions.iter_mut().map(|one| &mut one.request) {
        if request.body.bytes().is_empty() {
            request
                .headers
                .push(("content-type".to_owned(), "application/json".to_owned()));
            request.headers.sort();
        }
    }
    Cassette::new(&cassette.scenario, cassette.recorded_from, interactions)
}

fn replayed(scenario: &str) -> cassette_support::Replay {
    cassette_support::replay_cassette(recording(scenario), &[(TOKEN, SECRET)])
}

/// The tenant `client.py` sets up as `name` on `host`.
fn recorded_tenant(
    replay: &cassette_support::Replay,
    name: &str,
    host: &str,
) -> (Tenant, HttpClient) {
    cassette_support::tenant(
        replay,
        "graylog",
        name,
        &format!(
            r#"
ssl = true
url = "https://{host}/"
token = "${TOKEN}"
streams = ["sysmon"]

[stream_ids]
sysmon = "{STREAM_ID}"
"#
        ),
        &http_defaults(),
    )
}

/// The event definition `client.py`'s `definition()` sends, titled `title`, for
/// a tenant of `version`.
fn recorded_definition(title: &str, version: Version) -> CompiledDefinition {
    let definition = serde_json::json!({
        "_scope": "DEFAULT",
        "title": title,
        "description": "An Office application started PowerShell with an encoded command.",
        "priority": 3,
        "alert": true,
        "tags": ["opentide", "managed-by-opentide"],
        "tactics_techniques": ["T1059.001", "TA0002"],
        "config": {
            "type": "aggregation-v1",
            "query": RECORDED_QUERY,
            "query_parameters": [],
            "filters": [],
            "streams": [STREAM_ID],
            "stream_categories": [],
            "group_by": ["source"],
            "series": [{"id": "count-", "type": "count"}],
            "conditions": {"expression": {
                "expr": ">=",
                "left": {"expr": "number-ref", "ref": "count-"},
                "right": {"expr": "number", "value": 3},
            }},
            "search_within_ms": 900_000,
            "execute_every_ms": 300_000,
            "use_cron_scheduling": false,
        },
        "field_spec": {},
        "key_spec": [],
        "notification_settings": {"grace_period_ms": 0, "backlog_size": 0},
        "notifications": [{"notification_id": NOTIFICATION_ID}],
    });
    let Json::Object(definition) = cassette_support::json(&definition.to_string()) else {
        panic!("a definition is an object")
    };
    CompiledDefinition {
        uuid: "00000000-0000-4000-8003-000000000060".to_owned(),
        title: title.to_owned(),
        version,
        definition,
        warnings: Vec::new(),
        unresolved: Vec::new(),
    }
}

/// The verdict on `compiled` with its query replaced by `query`.
async fn verdict_on(client: &Client<'_>, compiled: &CompiledDefinition, query: &str) -> Verdict {
    let mut body = compile::validate_body(compiled);
    *body.get_mut("query").unwrap() = Json::Str(query.to_owned());
    client.validate_query(&body, None).await.unwrap().unwrap()
}

/// The client's calls, as `client.py deploy` makes them. The recording drives
/// the client alone: the deployer's reads before a write (of the definition and
/// its notifications) are not in it, and the tests above hold them.
#[test]
fn graylog_deploy_calls_send_the_recorded_requests() {
    let replay = replayed("graylog/deploy");
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let cancel = CancellationToken::new();
    let tenants = RECORDED_TENANTS.map(|(name, host)| recorded_tenant(&replay, name, host));
    let clients = tenants.each_ref().map(|(tenant, http)| {
        Client::new(TenantContext {
            tenant,
            http,
            cancel: &cancel,
        })
    });
    runtime.block_on(async {
        for client in &clients {
            let version = client.version().await.unwrap().unwrap();
            assert_eq!(version, Version(7, 2, 2));
            let compiled = recorded_definition(TITLE, version);
            let verdict = verdict_on(client, &compiled, RECORDED_QUERY).await;
            assert_eq!(verdict, Verdict::default());
            let created = client
                .create(&compile::create_body(&compiled))
                .await
                .unwrap()
                .unwrap()
                .unwrap();
            assert_eq!(created.id.as_deref(), Some(DEFINITION_ID));
            let body = compile::update_body(&compiled, DEFINITION_ID);
            for enabled in [true, false] {
                let updated = client.update(DEFINITION_ID, &body, enabled).await.unwrap();
                assert_eq!(updated, Ok(()));
            }
            assert_eq!(client.delete(permit(DEFINITION_ID)).await.unwrap(), Ok(()));
        }

        // The failure table, on the 7.2 tenant.
        let client = &clients[0];
        let titled = |title: &str| recorded_definition(title, Version(7, 2, 2));
        // A page with 200: nothing says what was saved.
        let unconfirmed = client
            .create(&compile::create_body(&titled("Unconfirmed create")))
            .await
            .unwrap();
        assert_eq!(unconfirmed, Ok(None));
        let refused = client
            .create(&compile::create_body(&titled("Refused create")))
            .await
            .unwrap()
            .unwrap_err();
        assert_eq!(
            (refused.status, refused.code()),
            (400, "graylog_definition_invalid")
        );
        assert_eq!(
            refused.detail(),
            "Validation failed | config.query: Query is not valid"
        );
        for (id, title, status, code) in [
            (
                MISSING_ID,
                "Missing definition",
                404,
                "graylog_request_failed",
            ),
            (
                IMMUTABLE_ID,
                "Immutable definition",
                400,
                "graylog_definition_immutable",
            ),
        ] {
            let body = compile::update_body(&titled(title), id);
            let error = client.update(id, &body, true).await.unwrap().unwrap_err();
            assert_eq!((error.status, error.code()), (status, code), "{title}");
        }
        let in_use = client.delete(permit(IN_USE_ID)).await.unwrap().unwrap_err();
        assert_eq!(
            (in_use.status, in_use.code()),
            (409, "graylog_definition_in_use")
        );
        let broken = verdict_on(client, &titled(TITLE), RECORDED_BROKEN_QUERY).await;
        assert_eq!(
            broken.errors,
            ["Cannot parse query: incomplete query, expected `)` (line 1, column 15)"]
        );
    });
    assert_eq!(replay.proxy.verify(), Vec::new());
}

#[test]
fn graylog_query_sends_the_recorded_requests() {
    let replay = replayed("graylog/query");
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let cancel = CancellationToken::new();
    let connector = Graylog::new();
    for (name, host) in RECORDED_TENANTS {
        let (tenant, http) = recorded_tenant(&replay, name, host);
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let mut request = QueryRequest::new(RECORDED_QUERY, "lucene", recorded_window());
        request.limit = 1;
        let outcome = runtime.block_on(connector.run(cx, &request)).unwrap();
        assert_eq!(
            outcome
                .columns
                .iter()
                .map(|column| column.name.as_str())
                .collect::<Vec<_>>(),
            ["timestamp", "source", "message", "EventID"]
        );
        assert_eq!(
            cassette_support::rows(&outcome.rows),
            cassette_support::json(
                r#"[{"timestamp": "2026-10-26T09:00:00.000Z", "source": "ws-01",
                     "message": "powershell.exe -enc ZQBj", "EventID": "1"}]"#
            )
        );
        assert!(outcome.truncated);
        assert_eq!(outcome.language.as_deref(), Some("lucene"));
    }
    assert_eq!(replay.proxy.verify(), Vec::new());
}

#[test]
fn graylog_validate_sends_the_recorded_requests() {
    let replay = replayed("graylog/validate");
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let cancel = CancellationToken::new();
    let (tenant, http) = recorded_tenant(&replay, "graylog-prod", "graylog-tenant.invalid");
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let connector = Graylog::new();
    let check = |query: &str| {
        let mut request = QueryRequest::new(query, "lucene", recorded_window());
        request.limit = 1;
        runtime.block_on(connector.validate(cx, &request))
    };
    let accepted = check(RECORDED_QUERY).unwrap();
    assert!(accepted.errors.is_empty() && accepted.warnings.is_empty());
    assert_eq!(
        check(RECORDED_WARNING_QUERY).unwrap().warnings,
        ["graylog_unknown_field: Unknown field: Unknown field: unknown_field (line 1, column 0)"]
    );
    match check(RECORDED_BROKEN_QUERY) {
        Err(ConnectorError::Refused { detail, .. }) => assert_eq!(
            detail.as_deref(),
            Some("Cannot parse query: incomplete query, expected `)` (line 1, column 15)")
        ),
        other => panic!("{other:?}"),
    }
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// A listed definition whose marker's member is there in another shape can't
/// be told from the rule's own copy: the lookup fails, nothing is created.
#[test]
fn a_listed_marker_member_of_another_type_fails_the_lookup_and_creates_nothing() {
    let odd = [
        serde_json::json!({"id": FIRST, "tags": [], "description": {"text": "x"}}),
        serde_json::json!({"id": FIRST, "tags": format!("opentide.{UUID}"), "description": ""}),
        serde_json::json!({"id": FIRST, "tags": [{"name": "x"}], "description": ""}),
        serde_json::json!({"id": 7, "tags": [], "description": format!("opentide: {UUID}")}),
    ];
    for definition in odd {
        let request = adopting(UUID, Operation::Create, Version(7, 2, 2));
        let (outcome, requests) = deployed_to(std::slice::from_ref(&definition), &request);
        assert!(!wrote(&requests), "{definition}: {:?}", seen(&requests));
        let failed = outcome.unwrap_err();
        assert_eq!(failed.failure.code, "graylog_rule_lookup_failed");
    }
}
