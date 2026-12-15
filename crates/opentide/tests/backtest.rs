//! `backtest`: a backtest through a `Connection`, on wiremock stand-in
//! tenants. Nothing leaves the machine: every connection is given its
//! environment, so no proxy of the process's applies.

#![cfg(feature = "connectors")]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a stand-in that does not start is a failure"
)]

use opentide::backtest::{BacktestOptions, BacktestWindow, Rule};
use opentide::connectors::{
    ConnectOptions, Connection, DeployRequest, Operation, TenantConfig, Timestamp,
};
use wiremock::matchers::{header, method, path_regex};
use wiremock::{Mock, MockServer, ResponseTemplate};

const SENTINEL_ONE_RULE: &str = "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
    schema: rule::1.1\nconfigurations:\n  sentinel_one:\n    status: RELEASE\n    name: Example\n    \
    severity: HIGH\n    condition:\n      type: Single Event\n      single_event:\n        \
    query: event.type = \"Process Creation\"\n";

fn now() -> Timestamp {
    "2026-12-14T05:00:00Z".parse().unwrap()
}

fn options() -> BacktestOptions {
    BacktestOptions::default()
        .window(BacktestWindow::Days(3))
        .now(now())
}

fn connect(env: &[(&str, &str)]) -> ConnectOptions {
    ConnectOptions::default().environment(env.iter().copied())
}

fn tenant(url: &str) -> TenantConfig {
    TenantConfig::new(
        "sentinel_one",
        "soc",
        [
            ("url", url),
            ("api_token", "$S1_WRITE"),
            ("account_id", "42"),
        ],
    )
    .with_backtest([("api_token", "$S1_READ")])
}

/// A console answering every PowerQuery with one timed row, but only to the
/// token `ApiToken {token}`: any other gets no mock, and so a 404.
async fn console(token: &str) -> MockServer {
    let server = MockServer::start().await;
    let body = serde_json::json!({"data": {
        "status": "FINISHED", "progress": 100, "queryId": "q-1",
        "columns": [{"name": "event.time"}, {"name": "endpoint.name"}],
        "data": [[1_797_069_600_000_i64, "ws-1"]],
    }});
    Mock::given(method("POST"))
        .and(path_regex("/dv/events/pq$"))
        .and(header(
            "Authorization",
            format!("ApiToken {token}").as_str(),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(body))
        .mount(&server)
        .await;
    server
}

#[tokio::test]
async fn a_tenant_with_a_backtest_table_is_measured_with_its_read_only_token() {
    let server = console("read-token").await;
    let connection = Connection::open(
        &tenant(&server.uri()),
        &connect(&[("S1_WRITE", "write-token"), ("S1_READ", "read-token")]),
    )
    .unwrap();
    let rule = Rule::from_yaml(SENTINEL_ONE_RULE).unwrap();
    let result = connection.backtest(&rule, &options()).await.unwrap();
    assert_eq!(result.alerts(), 1);
    // Every request carried the read-only token (the mock answers no other).
    let seen = server.received_requests().await.unwrap();
    assert!(!seen.is_empty());
    for request in seen {
        assert_eq!(
            request
                .headers
                .get("authorization")
                .unwrap()
                .to_str()
                .unwrap(),
            "ApiToken read-token"
        );
    }
}

#[tokio::test]
async fn the_same_tenant_opens_with_only_the_read_only_variable_set() {
    let server = console("read-token").await;
    let connection = Connection::open(
        &tenant(&server.uri()),
        &connect(&[("S1_READ", "read-token")]),
    )
    .unwrap();
    let rule = Rule::from_yaml(SENTINEL_ONE_RULE).unwrap();
    assert_eq!(
        connection
            .backtest(&rule, &options())
            .await
            .unwrap()
            .alerts(),
        1
    );
    // What needs the `setup`'s credential names it, and sends nothing more.
    let before = server.received_requests().await.unwrap().len();
    let request = opentide::connectors::QueryRequest::new(
        "x",
        "s1ql",
        opentide::connectors::TimeWindow::check(now()),
    );
    let error = connection.query(&request).await.unwrap_err();
    assert_eq!(error.code(), "credential_unset");
    assert!(error.to_string().contains("S1_WRITE"), "{error}");
    assert_eq!(server.received_requests().await.unwrap().len(), before);
}

#[tokio::test]
async fn a_tenant_with_no_table_still_needs_its_setup_credential_to_open() {
    let server = console("write-token").await;
    let bare = TenantConfig::new(
        "sentinel_one",
        "soc",
        [
            ("url", server.uri().as_str()),
            ("api_token", "$S1_WRITE"),
            ("account_id", "42"),
        ],
    );
    let error = Connection::open(&bare, &connect(&[("S1_READ", "read-token")])).unwrap_err();
    assert_eq!(error.code(), "credential_unset");
    // With it, the setup's credential backtests.
    let connection = Connection::open(&bare, &connect(&[("S1_WRITE", "write-token")])).unwrap();
    let rule = Rule::from_yaml(SENTINEL_ONE_RULE).unwrap();
    assert_eq!(
        connection
            .backtest(&rule, &options())
            .await
            .unwrap()
            .alerts(),
        1
    );
}

#[tokio::test]
async fn a_bound_the_command_refuses_sends_nothing() {
    let server = console("read-token").await;
    let connection = Connection::open(
        &tenant(&server.uri()),
        &connect(&[("S1_READ", "read-token")]),
    )
    .unwrap();
    let rule = Rule::from_yaml(SENTINEL_ONE_RULE).unwrap();
    let mut zero = options();
    zero.max_queries_per_rule = 0;
    let mut no_phases = options();
    no_phases.phases = 0;
    for refused in [zero, no_phases] {
        let error = connection.backtest(&rule, &refused).await.unwrap_err();
        assert_eq!(error.code(), "usage_invalid_value");
    }
    assert!(server.received_requests().await.unwrap().is_empty());
}

const ELASTIC_RULE: &str = "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
    schema: rule::1.1\nconfigurations:\n  elastic:\n    status: RELEASE\n    name: Example\n    \
    type: query\n    language: kuery\n    query: process.name:cmd.exe\n    severity: low\n    \
    risk_score: 21\n    interval: 5m\n    from: now-6m\n    index: [\"logs-*\"]\n";

fn elastic_tenant(url: &str, table: bool) -> TenantConfig {
    let tenant = TenantConfig::new(
        "elastic",
        "siem",
        [
            ("url", url),
            ("elasticsearch_url", url),
            ("api_key", "$ELASTIC_WRITE"),
            ("ssl", "true"),
        ],
    );
    if table {
        tenant.with_backtest([("api_key", "$ELASTIC_READ")])
    } else {
        tenant
    }
}

fn previews(requests: Vec<wiremock::Request>) -> usize {
    requests
        .iter()
        .filter(|request| request.url.path().contains("rules/preview"))
        .count()
}

/// A `[tenants.backtest]` credential is not assumed read-only (spec 1.9):
/// Elastic's preview is tried with it, as with the setup's, and it is the
/// table's key that signs the request.
#[tokio::test]
async fn a_backtest_table_credential_is_tried_on_elastics_preview() {
    let server = MockServer::start().await;
    Mock::given(method("POST"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "hits": {"hits": [], "total": {"value": 0}}, "aggregations": {}
        })))
        .mount(&server)
        .await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
        .mount(&server)
        .await;
    let url = server.uri();
    let rule = Rule::from_yaml(ELASTIC_RULE).unwrap();
    let compiled = options().compiled("{\"name\": \"Example\", \"type\": \"query\"}");
    let env = connect(&[("ELASTIC_WRITE", "w"), ("ELASTIC_READ", "r")]);

    let table = Connection::open(&elastic_tenant(&url, true), &env).unwrap();
    let _ = table.backtest(&rule, &compiled).await;
    let received = server.received_requests().await.unwrap();
    let previewed: Vec<_> = received
        .iter()
        .filter(|request| request.url.path().contains("rules/preview"))
        .collect();
    assert!(!previewed.is_empty(), "the preview was not tried");
    assert!(
        previewed.iter().all(|request| {
            request
                .headers
                .get("authorization")
                .is_some_and(|value| value.to_str().unwrap_or_default() == "ApiKey r")
        }),
        "the preview was not signed with the table's key"
    );

    // Without a table the setup's credential previews the same rule.
    server.reset().await;
    Mock::given(method("POST"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
        .mount(&server)
        .await;
    let setup = Connection::open(&elastic_tenant(&url, false), &env).unwrap();
    let _ = setup.backtest(&rule, &compiled).await;
    assert!(previews(server.received_requests().await.unwrap()) >= 1);
}

/// A preview the tenant refuses for privilege (`403`) of a rule that has no
/// replay (Kibana KQL) is `operation_unsupported` with the reason, never a
/// tenant that refused a query; a `401` is a credential the tenant does not
/// accept (spec 1.9).
#[tokio::test]
async fn a_forbidden_preview_of_a_kql_rule_is_unsupported_and_a_401_is_authentication() {
    let rule = Rule::from_yaml(ELASTIC_RULE).unwrap();
    let compiled = options().compiled("{\"name\": \"Example\", \"type\": \"query\"}");
    let env = connect(&[("ELASTIC_WRITE", "w"), ("ELASTIC_READ", "r")]);
    for (status, code) in [
        (403, "operation_unsupported"),
        (401, "authentication_failed"),
    ] {
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path_regex("rules/preview$"))
            .respond_with(
                ResponseTemplate::new(status)
                    .set_body_json(serde_json::json!({"statusCode": status, "message": "no"})),
            )
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "hits": {"hits": [], "total": {"value": 0}}, "aggregations": {}
            })))
            .mount(&server)
            .await;
        let connection = Connection::open(&elastic_tenant(&server.uri(), true), &env).unwrap();
        let error = connection.backtest(&rule, &compiled).await.unwrap_err();
        assert_eq!(error.code(), code, "{status}: {error}");
        if status == 403 {
            assert!(
                error.to_string().contains("has no replay"),
                "the reason is not said: {error}"
            );
        }
        assert!(previews(server.received_requests().await.unwrap()) >= 1);
    }
}

/// A connection opened for a backtest alone holds the read-only credential
/// and nothing that writes: a deploy of every kind names the setup's
/// variable, sends nothing, and the secret is in no header and no `Debug`.
#[tokio::test]
async fn a_deploy_on_a_connection_opened_for_a_backtest_alone_is_refused() {
    let server = console("read-token").await;
    let tenant = tenant(&server.uri());
    let connection =
        Connection::open(&tenant, &connect(&[("S1_READ", "secret-read-token")])).unwrap();
    for operation in [Operation::Create, Operation::Update, Operation::Delete] {
        let request = DeployRequest::new("rule-1", operation, b"{}".to_vec());
        let error = connection.deploy(&request).await.unwrap_err();
        assert_eq!(error.code(), "credential_unset", "{operation:?}");
        assert!(error.to_string().contains("S1_WRITE"), "{error}");
        assert!(!error.to_string().contains("secret-read-token"));
    }
    assert!(server.received_requests().await.unwrap().is_empty());
    for text in [format!("{connection:?}"), format!("{tenant:?}")] {
        assert!(!text.contains("secret-read-token"), "{text}");
    }
}

#[tokio::test]
async fn native_jobs_set_in_code_is_a_boolean_the_table_accepts_and_a_string_is_not() {
    let datadog = || {
        TenantConfig::new(
            "datadog",
            "prod",
            [("api_key", "$DD_W"), ("app_key", "$DD_WA")],
        )
        .with_backtest([("api_key", "$DD_R"), ("app_key", "$DD_RA")])
    };
    let env = connect(&[("DD_R", "r"), ("DD_RA", "ra")]);
    Connection::open(&datadog().with_native_jobs(true), &env).unwrap();
    Connection::open(&datadog().with_native_jobs(false), &env).unwrap();
    let as_text = TenantConfig::new(
        "datadog",
        "prod",
        [("api_key", "$DD_W"), ("app_key", "$DD_WA")],
    )
    .with_backtest([
        ("api_key", "$DD_R"),
        ("app_key", "$DD_RA"),
        ("native_jobs", "true"),
    ]);
    // A text `true` is refused when the table is used, naming the key.
    let connection = Connection::open(&as_text, &env).unwrap();
    let rule = Rule::from_yaml(SENTINEL_ONE_RULE).unwrap();
    let error = connection.backtest(&rule, &options()).await.unwrap_err();
    assert!(error.to_string().contains("native_jobs"), "{error}");
}
