//! An aborted backtest cleans up before it settles (#3783): on a Datadog
//! tenant that allows its historical job, cancelling the call (the per-call
//! [`BacktestCancel`], what the SDKs' abort signal and a cancelled task fire)
//! sends the job's cancel and delete **before** the call settles with
//! `interrupted`; a delete the tenant refuses is named on the error
//! ([`Error::Backtest`]), never left silently.

#![cfg(feature = "connectors")]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a stand-in that does not start is a failure"
)]

use std::time::Duration;

use opentide::Error;
use opentide::backtest::{BacktestCancel, BacktestOptions, BacktestWindow, Rule};
use opentide::connectors::{ConnectOptions, Connection, TenantConfig, Timestamp};
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

const INDEXES: &str = "/api/v1/logs/config/indexes";
const JOBS: &str = "/api/v2/siem-historical-detections/jobs";
const JOB: &str = "/api/v2/siem-historical-detections/jobs/job-1";
const CANCEL: &str = "/api/v2/siem-historical-detections/jobs/job-1/cancel";

const RULE: &str = "name: Impossible logins\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
    schema: rule::1.1\nconfigurations:\n  datadog:\n    schema: platform::datadog::1.0\n    \
    status: PRODUCTION\n    queries:\n      - query: \"source:okta\"\n        group_by: [\"@usr.name\"]\n    \
    detection:\n      window: 5m\n    cases:\n      - condition: \"a > 5\"\n        status: high\n";

fn now() -> Timestamp {
    "2026-12-04T01:00:00Z".parse().unwrap()
}

/// The body of a fixture of the connectors' Datadog job tests.
fn fixture(name: &str) -> serde_json::Value {
    let file = format!(
        "{}/../opentide-connectors/tests/fixtures/backtest/datadog_jobs/{name}.json",
        env!("CARGO_MANIFEST_DIR")
    );
    let whole: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    whole["body"].clone()
}

/// A tenant whose job runs until it is cancelled, and whose delete answers
/// `delete`.
async fn stand_in(delete: u16) -> MockServer {
    let server = MockServer::start().await;
    let on = |verb: &'static str, at: &'static str, answer: ResponseTemplate| {
        Mock::given(method(verb)).and(path(at)).respond_with(answer)
    };
    on(
        "GET",
        INDEXES,
        ResponseTemplate::new(200).set_body_json(fixture("indexes")),
    )
    .mount(&server)
    .await;
    on(
        "POST",
        JOBS,
        ResponseTemplate::new(201).set_body_json(fixture("job_created")),
    )
    .mount(&server)
    .await;
    on(
        "GET",
        JOB,
        ResponseTemplate::new(200)
            .set_body_json(fixture("job_running"))
            .set_delay(Duration::from_secs(8)),
    )
    .mount(&server)
    .await;
    on("PATCH", CANCEL, ResponseTemplate::new(204))
        .mount(&server)
        .await;
    on("DELETE", JOB, ResponseTemplate::new(delete))
        .mount(&server)
        .await;
    server
}

fn connection(url: &str) -> Connection {
    let tenant = TenantConfig::new(
        "datadog",
        "datadog-eu",
        [
            ("ssl", "true".to_owned()),
            ("site", "datadoghq.eu".to_owned()),
            ("api_key", "$DD_API_KEY".to_owned()),
            ("app_key", "$DD_APP_KEY".to_owned()),
            ("api_url", format!("{url}/")),
        ],
    )
    .with_native_jobs(true);
    Connection::open(
        &tenant,
        &ConnectOptions::default().environment([("DD_API_KEY", "api"), ("DD_APP_KEY", "app")]),
    )
    .unwrap()
}

fn options() -> BacktestOptions {
    BacktestOptions::default()
        .window(BacktestWindow::Days(3))
        .now(now())
        .compiled(
            serde_json::json!({
                "name": "Impossible logins", "type": "log_detection", "isEnabled": true,
                "message": "alert", "tags": [],
                "queries": [{ "query": "source:okta", "name": "a", "aggregation": "count",
                              "groupByFields": ["@usr.name"] }],
                "cases": [{ "name": "c", "status": "high", "condition": "a > 5",
                            "notifications": [] }],
                "options": { "evaluationWindow": 300, "keepAlive": 3600 },
                "groupSignalsBy": ["@usr.name"],
            })
            .to_string(),
        )
}

/// What the stand-in received, as `METHOD path`.
async fn received(server: &MockServer) -> Vec<String> {
    server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

/// Fires `cancel` once the job is being polled.
async fn cancel_on_poll(server: &MockServer, cancel: BacktestCancel) {
    let poll = format!("GET {JOB}");
    while !received(server).await.contains(&poll) {
        tokio::time::sleep(Duration::from_millis(10)).await;
    }
    cancel.cancel();
}

#[tokio::test]
async fn a_cancelled_backtest_cancels_and_deletes_the_job_before_it_settles() {
    let server = stand_in(204).await;
    let connection = connection(&server.uri());
    let rule = Rule::from_yaml(RULE).unwrap();
    let cancel = BacktestCancel::new();
    let options = options();
    let (result, ()) = tokio::join!(
        connection.backtest_until(&rule, &options, &cancel),
        cancel_on_poll(&server, cancel.clone())
    );
    let error = result.unwrap_err();
    assert_eq!(error.code(), "interrupted", "{error:?}");
    // The cancel and the delete were sent by the time the call settled.
    let seen = received(&server).await;
    assert!(seen.contains(&format!("PATCH {CANCEL}")), "{seen:?}");
    assert!(seen.contains(&format!("DELETE {JOB}")), "{seen:?}");
    // The job was deleted: nothing may remain, nothing is named.
    assert!(error.jobs().is_empty(), "{error:?}");
}

#[tokio::test]
async fn a_job_the_tenant_will_not_delete_is_named_on_the_error() {
    let server = stand_in(500).await;
    let connection = connection(&server.uri());
    let rule = Rule::from_yaml(RULE).unwrap();
    let cancel = BacktestCancel::new();
    let options = options();
    let (result, ()) = tokio::join!(
        connection.backtest_until(&rule, &options, &cancel),
        cancel_on_poll(&server, cancel.clone())
    );
    let error = result.unwrap_err();
    assert!(matches!(error, Error::Backtest(_)), "{error:?}");
    assert_eq!(error.code(), "interrupted");
    assert_eq!(error.jobs().len(), 1, "{error:?}");
    assert!(
        error.jobs()[0].contains("Impossible logins"),
        "{:?}",
        error.jobs()
    );
}

#[tokio::test]
async fn a_cancel_that_fired_before_the_call_stops_it_and_leaves_no_job() {
    let server = stand_in(204).await;
    let connection = connection(&server.uri());
    let rule = Rule::from_yaml(RULE).unwrap();
    let cancel = BacktestCancel::new();
    cancel.cancel();
    let error = connection
        .backtest_until(&rule, &options(), &cancel)
        .await
        .unwrap_err();
    assert_eq!(error.code(), "interrupted");
    assert!(error.jobs().is_empty());
    assert!(!received(&server).await.contains(&format!("POST {JOBS}")));
}

/// A backtest that ends on its own deadline, with a delete the tenant refuses,
/// is a result with the note `job_may_remain` and no name in its document
/// (backtest 1.4); the SDK names the job on the result it returns (1.8).
#[tokio::test]
async fn a_result_with_a_job_that_may_remain_names_it_beside_its_document() {
    let server = stand_in(500).await;
    let connection = connection(&server.uri());
    let rule = Rule::from_yaml(RULE).unwrap();
    let options = options().timeout(Duration::from_millis(1_500));
    let result = connection.backtest(&rule, &options).await.unwrap();
    assert_eq!(result.status(), "incomplete", "{:?}", result.as_json());
    let document = result.as_json().to_text();
    assert!(document.contains("job_may_remain"), "{document}");
    assert!(!document.contains("job-1"), "{document}");
    assert!(!document.contains("Impossible logins ["), "{document}");
    assert_eq!(result.jobs().len(), 1, "{:?}", result.jobs());
    assert!(
        result.jobs()[0].contains("Impossible logins"),
        "{:?}",
        result.jobs()
    );
}
