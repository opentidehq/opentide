//! Datadog's historical job against a stand-in tenant (wiremock): the opt-in,
//! the create, the poll, the signals and the cleanup (`specs/backtest.md`,
//! Safety and cost; issue 11j of epic #3632).
//!
//! The answers are `tests/fixtures/backtest/datadog_jobs/*.json`: `{synthetic,
//! status, body}`. Every one is `synthetic` (shaped from the vendor's
//! documentation of a beta API, not recorded from a tenant), so Datadog's
//! `backtest` capability stays `no` until issue 18 records them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_compile::Json;
use opentide_connectors::backtest::datadog::{DatadogBacktest, Pace};
use opentide_connectors::backtest::datadog_jobs::{
    CLEANUP_WAIT, JOB_CHUNK, JOB_WAIT, MAX_PAGES, MAX_PARTS, POLL_FIRST, POLL_MAX,
};
use opentide_connectors::backtest::{Backtester, Invocation, NativeAlerts, NativeRequest};
use opentide_connectors::connector::{BoxFuture, TenantContext, TimeWindow};
use opentide_connectors::credentials::{CredentialSource, Mode as Resolve};
use opentide_connectors::error::ConnectorError;
use opentide_connectors::pace::Clock as WaitClock;
use opentide_connectors::tenant::Backtest;
use opentide_connectors::tenant::TenantLabel;
use opentide_connectors::{Environment, HttpClient, Tenant, datadog};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

const JOBS: &str = "/api/v2/siem-historical-detections/jobs";
const JOB: &str = "/api/v2/siem-historical-detections/jobs/job-1";
const SECOND: &str = "/api/v2/siem-historical-detections/jobs/job-2";
const SIGNALS: &str = "/api/v2/siem-historical-detections/jobs/job-1/histsignals";
const CANCEL: &str = "/api/v2/siem-historical-detections/jobs/job-1/cancel";
/// Text only the tenant's answers carry: it must never reach a result.
const VENDOR_WORDS: &str = "vendor-words-must-not-reach-a-result";

fn fixture(name: &str) -> (u16, Value) {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/datadog_jobs")
        .join(format!("{name}.json"));
    let value: Value = serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    assert!(
        value["synthetic"]
            .as_str()
            .is_some_and(|why| !why.is_empty()),
        "{name} is not marked synthetic"
    );
    (
        u16::try_from(value["status"].as_u64().unwrap()).unwrap(),
        value["body"].clone(),
    )
}

fn answer(name: &str) -> ResponseTemplate {
    let (status, body) = fixture(name);
    ResponseTemplate::new(status).set_body_json(body)
}

fn at(text: &str) -> jiff::Timestamp {
    text.parse().unwrap()
}

fn span(start: &str, end: &str) -> TimeWindow {
    TimeWindow {
        start: at(start),
        end: at(end),
    }
}

/// A clock that sleeps by moving its time, and records each sleep.
#[derive(Default)]
struct Recorded {
    now: Mutex<Duration>,
    slept: Mutex<Vec<Duration>>,
}

impl WaitClock for Recorded {
    fn now(&self) -> Duration {
        *self.now.lock().unwrap()
    }

    fn sleep<'a>(
        &'a self,
        duration: Duration,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<(), ConnectorError>> {
        *self.now.lock().unwrap() += duration;
        self.slept.lock().unwrap().push(duration);
        Box::pin(async { Ok(()) })
    }
}

/// A clock whose first sleep cancels the run, as a command's cancellation
/// does while a backtest waits.
struct Cancelling {
    cancel: CancellationToken,
}

impl WaitClock for Cancelling {
    fn now(&self) -> Duration {
        Duration::ZERO
    }

    fn sleep<'a>(
        &'a self,
        _duration: Duration,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<(), ConnectorError>> {
        self.cancel.cancel();
        Box::pin(async { Err(ConnectorError::Cancelled) })
    }
}

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    clock: Arc<Recorded>,
    backtest: DatadogBacktest,
}

/// `[tenants.backtest]` of a tenant that opts in, with the setup credential.
const OPTED_IN: Backtest = Backtest {
    source: CredentialSource::Setup,
    native_jobs: true,
};

impl Stand {
    /// A tenant registered as allowing the job.
    async fn new() -> Self {
        let stand = Self::unregistered(true).await;
        assert!(stand.backtest.allow_jobs(&label(), &OPTED_IN));
        stand
    }

    /// A tenant nobody registered.
    async fn unregistered(keys_set: bool) -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
             app_key = \"$DD_APP_KEY\"\napi_url = \"{}/\"\n",
            server.uri()
        );
        let mut env = Environment::default();
        if keys_set {
            env = env
                .with("DD_API_KEY", "api-key")
                .with("DD_APP_KEY", "app-key");
        }
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let mode = if keys_set {
            Resolve::Required
        } else {
            Resolve::Counting
        };
        let tenant = Tenant::from_setup(
            "datadog",
            "datadog-eu",
            &setup,
            &env,
            mode,
            &datadog::http_defaults(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let clock = Arc::new(Recorded::default());
        Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            clock: clock.clone(),
            backtest: DatadogBacktest::new(clock),
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    async fn on(&self, verb: &str, at: &str, template: ResponseTemplate) {
        Mock::given(method(verb))
            .and(path(at))
            .respond_with(template)
            .mount(&self.server)
            .await;
    }

    /// The happy path's answers: created, done at the first poll, three
    /// signals, deleted.
    async fn happy(&self) {
        self.on("POST", JOBS, answer("job_created")).await;
        self.on("GET", JOB, answer("job_completed")).await;
        self.on("GET", SIGNALS, answer("signals_three")).await;
        self.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    }

    /// Every request the tenant took, `METHOD path`.
    async fn received(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    }

    async fn native(&self, request: &NativeRequest) -> Result<NativeAlerts, ConnectorError> {
        self.backtest.native(self.cx(), request).await
    }

    async fn count(&self, line: &str) -> usize {
        self.received()
            .await
            .iter()
            .filter(|seen| seen.as_str() == line)
            .count()
    }
}

fn label() -> TenantLabel {
    TenantLabel::new("datadog", "datadog-eu")
}

fn rule() -> Value {
    json!({
        "name": "Impossible logins", "type": "log_detection", "isEnabled": true,
        "message": "alert", "tags": ["team:soc"],
        "queries": [{ "query": "source:okta", "name": "a", "aggregation": "count",
                      "groupByFields": ["@usr.name"] }],
        "cases": [{ "name": "c", "status": "high", "condition": "a > 5",
                    "notifications": ["@slack-soc"] }],
        "options": { "evaluationWindow": 300, "keepAlive": 3600 },
        "groupSignalsBy": ["@usr.name"],
    })
}

fn request_for(rule: Value, window: TimeWindow, chunk: u32) -> NativeRequest {
    NativeRequest {
        compiled: serde_json::from_value::<Json>(rule).unwrap(),
        window,
        invocation: Invocation { chunk, of: 3 },
    }
}

fn day() -> NativeRequest {
    request_for(
        rule(),
        span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
        0,
    )
}

fn alert_times(alerts: &NativeAlerts) -> Vec<String> {
    alerts
        .alerts
        .iter()
        .map(|alert| alert.at.to_string())
        .collect()
}

fn assert_fixed(error: &ConnectorError) {
    let text = format!("{error} {error:?}");
    assert!(!text.contains(VENDOR_WORDS), "{text}");
    assert!(!text.contains("api-key"), "{text}");
    assert!(!text.contains("app-key"), "{text}");
}

// --- the opt-in ----------------------------------------------------------

#[tokio::test]
async fn a_tenant_nobody_registered_is_refused_and_nothing_is_sent() {
    let stand = Stand::unregistered(true).await;
    stand.happy().await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert!(error.to_string().contains("native_jobs"), "{error}");
    assert_fixed(&error);
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_tenant_without_native_jobs_is_not_registered_and_is_refused_with_no_request() {
    let stand = Stand::unregistered(true).await;
    stand.happy().await;
    let without = Backtest {
        source: CredentialSource::Setup,
        native_jobs: false,
    };
    assert!(!stand.backtest.allow_jobs(&label(), &without));
    assert!(matches!(
        stand.native(&day()).await.unwrap_err(),
        ConnectorError::Refused { .. }
    ));
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_read_only_credential_is_not_registered_and_is_refused_with_no_request() {
    for native_jobs in [true, false] {
        let stand = Stand::unregistered(true).await;
        stand.happy().await;
        let read_only = Backtest {
            source: CredentialSource::ReadOnly,
            native_jobs,
        };
        assert!(
            !stand.backtest.allow_jobs(&label(), &read_only),
            "{native_jobs}"
        );
        assert!(matches!(
            stand.native(&day()).await.unwrap_err(),
            ConnectorError::Refused { .. }
        ));
        assert_eq!(stand.received().await, Vec::<String>::new());
    }
}

#[tokio::test]
async fn an_opted_in_tenant_with_a_write_credential_runs_the_job() {
    let stand = Stand::unregistered(true).await;
    stand.happy().await;
    assert!(stand.backtest.allow_jobs(&label(), &OPTED_IN));
    stand.native(&day()).await.unwrap();
    assert_eq!(stand.count(&format!("POST {JOBS}")).await, 1);
}

#[tokio::test]
async fn the_registration_is_of_one_tenant_by_name() {
    let stand = Stand::unregistered(true).await;
    stand.happy().await;
    assert!(
        stand
            .backtest
            .allow_jobs(&TenantLabel::new("datadog", "another-tenant"), &OPTED_IN)
    );
    assert!(matches!(
        stand.native(&day()).await.unwrap_err(),
        ConnectorError::Refused { .. }
    ));
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn the_registration_is_by_the_full_label_not_the_name_alone() {
    let stand = Stand::unregistered(true).await;
    stand.happy().await;
    // The same name on another platform is another tenant.
    assert!(
        stand
            .backtest
            .allow_jobs(&TenantLabel::new("sentinel", "datadog-eu"), &OPTED_IN)
    );
    assert!(matches!(
        stand.native(&day()).await.unwrap_err(),
        ConnectorError::Refused { .. }
    ));
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn the_registration_is_of_the_instance_not_the_process() {
    let stand = Stand::new().await;
    stand.happy().await;
    // A second backtester was told nothing, though the first allows the tenant.
    let other = DatadogBacktest::new(Arc::new(Recorded::default()));
    let error = other.native(stand.cx(), &day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
    stand.native(&day()).await.unwrap();
}

#[tokio::test]
async fn an_unset_key_is_the_tenants_missing_credential_and_nothing_is_sent() {
    let stand = Stand::unregistered(false).await;
    assert!(stand.backtest.allow_jobs(&label(), &OPTED_IN));
    let error = stand.native(&day()).await.unwrap_err();
    let ConnectorError::MissingCredential { key, variable, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!((key.as_str(), variable.as_str()), ("api_key", "DD_API_KEY"));
    assert_eq!(stand.received().await, Vec::<String>::new());
}

// --- the job's request ---------------------------------------------------

#[tokio::test]
async fn the_job_is_created_from_the_rule_with_no_notifications_over_the_window() {
    let stand = Stand::new().await;
    stand.happy().await;
    stand.native(&day()).await.unwrap();
    let requests = stand.server.received_requests().await.unwrap();
    let create = requests
        .iter()
        .find(|request| request.method.as_str() == "POST")
        .unwrap();
    assert_eq!(create.url.path(), JOBS);
    assert_eq!(create.headers["dd-api-key"], "api-key");
    assert_eq!(create.headers["dd-application-key"], "app-key");
    let body: Value = serde_json::from_slice(&create.body).unwrap();
    assert_eq!(
        body,
        json!({ "data": {
            "type": "historicalDetectionsJobCreate",
            "attributes": {
                "signalOutput": false,
                "jobDefinition": {
                    "name": "opentide backtest: Impossible logins",
                    "message": "alert",
                    "index": "cloud_siem",
                    // 2026-12-01T00:00:00Z and the next day, in milliseconds.
                    "from": 1_796_083_200_000_i64,
                    "to": 1_796_169_600_000_i64,
                    "type": "log_detection",
                    "queries": [{ "query": "source:okta", "name": "a", "aggregation": "count",
                                  "groupByFields": ["@usr.name"] }],
                    // The case's notification is gone.
                    "cases": [{ "name": "c", "status": "high", "condition": "a > 5",
                                "notifications": [] }],
                    "options": { "evaluationWindow": 300, "keepAlive": 3600 },
                    "groupSignalsBy": ["@usr.name"],
                    "tags": ["team:soc"],
                },
            },
        }})
    );
    // `isEnabled` is a rule's, not a job's.
    assert!(!String::from_utf8_lossy(&create.body).contains("isEnabled"));
}

#[tokio::test]
async fn a_case_with_no_notifications_key_gets_an_empty_list_too() {
    let stand = Stand::new().await;
    stand.happy().await;
    let mut bare = rule();
    bare["cases"] = json!([{ "name": "c", "status": "low", "condition": "a > 1" }]);
    stand
        .native(&request_for(
            bare,
            span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            0,
        ))
        .await
        .unwrap();
    let requests = stand.server.received_requests().await.unwrap();
    let body: Value = serde_json::from_slice(&requests[0].body).unwrap();
    assert_eq!(
        body["data"]["attributes"]["jobDefinition"]["cases"],
        json!([{ "name": "c", "status": "low", "condition": "a > 1", "notifications": [] }])
    );
}

#[tokio::test]
async fn a_compiled_request_is_read_by_its_body() {
    let stand = Stand::new().await;
    stand.happy().await;
    let wrapped = json!({ "method": "POST", "path": "/x", "body": rule() });
    stand
        .native(&request_for(
            wrapped,
            span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            0,
        ))
        .await
        .unwrap();
    let requests = stand.server.received_requests().await.unwrap();
    let body: Value = serde_json::from_slice(&requests[0].body).unwrap();
    assert_eq!(
        body["data"]["attributes"]["jobDefinition"]["name"],
        "opentide backtest: Impossible logins"
    );
}

#[tokio::test]
async fn a_rule_a_job_cannot_take_is_refused_and_nothing_is_sent() {
    let ten = |key: &str| -> Value {
        let mut value = rule();
        let one = value[key][0].clone();
        value[key] = Value::Array(vec![one; MAX_PARTS + 1]);
        value
    };
    let mut no_queries = rule();
    no_queries["queries"] = json!([]);
    let mut no_cases = rule();
    no_cases["cases"] = json!([]);
    let mut missing = rule();
    missing.as_object_mut().unwrap().remove("cases");
    let cases = [
        ten("queries"),
        ten("cases"),
        no_queries,
        no_cases,
        missing,
        json!("not a rule"),
    ];
    for compiled in cases {
        let stand = Stand::new().await;
        stand.happy().await;
        let window = span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        let error = stand
            .native(&request_for(compiled.clone(), window, 0))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. }),
            "{compiled}: {error:?}"
        );
        assert_eq!(stand.received().await, Vec::<String>::new(), "{compiled}");
    }
}

#[tokio::test]
async fn exactly_ten_queries_and_ten_cases_are_taken() {
    let stand = Stand::new().await;
    stand.happy().await;
    let mut full = rule();
    let query = full["queries"][0].clone();
    let case = full["cases"][0].clone();
    full["queries"] = Value::Array(vec![query; MAX_PARTS]);
    full["cases"] = Value::Array(vec![case; MAX_PARTS]);
    stand
        .native(&request_for(
            full,
            span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            0,
        ))
        .await
        .unwrap();
    assert_eq!(stand.count(&format!("POST {JOBS}")).await, 1);
    assert_eq!(MAX_PARTS, 10);
}

#[tokio::test]
async fn a_window_with_no_width_is_nothing_and_sends_nothing() {
    let stand = Stand::new().await;
    stand.happy().await;
    let same = "2026-12-01T00:00:00Z";
    for window in [span(same, same), span("2026-12-01T00:05:00Z", same)] {
        let alerts = stand.native(&request_for(rule(), window, 0)).await.unwrap();
        assert_eq!(alerts, NativeAlerts::default());
    }
    assert_eq!(stand.received().await, Vec::<String>::new());
}

// --- the signals ---------------------------------------------------------

#[tokio::test]
async fn a_job_that_finishes_gives_its_signals_in_time_order_with_their_keys() {
    let stand = Stand::new().await;
    stand.happy().await;
    let alerts = stand.native(&day()).await.unwrap();
    assert_eq!(
        alert_times(&alerts),
        [
            "2026-12-01T09:00:00Z",
            "2026-12-01T10:00:00Z",
            "2026-12-01T12:30:00Z"
        ]
    );
    let keys: Vec<Vec<String>> = alerts
        .alerts
        .iter()
        .map(|alert| alert.key.clone())
        .collect();
    assert_eq!(
        keys,
        [
            vec!["bob".to_owned()],
            vec!["alice".to_owned()],
            vec![String::new()]
        ]
    );
    assert!(!alerts.truncated && !alerts.aborted);
    assert_eq!(alerts.state_resets, Vec::<jiff::Timestamp>::new());
}

#[tokio::test]
async fn the_requests_are_the_create_a_poll_the_signals_and_the_delete_in_that_order() {
    let stand = Stand::new().await;
    stand.happy().await;
    stand.native(&day()).await.unwrap();
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("GET {JOB}"),
            format!("GET {SIGNALS}"),
            format!("DELETE {JOB}"),
        ]
    );
    // A job seen to have finished is not cancelled.
    assert_eq!(stand.count(&format!("PATCH {CANCEL}")).await, 0);
}

#[tokio::test]
async fn the_signals_are_asked_for_the_window_to_its_last_millisecond() {
    let stand = Stand::new().await;
    Mock::given(method("GET"))
        .and(path(SIGNALS))
        .and(query_param("filter[from]", "2026-12-01T00:00:00.000Z"))
        .and(query_param("filter[to]", "2026-12-01T23:59:59.999Z"))
        .and(query_param("sort", "timestamp"))
        .and(query_param("page[limit]", "1000"))
        .respond_with(answer("signals_three"))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand.native(&day()).await.unwrap();
}

#[tokio::test]
async fn a_signal_is_counted_inside_the_half_open_window_only() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_edge")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let alerts = stand.native(&day()).await.unwrap();
    // 1 ms before the start and the end instant itself are outside.
    assert_eq!(
        alert_times(&alerts),
        ["2026-12-01T00:00:00Z", "2026-12-01T23:59:59.999Z"]
    );
}

#[tokio::test]
async fn adjacent_chunks_count_a_signal_at_their_boundary_once() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    Mock::given(method("GET"))
        .and(path(SIGNALS))
        .and(query_param("filter[from]", "2026-12-02T00:00:00.000Z"))
        .respond_with(answer("signals_edge_next"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.on("GET", SIGNALS, answer("signals_edge")).await;
    let first = stand.native(&day()).await.unwrap();
    let second = stand
        .native(&request_for(
            rule(),
            span("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z"),
            1,
        ))
        .await
        .unwrap();
    assert_eq!(
        alert_times(&first),
        ["2026-12-01T00:00:00Z", "2026-12-01T23:59:59.999Z"]
    );
    assert_eq!(
        alert_times(&second),
        ["2026-12-02T00:00:00Z", "2026-12-02T12:00:00Z"]
    );
    // The boundary signal is in the second chunk's alone, and that chunk
    // starts without the first's state.
    assert_eq!(second.state_resets, [at("2026-12-02T00:00:00Z")]);
    assert_eq!(first.state_resets, Vec::<jiff::Timestamp>::new());
}

#[tokio::test]
async fn a_time_in_milliseconds_is_read() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_millis")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let alerts = stand
        .native(&request_for(
            rule(),
            span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            0,
        ))
        .await
        .unwrap();
    assert_eq!(alert_times(&alerts), ["2026-12-01T10:00:00Z"]);
}

#[tokio::test]
async fn the_cursor_is_followed_and_sent_escaped() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    Mock::given(method("GET"))
        .and(path(SIGNALS))
        .and(query_param("page[cursor]", "cursor 2/x"))
        .respond_with(answer("signals_page_2"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.on("GET", SIGNALS, answer("signals_page_1")).await;
    let alerts = stand.native(&day()).await.unwrap();
    assert_eq!(
        alert_times(&alerts),
        ["2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"]
    );
    assert!(!alerts.truncated);
    let requests = stand.server.received_requests().await.unwrap();
    let last = requests
        .iter()
        .rfind(|request| request.url.path() == SIGNALS)
        .unwrap();
    assert!(
        last.url
            .as_str()
            .contains("page%5Bcursor%5D=cursor%202%2Fx"),
        "{}",
        last.url
    );
}

#[tokio::test]
async fn a_cursor_that_never_ends_is_cut_at_the_page_limit_and_truncated() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand
        .on("GET", SIGNALS, answer("signals_cursor_forever"))
        .await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let alerts = stand.native(&day()).await.unwrap();
    assert!(alerts.truncated);
    assert_eq!(
        stand.count(&format!("GET {SIGNALS}")).await,
        usize::try_from(MAX_PAGES).unwrap()
    );
    assert_eq!(alerts.alerts.len(), usize::try_from(MAX_PAGES).unwrap());
    assert_eq!(MAX_PAGES, 50);
}

#[tokio::test]
async fn the_last_page_that_ends_the_cursor_is_not_truncated() {
    // Two pages, the second without a cursor: complete, not a lower bound.
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    Mock::given(method("GET"))
        .and(path(SIGNALS))
        .and(query_param("page[cursor]", "cursor 2/x"))
        .respond_with(answer("signals_page_2"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.on("GET", SIGNALS, answer("signals_page_1")).await;
    assert!(!stand.native(&day()).await.unwrap().truncated);
}

#[tokio::test]
async fn signals_a_server_timeout_cut_are_a_lower_bound() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_timeout")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let alerts = stand.native(&day()).await.unwrap();
    assert_eq!(alert_times(&alerts), ["2026-12-01T10:00:00Z"]);
    assert!(alerts.truncated);
}

#[tokio::test]
async fn a_signal_page_that_is_cut_keeps_the_pages_before_it_and_the_first_alone_is_no_counts() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    Mock::given(method("GET"))
        .and(path(SIGNALS))
        .and(query_param("page[cursor]", "cursor 2/x"))
        .respond_with(answer("error_gateway_timeout"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.on("GET", SIGNALS, answer("signals_page_1")).await;
    let alerts = stand.native(&day()).await.unwrap();
    assert_eq!(alert_times(&alerts), ["2026-12-01T10:00:00Z"]);
    assert!(alerts.truncated);
    assert_eq!(stand.count(&format!("GET {SIGNALS}")).await, 2);

    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand
        .on("GET", SIGNALS, answer("error_gateway_timeout"))
        .await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_fixed(&error);
    assert_eq!(
        stand.count(&format!("GET {SIGNALS}")).await,
        1,
        "sent again"
    );
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn signals_that_cannot_be_read_are_refused_never_a_zero() {
    for name in ["signals_no_data", "signals_bad_time"] {
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer("job_created")).await;
        stand.on("GET", JOB, answer("job_completed")).await;
        stand.on("GET", SIGNALS, answer(name)).await;
        stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
        let error = stand.native(&day()).await.unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. }),
            "{name}: {error:?}"
        );
        assert_fixed(&error);
        assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1, "{name}");
    }
}

#[tokio::test]
async fn a_job_with_no_signals_is_an_empty_complete_answer() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_empty")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    assert_eq!(stand.native(&day()).await.unwrap(), NativeAlerts::default());
}

#[tokio::test]
async fn the_group_is_the_rules_signal_grouping_else_its_queries() {
    let by_queries = {
        let mut value = rule();
        value.as_object_mut().unwrap().remove("groupSignalsBy");
        value
    };
    let none = {
        let mut value = by_queries.clone();
        value["queries"][0]
            .as_object_mut()
            .unwrap()
            .remove("groupByFields");
        value
    };
    let cases = [
        (rule(), vec!["bob".to_owned()]),
        (by_queries, vec!["bob".to_owned()]),
        (none, Vec::<String>::new()),
    ];
    for (compiled, first_key) in cases {
        let stand = Stand::new().await;
        stand.happy().await;
        let window = span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        let alerts = stand
            .native(&request_for(compiled.clone(), window, 0))
            .await
            .unwrap();
        assert_eq!(alerts.alerts[0].key, first_key, "{compiled}");
    }
}

// --- polling -------------------------------------------------------------

#[tokio::test]
async fn a_running_job_is_polled_again_with_a_wait_that_doubles() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    Mock::given(method("GET"))
        .and(path(JOB))
        .respond_with(answer("job_running"))
        .up_to_n_times(3)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_three")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand.native(&day()).await.unwrap();
    assert_eq!(stand.count(&format!("GET {JOB}")).await, 4);
    assert_eq!(
        *stand.clock.slept.lock().unwrap(),
        [
            Duration::from_secs(5),
            Duration::from_secs(10),
            Duration::from_secs(20)
        ]
    );
    assert_eq!(POLL_FIRST, Duration::from_secs(5));
}

#[tokio::test]
async fn the_wait_between_polls_stops_doubling_at_a_minute_and_the_job_at_its_deadline() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_running")).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let error = stand.native(&day()).await.unwrap_err();
    let ConnectorError::Inconclusive { status, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 504);
    assert_fixed(&error);
    let slept = stand.clock.slept.lock().unwrap().clone();
    let secs: Vec<u64> = slept.iter().map(Duration::as_secs).collect();
    assert_eq!(secs[..5], [5, 10, 20, 40, 60]);
    assert!(secs[4..].iter().all(|wait| *wait == 60), "{secs:?}");
    let total: Duration = slept.iter().sum();
    assert!(
        total >= JOB_WAIT && total < JOB_WAIT + POLL_MAX,
        "{total:?}"
    );
    // A poll for each wait and one at the start; and the job is cleaned up.
    assert_eq!(stand.count(&format!("GET {JOB}")).await, slept.len() + 1);
    assert_eq!(stand.count(&format!("PATCH {CANCEL}")).await, 1);
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
    assert_eq!(JOB_WAIT, Duration::from_mins(20));
    assert_eq!(POLL_MAX, Duration::from_mins(1));
}

#[tokio::test]
async fn a_poll_that_is_cut_is_asked_again_and_a_missing_job_is_no_counts() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    Mock::given(method("GET"))
        .and(path(JOB))
        .respond_with(answer("error_gateway_timeout"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_three")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    assert_eq!(stand.native(&day()).await.unwrap().alerts.len(), 3);
    assert_eq!(stand.count(&format!("GET {JOB}")).await, 2);

    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("error_not_found")).await;
    stand.on("PATCH", CANCEL, answer("error_not_found")).await;
    stand.on("DELETE", JOB, answer("error_not_found")).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 404, .. }),
        "{error:?}"
    );
    assert_eq!(stand.count(&format!("GET {JOB}")).await, 1);
}

#[tokio::test]
async fn a_job_that_fails_is_read_by_its_failure_code_not_its_words() {
    let cases = [
        ("job_failed_rule", "rule_configuration", true),
        ("job_failed_expensive", "query_too_expensive", false),
        ("job_failed_other", "it failed", false),
    ];
    for (name, says, refused) in cases {
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer("job_created")).await;
        stand.on("GET", JOB, answer(name)).await;
        stand.on("PATCH", CANCEL, ResponseTemplate::new(409)).await;
        stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
        let error = stand.native(&day()).await.unwrap_err();
        assert_eq!(
            matches!(error, ConnectorError::Refused { .. }),
            refused,
            "{name}: {error:?}"
        );
        assert!(
            refused || matches!(error, ConnectorError::Inconclusive { status: 200, .. }),
            "{name}: {error:?}"
        );
        assert!(error.to_string().contains(says), "{name}: {error}");
        assert_fixed(&error);
        // Not seen to finish: cancelled and deleted once each.
        assert_eq!(stand.count(&format!("PATCH {CANCEL}")).await, 1, "{name}");
        assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1, "{name}");
        assert_eq!(stand.count(&format!("GET {SIGNALS}")).await, 0, "{name}");
    }
}

#[tokio::test]
async fn a_job_that_stopped_is_inconclusive_and_one_with_no_status_is_unreadable() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_stopped")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(409)).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 200, .. }),
        "{error:?}"
    );
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_no_status")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_fixed(&error);
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

// --- failures of the create ---------------------------------------------

#[tokio::test]
async fn a_refused_credential_is_an_authentication_error_with_fixed_text_and_no_job_to_clean() {
    for (name, status) in [("error_forbidden", 403), ("error_unauthorized", 401)] {
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer(name)).await;
        let error = stand.native(&day()).await.unwrap_err();
        let ConnectorError::Authentication {
            message, detail, ..
        } = &error
        else {
            panic!("{name}: {error:?}");
        };
        assert_eq!(
            message,
            &format!(
                "Datadog refused the credential for the job request on datadog-eu (HTTP {status})"
            )
        );
        assert_eq!(*detail, None);
        assert_fixed(&error);
        // Nothing was made, so nothing is cancelled or deleted.
        assert_eq!(stand.received().await, [format!("POST {JOBS}")], "{name}");
    }
}

#[tokio::test]
async fn a_bad_request_and_a_server_error_are_refused_and_inconclusive_with_fixed_text() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("error_bad_request")).await;
    let error = stand.native(&day()).await.unwrap_err();
    let ConnectorError::Refused {
        message, detail, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(
        message,
        "Datadog refused the job request on datadog-eu (HTTP 400)"
    );
    assert_eq!(*detail, None);
    assert_fixed(&error);

    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("error_server")).await;
    let error = stand.native(&day()).await.unwrap_err();
    let ConnectorError::Inconclusive {
        status, message, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 500);
    assert_eq!(
        message,
        "Datadog answered the job request on datadog-eu with HTTP 500"
    );
    assert_fixed(&error);
    assert_eq!(
        stand.received().await,
        [format!("POST {JOBS}")],
        "sent again"
    );
}

#[tokio::test]
async fn a_create_that_a_gateway_cut_is_never_sent_again() {
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_fixed(&error);
    assert_eq!(stand.received().await, [format!("POST {JOBS}")]);
}

#[tokio::test]
async fn a_429_on_the_create_was_not_executed_and_is_sent_again_after_its_wait() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(answer("error_rate_limited").insert_header("X-RateLimit-Reset", "7"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.happy().await;
    stand.native(&day()).await.unwrap();
    assert_eq!(stand.count(&format!("POST {JOBS}")).await, 2);
    assert_eq!(*stand.clock.slept.lock().unwrap(), [Duration::from_secs(7)]);
    // One job was made, and one deleted.
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn a_rate_limit_that_persists_is_inconclusive_429() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("error_rate_limited")).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
    assert_fixed(&error);
    // The first send and three resends, none of them a job.
    assert_eq!(stand.count(&format!("POST {JOBS}")).await, 4);
}

#[tokio::test]
async fn a_201_that_names_no_job_is_unreadable() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created_no_id")).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_fixed(&error);
    assert_eq!(stand.received().await, [format!("POST {JOBS}")]);
}

// --- cleanup -------------------------------------------------------------

#[tokio::test]
async fn a_cancelled_run_cancels_and_deletes_its_job_once_each() {
    let stand = Stand::new().await;
    let clock = Arc::new(Cancelling {
        cancel: stand.cancel.clone(),
    });
    let backtest = DatadogBacktest::paced(Pace::new(250, Duration::from_hours(1), 2, clock));
    assert!(backtest.allow_jobs(&label(), &OPTED_IN));
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_running")).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let error = backtest.native(stand.cx(), &day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    // The run's token is cancelled, and the cleanup still went out.
    assert!(stand.cancel.is_cancelled());
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("GET {JOB}"),
            format!("PATCH {CANCEL}"),
            format!("DELETE {JOB}"),
        ]
    );
    assert_eq!(CLEANUP_WAIT, Duration::from_mins(1));
}

#[tokio::test]
async fn a_job_that_is_already_gone_or_deleted_is_cleaned_up() {
    for status in [200_u16, 204, 404] {
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer("job_created")).await;
        stand.on("GET", JOB, answer("job_completed")).await;
        stand.on("GET", SIGNALS, answer("signals_three")).await;
        stand.on("DELETE", JOB, ResponseTemplate::new(status)).await;
        assert_eq!(
            stand.native(&day()).await.unwrap().alerts.len(),
            3,
            "{status}"
        );
        assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1, "{status}");
    }
}

#[tokio::test]
async fn a_delete_that_fails_is_reported_in_place_of_the_count_naming_the_job() {
    for status in [409_u16, 500, 403, 504] {
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer("job_created")).await;
        stand.on("GET", JOB, answer("job_completed")).await;
        stand.on("GET", SIGNALS, answer("signals_three")).await;
        stand.on("DELETE", JOB, ResponseTemplate::new(status)).await;
        let error = stand.native(&day()).await.unwrap_err();
        let ConnectorError::Inconclusive {
            status: got,
            message,
            ..
        } = &error
        else {
            panic!("{status}: {error:?}");
        };
        assert_eq!(*got, status);
        assert!(
            message.contains("job-1") && message.contains("delete it by hand"),
            "{message}"
        );
        assert_fixed(&error);
        assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1, "{status}");
    }
}

#[tokio::test]
async fn a_delete_that_stays_rate_limited_is_reported_too() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_three")).await;
    stand.on("DELETE", JOB, answer("error_rate_limited")).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { message, .. } if message.contains("job-1")),
        "{error:?}"
    );
}

#[tokio::test]
async fn a_run_that_failed_keeps_its_own_error_when_the_delete_fails_too() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_failed_rule")).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(409)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(500)).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn one_job_runs_at_a_time() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_three")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let (first, second) = (day(), day());
    let (a, b) = tokio::join!(stand.native(&first), stand.native(&second));
    assert_eq!(a.unwrap().alerts.len(), 3);
    assert_eq!(b.unwrap().alerts.len(), 3);
    // Never two creates before a delete.
    let mut open = 0_i32;
    for seen in stand.received().await {
        if seen == format!("POST {JOBS}") {
            open += 1;
        }
        assert!(open <= 1, "two jobs at once");
        if seen == format!("DELETE {JOB}") {
            open -= 1;
        }
    }
    assert_eq!(open, 0);
}

#[tokio::test]
async fn a_poll_and_every_other_send_takes_a_place_in_the_window() {
    let stand = Stand::unregistered(true).await;
    let clock = Arc::new(Recorded::default());
    let backtest = DatadogBacktest::paced(Pace::new(2, Duration::from_secs(60), 2, clock.clone()));
    assert!(backtest.allow_jobs(&label(), &OPTED_IN));
    stand.happy().await;
    backtest.native(stand.cx(), &day()).await.unwrap();
    // Four sends, two to a minute: the pacer made the run wait.
    let slept = clock.slept.lock().unwrap().clone();
    assert!(!slept.is_empty(), "{slept:?}");
    assert!(
        slept
            .iter()
            .all(|wait| *wait > Duration::ZERO && *wait <= Duration::from_secs(60)),
        "{slept:?}"
    );
    assert_eq!(stand.received().await.len(), 4);
}

// --- what is sent --------------------------------------------------------

#[tokio::test]
async fn every_request_is_the_jobs_own_and_nothing_converts_a_signal_or_touches_a_rule() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_running")).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let _ = stand.native(&day()).await;
    let allowed = [
        format!("POST {JOBS}"),
        format!("GET {JOB}"),
        format!("PATCH {CANCEL}"),
        format!("DELETE {JOB}"),
        format!("GET {SIGNALS}"),
    ];
    let seen = stand.received().await;
    for line in &seen {
        assert!(allowed.contains(line), "{line}");
        assert!(!line.contains("security_monitoring") && !line.contains("signal_convert"));
    }
    // The writes are the create, the cancel and the delete, and nothing else.
    let mut writes: Vec<&String> = seen
        .iter()
        .filter(|line| !line.starts_with("GET "))
        .collect();
    writes.sort();
    writes.dedup();
    assert_eq!(
        writes,
        [
            &format!("DELETE {JOB}"),
            &format!("PATCH {CANCEL}"),
            &format!("POST {JOBS}"),
        ]
    );
}

#[tokio::test]
async fn a_second_job_has_its_own_id_in_every_path() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created_second")).await;
    stand.on("GET", SECOND, answer("job_completed")).await;
    stand
        .on(
            "GET",
            &format!("{SECOND}/histsignals"),
            answer("signals_three"),
        )
        .await;
    stand.on("DELETE", SECOND, ResponseTemplate::new(204)).await;
    assert_eq!(stand.native(&day()).await.unwrap().alerts.len(), 3);
    assert_eq!(stand.count(&format!("DELETE {SECOND}")).await, 1);
    assert!(
        stand
            .server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .all(|request| !request.url.path().contains("job-1"))
    );
}

#[test]
fn the_chunk_is_seven_days_and_the_platform_hands_it_out() {
    assert_eq!(JOB_CHUNK, Duration::from_hours(7 * 24));
    let platform = datadog::Datadog::new();
    use opentide_connectors::Platform as _;
    assert_eq!(
        platform.backtester().unwrap().limits().native_chunk,
        Some(JOB_CHUNK)
    );
}

#[tokio::test]
async fn the_platforms_own_backtester_refuses_a_tenant_it_was_not_told_about_and_runs_one_it_was() {
    use opentide_connectors::Platform as _;
    let stand = Stand::unregistered(true).await;
    stand.happy().await;
    let platform = datadog::Datadog::new();
    let error = platform
        .backtester()
        .unwrap()
        .native(stand.cx(), &day())
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
    assert!(platform.allow_jobs(&label(), &OPTED_IN));
    let alerts = platform
        .backtester()
        .unwrap()
        .native(stand.cx(), &day())
        .await
        .unwrap();
    assert_eq!(alerts.alerts.len(), 3);
}
