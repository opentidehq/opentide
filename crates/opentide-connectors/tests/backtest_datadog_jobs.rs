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
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_compile::Json;
use opentide_compile::backtest::{
    AlertModel, Clock, Extracted, Fidelity, LowerBound, Measurement, Note, PlanKind, Schedule,
    Window,
};
use opentide_connectors::backtest::cache::NoCache;
use opentide_connectors::backtest::datadog::{DatadogBacktest, Pace};
use opentide_connectors::backtest::datadog_jobs::{
    CLEANUP_WAIT, JOB_CHUNK, JOB_WAIT, LOOKUP_PAGES, MAX_PAGES, MAX_PARTS, POLL_FIRST, POLL_MAX,
    pending_jobs,
};
use opentide_connectors::backtest::exec::{ExecError, ExecInput, execute};
use opentide_connectors::backtest::plan::{Phase, Plan, PlannedQuery, PlannedRequest};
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

const INDEXES: &str = "/api/v1/logs/config/indexes";
const JOBS: &str = "/api/v2/siem-historical-detections/jobs";
const JOB: &str = "/api/v2/siem-historical-detections/jobs/job-1";
const SECOND: &str = "/api/v2/siem-historical-detections/jobs/job-2";
const SIGNALS: &str = "/api/v2/siem-historical-detections/jobs/job-1/histsignals";
const CANCEL: &str = "/api/v2/siem-historical-detections/jobs/job-1/cancel";
/// Text only the tenant's answers carry: it must never reach a result.
/// The name of the job the stand-in's backtester gives (its run id is fixed).
const NAME: &str = "opentide backtest: Impossible logins [run-1]";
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

/// A clock whose waits never end (until the run is cancelled): a pace whose
/// hour is spent.
struct Stuck;

impl WaitClock for Stuck {
    fn now(&self) -> Duration {
        Duration::ZERO
    }

    fn sleep<'a>(
        &'a self,
        _duration: Duration,
        cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<(), ConnectorError>> {
        Box::pin(async move {
            cancel.cancelled().await;
            Err(ConnectorError::Cancelled)
        })
    }
}

/// A tenant name no other stand-in of this process has. The executor paces the requests to a
/// tenant for the whole process, by its label (Datadog's: 4 a minute), so tests that shared a
/// name waited for each other's, past the deadlines some of them set (#4363).
fn tenant_name() -> String {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    format!("datadog-eu-{}", NEXT.fetch_add(1, Ordering::Relaxed))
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
        stand.backtest.configure(&stand.tenant, &OPTED_IN);
        stand
    }

    /// A tenant nobody registered.
    async fn unregistered(keys_set: bool) -> Self {
        Self::at(keys_set, None).await
    }

    /// A tenant whose API address nothing listens on: every connection is
    /// refused. It is registered. Port 1, which no server of a test running
    /// at the same time can take (below every ephemeral range), as a port
    /// bound and released can be (#3749).
    async fn dead() -> Self {
        let stand = Self::at(true, Some("http://127.0.0.1:1".to_owned())).await;
        stand.backtest.configure(&stand.tenant, &OPTED_IN);
        stand
    }

    async fn at(keys_set: bool, url: Option<String>) -> Self {
        keep_callsites_enabled();
        let server = MockServer::start().await;
        let url = url.unwrap_or_else(|| server.uri());
        let setup = format!(
            "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
             app_key = \"$DD_APP_KEY\"\napi_url = \"{url}/\"\n"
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
            &tenant_name(),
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
            backtest: DatadogBacktest::new(clock).with_run_id("run-1"),
        }
    }

    /// The tenant's name, as the messages about it give it.
    fn name(&self) -> &str {
        &self.tenant.label.tenant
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

    async fn get_indexes(&self, name: &str) {
        self.on("GET", INDEXES, answer(name)).await;
    }

    /// The tenant's list of jobs: `jobs` (each `(id, name)`), all on the first
    /// page (number 0); every later page is empty.
    async fn list(&self, jobs: &[(&str, &str)]) {
        self.page(0, jobs).await;
        Mock::given(method("GET"))
            .and(path(JOBS))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!({ "data": [] })))
            .mount(&self.server)
            .await;
    }

    /// Page number `number` of the tenant's list of jobs.
    async fn page(&self, number: u32, jobs: &[(&str, &str)]) {
        let data: Vec<Value> = jobs
            .iter()
            .map(|(id, name)| {
                json!({ "id": id, "type": "historicalDetectionsJob",
                        "attributes": { "jobName": name } })
            })
            .collect();
        Mock::given(method("GET"))
            .and(path(JOBS))
            .and(query_param("page[number]", number.to_string()))
            .respond_with(ResponseTemplate::new(200).set_body_json(json!({ "data": data })))
            .with_priority(1)
            .mount(&self.server)
            .await;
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
    stand.backtest.configure(&stand.tenant, &without);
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
        stand.backtest.configure(&stand.tenant, &read_only);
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
    stand.backtest.configure(&stand.tenant, &OPTED_IN);
    stand.native(&day()).await.unwrap();
    assert_eq!(stand.count(&format!("POST {JOBS}")).await, 1);
}

#[tokio::test]
async fn the_registration_is_of_one_tenant_by_name() {
    let stand = Stand::unregistered(true).await;
    stand.happy().await;
    // Another tenant is told about; this one is not.
    let mut other = stand.tenant.clone();
    other.label = TenantLabel::new("datadog", "another-tenant");
    stand.backtest.configure(&other, &OPTED_IN);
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
    let mut other = stand.tenant.clone();
    other.label = TenantLabel::new("sentinel", stand.name());
    stand.backtest.configure(&other, &OPTED_IN);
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
    stand.backtest.configure(&stand.tenant, &OPTED_IN);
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
                    "name": NAME,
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
    assert_eq!(body["data"]["attributes"]["jobDefinition"]["name"], NAME);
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
                "Datadog refused the credential for the job request on {} (HTTP {status})",
                stand.name()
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
        &format!(
            "Datadog refused the job request on {} (HTTP 400)",
            stand.name()
        )
    );
    assert_eq!(*detail, None);
    assert_fixed(&error);
    // The tenant refused it: no job to look for.
    assert_eq!(stand.received().await, [format!("POST {JOBS}")]);

    // A 500 may have made the job: looked up by its name, none found, so the
    // answer is the 500, and the create was not sent again.
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("error_server")).await;
    stand.list(&[("other-job", "someone else's job")]).await;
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
        &format!(
            "Datadog answered the job request on {} with HTTP 500",
            stand.name()
        )
    );
    assert_fixed(&error);
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("GET {JOBS}"),
            format!("GET {JOBS}")
        ]
    );
}

#[tokio::test]
async fn a_create_that_a_gateway_cut_is_never_sent_again_and_its_job_is_found_and_deleted() {
    for (name, status) in [
        ("error_gateway_timeout", 504_u16),
        ("error_bad_gateway", 502),
    ] {
        // The cut hid a job: the lookup finds it by name and deletes it.
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer(name)).await;
        stand
            .list(&[("job-1", NAME), ("job-7", "another run")])
            .await;
        stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
        let error = stand.native(&day()).await.unwrap_err();
        assert!(
            matches!(error, ConnectorError::Inconclusive { status: got, .. } if got == status),
            "{name}: {error:?}"
        );
        assert_fixed(&error);
        assert_eq!(
            stand.received().await,
            [
                format!("POST {JOBS}"),
                format!("GET {JOBS}"),
                format!("DELETE {JOB}")
            ],
            "{name}"
        );
        // The same cut with no job made: the lookup finds none.
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer(name)).await;
        stand.list(&[]).await;
        let error = stand.native(&day()).await.unwrap_err();
        assert!(
            matches!(error, ConnectorError::Inconclusive { status: got, .. } if got == status),
            "{name}: {error:?}"
        );
        assert_eq!(
            stand.received().await,
            [format!("POST {JOBS}"), format!("GET {JOBS}")],
            "{name}"
        );
    }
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
async fn a_201_that_names_no_usable_job_looks_the_job_up_by_name_and_is_unreadable() {
    for name in ["job_created_no_id", "job_created_bad_id"] {
        let stand = Stand::new().await;
        stand.on("POST", JOBS, answer(name)).await;
        stand.list(&[]).await;
        let error = stand.native(&day()).await.unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. }),
            "{name}: {error:?}"
        );
        assert_fixed(&error);
        // No job by that name: nothing to delete, and the id is never used.
        assert_eq!(
            stand.received().await,
            [format!("POST {JOBS}"), format!("GET {JOBS}")],
            "{name}"
        );
    }
}

#[tokio::test]
async fn a_cancelled_run_cancels_and_deletes_its_job_once_each() {
    let stand = Stand::new().await;
    let clock = Arc::new(Cancelling {
        cancel: stand.cancel.clone(),
    });
    let backtest = DatadogBacktest::paced(Pace::new(250, Duration::from_hours(1), 2, clock));
    backtest.configure(&stand.tenant, &OPTED_IN);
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
async fn the_jobs_own_requests_take_a_place_in_the_job_pace_and_the_delete_does_not() {
    let stand = Stand::unregistered(true).await;
    let clock = Arc::new(Recorded::default());
    let backtest = DatadogBacktest::new(clock.clone()).with_job_pace(Pace::new(
        2,
        Duration::from_secs(60),
        1,
        clock.clone(),
    ));
    backtest.configure(&stand.tenant, &OPTED_IN);
    stand.happy().await;
    backtest.native(stand.cx(), &day()).await.unwrap();
    // The create, the poll and the signals are three sends at two to a
    // minute: the third waited. The delete did not wait for anything.
    let slept = clock.slept.lock().unwrap().clone();
    assert_eq!(slept.len(), 1, "{slept:?}");
    assert!(
        slept[0] > Duration::ZERO && slept[0] <= Duration::from_secs(60),
        "{slept:?}"
    );
    assert_eq!(stand.received().await.len(), 4);
}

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
    platform
        .backtester()
        .unwrap()
        .configure(&stand.tenant, &OPTED_IN);
    let alerts = platform
        .backtester()
        .unwrap()
        .native(stand.cx(), &day())
        .await
        .unwrap();
    assert_eq!(alerts.alerts.len(), 3);
}

// --- the job always goes: cancel, deadline, cut create, spent pace --------

/// The tenant's jobs and what was asked of it, for the three cancels below.
async fn running_job(poll_delay: Duration) -> Stand {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on("GET", JOB, answer("job_running").set_delay(poll_delay))
        .await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand
}

fn the_four() -> Vec<String> {
    vec![
        format!("POST {JOBS}"),
        format!("GET {JOB}"),
        format!("PATCH {CANCEL}"),
        format!("DELETE {JOB}"),
    ]
}

#[tokio::test]
async fn a_cancel_that_drops_the_request_still_cancels_and_deletes_the_job() {
    // The executor sends a request inside `select! { biased; cancelled, ... }`
    // (`exec.rs`), so a cancel drops the request wherever it is.
    let stand = running_job(Duration::from_millis(2_000)).await;
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(500)).await;
        cancel.cancel();
    });
    let request = day();
    let outcome = tokio::select! {
        biased;
        () = stand.cancel.cancelled() => None,
        answer = stand.backtest.native(stand.cx(), &request) => Some(answer),
    };
    assert!(outcome.is_none(), "the request was dropped");
    // What the run waits for before it returns.
    stand.backtest.settle().await;
    assert_eq!(stand.received().await, the_four());
}

#[tokio::test]
async fn a_deadline_that_drops_the_request_still_cancels_and_deletes_the_job() {
    let stand = running_job(Duration::from_millis(2_000)).await;
    let request = day();
    let outcome = tokio::select! {
        biased;
        () = tokio::time::sleep(Duration::from_millis(500)) => None,
        answer = stand.backtest.native(stand.cx(), &request) => Some(answer),
    };
    assert!(outcome.is_none(), "the request was dropped");
    stand.backtest.settle().await;
    assert_eq!(stand.received().await, the_four());
}

#[tokio::test]
async fn a_cancel_seen_by_the_request_waits_for_the_cleanup_and_is_cancelled() {
    let stand = running_job(Duration::from_millis(2_000)).await;
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(500)).await;
        cancel.cancel();
    });
    let error = stand.native(&day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    // The job is already deleted when the request answers.
    assert_eq!(stand.received().await, the_four());
}

#[tokio::test]
async fn settle_waits_for_nothing_when_nothing_was_left() {
    let stand = Stand::new().await;
    stand.happy().await;
    stand.native(&day()).await.unwrap();
    stand.backtest.settle().await;
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn a_cancel_while_the_create_is_on_the_wire_does_not_cut_it_and_the_job_is_deleted() {
    let stand = Stand::new().await;
    stand
        .on(
            "POST",
            JOBS,
            answer("job_created").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand.on("GET", JOB, answer("job_running")).await;
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(500)).await;
        cancel.cancel();
    });
    let error = stand.native(&day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    // The create's answer was read, so the job it made went through cleanup.
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("PATCH {CANCEL}"),
            format!("DELETE {JOB}")
        ]
    );
}

#[tokio::test]
async fn a_cancel_before_the_create_is_sent_sends_nothing() {
    let stand = Stand::unregistered(true).await;
    let clock = Arc::new(Recorded::default());
    // No slot for a request: the create waits for one.
    let backtest = DatadogBacktest::new(clock.clone()).with_job_pace(Pace::new(
        10,
        Duration::from_secs(60),
        0,
        clock,
    ));
    backtest.configure(&stand.tenant, &OPTED_IN);
    stand.happy().await;
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(100)).await;
        cancel.cancel();
    });
    let error = backtest.native(stand.cx(), &day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_spent_pace_does_not_leave_the_job_behind() {
    let stand = Stand::unregistered(true).await;
    // Three places an hour, and a clock whose wait never ends: the create,
    // the poll and the signals use them up. A delete that queued behind the
    // pace would hang.
    let backtest = DatadogBacktest::new(Arc::new(Recorded::default())).with_job_pace(Pace::new(
        3,
        Duration::from_hours(1),
        1,
        Arc::new(Stuck),
    ));
    backtest.configure(&stand.tenant, &OPTED_IN);
    stand.happy().await;
    let alerts = tokio::time::timeout(Duration::from_secs(10), backtest.native(stand.cx(), &day()))
        .await
        .expect("the cleanup waited for the pace")
        .unwrap();
    assert_eq!(alerts.alerts.len(), 3);
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
    // And a cancel and a delete of a job that never finished: also unpaced.
    let stand = Stand::unregistered(true).await;
    let backtest = DatadogBacktest::new(Arc::new(Recorded::default())).with_job_pace(Pace::new(
        2,
        Duration::from_hours(1),
        1,
        Arc::new(Stuck),
    ));
    backtest.configure(&stand.tenant, &OPTED_IN);
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_running")).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    // The create and the poll spend the two places; the next poll waits, and
    // the run is cancelled there.
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(500)).await;
        cancel.cancel();
    });
    let error = tokio::time::timeout(Duration::from_secs(10), backtest.native(stand.cx(), &day()))
        .await
        .expect("the cleanup waited for the pace")
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert_eq!(stand.count(&format!("PATCH {CANCEL}")).await, 1);
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn a_delete_that_stays_rate_limited_says_429_it_was_answered() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand.on("GET", SIGNALS, answer("signals_three")).await;
    stand.on("DELETE", JOB, answer("error_rate_limited")).await;
    let error = stand.native(&day()).await.unwrap_err();
    let ConnectorError::Inconclusive {
        status, message, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 429);
    assert_eq!(
        message,
        &format!(
            "Datadog job job-1 on {} could not be deleted (HTTP 429); delete it by hand",
            stand.name()
        )
    );
}

// --- a create whose outcome is unknown ----------------------------------

fn may_remain(stand: &Stand) -> String {
    format!(
        "a Datadog historical job named \"{NAME}\" may remain on {}; delete it by hand",
        stand.name()
    )
}

#[tokio::test]
async fn a_201_whose_body_cannot_be_read_still_has_its_job_found_and_deleted() {
    let stand = Stand::new().await;
    stand
        .on(
            "POST",
            JOBS,
            ResponseTemplate::new(201).set_body_string("not json"),
        )
        .await;
    stand.list(&[("job-1", NAME)]).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("GET {JOBS}"),
            format!("DELETE {JOB}")
        ]
    );
}

#[tokio::test]
async fn a_cancel_while_the_create_is_unanswered_does_not_stop_the_lookup_of_its_job() {
    let stand = Stand::new().await;
    stand
        .on(
            "POST",
            JOBS,
            answer("error_gateway_timeout").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.list(&[("job-1", NAME)]).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(500)).await;
        cancel.cancel();
    });
    let error = stand.native(&day()).await.unwrap_err();
    assert!(stand.cancel.is_cancelled());
    // The lookup runs on a token of its own: the run's cancel does not cut it.
    assert!(
        !matches!(&error, ConnectorError::Inconclusive { message, .. } if *message == may_remain(&stand)),
        "{error:?}"
    );
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("GET {JOBS}"),
            format!("DELETE {JOB}")
        ]
    );
}

#[tokio::test]
async fn a_lookup_that_fails_says_a_job_named_so_may_remain() {
    for status in [500_u16, 404, 403] {
        let stand = Stand::new().await;
        stand
            .on("POST", JOBS, answer("error_gateway_timeout"))
            .await;
        stand.on("GET", JOBS, ResponseTemplate::new(status)).await;
        let error = stand.native(&day()).await.unwrap_err();
        let ConnectorError::Inconclusive { message, .. } = &error else {
            panic!("{status}: {error:?}");
        };
        assert_eq!(*message, may_remain(&stand), "{status}");
        assert_fixed(&error);
    }
}

#[tokio::test]
async fn a_lookup_that_names_our_job_with_an_unusable_id_or_a_delete_that_fails_may_remain() {
    // The id is not one that can be put in a path.
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    stand.list(&[("bad id/../x", NAME)]).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { message, .. } if *message == may_remain(&stand)),
        "{error:?}"
    );
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 0);
    // The delete of the job found fails.
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    stand.list(&[("job-1", NAME)]).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(500)).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { message, .. } if *message == may_remain(&stand)),
        "{error:?}"
    );
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn a_create_that_never_connected_made_no_job_and_is_the_connection_error() {
    // Nothing listens: the create never left, so there is no job to look for
    // and no "may remain".
    let stand = Stand::dead().await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Unreachable { .. }),
        "{error:?}"
    );
    assert!(!error.to_string().contains("may remain"), "{error}");
}
#[tokio::test]
async fn every_job_gets_a_unique_name_carrying_the_run_id() {
    let stand = Stand::unregistered(true).await;
    // A backtester with no fixed run id: each job names itself.
    let backtest = DatadogBacktest::new(Arc::new(Recorded::default()));
    backtest.configure(&stand.tenant, &OPTED_IN);
    stand.happy().await;
    backtest.native(stand.cx(), &day()).await.unwrap();
    backtest.native(stand.cx(), &day()).await.unwrap();
    let names: Vec<String> = stand
        .server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .filter(|request| request.method.as_str() == "POST")
        .map(|request| {
            let body: Value = serde_json::from_slice(&request.body).unwrap();
            body["data"]["attributes"]["jobDefinition"]["name"]
                .as_str()
                .unwrap()
                .to_owned()
        })
        .collect();
    assert_eq!(names.len(), 2);
    assert_ne!(names[0], names[1]);
    for name in &names {
        let run = name
            .strip_prefix("opentide backtest: Impossible logins [")
            .and_then(|rest| rest.strip_suffix(']'))
            .unwrap();
        assert_eq!(run.len(), 32, "{name}");
        assert!(run.chars().all(|c| c.is_ascii_hexdigit()), "{name}");
    }
}

#[tokio::test]
async fn a_rule_name_is_printable_and_short_in_the_jobs_name() {
    let stand = Stand::new().await;
    stand.happy().await;
    let mut odd = rule();
    odd["name"] = json!(format!("evil\nname\u{202e}/{}", "x".repeat(200)));
    stand
        .native(&request_for(
            odd,
            span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            0,
        ))
        .await
        .unwrap();
    let requests = stand.server.received_requests().await.unwrap();
    let body: Value = serde_json::from_slice(&requests[0].body).unwrap();
    let name = body["data"]["attributes"]["jobDefinition"]["name"]
        .as_str()
        .unwrap();
    let expected = format!(
        "opentide backtest: evil_name__{} [run-1]",
        "x".repeat(80 - "evil_name__".len())
    );
    assert_eq!(name, expected);
}

#[tokio::test]
async fn a_later_configuration_that_no_longer_allows_the_job_withdraws_it() {
    let stand = Stand::new().await;
    stand.happy().await;
    stand.native(&day()).await.unwrap();
    // The tenant is connected again with `native_jobs` off, or a read-only
    // credential: fail closed, nothing sent; and allowed again, it runs.
    for settings in [
        Backtest {
            source: CredentialSource::Setup,
            native_jobs: false,
        },
        Backtest {
            source: CredentialSource::ReadOnly,
            native_jobs: true,
        },
    ] {
        let before = stand.received().await.len();
        stand.backtest.configure(&stand.tenant, &settings);
        let error = stand.native(&day()).await.unwrap_err();
        assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
        assert_eq!(stand.received().await.len(), before);
        stand.backtest.configure(&stand.tenant, &OPTED_IN);
        stand.native(&day()).await.unwrap();
        assert_eq!(stand.received().await.len(), before + 4);
    }
}

#[tokio::test]
async fn only_the_jobs_create_cancel_and_delete_write() {
    // A finished job: the create and the delete.
    let stand = Stand::new().await;
    stand.happy().await;
    stand.native(&day()).await.unwrap();
    assert_eq!(stand.http.writes_taken(), 2);
    // A job that failed: the create, the cancel and the delete are three,
    // and none was marked read-only (the polls and the lookups were).
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_failed_rule")).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand.native(&day()).await.unwrap_err();
    assert_eq!(stand.http.writes_taken(), 3);
}

// --- the lookup of a job by name reads the whole list -------------------

/// `count` jobs that are not ours, on a page.
fn others(count: usize, from: usize) -> Vec<(String, String)> {
    (from..from + count)
        .map(|n| (format!("other-{n}"), format!("someone else's job {n}")))
        .collect()
}

async fn page_of(stand: &Stand, number: u32, jobs: &[(String, String)]) {
    let jobs: Vec<(&str, &str)> = jobs.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
    stand.page(number, &jobs).await;
}

#[tokio::test]
async fn a_job_on_the_second_page_behind_a_hundred_others_is_found_and_deleted() {
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    page_of(&stand, 0, &others(100, 0)).await;
    stand.page(1, &[("job-1", NAME)]).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("GET {JOBS}"),
            format!("GET {JOBS}"),
            format!("DELETE {JOB}")
        ]
    );
    let requests = stand.server.received_requests().await.unwrap();
    assert!(
        requests[1]
            .url
            .query()
            .unwrap()
            .contains("page%5Bnumber%5D=0")
    );
    assert!(
        requests[2]
            .url
            .query()
            .unwrap()
            .contains("page%5Bnumber%5D=1")
    );
}

#[tokio::test]
async fn a_full_page_of_other_jobs_then_an_empty_one_is_no_job() {
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    let all = others(100, 0);
    let page: Vec<(&str, &str)> = all.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
    stand.list(&page).await;
    let error = stand.native(&day()).await.unwrap_err();
    // The whole list was read: the job was never made, and the answer is the cut.
    assert!(
        matches!(&error, ConnectorError::Inconclusive { status: 504, message, .. } if !message.contains("may remain")),
        "{error:?}"
    );
    assert_eq!(
        stand.received().await,
        [
            format!("POST {JOBS}"),
            format!("GET {JOBS}"),
            format!("GET {JOBS}")
        ]
    );
}

#[tokio::test]
async fn a_scan_cut_midway_says_a_job_may_remain() {
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    page_of(&stand, 0, &others(100, 0)).await;
    Mock::given(method("GET"))
        .and(path(JOBS))
        .and(query_param("page[number]", "1"))
        .respond_with(ResponseTemplate::new(500))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { message, .. } if *message == may_remain(&stand)),
        "{error:?}"
    );
    assert_eq!(stand.count(&format!("GET {JOBS}")).await, 2);
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 0);
}

#[tokio::test]
async fn a_tenant_that_ignores_the_paging_says_a_job_may_remain() {
    // Every page is the same: the rest of the list was never seen.
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    let page = others(3, 0);
    let page: Vec<(&str, &str)> = page.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
    let data: Vec<Value> = page
        .iter()
        .map(|(id, name)| json!({ "id": id, "attributes": { "jobName": name } }))
        .collect();
    Mock::given(method("GET"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(200).set_body_json(json!({ "data": data })))
        .mount(&stand.server)
        .await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { message, .. } if *message == may_remain(&stand)),
        "{error:?}"
    );
    assert_eq!(stand.count(&format!("GET {JOBS}")).await, 2);
}

/// A list whose every page brings jobs nobody has seen: it never ends.
struct EndlessList(std::sync::atomic::AtomicUsize);

impl wiremock::Respond for EndlessList {
    fn respond(&self, _: &wiremock::Request) -> ResponseTemplate {
        let n = self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        ResponseTemplate::new(200).set_body_json(json!({
            "data": [{ "id": format!("other-{n}"), "attributes": { "jobName": format!("job {n}") } }]
        }))
    }
}

#[tokio::test]
async fn a_list_that_never_ends_is_cut_at_the_page_cap_and_a_job_may_remain() {
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    Mock::given(method("GET"))
        .and(path(JOBS))
        .respond_with(EndlessList(std::sync::atomic::AtomicUsize::new(0)))
        .mount(&stand.server)
        .await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { message, .. } if *message == may_remain(&stand)),
        "{error:?}"
    );
    assert_eq!(
        stand.count(&format!("GET {JOBS}")).await,
        usize::try_from(LOOKUP_PAGES).unwrap()
    );
    assert_eq!(LOOKUP_PAGES, 50);
}

#[tokio::test]
async fn only_the_exact_name_is_our_job() {
    let stand = Stand::new().await;
    stand
        .on("POST", JOBS, answer("error_gateway_timeout"))
        .await;
    stand
        .list(&[
            ("job-7", &format!("{NAME} (copy)")),
            ("job-8", &format!("a {NAME}")),
            ("job-9", "opentide backtest: Impossible logins [run-2]"),
        ])
        .await;
    let error = stand.native(&day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 0);
    assert_eq!(
        stand
            .received()
            .await
            .iter()
            .filter(|r| r.starts_with("DELETE"))
            .count(),
        0
    );
}

// --- through the real `execute` -------------------------------------------

fn ts(text: &str) -> jiff::Timestamp {
    text.parse().unwrap()
}

fn exec_window() -> Window {
    Window::ending_before(ts("2026-12-04T01:00:00Z"), 14)
}

fn extracted() -> Extracted {
    Extracted {
        schedule: Schedule::Streaming {
            delay: Duration::ZERO,
            clock: Clock::Event,
        },
        model: AlertModel::default(),
        retention: None,
        source_note: None,
        unverified: Vec::new(),
        not_counted: None,
        append_search: None,
        scope: Vec::new(),
        reads_tenant_default: false,
    }
}

/// A native plan of one chunk, over the day the stand-in's signals are on.
fn native_plan() -> Plan {
    let window = exec_window();
    Plan {
        kind: PlanKind::Native,
        fidelity: Fidelity::Native,
        phases: vec![Phase {
            anchor: Duration::ZERO,
            runs: Vec::new(),
            population: 0,
            population_by_day: Vec::new(),
            folded_runs: Vec::new(),
        }],
        queries: vec![PlannedQuery {
            request: PlannedRequest::Native(day()),
            label: None,
            run: None,
        }],
        required: TimeWindow {
            start: window.from,
            end: window.to,
        },
        notes: Vec::new(),
        fallback: None,
        runs: 0,
        effective: window,
        retention_needed: Duration::ZERO,
        retention: None,
        chunks: Vec::new(),
        sample: None,
        self_check: Vec::new(),
        incomplete: false,
        warnings: Vec::new(),
    }
}

/// The real executor on a native plan, with `cancel` and `budget`.
async fn executed(
    stand: &Stand,
    cancel: &CancellationToken,
    budget: Option<Duration>,
) -> Result<Measurement, ExecError> {
    let plan = native_plan();
    let extracted = extracted();
    let window = exec_window();
    let input = ExecInput {
        extracted: &extracted,
        window: &window,
        budget,
        cache: &NoCache,
        samples: 0,
    };
    let cx = TenantContext {
        cancel,
        ..stand.cx()
    };
    execute(&stand.backtest, cx, &plan, input).await
}

/// What `tracing` logged at ERROR, WARN or below, by a subscriber of this thread.
#[derive(Clone, Default)]
struct Logged(Arc<Mutex<Vec<String>>>);

impl Logged {
    fn text(&self) -> String {
        self.0.lock().unwrap().join("\n")
    }
}

/// Writes an event's fields as `name=value` text.
struct Fields(String);

impl tracing::field::Visit for Fields {
    fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
        use std::fmt::Write as _;
        let _ = write!(self.0, " {}={value:?}", field.name());
    }
}

impl tracing::Subscriber for Logged {
    fn enabled(&self, metadata: &tracing::Metadata<'_>) -> bool {
        *metadata.level() <= tracing::Level::WARN
    }

    fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        tracing::span::Id::from_u64(1)
    }

    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}

    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}

    fn event(&self, event: &tracing::Event<'_>) {
        let mut fields = Fields(String::new());
        event.record(&mut fields);
        self.0
            .lock()
            .unwrap()
            .push(format!("{}{}", event.metadata().level(), fields.0));
    }

    fn enter(&self, _: &tracing::span::Id) {}

    fn exit(&self, _: &tracing::span::Id) {}
}

/// Installs, once for the process, a global subscriber nobody reads. `tracing` caches in each
/// callsite whether a subscriber wants it: with one [`capture`] alive, a callsite first hit by a
/// test that captures nothing asked that test's thread, cached "never", and the capture missed
/// the event. The global one wants what a capture does, so no such answer is cached (#4363).
fn keep_callsites_enabled() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| tracing::subscriber::set_global_default(Logged::default()).unwrap());
}

fn capture() -> (Logged, tracing::subscriber::DefaultGuard) {
    let logged = Logged::default();
    let guard = tracing::subscriber::set_default(logged.clone());
    (logged, guard)
}

/// Cancels the stand's run once the tenant has been sent `line`.
async fn cancel_on_seeing(stand: &Stand, line: String) {
    while !stand.received().await.contains(&line) {
        tokio::time::sleep(Duration::from_millis(10)).await;
    }
    stand.cancel.cancel();
}

/// What the stand-in received, with the retention read (`GET` indexes) taken out of the list
/// and counted. The executor sends that read (request 0) and the search's first request at
/// once, so which the tenant sees first is not part of the contract (#3774); the job's own
/// requests, each caused by the one before, are.
async fn received_apart_from_the_retention_read(stand: &Stand) -> (usize, Vec<String>) {
    let indexes = format!("GET {INDEXES}");
    let seen = stand.received().await;
    let reads = seen.iter().filter(|line| **line == indexes).count();
    let rest = seen.into_iter().filter(|line| *line != indexes).collect();
    (reads, rest)
}

async fn with_indexes(stand: &Stand) {
    stand.get_indexes("indexes").await;
}

#[tokio::test]
async fn execute_on_a_native_plan_reads_the_retention_then_runs_the_job_and_deletes_it() {
    let stand = Stand::new().await;
    stand.happy().await;
    with_indexes(&stand).await;
    let measured = executed(&stand, &stand.cancel.clone(), None).await.unwrap();
    assert_eq!(measured.plan, Some(PlanKind::Native));
    assert_eq!(measured.fidelity, Some(Fidelity::Native));
    assert_eq!(
        received_apart_from_the_retention_read(&stand).await,
        (
            1,
            vec![
                format!("POST {JOBS}"),
                format!("GET {JOB}"),
                format!("GET {SIGNALS}"),
                format!("DELETE {JOB}"),
            ]
        )
    );
}

#[tokio::test]
async fn execute_cancelled_during_a_poll_cancels_and_deletes_before_it_returns() {
    let stand = running_job(Duration::from_millis(2_000)).await;
    with_indexes(&stand).await;
    let token = stand.cancel.clone();
    let canceller = cancel_on_seeing(&stand, format!("GET {JOB}"));
    let (_, ()) = tokio::join!(executed(&stand, &token, None), canceller);
    assert_eq!(
        received_apart_from_the_retention_read(&stand).await,
        (1, the_four())
    );
}

#[tokio::test]
async fn execute_past_its_deadline_during_a_poll_cancels_and_deletes_before_it_returns() {
    let stand = running_job(Duration::from_millis(6_000)).await;
    with_indexes(&stand).await;
    let _ = executed(
        &stand,
        &stand.cancel.clone(),
        Some(Duration::from_millis(1_500)),
    )
    .await;
    assert_eq!(
        received_apart_from_the_retention_read(&stand).await,
        (1, the_four())
    );
}

#[tokio::test]
async fn a_job_that_may_remain_when_the_request_was_dropped_is_logged_through_execute() {
    // The create answers 504 after 400 ms, the lookup answers 500, and the run
    // is cancelled at 150 ms: nobody listens when the task finds out.
    let (logged, _guard) = capture();
    let stand = Stand::new().await;
    stand
        .on(
            "POST",
            JOBS,
            answer("error_gateway_timeout").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.on("GET", JOBS, ResponseTemplate::new(500)).await;
    with_indexes(&stand).await;
    let token = stand.cancel.clone();
    let canceller = cancel_on_seeing(&stand, format!("POST {JOBS}"));
    let (_, ()) = tokio::join!(executed(&stand, &token, None), canceller);
    let text = logged.text();
    assert!(text.contains("ERROR"), "{text}");
    assert!(text.contains("may remain on the tenant"), "{text}");
    assert!(text.contains(NAME), "{text}");
    assert!(!text.contains(VENDOR_WORDS), "{text}");
}

#[tokio::test]
async fn a_run_past_its_deadline_whose_job_cannot_be_deleted_says_so_in_the_result_and_the_log() {
    // The budget ends while the job runs; the cancel and the delete are
    // answered 500: the answer is a lower bound and carries the note, and the
    // job's name is on the log, not in the report (backtest 1.4).
    let (logged, _guard) = capture();
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on(
            "GET",
            JOB,
            answer("job_running").set_delay(Duration::from_millis(6_000)),
        )
        .await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(500)).await;
    with_indexes(&stand).await;
    let measured = executed(
        &stand,
        &stand.cancel.clone(),
        Some(Duration::from_millis(1_500)),
    )
    .await
    .expect("a deadline is an answer, not an error");
    assert!(
        measured.notes.contains(&Note::JobMayRemain),
        "{:?}",
        measured.notes
    );
    assert!(measured.lower_bound.contains(&LowerBound::TimedOut));
    let text = logged.text();
    assert!(text.contains("ERROR"), "{text}");
    assert!(text.contains(NAME), "{text}");
    assert!(!format!("{measured:?}").contains(NAME));
}

#[tokio::test]
async fn settle_returns_the_jobs_that_may_remain_and_logs_each_once() {
    let (logged, _guard) = capture();
    let stand = Stand::new().await;
    stand
        .on(
            "POST",
            JOBS,
            answer("error_gateway_timeout").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.on("GET", JOBS, ResponseTemplate::new(500)).await;
    let request = day();
    // The request is dropped while the create is on the wire.
    let dropped = tokio::select! {
        biased;
        () = tokio::time::sleep(Duration::from_millis(500)) => None,
        answer = stand.backtest.native(stand.cx(), &request) => Some(answer),
    };
    assert!(dropped.is_none());
    let left = stand.backtest.settle().await;
    assert_eq!(left, [NAME.to_owned()]);
    // Taken: a second settle has nothing more to say.
    assert_eq!(stand.backtest.settle().await, Vec::<String>::new());
    assert_eq!(logged.text().matches("may remain on the tenant").count(), 1);
}

#[tokio::test]
async fn a_finished_job_whose_delete_fails_after_the_request_was_dropped_is_named_with_its_id() {
    let (logged, _guard) = capture();
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer("job_completed")).await;
    stand
        .on(
            "GET",
            SIGNALS,
            answer("signals_three").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.on("DELETE", JOB, ResponseTemplate::new(500)).await;
    let request = day();
    let dropped = tokio::select! {
        biased;
        () = tokio::time::sleep(Duration::from_millis(500)) => None,
        answer = stand.backtest.native(stand.cx(), &request) => Some(answer),
    };
    assert!(dropped.is_none());
    let left = stand.backtest.settle().await;
    assert_eq!(left, [format!("{NAME} (job job-1)")]);
    assert!(logged.text().contains("may remain on the tenant"));
}

#[tokio::test]
async fn settle_waits_for_nothing_while_a_job_is_live_and_never_aborts_it() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on(
            "GET",
            JOB,
            answer("job_completed").set_delay(Duration::from_millis(500)),
        )
        .await;
    stand.on("GET", SIGNALS, answer("signals_three")).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    let request = day();
    let live = stand.backtest.native(stand.cx(), &request);
    let settling = async {
        tokio::time::sleep(Duration::from_millis(100)).await;
        // The live job is nobody's orphan: settle returns at once, and
        // abandoning it (the timeout) does not touch the job.
        let started = std::time::Instant::now();
        let left = tokio::time::timeout(Duration::from_millis(300), stand.backtest.settle())
            .await
            .expect("settle waited for a live job");
        (left, started.elapsed())
    };
    let (result, (left, took)) = tokio::join!(live, settling);
    assert_eq!(result.unwrap().alerts.len(), 3);
    assert_eq!(left, Vec::<String>::new());
    assert!(took < Duration::from_millis(250), "{took:?}");
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
    assert_eq!(stand.count(&format!("PATCH {CANCEL}")).await, 0);
}

#[tokio::test]
async fn a_settle_that_is_dropped_leaves_an_orphans_cleanup_running() {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on(
            "GET",
            JOB,
            answer("job_running").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand
        .on(
            "DELETE",
            JOB,
            ResponseTemplate::new(204).set_delay(Duration::from_millis(1_500)),
        )
        .await;
    let request = day();
    let dropped = tokio::select! {
        biased;
        () = tokio::time::sleep(Duration::from_millis(500)) => None,
        answer = stand.backtest.native(stand.cx(), &request) => Some(answer),
    };
    assert!(dropped.is_none());
    // Waiting is abandoned (an MCP request cancelled): the cleanup goes on.
    let _ = tokio::time::timeout(Duration::from_millis(100), stand.backtest.settle()).await;
    tokio::time::sleep(Duration::from_millis(2_500)).await;
    assert_eq!(stand.count(&format!("PATCH {CANCEL}")).await, 1);
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
    assert_eq!(stand.backtest.settle().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_settle_whose_bound_runs_out_reports_the_unfinished_job_and_leaves_it_running() {
    let (logged, _guard) = capture();
    let clock = Arc::new(Recorded::default());
    let stand = Stand::unregistered(true).await;
    let backtest = DatadogBacktest::new(clock)
        .with_run_id("run-1")
        .with_settle_wait(Duration::from_millis(200));
    backtest.configure(&stand.tenant, &OPTED_IN);
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on(
            "GET",
            JOB,
            answer("job_running").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand
        .on(
            "DELETE",
            JOB,
            ResponseTemplate::new(204).set_delay(Duration::from_millis(3_000)),
        )
        .await;
    let request = day();
    let dropped = tokio::select! {
        biased;
        () = tokio::time::sleep(Duration::from_millis(500)) => None,
        answer = backtest.native(stand.cx(), &request) => Some(answer),
    };
    assert!(dropped.is_none());
    let started = std::time::Instant::now();
    let left = backtest.settle().await;
    assert!(
        started.elapsed() < Duration::from_millis(700),
        "{:?}",
        started.elapsed()
    );
    assert_eq!(left, [NAME.to_owned()]);
    assert!(logged.text().contains("may remain on the tenant"));
    // The task was not aborted: its delete still goes out.
    tokio::time::sleep(Duration::from_millis(3_500)).await;
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn one_runs_settle_does_not_wait_for_or_report_another_runs_jobs() {
    // Run A is cancelled (an orphan with a slow delete); run B starts a job
    // after it and finishes normally. A's settle waits for A's cleanup only,
    // B's job is never aborted and B's answer is its own.
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on(
            "GET",
            JOB,
            answer("job_running").set_delay(Duration::from_millis(6_000)),
        )
        .await;
    stand.on("GET", SIGNALS, answer("signals_three")).await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(204)).await;
    stand.get_indexes("indexes").await;
    let cancel_a = CancellationToken::new();
    let cancel_b = CancellationToken::new();
    let canceller = {
        let cancel_a = cancel_a.clone();
        async move {
            tokio::time::sleep(Duration::from_millis(500)).await;
            cancel_a.cancel();
        }
    };
    let (a, b, ()) = tokio::join!(
        executed(&stand, &cancel_a, None),
        executed(&stand, &cancel_b, Some(Duration::from_secs(2))),
        canceller
    );
    let _ = a;
    // B ran its own job to the end or was bounded by its own budget; whatever
    // it came to, it was not told about A's cancel and its task was not
    // aborted: the tenant saw a delete for each job.
    let _ = b;
    assert!(stand.count(&format!("DELETE {JOB}")).await >= 1);
    assert_eq!(
        stand.count(&format!("POST {JOBS}")).await,
        stand.count(&format!("DELETE {JOB}")).await
    );
}

/// A stand whose job fails at the poll with `poll`, and whose cancel and
/// delete answer `cancel` and `delete`.
async fn failing_job(poll: &str, cancel: u16, delete: u16) -> Stand {
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand.on("GET", JOB, answer(poll)).await;
    stand
        .on("PATCH", CANCEL, ResponseTemplate::new(cancel))
        .await;
    stand.on("DELETE", JOB, ResponseTemplate::new(delete)).await;
    with_indexes(&stand).await;
    stand
}

#[tokio::test]
async fn a_refused_rule_whose_job_cannot_be_deleted_still_carries_the_note() {
    // `rule_configuration`, the cancel answers 409 and the delete 403: the run
    // fails (Refused) and a job may remain, which the error says.
    let stand = failing_job("job_failed_rule", 409, 403).await;
    let error = executed(&stand, &stand.cancel.clone(), None)
        .await
        .expect_err("a refused rule is no count");
    assert!(error.job_may_remain(), "{error:?}");
    assert!(matches!(error.cause(), ExecError::Rejected(_)), "{error:?}");
    assert_eq!(error.reason(), "query_rejected");
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
    // The message holds neither the job's name nor its id; the error names
    // the job (backtest 1.4), for a caller with no report to carry the note.
    let shown = error.to_string();
    assert!(!shown.contains(NAME), "{shown}");
    assert!(!shown.contains("job-1"), "{shown}");
    assert_eq!(error.jobs(), [format!("{NAME} (job job-1)")]);
}

#[tokio::test]
async fn a_failure_with_no_job_to_name_has_no_jobs() {
    let stand = failing_job("error_forbidden", 204, 204).await;
    let error = executed(&stand, &stand.cancel.clone(), None)
        .await
        .expect_err("a forbidden poll is no count");
    assert!(!error.job_may_remain(), "{error:?}");
    assert!(error.jobs().is_empty());
}

#[tokio::test]
async fn a_cancelled_run_whose_job_may_remain_is_cancelled_and_names_the_job() {
    // Cancel during the poll, the delete answers 500: a job may remain. The
    // run is cancelled (it reports nothing for the tenant), and its error
    // names the job for a caller with no report.
    let stand = Stand::new().await;
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on(
            "GET",
            JOB,
            answer("job_running").set_delay(Duration::from_millis(6_000)),
        )
        .await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand.on("DELETE", JOB, ResponseTemplate::new(500)).await;
    with_indexes(&stand).await;
    let canceller = cancel_on_seeing(&stand, format!("GET {JOB}"));
    let token = stand.cancel.clone();
    let (result, ()) = tokio::join!(executed(&stand, &token, None), canceller);
    let error = result.expect_err("a cancelled run is no count");
    assert!(matches!(error.cause(), ExecError::Cancelled), "{error:?}");
    assert!(error.job_may_remain(), "{error:?}");
    assert_eq!(error.jobs(), [format!("{NAME} (job job-1)")]);
    assert_eq!(error.reason(), "interrupted");
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn a_delete_confirmed_after_settle_gave_up_leaves_nothing_pending() {
    let own = NAME.replace("run-1", "pending-3");
    let stand = Stand::unregistered(true).await;
    let backtest = DatadogBacktest::new(Arc::new(Recorded::default()))
        .with_run_id("pending-3")
        .with_settle_wait(Duration::from_millis(200));
    backtest.configure(&stand.tenant, &OPTED_IN);
    stand.on("POST", JOBS, answer("job_created")).await;
    stand
        .on(
            "GET",
            JOB,
            answer("job_running").set_delay(Duration::from_millis(2_000)),
        )
        .await;
    stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
    stand
        .on(
            "DELETE",
            JOB,
            ResponseTemplate::new(204).set_delay(Duration::from_millis(1_500)),
        )
        .await;
    let request = day();
    let dropped = tokio::select! {
        biased;
        () = tokio::time::sleep(Duration::from_millis(500)) => None,
        answer = backtest.native(stand.cx(), &request) => Some(answer),
    };
    assert!(dropped.is_none());
    // `settle` gives up: the job is reported, and listed.
    assert_eq!(backtest.settle().await, std::slice::from_ref(&own));
    assert!(pending_jobs().contains(&own));
    // The task then confirms the delete: nothing remains, nothing is listed.
    for _ in 0..500 {
        if !pending_jobs().contains(&own) {
            break;
        }
        tokio::time::sleep(Duration::from_millis(20)).await;
    }
    assert!(!pending_jobs().contains(&own), "{:?}", pending_jobs());
    assert_eq!(stand.count(&format!("DELETE {JOB}")).await, 1);
}

#[tokio::test]
async fn a_forbidden_poll_whose_job_cannot_be_deleted_still_carries_the_note() {
    let stand = failing_job("error_forbidden", 403, 403).await;
    let error = executed(&stand, &stand.cancel.clone(), None)
        .await
        .expect_err("a forbidden poll is no count");
    assert!(error.job_may_remain(), "{error:?}");
    assert!(
        matches!(error.cause(), ExecError::Connector(_)),
        "{error:?}"
    );
    assert_eq!(error.reason(), "credentials");
}

#[tokio::test]
async fn a_failure_with_the_job_deleted_carries_no_note() {
    let stand = failing_job("error_forbidden", 204, 204).await;
    let error = executed(&stand, &stand.cancel.clone(), None)
        .await
        .expect_err("a forbidden poll is no count");
    assert!(!error.job_may_remain(), "{error:?}");
    assert_eq!(error.reason(), "credentials");
}

#[test]
fn the_job_that_may_remain_is_logged_on_a_multi_thread_runtime_too() {
    // The CLI sets its log layer for the calling thread only, and runs the
    // tenant's work on workers: the job's own task must log through the
    // caller's dispatcher.
    let logged = Logged::default();
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap();
    let measured = tracing::subscriber::with_default(logged.clone(), || {
        runtime.block_on(async {
            let stand = Stand::new().await;
            stand.on("POST", JOBS, answer("job_created")).await;
            stand
                .on(
                    "GET",
                    JOB,
                    answer("job_running").set_delay(Duration::from_millis(6_000)),
                )
                .await;
            stand.on("PATCH", CANCEL, ResponseTemplate::new(204)).await;
            stand.on("DELETE", JOB, ResponseTemplate::new(500)).await;
            with_indexes(&stand).await;
            executed(
                &stand,
                &stand.cancel.clone(),
                Some(Duration::from_millis(1_500)),
            )
            .await
        })
    });
    assert!(measured.unwrap().notes.contains(&Note::JobMayRemain));
    let text = logged.text();
    assert!(text.contains("ERROR"), "{text}");
    assert!(text.contains(NAME), "{text}");
}

#[tokio::test]
async fn pending_jobs_lists_a_job_from_its_create_to_its_delete() {
    let own = NAME.replace("run-1", "pending-1");
    let stand = running_job(Duration::from_millis(1_500)).await;
    let backtest = stand.backtest.clone().with_run_id("pending-1");
    assert!(!pending_jobs().contains(&own));
    let request = day();
    let cx = stand.cx();
    let native = backtest.native(cx, &request);
    tokio::pin!(native);
    let listed = tokio::select! {
        _ = &mut native => false,
        listed = async {
            loop {
                if pending_jobs().contains(&own) {
                    break true;
                }
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
        } => listed,
    };
    assert!(listed, "a job being made is pending");
    stand.cancel.cancel();
    let _ = native.await;
    let _ = backtest.settle().await;
    assert!(
        !pending_jobs().contains(&own),
        "a job deleted is not pending"
    );
}

#[tokio::test]
async fn pending_jobs_keeps_a_job_that_may_remain() {
    let stand = failing_job("error_forbidden", 403, 403).await;
    let _ = stand.backtest.clone().with_run_id("pending-2");
    let own = NAME.replace("run-1", "pending-2");
    let request = day();
    let _ = stand.native(&request).await;
    assert!(
        pending_jobs().iter().any(|job| job.starts_with(&own)),
        "{:?}",
        pending_jobs()
    );
}
