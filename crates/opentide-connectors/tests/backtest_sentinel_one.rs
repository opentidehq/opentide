//! SentinelOne's backtester (`opentide_connectors::backtest::sentinel_one`)
//! against a stand-in tenant (wiremock): the job it starts and polls, a span
//! cut into chunks and clamped to each chunk's half-open window, the row cap
//! and the console's own count, a job that was cut, cancelled or failed, a
//! refused token, a rate limit, a 5xx, the pace, and what a failure says. The
//! answers are the synthetic fixtures of
//! `tests/fixtures/backtest/sentinel_one/` (see its README); the row caps are
//! generated.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::Clock;
use opentide_connectors::backtest::exec::read_timeout;
use opentide_connectors::backtest::sentinel_one::{self, Pace, SentinelOneBacktest, shared_pace};
use opentide_connectors::backtest::slots::key_of;
use opentide_connectors::backtest::{
    Backtester, BinsRequest, Invocation, NativeRequest, Rows, RowsRequest, SourceEvents,
    SourceRequest,
};
use opentide_connectors::connector::{BoxFuture, TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode;
use opentide_connectors::pace::{Clock as PaceClock, Pacer};
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Tenant, TenantLabel,
    backtest_connection,
};
use opentide_core::LanguageId;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const TOKEN: &str = "s3cr3t-api-token";
const QUERY_PATH: &str = "/web/api/v2.1/dv/events/pq";
const PING_PATH: &str = "/web/api/v2.1/dv/events/pq-ping";
/// 2026-12-01T10:00:00Z in epoch milliseconds.
const T0: i64 = 1_796_119_200_000;
const HOUR_MS: i64 = 3_600_000;

/// A fixture's `answer`, as the stand-in serves it, and its header read.
fn fixture(name: &str) -> serde_json::Value {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/sentinel_one")
        .join(format!("{name}.json"));
    let whole: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    assert_eq!(whole["synthetic"], true, "{name} must say it is synthetic");
    whole["answer"].clone()
}

fn at(text: &str) -> Timestamp {
    text.parse().unwrap()
}

fn span(from: &str, to: &str) -> TimeWindow {
    TimeWindow {
        start: at(from),
        end: at(to),
    }
}

/// A clock a test moves: a sleep is recorded and takes no time, so a wait is
/// asserted by value and a test never sleeps.
#[derive(Default)]
struct Manual {
    nanos: AtomicU64,
    sleeps: Mutex<Vec<Duration>>,
}

impl Manual {
    fn sleeps(&self) -> Vec<Duration> {
        self.sleeps.lock().unwrap().clone()
    }
}

impl PaceClock for Manual {
    fn now(&self) -> Duration {
        Duration::from_nanos(self.nanos.load(Ordering::SeqCst))
    }

    fn sleep<'a>(
        &'a self,
        duration: Duration,
        cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<(), ConnectorError>> {
        Box::pin(async move {
            if cancel.is_cancelled() {
                return Err(ConnectorError::Cancelled);
            }
            self.sleeps.lock().unwrap().push(duration);
            self.nanos.fetch_add(
                u64::try_from(duration.as_nanos()).unwrap(),
                Ordering::SeqCst,
            );
            Ok(())
        })
    }
}

/// A stand-in tenant: the console in one server.
struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    clock: Arc<Manual>,
}

impl Stand {
    async fn new() -> Self {
        Self::build("soc", RetryPolicy::none(), Duration::from_secs(120)).await
    }

    async fn named(name: &str) -> Self {
        Self::build(name, RetryPolicy::none(), Duration::from_secs(120)).await
    }

    async fn with_retry(retry: RetryPolicy) -> Self {
        Self::build("soc", retry, Duration::from_secs(120)).await
    }

    /// A tenant connected as the executor connects one: `backtest_connection`
    /// on the settings [`http_settings`] makes of `base` and the backtester's
    /// own limits, so a request may wait [`Limits::request_timeout`].
    async fn through_backtest_connection(timeout: Duration) -> Self {
        Self::connect("soc", RetryPolicy::none(), timeout, true).await
    }

    async fn build(name: &str, retry: RetryPolicy, timeout: Duration) -> Self {
        Self::connect(name, retry, timeout, false).await
    }

    async fn connect(name: &str, retry: RetryPolicy, timeout: Duration, through: bool) -> Self {
        let server = MockServer::start().await;
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}\"\napi_token = \"$S1_API_TOKEN\"\naccount_id = 4242\nsite_id = 77\n",
            server.uri()
        ))
        .unwrap();
        let env = Environment::default().with("S1_API_TOKEN", TOKEN);
        let settings = HttpSettings {
            retry,
            timeout,
            ..HttpSettings::default()
        };
        let (tenant, http) = if through {
            let (tenant, http, _) =
                backtest_connection("sentinel_one", name, &setup, None, &env, &settings, None)
                    .unwrap();
            (tenant, http)
        } else {
            let tenant = Tenant::from_setup(
                "sentinel_one",
                name,
                &setup,
                &env,
                Mode::Required,
                &settings,
            )
            .unwrap();
            let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
            (tenant, http)
        };
        Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            clock: Arc::new(Manual::default()),
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    /// A backtester on a pace of its own, on this stand's manual clock (never
    /// the process's, so tests never spend one another's calls).
    fn backtester(&self) -> SentinelOneBacktest {
        SentinelOneBacktest::new().paced(Pace::on(
            Pacer::with_clock(1_000, Duration::from_secs(60), self.clock.clone()),
            2,
        ))
    }

    /// The bodies of the starts the console received.
    async fn starts(&self) -> Vec<serde_json::Value> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.url.path() == QUERY_PATH)
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }

    async fn polls(&self) -> usize {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .filter(|request| request.url.path() == PING_PATH)
            .count()
    }

    async fn total(&self) -> usize {
        self.server.received_requests().await.unwrap().len()
    }

    /// Every start answered with `body`.
    async fn start_with(&self, status: u16, body: &serde_json::Value) {
        Mock::given(method("POST"))
            .and(path(QUERY_PATH))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    async fn start(&self, name: &str) {
        self.start_with(200, &fixture(name)).await;
    }

    /// The next start answered with `body`, once.
    async fn start_once(&self, name: &str) {
        Mock::given(method("POST"))
            .and(path(QUERY_PATH))
            .respond_with(ResponseTemplate::new(200).set_body_json(fixture(name)))
            .up_to_n_times(1)
            .mount(&self.server)
            .await;
    }

    /// Every poll answered with `body`.
    async fn poll_with(&self, status: u16, body: &serde_json::Value) {
        Mock::given(method("GET"))
            .and(path(PING_PATH))
            .and(query_param("queryId", "q-1"))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    async fn poll(&self, name: &str) {
        self.poll_with(200, &fixture(name)).await;
    }

    async fn status(&self, method_name: &str, route: &str, status: u16) {
        Mock::given(method(method_name))
            .and(path(route))
            .respond_with(ResponseTemplate::new(status))
            .mount(&self.server)
            .await;
    }
}

fn rows_request(from: &str, to: &str) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: "event.type = 'Process Creation' and src.process.name = 'cmd.exe'".into(),
        language: LanguageId::TideYaml,
        span: span(from, to),
        columns: vec!["endpoint.name".into(), "src.process.user".into()],
        chunk_hint: None,
        clock: Clock::Event,
    }
}

const HOUR: (&str, &str) = ("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");

fn one_hour() -> RowsRequest {
    rows_request(HOUR.0, HOUR.1)
}

fn only_truncated() -> Rows {
    Rows {
        observations: Vec::new(),
        truncated: true,
        partial: false,
    }
}

/// An answer of `count` finished rows of one time each, that says `total`
/// matches when it is given.
fn records_with_total(count: usize, total: Option<u64>) -> serde_json::Value {
    let mut answer = records(count);
    if let Some(total) = total {
        answer["data"]["matchCount"] = total.into();
    }
    answer
}

/// An answer of `count` finished rows of one time each.
fn records(count: usize) -> serde_json::Value {
    let rows: Vec<serde_json::Value> = (0..count)
        .map(|_| serde_json::json!([T0, "ws", "alice"]))
        .collect();
    serde_json::json!({"data": {
        "status": "FINISHED", "queryId": "q-1",
        "columns": [{"name": "event.time"}, {"name": "endpoint.name"}, {"name": "src.process.user"}],
        "data": rows,
    }})
}

fn limit_of(start: &serde_json::Value) -> i64 {
    start["limit"].as_i64().unwrap()
}

// --- the request ------------------------------------------------------------

#[tokio::test]
async fn a_row_query_is_one_post_with_the_rules_text_the_window_and_the_scope() {
    let stand = Stand::new().await;
    stand.start("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    let sent = stand.server.received_requests().await.unwrap();
    assert_eq!(sent.len(), 1);
    let start = &sent[0];
    assert_eq!(start.method.as_str(), "POST");
    assert_eq!(
        start.headers.get("authorization").unwrap(),
        format!("ApiToken {TOKEN}").as_str()
    );
    assert_eq!(
        start.headers.get("content-type").unwrap(),
        "application/json"
    );
    let body: serde_json::Value = serde_json::from_slice(&start.body).unwrap();
    assert_eq!(
        body,
        serde_json::json!({
            "query": "event.type = 'Process Creation' and src.process.name = 'cmd.exe'\n\
                      | columns event.time, endpoint.name, src.process.user",
            "fromDate": "2026-12-01T10:00:00.000Z",
            "toDate": "2026-12-01T11:00:00.000Z",
            "limit": 20_001,
            "accountIds": ["4242"],
            "siteIds": ["77"],
        })
    );
}

#[tokio::test]
async fn a_name_that_is_not_plain_leaves_the_text_as_it_is() {
    let stand = Stand::new().await;
    stand.start("rows").await;
    let request = RowsRequest {
        scope: Vec::new(),
        columns: vec!["endpoint.name".into(), "src process".into()],
        ..one_hour()
    };
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        stand.starts().await[0]["query"],
        "event.type = 'Process Creation' and src.process.name = 'cmd.exe'"
    );
}

#[tokio::test]
async fn the_rows_are_read_by_name_with_epoch_and_iso_times() {
    let stand = Stand::new().await;
    stand.start("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    let seen: Vec<(Timestamp, Vec<String>)> = rows
        .observations
        .iter()
        .map(|o| (o.at, o.group.clone()))
        .collect();
    assert_eq!(
        seen,
        [
            (
                at("2026-12-01T10:00:00Z"),
                vec!["ws-01".into(), "alice".into()]
            ),
            (
                at("2026-12-01T10:01:00Z"),
                vec!["ws-é".into(), "Zoë".into()]
            ),
            (
                at("2026-12-01T10:02:30.5Z"),
                vec!["ws-02".into(), String::new()]
            ),
        ]
    );
    assert!(!rows.truncated && !rows.partial);
}

#[tokio::test]
async fn a_query_that_matches_nothing_is_empty_not_truncated() {
    let stand = Stand::new().await;
    stand.start("empty").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, Rows::default());
}

#[tokio::test]
async fn an_empty_text_and_another_clock_are_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    let blank = RowsRequest {
        scope: Vec::new(),
        text: "  \n ".into(),
        ..one_hour()
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &blank)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest has no PowerQuery to send on soc"
    );
    let ingest = RowsRequest {
        scope: Vec::new(),
        clock: Clock::Ingest,
        ..one_hour()
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &ingest)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "SentinelOne is read on the event's own time only, on soc"
    );
    assert!(matches!(error, ConnectorError::Refused { .. }));
    assert_eq!(stand.total().await, 0);
}

// --- the job: polling -----------------------------------------------------------

#[tokio::test]
async fn a_running_job_is_polled_by_its_id_until_it_finishes() {
    let stand = Stand::new().await;
    stand.start("running").await;
    stand.poll("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.polls().await, 1);
    assert_eq!(stand.clock.sleeps(), [Duration::from_millis(500)]);
    let sent = stand.server.received_requests().await.unwrap();
    let poll = sent.iter().find(|r| r.url.path() == PING_PATH).unwrap();
    assert_eq!(poll.method.as_str(), "GET");
    assert_eq!(poll.url.query(), Some("queryId=q-1"));
    assert_eq!(
        poll.headers.get("authorization").unwrap(),
        format!("ApiToken {TOKEN}").as_str()
    );
}

#[tokio::test]
async fn the_wait_between_polls_doubles_up_to_five_seconds() {
    let stand = Stand::new().await;
    stand.start("running").await;
    // five polls still running, then finished
    for _ in 0..5 {
        Mock::given(method("GET"))
            .and(path(PING_PATH))
            .respond_with(ResponseTemplate::new(200).set_body_json(fixture("running")))
            .up_to_n_times(1)
            .mount(&stand.server)
            .await;
    }
    stand.poll("rows").await;
    stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(
        stand.clock.sleeps(),
        [
            Duration::from_millis(500),
            Duration::from_secs(1),
            Duration::from_secs(2),
            Duration::from_secs(4),
            Duration::from_secs(5),
            Duration::from_secs(5),
        ]
    );
}

#[tokio::test]
async fn a_job_that_outlives_ten_minutes_is_truncated_and_the_start_is_sent_once() {
    let stand = Stand::new().await;
    stand.start("running").await;
    stand.poll("running").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, only_truncated());
    assert_eq!(stand.starts().await.len(), 1);
    // the waits add up to the ten minutes and no more than one poll past them
    let waited: Duration = stand.clock.sleeps().iter().sum();
    assert!(waited >= sentinel_one::MAX_JOB, "{waited:?}");
    assert!(
        waited < sentinel_one::MAX_JOB + Duration::from_secs(6),
        "{waited:?}"
    );
}

#[tokio::test]
async fn a_timed_out_job_is_truncated() {
    let stand = Stand::new().await;
    stand.start("timed_out").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, only_truncated());
}

#[tokio::test]
async fn a_cancelled_job_keeps_its_rows_and_says_partial() {
    let stand = Stand::new().await;
    stand.start("cancelled").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(rows.partial);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_failed_job_is_a_refused_query_with_fixed_text_and_no_vendor_text() {
    let stand = Stand::new().await;
    stand.start("failed").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "SentinelOne could not run the backtest's PowerQuery on soc"
    );
    let shown = format!("{error:?}");
    for leak in [TOKEN, "ceo", "cannot run"] {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
}

#[tokio::test]
async fn a_running_job_with_no_id_is_refused() {
    let stand = Stand::new().await;
    stand.start("running_without_id").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "SentinelOne returned no query id for the backtest on soc"
    );
    assert_eq!(stand.polls().await, 0);
}

#[tokio::test]
async fn an_answer_with_no_data_or_with_a_row_that_is_no_list_is_refused() {
    for name in ["no_data", "bad_row"] {
        let stand = Stand::new().await;
        stand.start(name).await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &one_hour())
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "SentinelOne answered the backtest's PowerQuery on soc with no result",
            "{name}"
        );
    }
}

#[tokio::test]
async fn a_status_200_with_no_json_is_refused() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(ResponseTemplate::new(200).set_body_string("<html>sign in</html>"))
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "SentinelOne answered the backtest's PowerQuery on soc with no result"
    );
}

#[tokio::test]
async fn a_row_with_no_readable_time_is_refused_not_dropped() {
    let stand = Stand::new().await;
    stand.start("no_time").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "SentinelOne answered the backtest's PowerQuery on soc with a row that cannot be read"
    );
}

// --- chunks and the half-open window ---------------------------------------------

#[tokio::test]
async fn a_row_at_the_end_of_the_window_is_not_in_it_and_one_at_its_start_is() {
    let stand = Stand::new().await;
    stand.start("boundary").await;
    let request = RowsRequest {
        scope: Vec::new(),
        columns: vec!["endpoint.name".into()],
        ..one_hour()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let names: Vec<&str> = rows
        .observations
        .iter()
        .map(|o| o.group[0].as_str())
        .collect();
    // 1 ms before the start and the end itself are out; the start and 1 ms
    // before the end are in
    assert_eq!(names, ["at-from", "last-ms"]);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_row_on_the_edge_between_two_chunks_is_counted_once() {
    let stand = Stand::new().await;
    // chunk 1 [10:00, 11:00) answers a row at 11:00; chunk 2 [11:00, 12:00)
    // answers the same row
    stand.start_once("at_next_chunk").await;
    stand.start_once("at_next_chunk").await;
    let request = RowsRequest {
        scope: Vec::new(),
        columns: vec!["endpoint.name".into()],
        chunk_hint: Some(Duration::from_hours(1)),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T12:00:00Z"),
        ..one_hour()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 1);
    assert_eq!(rows.observations[0].at, at("2026-12-01T11:00:00Z"));
    assert_eq!(stand.starts().await.len(), 2);
}

#[tokio::test]
async fn a_long_span_is_cut_at_multiples_of_the_chunk_one_job_each() {
    let stand = Stand::new().await;
    stand.start("empty").await;
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z")
    };
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let windows: Vec<(String, String)> = stand
        .starts()
        .await
        .iter()
        .map(|b| {
            (
                b["fromDate"].as_str().unwrap().to_owned(),
                b["toDate"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    assert_eq!(
        windows,
        [
            (
                "2026-12-01T10:00:00.000Z".into(),
                "2026-12-02T00:00:00.000Z".into()
            ),
            (
                "2026-12-02T00:00:00.000Z".into(),
                "2026-12-03T00:00:00.000Z".into()
            ),
            (
                "2026-12-03T00:00:00.000Z".into(),
                "2026-12-03T10:00:00.000Z".into()
            ),
        ]
    );
}

#[tokio::test]
async fn a_span_of_exactly_one_chunk_is_one_job() {
    let stand = Stand::new().await;
    stand.start("empty").await;
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z")
    };
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.starts().await.len(), 1);
}

// --- the cap ------------------------------------------------------------------------

/// The rows `answer` gives a one-hour window, and whether they are truncated.
async fn read_one_hour(answer: &serde_json::Value) -> (usize, bool) {
    let stand = Stand::new().await;
    stand.start_with(200, answer).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    (rows.observations.len(), rows.truncated)
}

#[tokio::test]
async fn an_answer_that_holds_the_consoles_cap_with_no_count_is_truncated() {
    // the console stops at 20,000: with nothing to compare, that is a cap
    assert_eq!(read_one_hour(&records(20_000)).await, (20_000, true));
}

#[tokio::test]
async fn with_the_consoles_count_equal_to_the_rows_the_cap_is_complete() {
    assert_eq!(
        read_one_hour(&records_with_total(20_000, Some(20_000))).await,
        (20_000, false)
    );
}

#[tokio::test]
async fn with_the_consoles_count_above_the_rows_it_is_truncated_at_any_size() {
    assert_eq!(
        read_one_hour(&records_with_total(20_000, Some(20_001))).await,
        (20_000, true)
    );
    assert_eq!(
        read_one_hour(&records_with_total(3, Some(4))).await,
        (3, true)
    );
    // a count below the rows is no cap
    assert_eq!(
        read_one_hour(&records_with_total(3, Some(2))).await,
        (3, false)
    );
}

#[tokio::test]
async fn a_stand_in_that_answers_past_the_cap_is_clamped_and_truncated() {
    assert_eq!(read_one_hour(&records(20_001)).await, (20_000, true));
}

#[tokio::test]
async fn one_below_the_cap_is_complete() {
    let stand = Stand::new().await;
    stand.start_with(200, &records(19_999)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 19_999);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_chunk_asks_for_the_rows_the_cap_leaves_and_one_more() {
    let stand = Stand::new().await;
    // chunk 1 holds 19,999 rows; chunk 2, which may hold the 1 the cap leaves,
    // answers one row of its window
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(ResponseTemplate::new(200).set_body_json(records(19_999)))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    let second = serde_json::json!({"data": {
        "status": "FINISHED", "queryId": "q-1",
        "columns": [{"name": "event.time"}],
        "data": [[T0 + HOUR_MS]],
    }});
    stand.start_with(200, &second).await;
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(1)),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T12:00:00Z"),
        ..no_columns()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let limits: Vec<i64> = stand.starts().await.iter().map(limit_of).collect();
    // the second asks for the 1 the cap leaves, and one more
    assert_eq!(limits, [20_001, 2]);
    // exactly the cap across two chunks is complete
    assert_eq!(rows.observations.len(), 20_000);
    assert!(!rows.truncated);
}

fn no_columns() -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        columns: Vec::new(),
        ..one_hour()
    }
}

#[tokio::test]
async fn the_cap_held_across_chunks_asks_for_one_and_one_row_more_is_truncated() {
    let stand = Stand::new().await;
    // chunk 1 holds 20,000 rows of the window; chunk 2's answer has one row in its window
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(records_with_total(20_000, Some(20_000))),
        )
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    let second = serde_json::json!({"data": {
        "status": "FINISHED", "queryId": "q-1",
        "columns": [{"name": "event.time"}],
        "data": [[T0 + HOUR_MS]],
    }});
    stand.start_with(200, &second).await;
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(1)),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T12:00:00Z"),
        ..no_columns()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let limits: Vec<i64> = stand.starts().await.iter().map(limit_of).collect();
    assert_eq!(limits, [20_001, 1]);
    assert_eq!(rows.observations.len(), 20_000);
    assert!(rows.truncated);
}

#[tokio::test]
async fn a_row_clamped_out_at_the_windows_end_still_shows_the_overflow() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(records_with_total(20_000, Some(20_000))),
        )
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    // chunk 2 asks for 1 and gets one row at its own end (the dates are
    // inclusive): dropped from the window, but it is the one more
    let at_end = serde_json::json!({"data": {
        "status": "FINISHED", "queryId": "q-1",
        "columns": [{"name": "event.time"}],
        "data": [[T0 + 2 * HOUR_MS]],
    }});
    stand.start_with(200, &at_end).await;
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(1)),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T12:00:00Z"),
        ..no_columns()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 20_000);
    assert!(rows.truncated);
}

#[tokio::test]
async fn the_consoles_own_count_finds_a_cap_the_rows_do_not_show() {
    let stand = Stand::new().await;
    stand.start("match_count").await;
    let request = RowsRequest {
        scope: Vec::new(),
        columns: vec!["endpoint.name".into()],
        ..one_hour()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(rows.truncated);
    let equal = Stand::new().await;
    equal.start("match_count_equal").await;
    let rows = equal.backtester().rows(equal.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(!rows.truncated);
}

// --- failures: the token, the query, the console -----------------------------------

#[tokio::test]
async fn a_401_and_a_403_are_the_tokens_with_fixed_text_never_a_refused_query() {
    for status in [401, 403] {
        let stand = Stand::new().await;
        stand
            .start_with(
                status,
                &serde_json::json!({"errors": [{"detail": format!("token {TOKEN} may not read endpoint.name = 'ceo'")}]}),
            )
            .await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &one_hour())
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{status}: {error:?}"
        );
        assert_eq!(
            error.to_string(),
            format!("SentinelOne refused the API token on soc (HTTP {status})")
        );
        let shown = format!("{error:?}");
        for leak in [TOKEN, "ceo", "may not read"] {
            assert!(!shown.contains(leak), "{leak} in {shown}");
        }
        // one send: a token is never retried
        assert_eq!(stand.starts().await.len(), 1);
    }
}

#[tokio::test]
async fn a_401_on_a_poll_is_the_token_too() {
    let stand = Stand::new().await;
    stand.start("running").await;
    stand.status("GET", PING_PATH, 401).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Authentication { .. }));
}

#[tokio::test]
async fn an_unset_credential_is_a_missing_credential_before_any_request() {
    let stand = Stand::new().await;
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\napi_token = \"$S1_API_TOKEN\"\naccount_id = 4242\n",
        stand.server.uri()
    ))
    .unwrap();
    let env = Environment::default();
    let tenant = Tenant::from_setup(
        "sentinel_one",
        "soc",
        &setup,
        &env,
        Mode::Counting,
        &HttpSettings::default(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &stand.cancel,
    };
    let backtester = stand.backtester();
    let error = backtester.rows(cx, &one_hour()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::MissingCredential { .. }),
        "{error:?}"
    );
    let source = backtester
        .source_events(
            cx,
            &source_request("event.type = 'x' | group opentide_count = count()"),
        )
        .await
        .unwrap_err();
    assert!(matches!(source, ConnectorError::MissingCredential { .. }));
    assert_eq!(stand.total().await, 0);
}

#[tokio::test]
async fn a_400_and_a_404_are_refused_queries_with_fixed_text() {
    for status in [400, 404] {
        let stand = Stand::new().await;
        stand
            .start_with(
                status,
                &serde_json::json!({"errors": [{"detail": "syntax error near ceo"}]}),
            )
            .await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &one_hour())
            .await
            .unwrap_err();
        assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
        assert_eq!(
            error.to_string(),
            format!("SentinelOne refused the backtest's PowerQuery with HTTP {status} on soc")
        );
        assert!(!format!("{error:?}").contains("ceo"));
    }
}

#[tokio::test]
async fn a_5xx_on_a_start_is_inconclusive_and_the_start_is_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    for status in [500, 502, 503] {
        let stand = Stand::with_retry(retry).await;
        stand.status("POST", QUERY_PATH, status).await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &one_hour())
            .await
            .unwrap_err();
        match &error {
            ConnectorError::Inconclusive {
                status: seen,
                message,
                detail,
                ..
            } => {
                assert_eq!(*seen, status);
                assert_eq!(
                    message,
                    &format!(
                        "SentinelOne answered HTTP {status} to the backtest's PowerQuery on soc"
                    )
                );
                assert_eq!(*detail, None);
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(stand.starts().await.len(), 1, "{status}");
    }
}

#[tokio::test]
async fn a_503_on_a_poll_is_sent_again_under_the_pacer() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.start("running").await;
    Mock::given(method("GET"))
        .and(path(PING_PATH))
        .respond_with(ResponseTemplate::new(503))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.poll("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.polls().await, 2);
    assert_eq!(stand.starts().await.len(), 1);
}

#[tokio::test]
async fn a_504_is_a_truncated_job_and_is_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.status("POST", QUERY_PATH, 504).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, only_truncated());
    assert_eq!(stand.starts().await.len(), 1);

    let polled = Stand::with_retry(retry).await;
    polled.start("running").await;
    polled.status("GET", PING_PATH, 504).await;
    let rows = polled
        .backtester()
        .rows(polled.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, only_truncated());
    assert_eq!(polled.polls().await, 1);
}

#[tokio::test]
async fn a_504_on_one_chunk_keeps_the_rows_of_the_others() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(ResponseTemplate::new(504))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.start("rows").await;
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z")
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    // the second chunk, [00:00, 10:00) of the next day, holds none of the rows'
    // times: only the cut is seen
    assert!(rows.truncated);
    assert!(!rows.partial);
    assert_eq!(stand.starts().await.len(), 2);
}

/// A tenant whose own timeout is 300 ms (so its client reads for at most
/// 600 ms: the connect limit and the timeout), and a console that answers the
/// start after one second.
async fn a_slow_start(through: bool) -> Stand {
    let stand = if through {
        Stand::through_backtest_connection(Duration::from_millis(300)).await
    } else {
        Stand::build("soc", RetryPolicy::none(), Duration::from_millis(300)).await
    };
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("rows"))
                .set_delay(Duration::from_secs(1)),
        )
        .mount(&stand.server)
        .await;
    stand
}

#[tokio::test]
async fn a_start_slower_than_the_tenants_timeout_is_waited_for_through_the_executors_connection() {
    let stand = a_slow_start(true).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_request_that_times_out_is_truncated_and_not_sent_again() {
    // the same answer on a connection that was not raised is cut at 600 ms
    let stand = a_slow_start(false).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, only_truncated());
    assert_eq!(stand.starts().await.len(), 1);
}

#[test]
fn the_request_timeout_is_a_constant_and_below_the_job_wait() {
    assert_eq!(sentinel_one::REQUEST_TIMEOUT, Duration::from_secs(150));
    assert_eq!(sentinel_one::MAX_JOB, Duration::from_secs(600));
    let limits = SentinelOneBacktest::new().limits();
    assert_eq!(limits.request_timeout, sentinel_one::REQUEST_TIMEOUT);
    assert_eq!(
        read_timeout(&limits, &HttpSettings::default()),
        Duration::from_secs(150),
    );
}

// --- a rate limit ---------------------------------------------------------------------

#[tokio::test]
async fn a_429_on_a_start_is_sent_again_after_exactly_its_retry_after() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(429)
                .insert_header("Retry-After", "7")
                .set_body_json(fixture("throttled")),
        )
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.start("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.clock.sleeps(), [Duration::from_secs(7)]);
    assert_eq!(stand.starts().await.len(), 2);
}

#[tokio::test]
async fn a_rate_limit_that_persists_is_inconclusive_429_after_the_last_resend() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(429)
                .insert_header("Retry-After", "0")
                .set_body_json(fixture("throttled")),
        )
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    match &error {
        ConnectorError::Inconclusive {
            status, message, ..
        } => {
            assert_eq!(*status, 429);
            assert_eq!(
                message,
                "SentinelOne answered HTTP 429 to the backtest's PowerQuery on soc"
            );
        }
        other => panic!("{other:?}"),
    }
    assert!(!format!("{error:?}").contains(TOKEN));
    assert_eq!(stand.starts().await.len(), 3);
}

// --- the pace ---------------------------------------------------------------------------

#[tokio::test]
async fn requests_beyond_the_window_wait_for_it() {
    let stand = Stand::new().await;
    stand.start("empty").await;
    let backtester = stand.backtester().paced(Pace::on(
        Pacer::with_clock(2, Duration::from_millis(600), stand.clock.clone()),
        5,
    ));
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-05T10:00:00Z")
    };
    backtester.rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.starts().await.len(), 5);
    assert_eq!(
        stand.clock.sleeps().iter().sum::<Duration>(),
        Duration::from_millis(1200)
    );
}

#[tokio::test]
async fn requests_within_the_window_do_not_wait() {
    let stand = Stand::new().await;
    stand.start("empty").await;
    let request = RowsRequest {
        scope: Vec::new(),
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-05T00:00:00Z")
    };
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.starts().await.len(), 4);
    assert_eq!(stand.clock.sleeps(), Vec::<Duration>::new());
}

#[tokio::test]
async fn a_resend_takes_a_place_in_the_window_like_the_first_send() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.start("empty").await;
    let backtester = stand.backtester().paced(Pace::on(
        Pacer::with_clock(1, Duration::from_millis(500), stand.clock.clone()),
        5,
    ));
    backtester.rows(stand.cx(), &one_hour()).await.unwrap();
    assert_eq!(stand.starts().await.len(), 2);
    assert!(
        stand.clock.sleeps().contains(&Duration::from_millis(500)),
        "{:?}",
        stand.clock.sleeps()
    );
}

#[tokio::test]
async fn a_slot_is_held_from_the_start_of_a_job_to_its_end() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("empty"))
                .set_delay(Duration::from_millis(600)),
        )
        .mount(&stand.server)
        .await;
    let one_slot = SentinelOneBacktest::new().paced(Pace::new(200, Duration::from_secs(30), 1));
    let request = one_hour();
    let started = Instant::now();
    let (a, b) = tokio::join!(
        one_slot.rows(stand.cx(), &request),
        one_slot.rows(stand.cx(), &request)
    );
    a.unwrap();
    b.unwrap();
    // one after the other: a lower bound only, so a loaded machine never fails it
    assert!(
        started.elapsed() >= Duration::from_millis(1200),
        "{:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn a_cancelled_run_does_not_wait_for_a_slot() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("empty"))
                .set_delay(Duration::from_secs(3)),
        )
        .mount(&stand.server)
        .await;
    let backtester = SentinelOneBacktest::new().paced(Pace::new(200, Duration::from_secs(30), 1));
    let waiting = CancellationToken::new();
    let cx = TenantContext {
        tenant: &stand.tenant,
        http: &stand.http,
        cancel: &waiting,
    };
    let request = one_hour();
    let (first, second) = tokio::join!(backtester.rows(stand.cx(), &request), async {
        tokio::time::sleep(Duration::from_millis(200)).await;
        waiting.cancel();
        backtester.rows(cx, &request).await
    });
    first.unwrap();
    assert!(
        matches!(second, Err(ConnectorError::Cancelled)),
        "{second:?}"
    );
    assert_eq!(stand.starts().await.len(), 1);
}

// --- the pace is the tenant's, not an instance's -------------------------------------------

fn calls_left(tenant: &TenantLabel) -> usize {
    let pace = shared_pace(tenant);
    let key = key_of(&tenant.tenant);
    (0..=sentinel_one::PACED_REQUESTS)
        .take_while(|_| pace.pacer().reserve(key).is_none())
        .count()
}

#[test]
fn a_tenant_has_one_pace_for_the_whole_process() {
    let a = TenantLabel::new("sentinel_one", "pace-a");
    let b = TenantLabel::new("sentinel_one", "pace-b");
    assert!(Arc::ptr_eq(&shared_pace(&a), &shared_pace(&a)));
    assert!(!Arc::ptr_eq(&shared_pace(&a), &shared_pace(&b)));
    assert_eq!(
        shared_pace(&a).pacer().limit(),
        sentinel_one::PACED_REQUESTS
    );
}

#[tokio::test]
async fn two_backtesters_of_one_tenant_spend_one_call_budget() {
    let stand = Stand::named("shared-pace-tenant").await;
    stand.start("empty").await;
    // two instances, none given a pace of its own
    let one = SentinelOneBacktest::new();
    let two = SentinelOneBacktest::new();
    one.rows(stand.cx(), &one_hour()).await.unwrap();
    two.rows(stand.cx(), &one_hour()).await.unwrap();
    assert_eq!(
        calls_left(&stand.tenant.label),
        sentinel_one::PACED_REQUESTS - 2
    );
}

#[tokio::test]
async fn another_tenant_is_not_charged_for_it() {
    let other = TenantLabel::new("sentinel_one", "untouched-tenant");
    assert_eq!(calls_left(&other), sentinel_one::PACED_REQUESTS);
}

// --- data presence ---------------------------------------------------------------------------

fn source_request(count_query: &str) -> SourceRequest {
    SourceRequest {
        scope: Vec::new(),
        language: LanguageId::TideYaml,
        filter: SourceFilter::new(["Process Creation"], count_query),
        span: span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
    }
}

#[tokio::test]
async fn the_source_events_are_the_count_the_query_answers_by_name() {
    let stand = Stand::new().await;
    stand.start("count").await;
    let events = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request("  event.type = 'Process Creation'\n"),
        )
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 1_840_233,
            partial: false
        }
    );
    let start = &stand.starts().await[0];
    assert_eq!(start["query"], "event.type = 'Process Creation'");
    assert_eq!(start["fromDate"], "2026-12-01T00:00:00.000Z");
    assert_eq!(start["toDate"], "2026-12-02T00:00:00.000Z");
    assert_eq!(start["limit"], 20_001);
}

#[tokio::test]
async fn several_sources_are_summed_and_the_other_column_is_not() {
    let stand = Stand::new().await;
    stand.start("count_grouped").await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("x"))
        .await
        .unwrap();
    assert_eq!(events.events, 10);
    let both = Stand::new().await;
    both.start("count_both").await;
    // our alias wins over the vendor's own
    let events = both
        .backtester()
        .source_events(both.cx(), &source_request("x"))
        .await
        .unwrap();
    assert_eq!(events.events, 2);
}

#[tokio::test]
async fn a_match_count_on_a_count_answer_does_not_make_it_partial() {
    let stand = Stand::new().await;
    stand
        .start_with(
            200,
            &serde_json::json!({"data": {"status": "FINISHED", "queryId": "q-1",
                "columns": [{"name": "opentide_count"}], "data": [[7]], "matchCount": 1_000}}),
        )
        .await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("x"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 7,
            partial: false
        }
    );
}

#[tokio::test]
async fn a_count_that_cannot_be_read_is_refused_not_guessed() {
    for name in ["count_other", "count_text"] {
        let stand = Stand::new().await;
        stand.start(name).await;
        let error = stand
            .backtester()
            .source_events(stand.cx(), &source_request("x"))
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "SentinelOne answered the backtest's PowerQuery on soc with a row that cannot be read",
            "{name}"
        );
    }
}

#[tokio::test]
async fn no_count_query_is_cannot_say_never_zero() {
    let stand = Stand::new().await;
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request("  "))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }));
    assert_eq!(
        error.to_string(),
        "the backtest has no count of the rule's sources to send on soc"
    );
    assert_eq!(stand.total().await, 0);
}

#[tokio::test]
async fn a_cut_or_cancelled_source_count_says_partial() {
    let cut = Stand::new().await;
    cut.status("POST", QUERY_PATH, 504).await;
    let events = cut
        .backtester()
        .source_events(cut.cx(), &source_request("x"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 0,
            partial: true
        }
    );
    let cancelled = Stand::new().await;
    cancelled
        .start_with(
            200,
            &serde_json::json!({"data": {"status": "CANCELLED", "queryId": "q-1",
                "columns": [{"name": "opentide_count"}], "data": [[5]]}}),
        )
        .await;
    let events = cancelled
        .backtester()
        .source_events(cancelled.cx(), &source_request("x"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 5,
            partial: true
        }
    );
}

// --- the platform ------------------------------------------------------------------------------

#[tokio::test]
async fn the_platform_hands_out_this_backtester_with_its_limits() {
    let platform = opentide_connectors::sentinel_one::SentinelOne;
    let backtester = platform.backtester().unwrap();
    let limits = backtester.limits();
    assert_eq!(limits.max_rows, 20_000);
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, Some(60));
    assert_eq!(limits.native_chunk, None);
    assert_eq!(limits.max_span, Duration::from_hours(24 * 365));
}

#[tokio::test]
async fn the_retention_is_fourteen_days_and_asks_no_one() {
    let stand = Stand::new().await;
    let kept = stand.backtester().retention(stand.cx()).await.unwrap();
    assert_eq!(kept, Some(Duration::from_hours(24 * 14)));
    assert_eq!(stand.total().await, 0);
}

#[tokio::test]
async fn bins_and_a_native_replay_are_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    let bins = BinsRequest {
        scope: Vec::new(),
        text: "x".into(),
        language: LanguageId::TideYaml,
        span: span(HOUR.0, HOUR.1),
        columns: Vec::new(),
        chunk_hint: None,
        bin: Duration::from_mins(5),
        clock: Clock::Event,
    };
    let error = stand
        .backtester()
        .bins(stand.cx(), &bins)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "SentinelOne is estimated from rows, never counted in bins, on soc"
    );
    let native = NativeRequest {
        compiled: Json::Null,
        window: span(HOUR.0, HOUR.1),
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = stand
        .backtester()
        .native(stand.cx(), &native)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "SentinelOne has no native backtest to run on soc"
    );
    assert_eq!(stand.total().await, 0);
}

// --- read-only by construction ---------------------------------------------------------------------

#[tokio::test]
async fn every_request_is_a_start_or_a_poll_and_nothing_else() {
    let stand = Stand::new().await;
    stand.start("running").await;
    stand.poll("rows").await;
    stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    let paths: Vec<(String, String)> = stand
        .server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .map(|request: &Request| (request.method.to_string(), request.url.path().to_owned()))
        .collect();
    assert_eq!(
        paths,
        [
            ("POST".to_owned(), QUERY_PATH.to_owned()),
            ("GET".to_owned(), PING_PATH.to_owned()),
        ]
    );
}
