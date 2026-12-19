//! Exabeam's backtester against a stand-in tenant (wiremock): the request's
//! shape, chunking and splitting, truncation, partial answers, a timeout and
//! gateway errors that are never resent, refused and unset credentials, a rate
//! limit, and the 100-a-minute pace the backtest shares with a deploy
//! (`specs/backtest.md`, Platforms; issue 11g of epic #3632).
//!
//! The answers are `tests/fixtures/backtest/exabeam/*.json`: `{synthetic,
//! status, body}`. Every one is `synthetic` (shaped from the vendor's
//! documentation, not recorded from a tenant), so Exabeam's `backtest`
//! capability stays `no` until issue 18 records them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::{Clock as RuleClock, Observation};
use opentide_connectors::backtest::exabeam::{
    COUNT, ExabeamBacktest, MAX_ROWS, MAX_SPAN, PAGE, REQUEST_TIMEOUT, TIME,
};
use opentide_connectors::backtest::{
    Backtester, Bin, BinsRequest, Invocation, NativeRequest, RowsRequest, SourceEvents,
    SourceRequest,
};
use opentide_connectors::connector::{BoxFuture, TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::exabeam::{self, Exabeam};
use opentide_connectors::pace::{Clock, Pacer};
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, Platform, Tenant, backtest_connection,
};
use opentide_core::LanguageId;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_partial_json, method, path};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const SEARCH: &str = "/search/v2/events";
/// Text only the tenant's answers carry: it must never reach a result.
const VENDOR_WORDS: &str = "vendor-words-must-not-reach-a-result";
const TENANT: &str = "exabeam-eu";
const FILTER: &str = "src_ip = \"10.0.0.1\" AND user = \"alice\"";

fn fixture(name: &str) -> (u16, Value) {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/exabeam")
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

fn window(start: &str, end: &str) -> TimeWindow {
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

impl Clock for Recorded {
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

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    clock: Arc<Recorded>,
    pacer: Arc<Pacer>,
    platform: Exabeam,
}

impl Stand {
    async fn start() -> Self {
        Self::build(true).await
    }

    /// A tenant whose client id and secret variables are unset.
    async fn unset() -> Self {
        Self::build(false).await
    }

    /// A tenant whose client waits `timeout` for an answer (it is not raised).
    async fn timed(timeout: Duration) -> Self {
        Self::build_with(true, Some(timeout), false).await
    }

    /// A tenant connected as the executor connects it: the client reads for
    /// the backtester's own `Limits::request_timeout`.
    async fn through_backtest_connection(timeout: Duration) -> Self {
        Self::build_with(true, Some(timeout), true).await
    }

    async fn build(set: bool) -> Self {
        Self::build_with(set, None, false).await
    }

    async fn build_with(set: bool, timeout: Option<Duration>, through: bool) -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nregion = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\n\
             client_secret = \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"{}/\"\n",
            server.uri()
        );
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let mut env = Environment::default();
        if set {
            env = env
                .with("EXABEAM_CLIENT_ID", "client-id")
                .with("EXABEAM_CLIENT_SECRET", "client-secret");
        }
        let mode = if set {
            Resolve::Required
        } else {
            Resolve::Counting
        };
        let mut settings = exabeam::http_defaults();
        if let Some(timeout) = timeout {
            settings.timeout = timeout;
        }
        let (tenant, http) = if through {
            let (tenant, http, _) =
                backtest_connection("exabeam", TENANT, &setup, None, &env, &settings, None)
                    .unwrap();
            (tenant, http)
        } else {
            let tenant =
                Tenant::from_setup("exabeam", TENANT, &setup, &env, mode, &settings).unwrap();
            let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
            (tenant, http)
        };
        let clock = Arc::new(Recorded::default());
        let pacer = Arc::new(Pacer::with_clock(
            exabeam::PACED_CALLS,
            exabeam::PACE_WINDOW,
            Arc::clone(&clock) as Arc<dyn Clock>,
        ));
        let platform = Exabeam::with_pacer(Arc::clone(&pacer));
        let stand = Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            clock,
            pacer,
            platform,
        };
        if set {
            stand.token().await;
        }
        stand
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    /// The backtester the platform hands out.
    fn backtester(&self) -> &dyn Backtester {
        self.platform.backtester().unwrap()
    }

    async fn token(&self) {
        let (status, body) = fixture("token");
        Mock::given(method("POST"))
            .and(path(exabeam::TOKEN_PATH))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    /// Every search answers `name`.
    async fn searches(&self, name: &str) {
        Mock::given(method("POST"))
            .and(path(SEARCH))
            .respond_with(answer(name))
            .mount(&self.server)
            .await;
    }

    /// The search that starts at `start` answers `response`.
    async fn search_from(&self, start: &str, response: ResponseTemplate) {
        Mock::given(method("POST"))
            .and(path(SEARCH))
            .and(body_partial_json(json!({ "startTime": start })))
            .respond_with(response)
            .mount(&self.server)
            .await;
    }

    async fn requests(&self) -> Vec<Request> {
        self.server.received_requests().await.unwrap_or_default()
    }

    /// The bodies of the searches, in order.
    async fn sent(&self) -> Vec<Value> {
        self.requests()
            .await
            .iter()
            .filter(|request| request.url.path() == SEARCH)
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }

    /// `[startTime, endTime)` of each search, in order.
    async fn windows(&self) -> Vec<(String, String)> {
        self.sent()
            .await
            .iter()
            .map(|body| {
                (
                    body["startTime"].as_str().unwrap().to_owned(),
                    body["endTime"].as_str().unwrap().to_owned(),
                )
            })
            .collect()
    }

    fn slept(&self) -> Vec<Duration> {
        self.clock.slept.lock().unwrap().clone()
    }
}

fn rows_request(span: TimeWindow, hint: Option<Duration>) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: FILTER.to_owned(),
        language: LanguageId::Exabeam,
        span,
        columns: vec!["user".to_owned(), "src_ip".to_owned()],
        chunk_hint: hint,
        clock: RuleClock::Event,
    }
}

fn bins_request(span: TimeWindow) -> BinsRequest {
    BinsRequest {
        scope: Vec::new(),
        text: FILTER.to_owned(),
        language: LanguageId::Exabeam,
        span,
        columns: vec!["user".to_owned()],
        chunk_hint: None,
        bin: Duration::from_mins(4),
        clock: RuleClock::Event,
    }
}

fn source_request(span: TimeWindow) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Exabeam,
        filter: SourceFilter::new(["a", "b"], "serviceName = \"a\" OR serviceName = \"b\""),
        span,
    }
}

fn observation(time: &str, group: [&str; 2]) -> Observation {
    Observation::new(at(time)).with_group(group)
}

/// The class and status of a failure, for exact assertions.
fn inconclusive(error: &ConnectorError) -> (u16, String) {
    match error {
        ConnectorError::Inconclusive {
            status, message, ..
        } => (*status, message.clone()),
        other => panic!("not inconclusive: {other:?}"),
    }
}

fn texts(error: &ConnectorError) -> String {
    format!("{error} | {error:?}")
}

const TEN: (&str, &str) = ("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");

// ---- the request ----

#[tokio::test]
async fn rows_ask_for_the_clock_and_the_columns_with_one_page() {
    let stand = Stand::start().await;
    stand.searches("rows").await;
    let request = rows_request(window(TEN.0, TEN.1), None);
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        stand.sent().await,
        [json!({
            "filter": FILTER,
            "fields": ["approxLogTime", "user", "src_ip"],
            "startTime": "2026-12-01T10:00:00Z",
            "endTime": "2026-12-01T10:01:00Z",
            "limit": 3000,
        })]
    );
    let searches = stand
        .requests()
        .await
        .into_iter()
        .filter(|request| request.url.path() == SEARCH)
        .collect::<Vec<_>>();
    assert_eq!(
        searches[0]
            .headers
            .get("authorization")
            .unwrap()
            .to_str()
            .unwrap(),
        "Bearer t1"
    );
}

#[tokio::test]
async fn bins_group_by_the_clock_and_the_columns_and_count() {
    let stand = Stand::start().await;
    stand.searches("bins").await;
    stand
        .backtester()
        .bins(
            stand.cx(),
            &bins_request(window(TEN.0, "2026-12-01T10:08:00Z")),
        )
        .await
        .unwrap();
    assert_eq!(
        stand.sent().await,
        [json!({
            "filter": FILTER,
            "fields": ["approxLogTime", "user", "COUNT(*) AS opentide_count"],
            "groupBy": ["approxLogTime", "user"],
            "startTime": "2026-12-01T10:00:00Z",
            "endTime": "2026-12-01T10:08:00Z",
            "limit": 3000,
        })]
    );
}

#[tokio::test]
async fn a_source_count_asks_the_count_query_alone_for_a_count() {
    let stand = Stand::start().await;
    stand.searches("source_count_one").await;
    stand
        .backtester()
        .source_events(stand.cx(), &source_request(window(TEN.0, TEN.1)))
        .await
        .unwrap();
    assert_eq!(
        stand.sent().await,
        [json!({
            "filter": "serviceName = \"a\" OR serviceName = \"b\"",
            "fields": ["COUNT(*) AS opentide_count"],
            "startTime": "2026-12-01T10:00:00Z",
            "endTime": "2026-12-01T10:01:00Z",
            "limit": 3000,
        })]
    );
}

#[tokio::test]
async fn the_field_names_are_the_ones_the_answers_are_read_by() {
    assert_eq!(TIME, "approxLogTime");
    assert_eq!(COUNT, "opentide_count");
}

// ---- reading ----

#[tokio::test]
async fn rows_are_read_by_name_clamped_to_the_window_and_sorted() {
    let stand = Stand::start().await;
    stand.searches("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap();
    // The 09:59:59 row is before the window; a number is a value's text; the
    // two rows of 10:00:07 keep the server's order (a stable sort).
    assert_eq!(
        rows.observations,
        [
            observation("2026-12-01T10:00:03Z", ["alice", "10.0.0.1"]),
            observation("2026-12-01T10:00:07Z", ["bob", "10.0.0.2"]),
            observation("2026-12-01T10:00:07Z", ["alice", "42"]),
        ]
    );
    assert!(!rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn a_time_in_milliseconds_is_read_too() {
    let stand = Stand::start().await;
    stand.searches("rows_epoch").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [observation("2026-12-01T10:00:03Z", ["alice", ""])]
    );
}

#[tokio::test]
async fn a_row_whose_time_cannot_be_read_is_an_error_never_a_missing_row() {
    let stand = Stand::start().await;
    stand.searches("rows_unreadable_time").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "exabeam tenant 'exabeam-eu' at POST /search/v2/events: the answer to the backtest's search has no rows it can read"
    );
    assert!(matches!(error, ConnectorError::Answer { .. }));
}

#[tokio::test]
async fn adjacent_chunks_count_a_row_on_the_edge_once() {
    let stand = Stand::start().await;
    let edge = "2026-12-01T12:00:00Z";
    // The server reads its end inclusively and its start loosely: the first
    // chunk returns the row at the edge, the second one a row before its start.
    stand
        .search_from(
            "2026-12-01T00:00:00Z",
            ResponseTemplate::new(200).set_body_json(json!({"totalRows": 2, "rows": [
                {"approxLogTime": "2026-12-01T11:59:59Z", "user": "first", "src_ip": "1"},
                {"approxLogTime": edge, "user": "edge", "src_ip": "2"},
            ]})),
        )
        .await;
    stand
        .search_from(
            edge,
            ResponseTemplate::new(200).set_body_json(json!({"totalRows": 2, "rows": [
                {"approxLogTime": "2026-12-01T11:59:59Z", "user": "first", "src_ip": "1"},
                {"approxLogTime": edge, "user": "edge", "src_ip": "2"},
            ]})),
        )
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request(
                window("2026-12-01T00:00:00Z", "2026-12-01T12:00:01Z"),
                Some(Duration::from_hours(12)),
            ),
        )
        .await
        .unwrap();
    assert_eq!(
        stand.windows().await,
        [
            ("2026-12-01T00:00:00Z".to_owned(), edge.to_owned()),
            (edge.to_owned(), "2026-12-01T12:00:01Z".to_owned()),
        ]
    );
    // 11:59:59 belongs to the first chunk only, 12:00:00 to the second only.
    assert_eq!(
        rows.observations,
        [
            observation("2026-12-01T11:59:59Z", ["first", "1"]),
            observation(edge, ["edge", "2"]),
        ]
    );
}

#[tokio::test]
async fn a_full_page_is_split_in_halves_and_both_are_read() {
    let stand = Stand::start().await;
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:00:10Z");
    stand
        .search_from("2026-12-01T10:00:00Z", answer("rows_first_half"))
        .await;
    stand
        .search_from("2026-12-01T10:00:05Z", answer("rows_second_half"))
        .await;
    // The first answer reports more rows than it holds: priority over the
    // halves, which start at the same instant, for the whole ten seconds.
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .and(body_partial_json(
            json!({"endTime": "2026-12-01T10:00:10Z", "startTime": "2026-12-01T10:00:00Z"}),
        ))
        .respond_with(answer("rows_more"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request(span, Some(Duration::from_secs(10))),
        )
        .await
        .unwrap();
    assert_eq!(
        stand.windows().await,
        [
            (
                "2026-12-01T10:00:00Z".to_owned(),
                "2026-12-01T10:00:10Z".to_owned()
            ),
            (
                "2026-12-01T10:00:00Z".to_owned(),
                "2026-12-01T10:00:05Z".to_owned()
            ),
            (
                "2026-12-01T10:00:05Z".to_owned(),
                "2026-12-01T10:00:10Z".to_owned()
            ),
        ]
    );
    // The full page's own rows are not kept: the halves hold them once.
    assert_eq!(
        rows.observations,
        [
            observation("2026-12-01T10:00:03Z", ["alice", ""]),
            observation("2026-12-01T10:00:07Z", ["bob", ""]),
        ]
    );
    assert!(!rows.truncated);
}

fn page_of(count: usize) -> ResponseTemplate {
    let rows: Vec<Value> = (0..count)
        .map(|n| json!({"approxLogTime": "2026-12-01T10:00:00Z", "user": format!("u{n}")}))
        .collect();
    ResponseTemplate::new(200).set_body_json(json!({ "totalRows": count, "rows": rows }))
}

#[tokio::test]
async fn a_page_of_exactly_the_cap_is_full_and_one_row_less_is_not() {
    let one_second = window("2026-12-01T10:00:00Z", "2026-12-01T10:00:01Z");
    // 3,000 rows in a part that cannot be split: truncated, rows kept.
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(page_of(PAGE))
        .mount(&stand.server)
        .await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &rows_request(one_second, None))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3000);
    assert!(rows.truncated);
    assert_eq!(stand.sent().await.len(), 1);
    // 2,999 are all there is.
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(page_of(PAGE - 1))
        .mount(&stand.server)
        .await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &rows_request(one_second, None))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2999);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_part_longer_than_a_second_is_split_and_one_of_a_second_is_not() {
    // Two seconds: split into two parts of one second, each full, so the
    // read ends truncated after three searches.
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(answer("rows_more"))
        .mount(&stand.server)
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request(window("2026-12-01T10:00:00Z", "2026-12-01T10:00:02Z"), None),
        )
        .await
        .unwrap();
    assert_eq!(
        stand.windows().await,
        [
            (
                "2026-12-01T10:00:00Z".to_owned(),
                "2026-12-01T10:00:02Z".to_owned()
            ),
            (
                "2026-12-01T10:00:00Z".to_owned(),
                "2026-12-01T10:00:01Z".to_owned()
            ),
            (
                "2026-12-01T10:00:01Z".to_owned(),
                "2026-12-01T10:00:02Z".to_owned()
            ),
        ]
    );
    assert!(rows.truncated);
    // The rows of the second at 10:00:03 and :07 lie outside both parts.
    assert!(rows.observations.is_empty());
}

#[tokio::test]
async fn bins_sum_the_count_field_by_name_into_epoch_aligned_bins() {
    let stand = Stand::start().await;
    stand.searches("bins").await;
    let bins = stand
        .backtester()
        .bins(
            stand.cx(),
            &bins_request(window(TEN.0, "2026-12-01T10:08:00Z")),
        )
        .await
        .unwrap();
    // `EventID` is an integer cell and is not summed in.
    let bin = |start: &str, user: &str, count: u64| Bin {
        start: at(start),
        count,
        group: vec![user.to_owned()],
    };
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T10:00:00Z", "alice", 5),
            bin("2026-12-01T10:00:00Z", "bob", 1),
            bin("2026-12-01T10:04:00Z", "alice", 5),
        ]
    );
    assert!(!bins.truncated && !bins.partial);
}

#[tokio::test]
async fn a_bin_row_on_the_first_second_of_the_span_is_counted_and_ones_outside_are_not() {
    let stand = Stand::start().await;
    stand.searches("bins_on_edge").await;
    let bins = stand
        .backtester()
        .bins(
            stand.cx(),
            &bins_request(window(TEN.0, "2026-12-01T10:08:00Z")),
        )
        .await
        .unwrap();
    // The span is [start, end): its first second is in, the second before
    // and the end itself are out.
    assert_eq!(
        bins.bins,
        [Bin {
            start: at("2026-12-01T10:00:00Z"),
            count: 7,
            group: vec!["alice".to_owned()],
        }]
    );
}

#[tokio::test]
async fn a_bin_answer_without_the_count_field_or_with_a_negative_one_is_an_error() {
    for name in ["bins_no_count", "bins_negative_count"] {
        let stand = Stand::start().await;
        stand.searches(name).await;
        let error = stand
            .backtester()
            .bins(stand.cx(), &bins_request(window(TEN.0, TEN.1)))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Answer { .. }),
            "{name}: {error:?}"
        );
    }
}

#[tokio::test]
async fn a_bin_shorter_than_a_second_is_refused_before_any_request() {
    let stand = Stand::start().await;
    let mut request = bins_request(window(TEN.0, TEN.1));
    request.bin = Duration::from_millis(500);
    let error = stand
        .backtester()
        .bins(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }));
    assert!(stand.requests().await.is_empty());
}

#[tokio::test]
async fn an_answer_with_errors_is_partial_never_complete() {
    let stand = Stand::start().await;
    stand.searches("partial").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [observation("2026-12-01T10:00:03Z", ["alice", ""])]
    );
    assert!(rows.partial);
    assert!(!rows.truncated);
}

// ---- the source count ----

#[tokio::test]
async fn the_source_events_are_the_count_of_the_filter_over_every_source() {
    let stand = Stand::start().await;
    stand.searches("source_count").await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request(window(TEN.0, TEN.1)))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 1_840_233,
            partial: false
        }
    );
}

#[tokio::test]
async fn a_span_longer_than_the_search_span_is_counted_in_parts_and_summed() {
    let stand = Stand::start().await;
    stand.searches("source_count_one").await;
    let events = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(window("2026-10-20T00:00:00Z", "2026-12-01T00:00:00Z")),
        )
        .await
        .unwrap();
    assert_eq!(stand.sent().await.len(), 2);
    assert_eq!(events.events, 14);
    assert!(!events.partial);
}

#[tokio::test]
async fn a_source_count_with_no_count_query_is_an_error_never_zero() {
    let stand = Stand::start().await;
    let mut request = source_request(window(TEN.0, TEN.1));
    request.filter = SourceFilter::new(["a"], "  ");
    let error = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest has no Exabeam count query for the sources on exabeam-eu"
    );
    assert!(stand.requests().await.is_empty());
}

#[tokio::test]
async fn a_partial_source_count_says_so() {
    let stand = Stand::start().await;
    stand.searches("partial").await;
    // The partial fixture holds a row with no count: it is unreadable, not 0.
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request(window(TEN.0, TEN.1)))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Answer { .. }));
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(200).set_body_json(json!({
            "totalRows": 1,
            "rows": [{"opentide_count": 5}],
            "errors": [{"code": "SHARD_UNAVAILABLE"}],
        })))
        .mount(&stand.server)
        .await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request(window(TEN.0, TEN.1)))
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

#[tokio::test]
async fn a_source_count_cut_after_a_part_is_partial_and_before_any_is_inconclusive() {
    let stand = Stand::start().await;
    let span = window("2026-10-20T00:00:00Z", "2026-12-01T00:00:00Z");
    // The span is cut at multiples of 31 days since the epoch: the second part
    // starts at 2026-11-13T00:00:00Z.
    stand
        .search_from("2026-10-20T00:00:00Z", answer("source_count_one"))
        .await;
    stand.searches("gateway").await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request(span))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 7,
            partial: true
        }
    );
    let stand = Stand::start().await;
    stand.searches("gateway").await;
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request(span))
        .await
        .unwrap_err();
    assert_eq!(inconclusive(&error).0, 504);
    assert_eq!(stand.sent().await.len(), 1);
}

// ---- a query that is not a filter ----

#[tokio::test]
async fn a_query_that_does_not_parse_or_has_clauses_is_refused_before_any_request() {
    let stand = Stand::start().await;
    let cases = [
        ("user = = 1", "does not parse"),
        ("   ", "is empty"),
        (
            "SELECT user FROM events WHERE user = \"a\"",
            "has clauses of its own",
        ),
        ("user = \"a\" GROUP-BY user", "has clauses of its own"),
        ("user = \"a\" | src_ip = \"b\"", "has clauses of its own"),
    ];
    for (text, why) in cases {
        let mut request = rows_request(window(TEN.0, TEN.1), None);
        request.text = text.to_owned();
        let error = stand
            .backtester()
            .rows(stand.cx(), &request)
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            format!("the backtest's Exabeam query on exabeam-eu {why}"),
            "{text}"
        );
        assert!(matches!(error, ConnectorError::Refused { .. }));
    }
    let mut request = rows_request(window(TEN.0, TEN.1), None);
    request.language = LanguageId::Kql;
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest's Exabeam query on exabeam-eu is not in the Exabeam Query Language"
    );
    assert!(stand.requests().await.is_empty());
}

// ---- timeouts and gateway errors: truncated or inconclusive, sent once ----

fn two_chunks() -> RowsRequest {
    rows_request(
        window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
        Some(Duration::from_hours(12)),
    )
}

#[tokio::test]
async fn a_search_that_outlives_the_request_timeout_truncates_the_table_and_is_not_resent() {
    let stand = Stand::timed(Duration::from_millis(400)).await;
    stand
        .search_from("2026-12-01T00:00:00Z", answer("rows"))
        .await;
    stand
        .search_from(
            "2026-12-01T12:00:00Z",
            answer("rows").set_delay(Duration::from_secs(5)),
        )
        .await;
    let backtest = ExabeamBacktest::new(Arc::clone(&stand.pacer));
    let rows = backtest.rows(stand.cx(), &two_chunks()).await.unwrap();
    assert_eq!(rows.observations.len(), 4);
    assert!(rows.truncated);
    assert!(!rows.partial);
    // One search for the first chunk, one for the second: never a third.
    assert_eq!(stand.sent().await.len(), 2);
}

#[tokio::test]
async fn a_timeout_on_the_first_chunk_is_inconclusive_with_no_counts_and_not_unreachable() {
    let stand = Stand::timed(Duration::from_millis(400)).await;
    stand.searches_delayed("rows", Duration::from_secs(5)).await;
    let backtest = ExabeamBacktest::new(Arc::clone(&stand.pacer));
    let error = backtest.rows(stand.cx(), &two_chunks()).await.unwrap_err();
    assert_eq!(
        inconclusive(&error),
        (
            408,
            "Exabeam gave no complete answer (HTTP 408) to the backtest's search on exabeam-eu"
                .to_owned()
        )
    );
    assert_eq!(stand.sent().await.len(), 1);
}

impl Stand {
    async fn searches_delayed(&self, name: &str, delay: Duration) {
        Mock::given(method("POST"))
            .and(path(SEARCH))
            .respond_with(answer(name).set_delay(delay))
            .mount(&self.server)
            .await;
    }
}

#[tokio::test]
async fn a_search_that_takes_longer_than_the_tenants_timeout_is_waited_for_on_the_backtest_connection()
 {
    // The connection built for a backtest reads for `Limits::request_timeout`:
    // an answer after 1 s is waited for at a tenant timeout of 300 ms.
    let stand = Stand::through_backtest_connection(Duration::from_millis(300)).await;
    stand.searches_delayed("rows", Duration::from_secs(1)).await;
    let backtest = ExabeamBacktest::new(Arc::clone(&stand.pacer));
    let rows = backtest.rows(stand.cx(), &two_chunks()).await.unwrap();
    assert!(!rows.truncated);
    assert_eq!(rows.observations.len(), 4);
    assert_eq!(stand.sent().await.len(), 2);
}

#[tokio::test]
async fn the_connection_reads_for_the_limits_request_timeout() {
    let stand = Stand::through_backtest_connection(Duration::from_millis(300)).await;
    assert_eq!(stand.http.read_timeout(), REQUEST_TIMEOUT);
    assert_eq!(
        opentide_connectors::backtest::exec::read_timeout(
            &stand.backtester().limits(),
            &exabeam::http_defaults(),
        ),
        Duration::from_secs(150)
    );
}

#[tokio::test]
async fn a_gateway_error_on_a_later_chunk_truncates_and_is_not_resent() {
    for name in ["gateway", "bad_gateway"] {
        let stand = Stand::start().await;
        stand
            .search_from("2026-12-01T00:00:00Z", answer("rows"))
            .await;
        stand
            .search_from("2026-12-01T12:00:00Z", answer(name))
            .await;
        let rows = stand
            .backtester()
            .rows(stand.cx(), &two_chunks())
            .await
            .unwrap();
        assert_eq!(rows.observations.len(), 4, "{name}");
        assert!(rows.truncated, "{name}");
        assert_eq!(stand.sent().await.len(), 2, "{name}");
    }
}

#[tokio::test]
async fn a_gateway_error_with_no_answered_chunk_is_inconclusive_and_sent_once() {
    for (name, status) in [("gateway", 504), ("bad_gateway", 502)] {
        let stand = Stand::start().await;
        stand.searches(name).await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &two_chunks())
            .await
            .unwrap_err();
        let (got, message) = inconclusive(&error);
        assert_eq!(got, status);
        assert_eq!(
            message,
            format!(
                "Exabeam gave no complete answer (HTTP {status}) to the backtest's search on exabeam-eu"
            )
        );
        assert!(!texts(&error).contains(VENDOR_WORDS));
        assert_eq!(stand.sent().await.len(), 1, "{name}");
    }
}

#[tokio::test]
async fn a_cut_bins_read_is_truncated_the_same_way() {
    let stand = Stand::start().await;
    stand
        .search_from("2026-12-01T00:00:00Z", answer("bins"))
        .await;
    stand
        .search_from("2026-12-01T12:00:00Z", answer("gateway"))
        .await;
    let mut request = bins_request(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"));
    request.chunk_hint = Some(Duration::from_hours(12));
    let bins = stand.backtester().bins(stand.cx(), &request).await.unwrap();
    assert_eq!(bins.bins.len(), 3);
    assert!(bins.truncated);
    assert_eq!(stand.sent().await.len(), 2);
}

#[tokio::test]
async fn a_server_error_is_inconclusive_and_sent_once() {
    let stand = Stand::start().await;
    stand.searches("server_error").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &two_chunks())
        .await
        .unwrap_err();
    assert_eq!(
        inconclusive(&error),
        (
            500,
            "Exabeam answered HTTP 500 to the backtest's search on exabeam-eu".to_owned()
        )
    );
    assert!(!texts(&error).contains(VENDOR_WORDS));
    assert_eq!(stand.sent().await.len(), 1);
}

#[tokio::test]
async fn a_refused_query_says_so_in_fixed_words() {
    let stand = Stand::start().await;
    stand.searches("bad_query").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Exabeam refused the backtest's search with HTTP 400 on exabeam-eu"
    );
    assert!(matches!(
        error,
        ConnectorError::Refused { detail: None, .. }
    ));
    assert!(!texts(&error).contains(VENDOR_WORDS));
}

// ---- credentials ----

#[tokio::test]
async fn a_refused_credential_is_an_authentication_error_in_fixed_words() {
    for name in ["unauthorized", "forbidden"] {
        let stand = Stand::start().await;
        stand.searches(name).await;
        for error in [
            stand
                .backtester()
                .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
                .await
                .unwrap_err(),
            stand
                .backtester()
                .bins(stand.cx(), &bins_request(window(TEN.0, TEN.1)))
                .await
                .unwrap_err(),
            stand
                .backtester()
                .source_events(stand.cx(), &source_request(window(TEN.0, TEN.1)))
                .await
                .unwrap_err(),
        ] {
            assert!(
                matches!(error, ConnectorError::Authentication { detail: None, .. }),
                "{name}: {error:?}"
            );
            assert_eq!(
                error.to_string(),
                "Exabeam refused the credentials of exabeam-eu"
            );
            let all = texts(&error);
            assert!(!all.contains(VENDOR_WORDS), "{all}");
            assert!(
                !all.contains("t1") && !all.contains("client-secret"),
                "{all}"
            );
        }
    }
}

#[tokio::test]
async fn a_refused_api_key_at_the_token_endpoint_is_an_authentication_error_too() {
    let stand = Stand::start().await;
    stand.server.reset().await;
    Mock::given(method("POST"))
        .and(path(exabeam::TOKEN_PATH))
        .respond_with(ResponseTemplate::new(401).set_body_json(json!({"message": VENDOR_WORDS})))
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Exabeam refused the credentials of exabeam-eu"
    );
    assert!(!texts(&error).contains(VENDOR_WORDS));
    assert!(stand.sent().await.is_empty());
}

#[tokio::test]
async fn a_subscription_without_the_search_feature_is_refused_in_fixed_words() {
    let stand = Stand::start().await;
    stand.searches("feature").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the subscription of exabeam-eu does not include the search API"
    );
    assert!(!texts(&error).contains(VENDOR_WORDS));
}

#[tokio::test]
async fn an_unset_credential_is_a_missing_credential_before_any_request() {
    let stand = Stand::unset().await;
    let errors = [
        stand
            .backtester()
            .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
            .await
            .unwrap_err(),
        stand
            .backtester()
            .bins(stand.cx(), &bins_request(window(TEN.0, TEN.1)))
            .await
            .unwrap_err(),
        stand
            .backtester()
            .source_events(stand.cx(), &source_request(window(TEN.0, TEN.1)))
            .await
            .unwrap_err(),
    ];
    for error in errors {
        match error {
            ConnectorError::MissingCredential { key, variable, .. } => {
                assert_eq!(key, "client_id");
                assert_eq!(variable, "EXABEAM_CLIENT_ID");
            }
            other => panic!("not a missing credential: {other:?}"),
        }
    }
    assert!(stand.requests().await.is_empty());
}

// ---- rate limits and the shared pace ----

#[tokio::test]
async fn a_429_waits_and_the_same_search_is_sent_again_through_the_pacer() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.searches("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    let sent = stand.sent().await;
    assert_eq!(sent.len(), 2);
    assert_eq!(sent[0], sent[1]);
}

#[tokio::test]
async fn a_search_still_rate_limited_after_the_waits_is_inconclusive() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap_err();
    assert_eq!(
        inconclusive(&error),
        (
            429,
            "Exabeam answered HTTP 429 to the backtest's search on exabeam-eu".to_owned()
        )
    );
    // The first send and ten resends.
    assert_eq!(stand.sent().await.len(), 11);
}

/// A request over `hours` hours of one-hour chunks.
fn hourly(hours: i64) -> RowsRequest {
    let start = at("2026-12-01T00:00:00Z");
    rows_request(
        TimeWindow {
            start,
            end: start
                .checked_add(jiff::SignedDuration::from_hours(hours))
                .unwrap(),
        },
        Some(Duration::from_hours(1)),
    )
}

async fn empty_searches(stand: &Stand) {
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(200).set_body_json(json!({"totalRows": 0, "rows": []})))
        .mount(&stand.server)
        .await;
}

#[tokio::test]
async fn the_hundred_and_first_request_of_a_minute_waits_for_the_window() {
    // One token request and 99 searches are 100 requests: no wait.
    let stand = Stand::start().await;
    empty_searches(&stand).await;
    stand
        .backtester()
        .rows(stand.cx(), &hourly(99))
        .await
        .unwrap();
    assert_eq!(stand.sent().await.len(), 99);
    assert_eq!(stand.slept(), Vec::<Duration>::new());
    // The 100th search is the 101st request of the minute.
    let stand = Stand::start().await;
    empty_searches(&stand).await;
    stand
        .backtester()
        .rows(stand.cx(), &hourly(100))
        .await
        .unwrap();
    assert_eq!(stand.sent().await.len(), 100);
    assert_eq!(stand.slept(), [Duration::from_secs(60)]);
}

#[tokio::test]
async fn the_backtest_and_a_session_of_the_platform_share_one_window() {
    // A deploy-side session on the platform's pacer uses places of the same
    // window the backtester waits on.
    let stand = Stand::start().await;
    empty_searches(&stand).await;
    let session = stand.platform.session(stand.cx()).unwrap();
    for _ in 0..98 {
        session.search(&json_body(), None).await.unwrap();
    }
    // 1 token + 98 searches so far; the backtest's token and one search are
    // the 100th and 101st request of the window.
    stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap();
    assert_eq!(stand.slept(), [Duration::from_secs(60)]);
}

fn json_body() -> Json {
    serde_json::from_value(json!({"filter": FILTER})).unwrap()
}

// ---- the platform's limits ----

#[tokio::test]
async fn the_limits_and_the_retention_are_the_default_search_span() {
    let stand = Stand::unset().await;
    let limits = stand.backtester().limits();
    assert_eq!(limits.max_span, Duration::from_hours(31 * 24));
    assert_eq!(limits.max_span, MAX_SPAN);
    assert_eq!(limits.max_rows, 500_000);
    assert_eq!(limits.max_rows, MAX_ROWS);
    assert_eq!(limits.native_chunk, None);
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, Some(100));
    assert_eq!(limits.request_timeout, REQUEST_TIMEOUT);
    assert_eq!(limits.request_timeout, Duration::from_secs(150));
    // No request: it answers even for a tenant with no credential.
    assert_eq!(
        stand.backtester().retention(stand.cx(), &[]).await.unwrap(),
        Some(Duration::from_hours(31 * 24))
    );
    assert!(stand.requests().await.is_empty());
}

#[tokio::test]
async fn there_is_no_native_backtest() {
    let stand = Stand::start().await;
    let request = NativeRequest {
        compiled: Json::Null,
        window: window(TEN.0, TEN.1),
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = stand
        .backtester()
        .native(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Exabeam has no native backtest to run on exabeam-eu"
    );
    assert!(stand.requests().await.is_empty());
}

#[tokio::test]
async fn only_searches_and_the_sign_in_are_ever_sent() {
    let stand = Stand::start().await;
    stand.searches("rows").await;
    let backtester = stand.backtester();
    backtester
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap();
    backtester
        .bins(stand.cx(), &bins_request(window(TEN.0, TEN.1)))
        .await
        .unwrap_err();
    backtester
        .source_events(stand.cx(), &source_request(window(TEN.0, TEN.1)))
        .await
        .unwrap_err();
    let mut routes: Vec<String> = stand
        .requests()
        .await
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect();
    routes.sort();
    routes.dedup();
    assert_eq!(routes, ["POST /auth/v1/token", "POST /search/v2/events"]);
}

// ---- answers that must never be a complete zero ----

#[tokio::test]
async fn an_answer_with_no_rows_array_or_a_row_that_is_not_an_object_is_unreadable() {
    for name in ["no_rows", "rows_not_a_list", "rows_with_a_non_object"] {
        let stand = Stand::start().await;
        stand.searches(name).await;
        let span = window(TEN.0, TEN.1);
        let errors = [
            stand
                .backtester()
                .rows(stand.cx(), &rows_request(span, None))
                .await
                .unwrap_err(),
            stand
                .backtester()
                .bins(stand.cx(), &bins_request(span))
                .await
                .unwrap_err(),
            stand
                .backtester()
                .source_events(stand.cx(), &source_request(span))
                .await
                .unwrap_err(),
        ];
        for error in errors {
            assert!(
                matches!(error, ConnectorError::Answer { .. }),
                "{name}: {error:?}"
            );
        }
    }
}

#[tokio::test]
async fn a_time_in_seconds_or_microseconds_is_unreadable_never_a_time_in_1970() {
    for name in ["rows_epoch_seconds", "rows_epoch_micros"] {
        let stand = Stand::start().await;
        stand.searches(name).await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Answer { .. }),
            "{name}: {error:?}"
        );
    }
}

#[tokio::test]
async fn cells_that_are_not_text_stay_distinct_groups() {
    let stand = Stand::start().await;
    stand.searches("rows_typed_groups").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
        .await
        .unwrap();
    let groups: Vec<_> = rows
        .observations
        .iter()
        .map(|observation| observation.group.clone())
        .collect();
    assert_eq!(
        groups,
        [
            ["1.5", "[\"a\",\"b\"]"],
            ["2.5", "{\"k\":1}"],
            ["", ""],
            ["true", "[\"a\",\"b\"]"],
        ]
    );
}

#[tokio::test]
async fn a_window_that_ends_inside_a_second_asks_for_the_next_whole_second_and_clamps() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(json!({"totalRows": 3, "rows": [
                {"approxLogTime": "2026-12-01T10:00:00.700Z", "user": "in", "src_ip": "1"},
                {"approxLogTime": "2026-12-01T10:00:00.999Z", "user": "in", "src_ip": "2"},
                {"approxLogTime": "2026-12-01T10:00:01Z", "user": "out", "src_ip": "3"},
            ]})),
        )
        .mount(&stand.server)
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request(
                window("2026-12-01T10:00:00Z", "2026-12-01T10:00:00.800Z"),
                None,
            ),
        )
        .await
        .unwrap();
    assert_eq!(
        stand.windows().await,
        [(
            "2026-12-01T10:00:00Z".to_owned(),
            "2026-12-01T10:00:01Z".to_owned()
        )]
    );
    assert_eq!(
        rows.observations,
        [observation("2026-12-01T10:00:00.700Z", ["in", "1"])]
    );
}

// ---- the sign-in ----

#[tokio::test]
async fn a_rate_limited_or_failing_sign_in_is_inconclusive_with_its_status() {
    for (status, sends) in [(429_u16, 11_usize), (503, 1)] {
        let stand = Stand::start().await;
        stand.server.reset().await;
        let response = ResponseTemplate::new(status).insert_header("Retry-After", "0");
        Mock::given(method("POST"))
            .and(path(exabeam::TOKEN_PATH))
            .respond_with(response)
            .mount(&stand.server)
            .await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &rows_request(window(TEN.0, TEN.1), None))
            .await
            .unwrap_err();
        assert_eq!(inconclusive(&error).0, status);
        assert!(!texts(&error).contains(VENDOR_WORDS));
        assert_eq!(stand.requests().await.len(), sends, "{status}");
        assert!(stand.sent().await.is_empty());
    }
}

// ---- the cap ----

/// Answers every search with `per_chunk(index)` rows at the search's start,
/// the index being the chunk's place by its start.
struct Rowful {
    first: jiff::Timestamp,
    last_extra: usize,
    chunks: usize,
}

impl wiremock::Respond for Rowful {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let body: Value = serde_json::from_slice(&request.body).unwrap();
        let start = at(body["startTime"].as_str().unwrap());
        let index = usize::try_from((start.as_second() - self.first.as_second()) / 3600).unwrap();
        let count = 2500
            + if index + 1 == self.chunks {
                self.last_extra
            } else {
                0
            };
        let rows: Vec<Value> = (0..count)
            .map(|_| json!({"approxLogTime": body["startTime"], "user": "u"}))
            .collect();
        ResponseTemplate::new(200).set_body_json(json!({"totalRows": count, "rows": rows}))
    }
}

async fn capped(extra: usize) -> opentide_connectors::backtest::Rows {
    let stand = Stand::start().await;
    let request = hourly(200);
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(Rowful {
            first: request.span.start,
            last_extra: extra,
            chunks: 200,
        })
        .mount(&stand.server)
        .await;
    let mut request = request;
    request.columns = vec!["user".to_owned()];
    stand.backtester().rows(stand.cx(), &request).await.unwrap()
}

#[tokio::test]
async fn exactly_the_cap_of_rows_is_complete_and_one_more_is_truncated() {
    // 200 chunks of 2,500 rows are 500,000.
    let rows = capped(0).await;
    assert_eq!(rows.observations.len(), 500_000);
    assert!(!rows.truncated);
    let rows = capped(1).await;
    assert_eq!(rows.observations.len(), 500_000);
    assert!(rows.truncated);
}
