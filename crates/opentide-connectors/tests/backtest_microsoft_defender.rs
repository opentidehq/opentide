//! Microsoft Defender's backtester (`opentide_connectors::backtest::microsoft_defender`)
//! against a stand-in tenant (wiremock): the request it sends, a span cut into
//! chunks, the 100,000-row cap, a query the server cut, partial results, a
//! refused credential, Graph's throttling and the hunting quota (the meter),
//! a 5xx, the pace, and what a failure says. The answers are the synthetic
//! fixtures of `tests/fixtures/backtest/microsoft_defender/` (see its README);
//! the record caps are generated.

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
use opentide_connectors::backtest::microsoft_defender::{
    self, DefenderBacktest, Endpoints, Meter, Pace, bins_text, rows_text, shared_pace,
};
use opentide_connectors::backtest::slots::key_of;
use opentide_connectors::backtest::{
    Backtester, Bin, Bins, BinsRequest, Invocation, NativeRequest, Rows, RowsRequest, SourceEvents,
    SourceRequest,
};
use opentide_connectors::connector::{BoxFuture, TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode;
use opentide_connectors::pace::{Clock as PaceClock, Pacer};
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::token::TokenCache;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Tenant, backtest_connection,
};
use opentide_core::LanguageId;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const TENANT_ID: &str = "contoso-tenant-id";
const SECRET: &str = "s3cr3t-client-value";
const HUNT_PATH: &str = "/beta/security/runHuntingQuery";
const TOKEN_PATH: &str = "/contoso-tenant-id/oauth2/v2.0/token";
/// The moment the 30 days of retention are counted from.
const NOW: &str = "2026-12-14T00:00:00Z";

/// A fixture's `answer`, as the stand-in serves it, and its header read.
fn fixture(name: &str) -> serde_json::Value {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/microsoft_defender")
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
    fn advance(&self, by: Duration) {
        self.nanos
            .fetch_add(u64::try_from(by.as_nanos()).unwrap(), Ordering::SeqCst);
    }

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
            self.advance(duration);
            Ok(())
        })
    }
}

/// A stand-in tenant: the identity platform and Graph in one server.
struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Stand {
    async fn new() -> Self {
        Self::build("soc", HttpSettings::default()).await
    }

    async fn named(name: &str) -> Self {
        Self::build(name, HttpSettings::default()).await
    }

    async fn with_retry(retry: RetryPolicy) -> Self {
        Self::build(
            "soc",
            HttpSettings {
                retry,
                ..HttpSettings::default()
            },
        )
        .await
    }

    async fn with_settings(settings: HttpSettings) -> Self {
        Self::build("soc", settings).await
    }

    /// A tenant connected as the executor connects one: `backtest_connection`
    /// on the settings [`http_settings`] makes of `base` and the backtester's
    /// own limits, so a request may wait [`Limits::request_timeout`].
    async fn through_backtest_connection(base: HttpSettings) -> Self {
        Self::connect("soc", base, true).await
    }

    async fn build(name: &str, settings: HttpSettings) -> Self {
        Self::connect(name, settings, false).await
    }

    async fn connect(name: &str, settings: HttpSettings, through: bool) -> Self {
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path(TOKEN_PATH))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"access_token": "tok-1", "expires_in": 3600, "token_type": "Bearer"}),
            ))
            .mount(&server)
            .await;
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "tenant_id = \"{TENANT_ID}\"\nclient_id = \"app-id\"\n\
             client_secret = \"$DEFENDER_CLIENT_SECRET\"\n"
        ))
        .unwrap();
        let env = Environment::default().with("DEFENDER_CLIENT_SECRET", SECRET);
        let (tenant, http) = if through {
            let (tenant, http, _) = backtest_connection(
                "microsoft_defender",
                name,
                &setup,
                None,
                &env,
                &settings,
                None,
            )
            .unwrap();
            (tenant, http)
        } else {
            let tenant = Tenant::from_setup(
                "microsoft_defender",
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
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    /// A backtester on this tenant, on a meter and a pace of its own (not the
    /// process's, so tests never spend one another's quota).
    fn backtester(&self) -> DefenderBacktest {
        DefenderBacktest::new(Arc::new(TokenCache::new()))
            .paced(microsoft_defender::pace())
            .at(Endpoints {
                login: self.server.uri(),
                hunting: format!("{}{HUNT_PATH}", self.server.uri()),
            })
            .metered(Arc::new(Meter::new(
                microsoft_defender::QUERY_TIME_BUDGET,
                microsoft_defender::METER_WINDOW,
            )))
            .counting_from(at(NOW))
    }

    /// A backtester with no pace of its own: it takes the tenant's shared one.
    fn backtester_on_shared_pace(&self) -> DefenderBacktest {
        DefenderBacktest::new(Arc::new(TokenCache::new()))
            .at(Endpoints {
                login: self.server.uri(),
                hunting: format!("{}{HUNT_PATH}", self.server.uri()),
            })
            .metered(Arc::new(Meter::new(
                microsoft_defender::QUERY_TIME_BUDGET,
                microsoft_defender::METER_WINDOW,
            )))
            .counting_from(at(NOW))
    }

    /// Every hunting query the tenant received, as its JSON body.
    async fn queries(&self) -> Vec<serde_json::Value> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.url.path() == HUNT_PATH)
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }

    /// The `Timespan` of every hunting query received, in order.
    async fn timespans(&self) -> Vec<String> {
        self.queries()
            .await
            .iter()
            .map(|body| body["Timespan"].as_str().unwrap().to_owned())
            .collect()
    }

    async fn answer_with(&self, status: u16, body: &serde_json::Value) {
        Mock::given(method("POST"))
            .and(path(HUNT_PATH))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    async fn answer(&self, name: &str) {
        self.answer_with(200, &fixture(name)).await;
    }

    async fn status(&self, status: u16) {
        Mock::given(method("POST"))
            .and(path(HUNT_PATH))
            .respond_with(ResponseTemplate::new(status))
            .mount(&self.server)
            .await;
    }
}

fn rows_request(from: &str, to: &str) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: "DeviceLogonEvents | where ActionType == 'LogonFailed'".into(),
        language: LanguageId::Kql,
        span: span(from, to),
        columns: vec!["Account".into(), "Computer".into()],
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn bins_request(from: &str, to: &str) -> BinsRequest {
    BinsRequest {
        scope: Vec::new(),
        text: "DeviceLogonEvents | where ActionType == 'LogonFailed'".into(),
        language: LanguageId::Kql,
        span: span(from, to),
        columns: vec!["Account".into()],
        chunk_hint: None,
        bin: Duration::from_mins(5),
        clock: Clock::Event,
    }
}

const HOUR_OF_DEC_1: (&str, &str) = ("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");

fn one_hour() -> RowsRequest {
    rows_request(HOUR_OF_DEC_1.0, HOUR_OF_DEC_1.1)
}

fn rows_of(text: &str) -> Rows {
    Rows {
        observations: Vec::new(),
        truncated: text.contains("truncated"),
        partial: text.contains("partial"),
    }
}

// --- the request ---------------------------------------------------------

#[tokio::test]
async fn a_row_query_is_one_post_with_the_rules_text_and_the_span() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    let sent = stand.server.received_requests().await.unwrap();
    let query: Vec<&Request> = sent
        .iter()
        .filter(|request| request.url.path() == HUNT_PATH)
        .collect();
    assert_eq!(query.len(), 1);
    let query = query[0];
    assert_eq!(query.method.as_str(), "POST");
    assert_eq!(query.headers.get("authorization").unwrap(), "Bearer tok-1");
    assert_eq!(
        query.headers.get("content-type").unwrap(),
        "application/json"
    );
    // advanced hunting has no `Prefer: wait`: the server's limit is its own
    assert!(query.headers.get("prefer").is_none());
    let body: serde_json::Value = serde_json::from_slice(&query.body).unwrap();
    assert_eq!(
        body,
        serde_json::json!({
            "Query": "DeviceLogonEvents | where ActionType == 'LogonFailed'\n\
                      | extend opentide_at = Timestamp\n\
                      | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T11:00:00.000Z)\n\
                      | project opentide_at, ['Account'], ['Computer']",
            "Timespan": "2026-12-01T10:00:00.000Z/2026-12-01T11:00:00.000Z",
        })
    );
}

#[tokio::test]
async fn a_row_query_reads_the_time_and_the_group_columns_by_name() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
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
                vec!["alice".into(), "ws-01".into()]
            ),
            (
                at("2026-12-01T10:01:00Z"),
                vec!["Zoë".into(), String::new()]
            ),
            (
                at("2026-12-01T10:02:30.5Z"),
                vec!["bob".into(), "ws-02".into()]
            ),
        ]
    );
    assert!(!rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn graph_may_write_its_keys_capitalised() {
    let stand = Stand::new().await;
    stand.answer("rows_capitalised").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    let seen: Vec<Vec<String>> = rows.observations.iter().map(|o| o.group.clone()).collect();
    assert_eq!(
        seen,
        [
            vec!["alice".to_owned(), String::new()],
            vec!["bob".to_owned(), String::new()]
        ]
    );
}

#[tokio::test]
async fn a_row_query_that_matches_nothing_is_empty_not_truncated() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, Rows::default());
}

#[tokio::test]
async fn a_count_query_is_a_summarize_by_bin_of_every() {
    let stand = Stand::new().await;
    stand.answer("bins").await;
    let request = bins_request(HOUR_OF_DEC_1.0, HOUR_OF_DEC_1.1);
    let bins = stand.backtester().bins(stand.cx(), &request).await.unwrap();
    let query = &stand.queries().await[0];
    assert_eq!(
        query["Query"],
        "DeviceLogonEvents | where ActionType == 'LogonFailed'\n\
         | extend opentide_at = Timestamp\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T11:00:00.000Z)\n\
         | summarize opentide_count = count() by opentide_bin = bin(opentide_at, 300s), ['Account']"
    );
    let bin = |start: &str, group: &str, count: u64| Bin {
        start: at(start),
        count,
        group: vec![group.to_owned()],
    };
    assert_eq!(
        bins,
        Bins {
            bins: vec![
                bin("2026-12-01T10:00:00Z", "alice", 7),
                bin("2026-12-01T10:00:00Z", "bob", 2),
                bin("2026-12-01T10:05:00Z", "alice", 11),
                bin("2026-12-01T10:10:00Z", "bob", 1),
            ],
            truncated: false,
            partial: false,
        }
    );
}

#[tokio::test]
async fn a_rule_on_the_ingest_clock_is_filtered_on_ingestion_time_a_day_wider() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let request = RowsRequest {
        text: "DeviceEvents | project Account, Computer | where Account != ''".into(),
        clock: Clock::Ingest,
        ..one_hour()
    };
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let query = &stand.queries().await[0];
    // the filter is right after the source, before the rule's own `project`
    assert_eq!(
        query["Query"],
        "DeviceEvents\n| extend opentide_at = ingestion_time()\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T11:00:00.000Z)\n\
         | project Account, Computer | where Account != ''\n\
         | project opentide_at, ['Account'], ['Computer']"
    );
    // the API's own filter is on `Timestamp`: a day earlier
    assert_eq!(
        query["Timespan"],
        "2026-11-30T10:00:00.000Z/2026-12-01T11:00:00.000Z"
    );
}

#[tokio::test]
async fn an_ingest_clock_rule_whose_query_does_not_parse_is_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    for text in ["DeviceEvents | where (", "", "let x = 1;"] {
        let request = RowsRequest {
            text: text.into(),
            clock: Clock::Ingest,
            ..one_hour()
        };
        let error = stand
            .backtester()
            .rows(stand.cx(), &request)
            .await
            .unwrap_err();
        assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
        assert_eq!(
            error.to_string(),
            "the backtest cannot place the ingestion-time filter in the rule's query on soc: it does not parse or holds no query"
        );
    }
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

// --- what advanced hunting keeps -------------------------------------------

#[tokio::test]
async fn the_retention_is_the_thirty_days_advanced_hunting_keeps_and_asks_no_one() {
    let stand = Stand::new().await;
    let kept = stand.backtester().retention(stand.cx(), &[]).await.unwrap();
    assert_eq!(kept, Some(Duration::from_hours(720)));
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

#[tokio::test]
async fn a_span_that_starts_before_the_retention_is_clipped_and_partial() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    // 30 days before NOW is 2026-11-14T00:00:00Z
    let request = rows_request("2026-11-13T00:00:00Z", "2026-11-15T00:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        stand.timespans().await,
        ["2026-11-14T00:00:00.000Z/2026-11-15T00:00:00.000Z"]
    );
    assert_eq!(rows, rows_of("partial"));
}

#[tokio::test]
async fn a_span_that_starts_where_the_retention_starts_is_not_partial() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    let request = rows_request("2026-11-14T00:00:00Z", "2026-11-15T00:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows, Rows::default());
    // one second earlier is
    let earlier = rows_request("2026-11-13T23:59:59Z", "2026-11-15T00:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &earlier).await.unwrap();
    assert_eq!(rows, rows_of("partial"));
}

#[tokio::test]
async fn the_lags_day_of_an_ingest_clock_is_clipped_without_saying_partial() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    let request = RowsRequest {
        clock: Clock::Ingest,
        ..rows_request("2026-11-14T00:00:00Z", "2026-11-15T00:00:00Z")
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    // a day earlier would be before what is kept: the oldest is sent instead
    assert_eq!(
        stand.timespans().await,
        ["2026-11-14T00:00:00.000Z/2026-11-15T00:00:00.000Z"]
    );
    assert_eq!(rows, Rows::default());
}

#[tokio::test]
async fn a_span_wholly_before_the_retention_sends_nothing_and_is_partial() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    // a chunk that ends where the retention starts has nothing in it
    let request = rows_request("2026-11-01T00:00:00Z", "2026-11-14T00:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows, rows_of("partial"));
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

// --- chunks ----------------------------------------------------------------

#[tokio::test]
async fn a_long_span_is_cut_at_multiples_of_the_chunk_and_the_answers_joined() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 9);
    assert_eq!(
        stand.timespans().await,
        [
            "2026-12-01T10:00:00.000Z/2026-12-02T00:00:00.000Z",
            "2026-12-02T00:00:00.000Z/2026-12-03T00:00:00.000Z",
            "2026-12-03T00:00:00.000Z/2026-12-03T10:00:00.000Z",
        ]
    );
}

#[tokio::test]
async fn a_span_of_exactly_one_chunk_is_one_query() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    let mut request = rows_request("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.queries().await.len(), 1);
}

#[tokio::test]
async fn a_chunk_of_bins_is_a_multiple_of_the_bin_so_no_bin_is_split() {
    let stand = Stand::new().await;
    stand.answer("bins").await;
    let mut request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:25:00Z");
    // 12 minutes is rounded down to two bins of 5
    request.chunk_hint = Some(Duration::from_mins(12));
    stand.backtester().bins(stand.cx(), &request).await.unwrap();
    assert_eq!(
        stand.timespans().await,
        [
            "2026-12-01T10:00:00.000Z/2026-12-01T10:10:00.000Z",
            "2026-12-01T10:10:00.000Z/2026-12-01T10:20:00.000Z",
            "2026-12-01T10:20:00.000Z/2026-12-01T10:25:00.000Z",
        ]
    );
}

// --- the cap ---------------------------------------------------------------

/// An answer of `count` rows of one time each.
fn records(count: usize) -> serde_json::Value {
    let mut body = String::with_capacity(count * 36 + 200);
    body.push_str(r#"{"schema":[{"name":"opentide_at","type":"DateTime"}],"results":["#);
    for index in 0..count {
        if index > 0 {
            body.push(',');
        }
        body.push_str(r#"{"opentide_at":"2026-12-01T10:00:00Z"}"#);
    }
    body.push_str("]}");
    serde_json::from_str(&body).unwrap()
}

fn no_columns() -> RowsRequest {
    RowsRequest {
        columns: Vec::new(),
        ..one_hour()
    }
}

fn two_chunks() -> RowsRequest {
    RowsRequest {
        chunk_hint: Some(Duration::from_hours(1)),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T12:00:00Z"),
        ..no_columns()
    }
}

#[tokio::test]
async fn an_answer_of_100000_records_is_truncated() {
    let stand = Stand::new().await;
    stand.answer_with(200, &records(100_000)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 100_000);
    assert!(rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn an_answer_of_99999_records_is_not_truncated() {
    let stand = Stand::new().await;
    stand.answer_with(200, &records(99_999)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 99_999);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn two_chunks_past_the_cap_keep_100000_and_say_truncated() {
    let stand = Stand::new().await;
    stand.answer_with(200, &records(60_000)).await;
    let mut request = two_chunks();
    request.span = span("2026-12-01T10:00:00Z", "2026-12-01T13:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 100_000);
    assert!(rows.truncated);
    // the second chunk crossed the cap, so there was no third
    assert_eq!(stand.queries().await.len(), 2);
}

#[tokio::test]
async fn two_chunks_that_total_exactly_the_cap_are_flagged_truncated() {
    // conservative and pinned: 100,000 held is the cap, whatever it came from
    let stand = Stand::new().await;
    stand.answer_with(200, &records(50_000)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &two_chunks())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 100_000);
    assert!(rows.truncated);
}

#[tokio::test]
async fn two_chunks_one_short_of_the_cap_are_not_truncated() {
    let stand = Stand::new().await;
    stand.answer_with(200, &records(49_999)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &two_chunks())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 99_998);
    assert!(!rows.truncated);
}

// --- partial results ---------------------------------------------------------

#[tokio::test]
async fn a_partial_result_keeps_its_rows_and_says_partial() {
    let stand = Stand::new().await;
    stand.answer("partial").await;
    let request = RowsRequest {
        columns: vec!["Account".into()],
        ..one_hour()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(rows.partial);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_partial_result_that_ran_out_of_time_is_also_truncated_by_its_code() {
    let stand = Stand::new().await;
    stand.answer("partial_timeout").await;
    let request = RowsRequest {
        columns: vec!["Account".into()],
        ..one_hour()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(rows.partial);
    assert!(rows.truncated);
}

#[tokio::test]
async fn the_words_of_a_partial_message_do_not_truncate_it() {
    let stand = Stand::new().await;
    stand.answer("partial_with_limit_words").await;
    let request = RowsRequest {
        columns: vec!["Account".into()],
        ..one_hour()
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 1);
    assert!(rows.partial);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_null_error_is_not_a_partial_result() {
    let stand = Stand::new().await;
    let mut answer = fixture("rows");
    answer["error"] = serde_json::Value::Null;
    stand.answer_with(200, &answer).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert!(!rows.partial && !rows.truncated);
    assert_eq!(rows.observations.len(), 3);
}

#[tokio::test]
async fn a_partial_chunk_makes_the_whole_answer_partial() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(ResponseTemplate::new(200).set_body_json(fixture("partial")))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.answer("empty").await;
    let mut request = two_chunks();
    request.columns = vec!["Account".into()];
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(rows.partial);
    assert!(!rows.truncated);
    assert_eq!(stand.queries().await.len(), 2);
}

#[tokio::test]
async fn a_row_with_no_readable_time_is_refused_not_dropped() {
    let stand = Stand::new().await;
    stand.answer("no_time").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Graph answered the backtest's query on soc with a row that has no readable time"
    );
}

#[tokio::test]
async fn a_status_200_with_no_result_is_refused() {
    let stand = Stand::new().await;
    stand.answer("no_result").await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Graph answered the backtest's query on soc with no result"
    );
}

#[tokio::test]
async fn a_status_200_with_no_json_is_refused() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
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
        "Graph answered the backtest's query on soc with no result"
    );
}

// --- failures ---------------------------------------------------------------

/// A vendor body that quotes a secret and a query, which must never be shown.
fn vendor_body() -> serde_json::Value {
    serde_json::json!({"error": {
        "code": "Forbidden",
        "message": format!("token tok-1 secret {SECRET} cannot read DeviceEvents | where Account == 'ceo'"),
        "innererror": {"message": "the query was: DeviceEvents | take 5"},
    }})
}

const LEAKS: [&str; 6] = [
    SECRET,
    "tok-1",
    "Forbidden",
    "ceo",
    "take 5",
    "invalid_client",
];

fn assert_no_leak(error: &ConnectorError) {
    let shown = format!("{error:?} {error}");
    for leak in LEAKS {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
}

#[tokio::test]
async fn a_refused_credential_is_an_authentication_error_and_no_query_is_sent() {
    let stand = Stand::new().await;
    stand.server.reset().await;
    Mock::given(method("POST"))
        .and(path(TOKEN_PATH))
        .respond_with(ResponseTemplate::new(401).set_body_json(
            serde_json::json!({"error": "invalid_client", "error_description": format!("bad secret {SECRET}")}),
        ))
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_no_leak(&error);
    assert!(!format!("{error:?}").contains("bad secret"));
    assert_eq!(
        error.to_string(),
        "Entra ID refused the backtest's credentials for soc"
    );
    assert_eq!(stand.queries().await.len(), 0);
}

#[tokio::test]
async fn an_unset_credential_is_a_missing_credential_before_any_request() {
    let stand = Stand::new().await;
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "tenant_id = \"{TENANT_ID}\"\nclient_id = \"app-id\"\n\
         client_secret = \"$DEFENDER_CLIENT_SECRET\"\n"
    ))
    .unwrap();
    let env = Environment::default();
    let tenant = Tenant::from_setup(
        "microsoft_defender",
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
    // and the same on a count and on a source count
    let bins = backtester
        .bins(cx, &bins_request(HOUR_OF_DEC_1.0, HOUR_OF_DEC_1.1))
        .await
        .unwrap_err();
    assert!(matches!(bins, ConnectorError::MissingCredential { .. }));
    let source = backtester
        .source_events(cx, &source_request("DeviceEvents | count"))
        .await
        .unwrap_err();
    assert!(matches!(source, ConnectorError::MissingCredential { .. }));
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

#[tokio::test]
async fn a_forbidden_answer_is_the_apps_permission_with_fixed_text_and_no_vendor_text() {
    let stand = Stand::new().await;
    stand.answer_with(403, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Graph refused the backtest's query with HTTP 403 on soc: the app registration needs \
         ThreatHunting.Read.All"
    );
    assert_no_leak(&error);
    assert_eq!(stand.queries().await.len(), 1);
}

#[tokio::test]
async fn a_bad_request_is_refused_with_fixed_text_not_inconclusive() {
    let stand = Stand::new().await;
    stand.answer_with(400, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "Graph refused the backtest's query with HTTP 400 on soc"
    );
    assert_no_leak(&error);
}

#[tokio::test]
async fn the_words_of_an_error_do_not_make_it_a_cut_only_its_code_does() {
    let stand = Stand::new().await;
    stand
        .answer_with(400, &fixture("bad_request_with_limit_words"))
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert!(!format!("{error:?}").contains("ceo"));
}

#[tokio::test]
async fn a_5xx_still_there_after_the_resends_is_inconclusive_with_its_status_and_fixed_text() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.answer_with(503, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    match &error {
        ConnectorError::Inconclusive {
            status,
            message,
            detail,
            ..
        } => {
            assert_eq!(*status, 503);
            assert_eq!(
                message,
                "Graph answered HTTP 503 to the backtest's query on soc"
            );
            assert_eq!(*detail, None);
        }
        other => panic!("{other:?}"),
    }
    assert_no_leak(&error);
    // the first send and two resends, each through the pacer
    assert_eq!(stand.queries().await.len(), 3);
}

#[tokio::test]
async fn a_500_is_one_send_the_connectors_retry_never_runs() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.answer_with(500, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 500, .. }),
        "{error:?}"
    );
    assert_eq!(stand.queries().await.len(), 1);
}

// --- Graph's throttling and the hunting quota --------------------------------

#[tokio::test]
async fn a_rate_limit_that_persists_is_inconclusive_429_after_the_last_resend() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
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
                "Graph answered HTTP 429 to the backtest's query on soc"
            );
        }
        other => panic!("{other:?}"),
    }
    assert!(!format!("{error:?}").contains("TooManyRequests"));
    assert_eq!(stand.queries().await.len(), 3);
}

#[tokio::test]
async fn a_429_with_retry_after_is_sent_again_after_exactly_that_wait() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "7"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.answer("rows").await;
    let clock = Arc::new(Manual::default());
    let backtester = stand.backtester().paced(Pace::on(
        Pacer::with_clock(30, Duration::from_secs(60), clock.clone()),
        3,
    ));
    let rows = backtester.rows(stand.cx(), &one_hour()).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(clock.sleeps(), [Duration::from_secs(7)]);
    assert_eq!(stand.queries().await.len(), 2);
}

#[tokio::test]
async fn a_429_spends_no_query_time() {
    let stand = Stand::with_retry(RetryPolicy::none()).await;
    stand.status(429).await;
    let meter = Arc::new(Meter::new(
        Duration::from_hours(2),
        Duration::from_hours(24),
    ));
    let backtester = stand.backtester().metered(meter.clone());
    backtester.rows(stand.cx(), &one_hour()).await.unwrap_err();
    assert_eq!(meter.spent(&stand.tenant.label), Duration::ZERO);
}

#[tokio::test]
async fn a_resend_takes_a_place_in_the_window_like_the_first_send() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.answer("empty").await;
    // one request per 500 ms: the resend waits for the first to leave
    let clock = Arc::new(Manual::default());
    let backtester = stand.backtester().paced(Pace::on(
        Pacer::with_clock(1, Duration::from_millis(500), clock.clone()),
        5,
    ));
    backtester.rows(stand.cx(), &one_hour()).await.unwrap();
    assert_eq!(stand.queries().await.len(), 2);
    assert!(
        clock.sleeps().contains(&Duration::from_millis(500)),
        "{:?}",
        clock.sleeps()
    );
}

// --- the meter ----------------------------------------------------------------

/// A backtester of `stand` on `meter`, whose queries each run 4 seconds
/// (`rows_stats`).
async fn four_seconds_a_query(stand: &Stand, meter: Arc<Meter>) -> DefenderBacktest {
    stand.answer("rows_stats").await;
    stand.backtester().metered(meter)
}

fn three_chunks() -> RowsRequest {
    RowsRequest {
        chunk_hint: Some(Duration::from_hours(1)),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T13:00:00Z"),
        ..no_columns()
    }
}

fn is_quota(error: &ConnectorError) -> bool {
    matches!(
        error,
        ConnectorError::Inconclusive {
            status: 429,
            message,
            detail: None,
            ..
        } if message == "the backtest's share of the advanced hunting query time of soc is spent: no more is sent"
    )
}

#[tokio::test]
async fn a_query_is_sent_while_the_budget_is_one_query_short_and_not_when_it_is_spent() {
    // 4 s a query. A budget of 9 s: spent 8 s after two is one short, so a
    // third is sent (12 s), and a fourth is not.
    let stand = Stand::new().await;
    let meter = Arc::new(Meter::new(Duration::from_secs(9), Duration::from_hours(24)));
    let backtester = four_seconds_a_query(&stand, meter.clone()).await;
    let mut request = three_chunks();
    request.span = span("2026-12-01T10:00:00Z", "2026-12-01T14:00:00Z");
    let error = backtester.rows(stand.cx(), &request).await.unwrap_err();
    assert!(is_quota(&error), "{error:?}");
    assert_eq!(stand.queries().await.len(), 3);
    assert_eq!(meter.spent(&stand.tenant.label), Duration::from_secs(12));
}

#[tokio::test]
async fn a_query_is_not_sent_once_the_budget_is_exactly_spent() {
    // a budget of 8 s: spent 8 s after two is the budget, so no third
    let stand = Stand::new().await;
    let meter = Arc::new(Meter::new(Duration::from_secs(8), Duration::from_hours(24)));
    let backtester = four_seconds_a_query(&stand, meter.clone()).await;
    let error = backtester
        .rows(stand.cx(), &three_chunks())
        .await
        .unwrap_err();
    assert!(is_quota(&error), "{error:?}");
    assert_eq!(stand.queries().await.len(), 2);
    assert_eq!(meter.spent(&stand.tenant.label), Duration::from_secs(8));
}

#[tokio::test]
async fn a_spent_budget_sends_nothing_at_all_not_even_the_sign_in() {
    let stand = Stand::new().await;
    let meter = Arc::new(Meter::new(Duration::from_secs(4), Duration::from_hours(24)));
    meter.charge(&stand.tenant.label, Duration::from_secs(4));
    let backtester = stand.backtester().metered(meter);
    let error = backtester.rows(stand.cx(), &one_hour()).await.unwrap_err();
    assert!(is_quota(&error), "{error:?}");
    let bins = backtester
        .bins(stand.cx(), &bins_request(HOUR_OF_DEC_1.0, HOUR_OF_DEC_1.1))
        .await
        .unwrap_err();
    assert!(is_quota(&bins), "{bins:?}");
    let source = backtester
        .source_events(stand.cx(), &source_request("DeviceEvents | count"))
        .await
        .unwrap_err();
    assert!(is_quota(&source), "{source:?}");
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

#[tokio::test]
async fn two_tenants_are_metered_independently() {
    let soc = Stand::new().await;
    let other = Stand::named("other").await;
    let meter = Arc::new(Meter::new(Duration::from_secs(8), Duration::from_hours(24)));
    let soc_backtester = four_seconds_a_query(&soc, meter.clone()).await;
    let other_backtester = four_seconds_a_query(&other, meter.clone()).await;
    // soc spends its 8 s
    soc_backtester
        .rows(soc.cx(), &three_chunks())
        .await
        .unwrap_err();
    assert_eq!(meter.spent(&soc.tenant.label), Duration::from_secs(8));
    assert_eq!(meter.spent(&other.tenant.label), Duration::ZERO);
    // other is not touched by it
    other_backtester
        .rows(other.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(meter.spent(&other.tenant.label), Duration::from_secs(4));
    assert_eq!(other.queries().await.len(), 1);
}

#[tokio::test]
async fn a_query_without_stats_is_charged_the_time_the_request_took() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("empty"))
                .set_delay(Duration::from_millis(300)),
        )
        .mount(&stand.server)
        .await;
    let meter = Arc::new(Meter::new(
        Duration::from_hours(2),
        Duration::from_hours(24),
    ));
    let backtester = stand.backtester().metered(meter.clone());
    backtester.rows(stand.cx(), &one_hour()).await.unwrap();
    let spent = meter.spent(&stand.tenant.label);
    assert!(spent >= Duration::from_millis(300), "{spent:?}");
    assert!(spent < Duration::from_secs(60), "{spent:?}");
}

#[tokio::test]
async fn the_time_the_api_reports_is_charged_not_the_time_the_request_took() {
    let stand = Stand::new().await;
    let meter = Arc::new(Meter::new(
        Duration::from_hours(2),
        Duration::from_hours(24),
    ));
    let backtester = four_seconds_a_query(&stand, meter.clone()).await;
    backtester.rows(stand.cx(), &one_hour()).await.unwrap();
    assert_eq!(meter.spent(&stand.tenant.label), Duration::from_secs(4));
}

#[tokio::test]
async fn a_cut_query_is_charged_what_it_ran() {
    let stand = Stand::with_retry(RetryPolicy::none()).await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(ResponseTemplate::new(504).set_delay(Duration::from_millis(200)))
        .mount(&stand.server)
        .await;
    let meter = Arc::new(Meter::new(
        Duration::from_hours(2),
        Duration::from_hours(24),
    ));
    let backtester = stand.backtester().metered(meter.clone());
    backtester.rows(stand.cx(), &one_hour()).await.unwrap();
    assert!(meter.spent(&stand.tenant.label) >= Duration::from_millis(200));
}

#[test]
fn the_meter_is_a_rolling_window() {
    let clock = Arc::new(Manual::default());
    let meter = Meter::with_clock(
        Duration::from_secs(10),
        Duration::from_hours(24),
        clock.clone(),
    );
    let label = opentide_connectors::tenant::TenantLabel::new("microsoft_defender", "soc");
    assert!(!meter.exhausted(&label));
    meter.charge(&label, Duration::from_secs(9));
    assert_eq!(meter.spent(&label), Duration::from_secs(9));
    assert!(!meter.exhausted(&label));
    meter.charge(&label, Duration::from_secs(1));
    assert!(meter.exhausted(&label));
    // an hour later the first query is still in the window
    clock.advance(Duration::from_hours(24) - Duration::from_nanos(1));
    assert_eq!(meter.spent(&label), Duration::from_secs(10));
    // at a day it leaves it
    clock.advance(Duration::from_nanos(1));
    assert_eq!(meter.spent(&label), Duration::ZERO);
    assert!(!meter.exhausted(&label));
}

#[test]
fn the_budgets_are_a_share_of_microsofts_allowance() {
    // 10 minutes an hour; 3 hours a day (the lower of the two figures the
    // vendor's pages give); the backtest takes half of each.
    assert_eq!(
        microsoft_defender::HOURLY_QUERY_TIME,
        Duration::from_mins(10)
    );
    assert_eq!(
        microsoft_defender::DAILY_QUERY_TIME,
        Duration::from_hours(3)
    );
    assert_eq!(microsoft_defender::HEADROOM, 2);
    assert_eq!(
        microsoft_defender::HOURLY_QUERY_BUDGET,
        Duration::from_mins(5)
    );
    assert_eq!(
        microsoft_defender::QUERY_TIME_BUDGET,
        Duration::from_mins(90)
    );
    assert_eq!(microsoft_defender::HOURLY_WINDOW, Duration::from_hours(1));
    assert_eq!(microsoft_defender::METER_WINDOW, Duration::from_hours(24));
    assert_eq!(microsoft_defender::PACED_REQUESTS, 30);
    assert_eq!(microsoft_defender::PACE_WINDOW, Duration::from_secs(60));
    // The process's meter holds both limits: the day's budget is the longest.
    assert_eq!(Meter::shared().budget(), Duration::from_mins(90));
}

/// Which budget goes with which window on the process's meter: five minutes of
/// the hour and ninety of the day, never the other way about.
#[test]
fn the_process_meter_pairs_each_budget_with_its_own_window() {
    let limits = Meter::shared().limits().to_vec();
    assert_eq!(
        limits,
        vec![
            (Duration::from_mins(5), Duration::from_hours(1)),
            (Duration::from_mins(90), Duration::from_hours(24)),
        ]
    );
}

#[test]
fn the_process_shares_one_meter() {
    assert!(Arc::ptr_eq(&Meter::shared(), &Meter::shared()));
}

// --- the pace --------------------------------------------------------------

#[tokio::test]
async fn requests_beyond_the_window_wait_for_it() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    // two requests per 600 ms: the third waits for the first to leave the window
    let clock = Arc::new(Manual::default());
    let backtester = stand.backtester().paced(Pace::on(
        Pacer::with_clock(2, Duration::from_millis(600), clock.clone()),
        5,
    ));
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-05T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    backtester.rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.queries().await.len(), 5);
    assert_eq!(
        clock.sleeps().iter().sum::<Duration>(),
        Duration::from_millis(1200)
    );
}

#[tokio::test]
async fn requests_within_the_window_do_not_wait() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    let clock = Arc::new(Manual::default());
    let backtester = stand.backtester().paced(Pace::on(
        Pacer::with_clock(4, Duration::from_secs(30), clock.clone()),
        5,
    ));
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-05T00:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    backtester.rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.queries().await.len(), 4);
    assert_eq!(clock.sleeps(), Vec::<Duration>::new());
}

#[tokio::test]
async fn queries_in_flight_are_bounded_by_the_slots() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("empty"))
                .set_delay(Duration::from_millis(600)),
        )
        .mount(&stand.server)
        .await;
    let one_slot = stand
        .backtester()
        .paced(Pace::new(200, Duration::from_secs(30), 1));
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
        .and(path(HUNT_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("empty"))
                .set_delay(Duration::from_secs(3)),
        )
        .mount(&stand.server)
        .await;
    let backtester = stand
        .backtester()
        .paced(Pace::new(200, Duration::from_secs(30), 1));
    let waiting = CancellationToken::new();
    let cx = TenantContext {
        tenant: &stand.tenant,
        http: &stand.http,
        cancel: &waiting,
    };
    let request = one_hour();
    let (first, second) = tokio::join!(backtester.rows(stand.cx(), &request), async {
        // the first holds the only slot for 3 s; the second is cancelled at once
        tokio::time::sleep(Duration::from_millis(200)).await;
        waiting.cancel();
        backtester.rows(cx, &request).await
    });
    first.unwrap();
    assert!(
        matches!(second, Err(ConnectorError::Cancelled)),
        "{second:?}"
    );
    assert_eq!(stand.queries().await.len(), 1);
}

// --- the server's limits, the timeout, the 401 --------------------------------

/// A tenant whose own timeout is 300 ms (so its client reads for at most
/// 600 ms: the connect limit and the timeout), and a server that answers
/// `rows` after one second.
async fn a_slow_answer(
    connect: fn(HttpSettings) -> std::pin::Pin<Box<dyn std::future::Future<Output = Stand>>>,
) -> Stand {
    let stand = connect(HttpSettings {
        timeout: Duration::from_millis(300),
        retry: RetryPolicy::none(),
        ..HttpSettings::default()
    })
    .await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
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
async fn a_query_longer_than_the_tenants_timeout_is_waited_for_through_the_executors_connection() {
    // the tenant's own timeout is 300 ms; the server answers after 1 s, past
    // the client's 600 ms read, and well under the request timeout
    let stand =
        a_slow_answer(|settings| Box::pin(Stand::through_backtest_connection(settings))).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(!rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn the_same_answer_on_a_connection_that_was_not_raised_is_cut_and_truncated() {
    // what the wiring is for: the plain connection reads 600 ms and gives up
    let stand = a_slow_answer(|settings| Box::pin(Stand::with_settings(settings))).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, rows_of("truncated"));
    assert_eq!(stand.queries().await.len(), 1);
}

#[test]
fn the_backtesters_request_timeout_is_the_servers_limit_and_a_margin() {
    let limits = DefenderBacktest::default().limits();
    assert_eq!(limits.request_timeout, Duration::from_secs(630));
    assert_eq!(
        read_timeout(&limits, &HttpSettings::default()),
        Duration::from_secs(630),
    );
}

#[tokio::test]
async fn a_request_that_times_out_is_truncated_and_not_sent_again() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_settings(HttpSettings {
        retry,
        timeout: Duration::from_millis(300),
        ..HttpSettings::default()
    })
    .await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("rows"))
                .set_delay(Duration::from_secs(2)),
        )
        .mount(&stand.server)
        .await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, rows_of("truncated"));
    assert_eq!(stand.queries().await.len(), 1);
}

#[tokio::test]
async fn a_504_is_a_truncated_chunk_and_is_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.answer_with(504, &vendor_body()).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, rows_of("truncated"));
    assert_eq!(stand.queries().await.len(), 1);
    let bins = stand
        .backtester()
        .bins(stand.cx(), &bins_request(HOUR_OF_DEC_1.0, HOUR_OF_DEC_1.1))
        .await
        .unwrap();
    assert_eq!(
        bins,
        Bins {
            bins: Vec::new(),
            truncated: true,
            partial: false,
        }
    );
    assert_eq!(stand.queries().await.len(), 2);
}

#[tokio::test]
async fn a_504_on_one_chunk_keeps_the_rows_of_the_others() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(ResponseTemplate::new(504))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.answer("rows").await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.truncated);
    assert!(!rows.partial);
    assert_eq!(stand.queries().await.len(), 2);
}

#[tokio::test]
async fn a_timeout_code_is_a_truncated_chunk_and_never_a_tenant_error() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.answer_with(400, &fixture("timeout_error")).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows, rows_of("truncated"));
    assert_eq!(stand.queries().await.len(), 1);
}

fn token_hits(requests: &[Request]) -> usize {
    requests
        .iter()
        .filter(|request| request.url.path() == TOKEN_PATH)
        .count()
}

#[tokio::test]
async fn a_401_from_the_query_gets_one_new_token_and_one_resend() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(ResponseTemplate::new(401))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.answer("rows").await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.queries().await.len(), 2);
    assert_eq!(
        token_hits(&stand.server.received_requests().await.unwrap()),
        2
    );
}

#[tokio::test]
async fn a_401_after_the_new_token_is_an_authentication_error() {
    let stand = Stand::new().await;
    stand.answer_with(401, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &one_hour())
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Graph refused the token for soc with HTTP 401"
    );
    assert_no_leak(&error);
    // one send, one new token, one resend: two of each, never a third
    assert_eq!(stand.queries().await.len(), 2);
    assert_eq!(
        token_hits(&stand.server.received_requests().await.unwrap()),
        2
    );
}

// --- sources ------------------------------------------------------------------

fn source_request(count_query: &str) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Kql,
        filter: SourceFilter::new(["DeviceLogonEvents"], count_query),
        span: span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
    }
}

#[tokio::test]
async fn the_source_events_are_the_count_the_query_answers() {
    let stand = Stand::new().await;
    stand.answer("source_count").await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("DeviceLogonEvents | count;"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 1_840_233,
            partial: false
        }
    );
    let query = &stand.queries().await[0];
    assert_eq!(query["Query"], "DeviceLogonEvents | count");
    assert_eq!(
        query["Timespan"],
        "2026-12-01T00:00:00.000Z/2026-12-02T00:00:00.000Z"
    );
}

#[tokio::test]
async fn an_integer_group_column_is_not_added_to_the_count() {
    let stand = Stand::new().await;
    stand.answer("source_count_grouped").await;
    let events = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request("DeviceEvents | summarize count() by ActionType"),
        )
        .await
        .unwrap();
    assert_eq!(events.events, 10);
}

#[tokio::test]
async fn a_partial_source_count_says_partial() {
    let stand = Stand::new().await;
    let mut answer = fixture("source_count");
    answer["error"] = serde_json::json!({"code": "PartialError"});
    stand.answer_with(200, &answer).await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("DeviceEvents | count"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 1_840_233,
            partial: true
        }
    );
}

#[tokio::test]
async fn a_cut_source_count_is_zero_and_partial_not_an_error() {
    let stand = Stand::new().await;
    stand.status(504).await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("DeviceEvents | count"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 0,
            partial: true
        }
    );
}

#[tokio::test]
async fn a_source_span_before_the_retention_is_not_asked_and_is_partial() {
    let stand = Stand::new().await;
    let mut request = source_request("DeviceEvents | count");
    request.span = span("2026-11-01T00:00:00Z", "2026-11-14T00:00:00Z");
    let events = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 0,
            partial: true
        }
    );
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

#[tokio::test]
async fn a_source_count_that_starts_before_the_retention_is_partial() {
    let stand = Stand::new().await;
    stand.answer("source_count").await;
    let mut request = source_request("DeviceEvents | count");
    request.span = span("2026-11-13T00:00:00Z", "2026-11-20T00:00:00Z");
    let events = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    assert!(events.partial);
    assert_eq!(
        stand.timespans().await,
        ["2026-11-14T00:00:00.000Z/2026-11-20T00:00:00.000Z"]
    );
}

#[tokio::test]
async fn a_source_count_without_a_query_or_in_another_language_is_refused() {
    let stand = Stand::new().await;
    let backtester = stand.backtester();
    let blank = backtester
        .source_events(stand.cx(), &source_request("   "))
        .await
        .unwrap_err();
    assert_eq!(
        blank.to_string(),
        "the backtest has no KQL count query for the sources on soc"
    );
    let mut spl = source_request("DeviceEvents | count");
    spl.language = LanguageId::Spl;
    let error = backtester
        .source_events(stand.cx(), &spl)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }));
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

// --- the platform ---------------------------------------------------------------

#[tokio::test]
async fn the_platform_hands_out_this_backtester_with_the_vendors_limits() {
    let platform = opentide_connectors::microsoft_defender::MicrosoftDefender::new();
    let limits = platform.backtester().unwrap().limits();
    assert_eq!(limits.max_rows, 100_000);
    assert_eq!(limits.concurrency, 3);
    assert_eq!(limits.per_minute, Some(30));
    assert_eq!(limits.native_chunk, None);
    assert_eq!(limits.max_span, Duration::from_hours(720));
}

#[tokio::test]
async fn microsoft_defender_has_no_native_backtest() {
    let stand = Stand::new().await;
    let request = NativeRequest {
        compiled: Json::Null,
        window: span(HOUR_OF_DEC_1.0, HOUR_OF_DEC_1.1),
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = stand
        .backtester()
        .native(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Microsoft Defender has no native backtest to run on soc"
    );
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

// --- read-only by construction ----------------------------------------------------

#[tokio::test]
async fn every_request_is_a_hunting_query_or_the_sign_in_and_nothing_else() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(HUNT_PATH))
        .respond_with(ResponseTemplate::new(200).set_body_json(fixture("rows")))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.answer("source_count").await;
    let backtester = stand.backtester();
    backtester.rows(stand.cx(), &one_hour()).await.unwrap();
    backtester
        .source_events(stand.cx(), &source_request("DeviceEvents | count"))
        .await
        .unwrap();
    let paths: Vec<(String, String)> = stand
        .server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .map(|request| (request.method.to_string(), request.url.path().to_owned()))
        .collect();
    assert_eq!(
        paths,
        [
            ("POST".to_owned(), TOKEN_PATH.to_owned()),
            ("POST".to_owned(), HUNT_PATH.to_owned()),
            ("POST".to_owned(), HUNT_PATH.to_owned()),
        ]
    );
}

// --- the query text, by itself -------------------------------------------------------

#[test]
fn the_texts_of_a_row_and_a_count_query_are_exact() {
    let rows = RowsRequest {
        text: "  T | where x == 1 ;; \n".into(),
        columns: vec!["a".into(), "Tàble".into(), "it's".into(), "by".into()],
        ..one_hour()
    };
    let part = span("2026-12-01T10:00:00Z", "2026-12-01T10:30:00.1234Z");
    assert_eq!(
        rows_text(&rows, Clock::Event, part).unwrap(),
        "T | where x == 1\n| extend opentide_at = Timestamp\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:30:00.1234Z)\n\
         | project opentide_at, ['a'], ['Tàble'], ['it\\'s'], ['by']"
    );
    let bins = BinsRequest {
        text: "T".into(),
        columns: Vec::new(),
        bin: Duration::from_millis(1500),
        ..bins_request(HOUR_OF_DEC_1.0, HOUR_OF_DEC_1.1)
    };
    assert_eq!(
        bins_text(&bins, Clock::Ingest, part).unwrap(),
        "T\n| extend opentide_at = ingestion_time()\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:30:00.1234Z)\n\
         | summarize opentide_count = count() by opentide_bin = bin(opentide_at, 1500ms)"
    );
    assert!(rows_text(&rows, Clock::Ingest, part).is_some());
    let broken = RowsRequest {
        text: "T | where (".into(),
        ..rows
    };
    assert_eq!(rows_text(&broken, Clock::Ingest, part), None);
}

// --- the pace is the tenant's, not an instance's ----------------------------------------

/// How many calls the pace of `tenant` still lets through now: each is counted.
fn calls_left(tenant: &opentide_connectors::TenantLabel) -> usize {
    let pace = shared_pace(tenant);
    let key = key_of(&tenant.tenant);
    (0..=microsoft_defender::PACED_REQUESTS)
        .take_while(|_| pace.pacer().reserve(key).is_none())
        .count()
}

#[test]
fn a_tenant_has_one_pace_for_the_whole_process() {
    let a = opentide_connectors::TenantLabel::new("microsoft_defender", "pace-a");
    let b = opentide_connectors::TenantLabel::new("microsoft_defender", "pace-b");
    assert!(Arc::ptr_eq(&shared_pace(&a), &shared_pace(&a)));
    assert!(!Arc::ptr_eq(&shared_pace(&a), &shared_pace(&b)));
    assert_eq!(
        shared_pace(&a).pacer().limit(),
        microsoft_defender::PACED_REQUESTS
    );
}

#[tokio::test]
async fn two_backtesters_of_one_tenant_spend_one_call_budget() {
    let stand = Stand::named("shared-pace-tenant").await;
    stand.answer("empty").await;
    // two instances, each its own meter, none given a pace of its own
    let one = stand.backtester_on_shared_pace();
    let two = stand.backtester_on_shared_pace();
    one.rows(stand.cx(), &one_hour()).await.unwrap();
    two.rows(stand.cx(), &one_hour()).await.unwrap();
    // 30 a minute, two spent by two instances: 28 are left, not 29 or 30
    assert_eq!(
        calls_left(&stand.tenant.label),
        microsoft_defender::PACED_REQUESTS - 2
    );
}

#[tokio::test]
async fn another_tenant_is_not_charged_for_it() {
    let other = opentide_connectors::TenantLabel::new("microsoft_defender", "untouched-tenant");
    assert_eq!(calls_left(&other), microsoft_defender::PACED_REQUESTS);
}

// --- the vendor's limits: an hour and a day ------------------------------------

#[tokio::test]
async fn the_hourly_limit_stops_a_run_the_daily_one_would_let_through() {
    // 4 s a query. 8 s an hour (and a day's much larger): after two queries the
    // hour is spent, so a third is not sent; an hour later it is.
    let stand = Stand::new().await;
    let clock = Arc::new(Manual::default());
    let meter = Arc::new(Meter::with_limits(
        &[
            (Duration::from_secs(8), microsoft_defender::HOURLY_WINDOW),
            (Duration::from_hours(2), microsoft_defender::METER_WINDOW),
        ],
        clock.clone(),
    ));
    let backtester = four_seconds_a_query(&stand, meter.clone()).await;
    let error = backtester
        .rows(stand.cx(), &three_chunks())
        .await
        .unwrap_err();
    assert!(is_quota(&error), "{error:?}");
    assert_eq!(
        stand.queries().await.len(),
        2,
        "two sent, the third held back"
    );
    // Not an hour: still spent.
    clock.advance(Duration::from_mins(59));
    assert!(meter.exhausted(&stand.tenant.label));
    // Exactly an hour after the queries: they are out of the hour (the day's
    // total still counts both).
    clock.advance(Duration::from_mins(1));
    assert!(!meter.exhausted(&stand.tenant.label));
    assert_eq!(
        meter.spent_in(&stand.tenant.label, microsoft_defender::METER_WINDOW),
        Duration::from_secs(8)
    );
    assert_eq!(
        meter.spent_in(&stand.tenant.label, microsoft_defender::HOURLY_WINDOW),
        Duration::ZERO
    );
}

#[tokio::test]
async fn the_daily_limit_stops_a_run_the_hourly_one_would_let_through() {
    let stand = Stand::new().await;
    let clock = Arc::new(Manual::default());
    let meter = Arc::new(Meter::with_limits(
        &[
            (Duration::from_hours(1), microsoft_defender::HOURLY_WINDOW),
            (Duration::from_secs(8), microsoft_defender::METER_WINDOW),
        ],
        clock,
    ));
    let backtester = four_seconds_a_query(&stand, meter).await;
    let error = backtester
        .rows(stand.cx(), &three_chunks())
        .await
        .unwrap_err();
    assert!(is_quota(&error), "{error:?}");
    assert_eq!(stand.queries().await.len(), 2);
}

#[tokio::test]
async fn two_backtesters_of_one_tenant_spend_one_process_wide_account() {
    // `DefenderBacktest::new` meters on `Meter::shared()`: two of them, as two
    // connections of a process are, share a tenant's account; another tenant
    // has its own.
    let one = Stand::named("shared-account-a").await;
    let other = Stand::named("shared-account-b").await;
    one.answer("rows_stats").await;
    other.answer("rows_stats").await;
    let first = default_metered(&one);
    let second = default_metered(&one);
    let elsewhere = default_metered(&other);
    first.rows(one.cx(), &one_hour()).await.unwrap();
    let shared = Meter::shared();
    assert_eq!(shared.spent(&one.tenant.label), Duration::from_secs(4));
    second.rows(one.cx(), &one_hour()).await.unwrap();
    assert_eq!(shared.spent(&one.tenant.label), Duration::from_secs(8));
    assert_eq!(shared.spent(&other.tenant.label), Duration::ZERO);
    elsewhere.rows(other.cx(), &one_hour()).await.unwrap();
    assert_eq!(shared.spent(&other.tenant.label), Duration::from_secs(4));
    assert_eq!(shared.spent(&one.tenant.label), Duration::from_secs(8));
    // The hour's budget spent on the process-wide account holds back the
    // other backtester too, with nothing sent.
    shared.charge(&one.tenant.label, microsoft_defender::HOURLY_QUERY_BUDGET);
    let sent = one.server.received_requests().await.unwrap().len();
    let error = second.rows(one.cx(), &one_hour()).await.unwrap_err();
    assert!(
        error
            .to_string()
            .contains("share of the advanced hunting query time"),
        "{error:?}"
    );
    assert_eq!(one.server.received_requests().await.unwrap().len(), sent);
}

/// A backtester of `stand` on the process's own meter, as every backtester made
/// without `metered` is.
fn default_metered(stand: &Stand) -> DefenderBacktest {
    DefenderBacktest::new(Arc::new(TokenCache::new()))
        .paced(microsoft_defender::pace())
        .at(Endpoints {
            login: stand.server.uri(),
            hunting: format!("{}{HUNT_PATH}", stand.server.uri()),
        })
        .counting_from(at(NOW))
}
