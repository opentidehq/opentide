//! CrowdStrike's backtester (`opentide_connectors::backtest::crowdstrike`)
//! against a stand-in tenant (wiremock): the query job lifecycle it sends
//! (start, poll, stop), a span cut into chunks, the row cap, partial and
//! cancelled jobs, a refused or unset credential, a rate limit, a 5xx, the
//! server's limits (a timeout, a `504`), the pace and the two jobs at a time.
//! The answers are the synthetic fixtures of
//! `tests/fixtures/backtest/crowdstrike/` (see its README); the row caps are
//! generated.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::{
    AlertModel, Clock, Extracted, Fidelity, LowerBound, Measurement, Observation, PlanKind,
    Schedule, Window,
};
use opentide_connectors::backtest::cache::NoCache;
use opentide_connectors::backtest::crowdstrike::{
    self, CrowdstrikeBacktest, Endpoints, Pace, bins_text, rows_text,
};
use opentide_connectors::backtest::exec::{
    ExecError, ExecInput, RetentionUnknown, execute, read_retention, read_timeout,
};
use opentide_connectors::backtest::plan::{Plan, PlannedQuery, PlannedRequest};
use opentide_connectors::backtest::{
    Backtester, Bin, Bins, BinsRequest, Invocation, NativeRequest, Rows, RowsRequest, SourceEvents,
    SourceRequest,
};
use opentide_connectors::connector::{TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode;
use opentide_connectors::crowdstrike::Crowdstrike;
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::token::TokenCache;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Tenant, backtest_connection,
};
use opentide_core::LanguageId;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, path_regex};
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

use shared::{at, window as span};

const SECRET: &str = "cs-s3cr3t-client-value";
const JOBS: &str = "/humio/api/v1/repositories/search-all/queryjobs";
const TOKEN: &str = "/oauth2/token";
const POLLS: &str = r"^/humio/api/v1/repositories/search-all/queryjobs/job-\d+$";
/// 2026-12-01T10:00:00Z in milliseconds.
const TEN: i64 = 1_796_119_200_000;
/// 2026-12-02T00:00:00Z in milliseconds.
const MIDNIGHT: i64 = 1_796_169_600_000;

/// A fixture's `answer`, as the stand-in serves it.
fn fixture(name: &str) -> serde_json::Value {
    shared::answer("crowdstrike", name)
}

/// Answers each start with the next job (`job-1`, `job-2`, ...).
struct Starts(AtomicUsize);

impl Respond for Starts {
    fn respond(&self, _: &Request) -> ResponseTemplate {
        let n = self.0.fetch_add(1, Ordering::SeqCst) + 1;
        ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": format!("job-{n}")}))
    }
}

/// Answers the polls of each job: `running` until its `after`-th poll, then
/// `done` for good.
struct Polls {
    after: usize,
    done: serde_json::Value,
    seen: Mutex<std::collections::HashMap<String, usize>>,
}

impl Respond for Polls {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let mut seen = self.seen.lock().unwrap();
        let n = seen.entry(request.url.path().to_owned()).or_insert(0);
        *n += 1;
        let body = if *n >= self.after {
            self.done.clone()
        } else {
            fixture("running")
        };
        ResponseTemplate::new(200).set_body_json(body)
    }
}

/// A stand-in tenant: the token endpoint and the query jobs in one server.
struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Stand {
    async fn new() -> Self {
        Self::with_settings(HttpSettings::default()).await
    }

    async fn with_retry(retry: RetryPolicy) -> Self {
        Self::with_settings(HttpSettings {
            retry,
            ..HttpSettings::default()
        })
        .await
    }

    async fn with_settings(settings: HttpSettings) -> Self {
        Self::connect(settings, false).await
    }

    /// A tenant connected as the executor connects one: `backtest_connection`
    /// on the settings [`http_settings`] makes of `base` and the backtester's
    /// own limits, so a request may wait [`Limits::request_timeout`].
    async fn through_backtest_connection(base: HttpSettings) -> Self {
        Self::connect(base, true).await
    }

    async fn connect(settings: HttpSettings, through: bool) -> Self {
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path(TOKEN))
            .respond_with(ResponseTemplate::new(201).set_body_json(
                serde_json::json!({"access_token": "tok-1", "expires_in": 1799, "token_type": "bearer"}),
            ))
            .mount(&server)
            .await;
        let (tenant, http) = if through {
            through_connection(&settings)
        } else {
            tenant(&settings, true)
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

    fn backtester(&self) -> CrowdstrikeBacktest {
        CrowdstrikeBacktest::new(Arc::new(TokenCache::new()))
            .at(Endpoints {
                api: Some(self.server.uri()),
            })
            .polling(Duration::from_millis(1), Duration::from_millis(4))
    }

    /// Every request the tenant received: method and path.
    async fn requests(&self) -> Vec<(String, String)> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|request| (request.method.to_string(), request.url.path().to_owned()))
            .collect()
    }

    /// The bodies of the job starts.
    async fn starts(&self) -> Vec<serde_json::Value> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.method.as_str() == "POST" && request.url.path() == JOBS)
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }

    async fn count(&self, verb: &str, pattern: &str) -> usize {
        self.requests()
            .await
            .iter()
            .filter(|(m, p)| m == verb && p.starts_with(pattern))
            .count()
    }

    async fn stops(&self) -> usize {
        self.count("DELETE", JOBS).await
    }

    async fn gets(&self) -> usize {
        self.count("GET", JOBS).await
    }

    /// Jobs start as `job-N`, are polled `after` times and answer `done`;
    /// every stop is answered.
    async fn jobs(&self, after: usize, done: serde_json::Value) {
        Mock::given(method("POST"))
            .and(path(JOBS))
            .respond_with(Starts(AtomicUsize::new(0)))
            .mount(&self.server)
            .await;
        Mock::given(method("GET"))
            .and(path_regex(POLLS))
            .respond_with(Polls {
                after,
                done,
                seen: Mutex::default(),
            })
            .mount(&self.server)
            .await;
        self.stoppable().await;
    }

    async fn stoppable(&self) {
        Mock::given(method("DELETE"))
            .and(path_regex(POLLS))
            .respond_with(ResponseTemplate::new(204))
            .mount(&self.server)
            .await;
    }

    async fn job(&self, name: &str) {
        self.jobs(1, fixture(name)).await;
    }

    async fn start_with(&self, status: u16, body: &serde_json::Value) {
        Mock::given(method("POST"))
            .and(path(JOBS))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    /// A started job `job-1` whose poll is answered by `response`.
    async fn polled_with(&self, response: ResponseTemplate) {
        Mock::given(method("POST"))
            .and(path(JOBS))
            .respond_with(Starts(AtomicUsize::new(0)))
            .mount(&self.server)
            .await;
        Mock::given(method("GET"))
            .and(path_regex(POLLS))
            .respond_with(response)
            .mount(&self.server)
            .await;
        self.stoppable().await;
    }
}

/// The tenant of the stand-in, its credential set or not.
fn tenant(settings: &HttpSettings, set: bool) -> (Tenant, HttpClient) {
    let setup: opentide_core::json::Object = toml::from_str(
        "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\n\
         client_secret = \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
    )
    .unwrap();
    let mut env = Environment::default();
    if set {
        env = env.with("CROWDSTRIKE_CLIENT_SECRET", SECRET);
    }
    let mode = if set { Mode::Required } else { Mode::Counting };
    let tenant = Tenant::from_setup("crowdstrike", "soc", &setup, &env, mode, settings).unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    (tenant, http)
}

/// The tenant of the stand-in as the executor connects it.
fn through_connection(settings: &HttpSettings) -> (Tenant, HttpClient) {
    let setup: opentide_core::json::Object = toml::from_str(
        "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\n\
         client_secret = \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
    )
    .unwrap();
    let env = Environment::default().with("CROWDSTRIKE_CLIENT_SECRET", SECRET);
    let (tenant, http, _) =
        backtest_connection("crowdstrike", "soc", &setup, None, &env, settings, None).unwrap();
    (tenant, http)
}

fn rows_request(from: &str, to: &str) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: "#event_simpleName=ProcessRollup2".into(),
        language: LanguageId::Cql,
        span: span(from, to),
        columns: vec!["user".into(), "aid".into()],
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn bins_request(from: &str, to: &str) -> BinsRequest {
    BinsRequest {
        scope: Vec::new(),
        text: "#event_simpleName=ProcessRollup2".into(),
        language: LanguageId::Cql,
        span: span(from, to),
        columns: vec!["user".into()],
        chunk_hint: None,
        bin: Duration::from_mins(5),
        clock: Clock::Event,
    }
}

fn truncated() -> Rows {
    Rows {
        observations: Vec::new(),
        truncated: true,
        partial: false,
    }
}

/// A vendor body that quotes a secret and a query, which must never be shown.
fn vendor_body() -> serde_json::Value {
    serde_json::json!({"errors": [{"code": 403,
        "message": format!("token tok-1 secret {SECRET} cannot read #event_simpleName=ProcessRollup2 | user=ceo")}]})
}

fn assert_no_vendor_text(error: &ConnectorError) {
    let shown = format!("{error:?} {error}");
    for leak in [
        SECRET,
        "tok-1",
        "ceo",
        "cannot read",
        "invalid_client",
        "bad secret",
    ] {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
}

// --- the request --------------------------------------------------------------

#[tokio::test]
async fn a_row_query_is_a_job_started_polled_and_read_and_nothing_else() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        stand.requests().await,
        [
            ("POST".to_owned(), TOKEN.to_owned()),
            ("POST".to_owned(), JOBS.to_owned()),
            ("GET".to_owned(), format!("{JOBS}/job-1")),
        ]
    );
}

#[tokio::test]
async fn a_row_job_sends_the_text_the_span_in_milliseconds_and_the_token() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        stand.starts().await,
        [serde_json::json!({
            "queryString": "#event_simpleName=ProcessRollup2\n| select([@timestamp, user, aid])\n| head(limit=500001)",
            "start": TEN,
            "end": TEN + 3_600_000,
            "isLive": false,
        })]
    );
    let received = stand.server.received_requests().await.unwrap();
    let start = &received[1];
    assert_eq!(
        start
            .headers
            .get("authorization")
            .unwrap()
            .to_str()
            .unwrap(),
        "Bearer tok-1"
    );
    assert_eq!(
        start.headers.get("content-type").unwrap().to_str().unwrap(),
        "application/json"
    );
}

#[tokio::test]
async fn a_row_query_reads_the_time_and_the_columns_by_name_in_order() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        rows,
        Rows {
            observations: vec![
                Observation::new(at("2026-12-01T10:00:00Z")).with_group(["alice", "a1"]),
                Observation::new(at("2026-12-01T10:00:30.5Z")).with_group(["Zoë—müller", ""]),
                Observation::new(at("2026-12-01T10:05:00Z")).with_group(["bob", ""]),
            ],
            truncated: false,
            partial: false,
        }
    );
}

#[tokio::test]
async fn a_row_query_that_matches_nothing_is_empty_not_truncated() {
    let stand = Stand::new().await;
    stand.job("empty").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows, Rows::default());
}

#[tokio::test]
async fn a_count_query_is_a_bucket_of_every_and_reads_bins_by_name() {
    let stand = Stand::new().await;
    stand.job("bins").await;
    let request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let bins = stand.backtester().bins(stand.cx(), &request).await.unwrap();
    assert_eq!(
        stand.starts().await[0]["queryString"],
        "#event_simpleName=ProcessRollup2\n| bucket(span=300s, field=[user], function=count(as=opentide_count))\n| head(limit=500001)"
    );
    assert_eq!(
        bins,
        Bins {
            bins: vec![
                Bin {
                    start: at("2026-12-01T10:00:00Z"),
                    count: 3,
                    group: vec!["alice".into()]
                },
                Bin {
                    start: at("2026-12-01T10:00:00Z"),
                    count: 1,
                    group: vec!["bob".into()]
                },
                Bin {
                    start: at("2026-12-01T10:05:00Z"),
                    count: 7,
                    group: vec!["alice".into()]
                },
                Bin {
                    start: at("2026-12-01T10:10:00Z"),
                    count: 2,
                    group: vec![String::new()]
                },
            ],
            truncated: false,
            partial: false,
        }
    );
}

#[tokio::test]
async fn a_rule_text_that_does_not_parse_is_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    let request = RowsRequest {
        text: "x=1 | groupBy(".into(),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest cannot read the rule's query on soc: it does not parse or holds no query"
    );
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn another_clock_or_language_is_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    let request = RowsRequest {
        clock: Clock::Ingest,
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest of soc reads CQL on the event clock only"
    );
    let request = BinsRequest {
        language: LanguageId::Kql,
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    let error = stand
        .backtester()
        .bins(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest of soc reads CQL on the event clock only"
    );
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn a_row_with_no_readable_time_or_a_bin_with_no_count_is_refused_not_dropped() {
    let stand = Stand::new().await;
    stand.job("no_time").await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered the backtest's search on soc with a result that has no readable time or count"
    );
    let stand = Stand::new().await;
    stand.job("no_count").await;
    let error = stand
        .backtester()
        .bins(
            stand.cx(),
            &bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered the backtest's search on soc with a result that has no readable time or count"
    );
}

#[tokio::test]
async fn a_start_that_names_no_job_is_refused() {
    let stand = Stand::new().await;
    stand.start_with(200, &fixture("no_job")).await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered the backtest's search on soc with no job"
    );
    assert_eq!(stand.gets().await, 0);
}

// --- chunks and polling -------------------------------------------------------

#[tokio::test]
async fn a_long_span_is_cut_at_multiples_of_the_chunk_and_the_answers_joined() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    // every job answers the same three events at 10:00 on the 1st: only the
    // first chunk's span holds them, so the others' copies are clamped away
    assert_eq!(rows.observations.len(), 3);
    let starts = stand.starts().await;
    let windows: Vec<(i64, i64)> = starts
        .iter()
        .map(|body| {
            (
                body["start"].as_i64().unwrap(),
                body["end"].as_i64().unwrap(),
            )
        })
        .collect();
    let midnight = MIDNIGHT;
    assert_eq!(
        windows,
        [
            (TEN, midnight),
            (midnight, midnight + 86_400_000),
            (midnight + 86_400_000, TEN + 2 * 86_400_000),
        ]
    );
}

#[tokio::test]
async fn a_span_of_exactly_one_chunk_is_one_job() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    let mut request = rows_request("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.starts().await.len(), 1);
}

#[tokio::test]
async fn a_chunk_of_bins_is_a_multiple_of_the_bin_so_no_bin_is_split() {
    let stand = Stand::new().await;
    stand.job("empty").await;
    let mut request = bins_request("2026-12-01T00:00:00Z", "2026-12-01T01:00:00Z");
    // 1000 s is not a multiple of 5 minutes: the chunk is 900 s.
    request.chunk_hint = Some(Duration::from_secs(1000));
    stand.backtester().bins(stand.cx(), &request).await.unwrap();
    let starts = stand.starts().await;
    let lengths: Vec<i64> = starts
        .iter()
        .map(|body| (body["end"].as_i64().unwrap() - body["start"].as_i64().unwrap()) / 1000)
        .collect();
    assert_eq!(lengths, [900, 900, 900, 900]);
}

#[tokio::test]
async fn a_job_is_polled_until_it_is_done() {
    let stand = Stand::new().await;
    stand.jobs(4, fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.gets().await, 4);
    assert_eq!(stand.stops().await, 0, "a job that answered is not stopped");
}

/// The wait between two polls doubles, up to the longest: four polls of a job
/// that is done on the fourth wait 20, 40 and 80 ms (a floor: a loaded runner
/// only waits longer), and with a longest of 30 ms, 20, 30 and 30.
#[tokio::test]
async fn the_wait_between_polls_doubles_up_to_the_longest() {
    let waited = |first: u64, longest: u64| async move {
        let stand = Stand::new().await;
        stand.jobs(4, fixture("rows")).await;
        let backtester = stand
            .backtester()
            .polling(Duration::from_millis(first), Duration::from_millis(longest));
        let started = std::time::Instant::now();
        backtester
            .rows(
                stand.cx(),
                &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
            )
            .await
            .unwrap();
        assert_eq!(stand.gets().await, 4);
        started.elapsed()
    };
    assert!(waited(20, 1_000).await >= Duration::from_millis(140));
    assert!(waited(20, 30).await >= Duration::from_millis(80));
}

/// A job timeout too long to add to the clock is no deadline at all in the
/// past: the job is polled until it is done, as with any long timeout.
#[tokio::test]
async fn a_job_timeout_too_long_for_the_clock_still_polls_until_the_job_is_done() {
    let stand = Stand::new().await;
    stand.jobs(4, fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand
        .backtester()
        .job_timeout(Duration::MAX)
        .rows(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(!rows.truncated && !rows.partial, "{rows:?}");
    assert_eq!(stand.gets().await, 4);
    assert_eq!(stand.stops().await, 0, "a job that answered is not stopped");
}

// --- the cap ------------------------------------------------------------------

/// A done job of `count` events at `TEN`.
fn events(count: usize) -> serde_json::Value {
    events_at(count, TEN)
}

/// A done job of `count` events at `at` milliseconds.
fn events_at(count: usize, at: i64) -> serde_json::Value {
    let event = format!("{{\"@timestamp\":{at}}}");
    let body = format!(
        "{{\"done\":true,\"cancelled\":false,\"events\":[{}]}}",
        vec![event; count].join(",")
    );
    serde_json::from_str(&body).unwrap()
}

fn no_columns() -> RowsRequest {
    RowsRequest {
        columns: Vec::new(),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    }
}

#[tokio::test]
async fn an_answer_of_500001_events_is_truncated_to_500000() {
    let stand = Stand::new().await;
    stand.jobs(1, events(500_001)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 500_000);
    assert!(rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn an_answer_of_500000_events_is_not_truncated() {
    let stand = Stand::new().await;
    stand.jobs(1, events(500_000)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 500_000);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn an_answer_of_499999_events_is_not_truncated() {
    let stand = Stand::new().await;
    stand.jobs(1, events(499_999)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 499_999);
    assert!(!rows.truncated);
}

/// Two chunks that answer `first` and `second` events.
async fn two_chunks(first: usize, second: usize) -> (Stand, Rows) {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(Starts(AtomicUsize::new(0)))
        .mount(&stand.server)
        .await;
    // the first chunk is [Dec 1 10:00, Dec 2 00:00), the second [Dec 2 00:00, ...)
    for (job, count, at) in [(1, first, TEN), (2, second, MIDNIGHT)] {
        Mock::given(method("GET"))
            .and(path(format!("{JOBS}/job-{job}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(events_at(count, at)))
            .mount(&stand.server)
            .await;
    }
    let mut request = no_columns();
    request.span = span("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    (stand, rows)
}

#[tokio::test]
async fn the_second_chunk_asks_for_what_the_cap_leaves_and_one_more() {
    let (stand, rows) = two_chunks(300_000, 200_000).await;
    let limits: Vec<String> = stand
        .starts()
        .await
        .iter()
        .map(|body| {
            let text = body["queryString"].as_str().unwrap();
            text.rsplit("\n| ").next().unwrap().to_owned()
        })
        .collect();
    assert_eq!(limits, ["head(limit=500001)", "head(limit=200001)"]);
    assert_eq!(rows.observations.len(), 500_000);
    assert!(!rows.truncated, "exactly the cap is not past it");
}

#[tokio::test]
async fn two_chunks_one_past_the_cap_keep_500000_and_say_truncated() {
    let (_, rows) = two_chunks(300_000, 200_001).await;
    assert_eq!(rows.observations.len(), 500_000);
    assert!(rows.truncated);
}

#[tokio::test]
async fn two_chunks_one_short_of_the_cap_are_not_truncated() {
    let (_, rows) = two_chunks(300_000, 199_999).await;
    assert_eq!(rows.observations.len(), 499_999);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_chunk_after_a_full_cap_is_truncated_by_its_first_event() {
    let (stand, rows) = two_chunks(500_000, 1).await;
    assert_eq!(rows.observations.len(), 500_000);
    assert!(rows.truncated);
    assert_eq!(
        stand.starts().await[1]["queryString"],
        "#event_simpleName=ProcessRollup2\n| select([@timestamp])\n| head(limit=1)"
    );
}

#[tokio::test]
async fn an_event_on_the_boundary_between_two_chunks_is_counted_once() {
    let stand = Stand::new().await;
    let midnight = MIDNIGHT;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(Starts(AtomicUsize::new(0)))
        .mount(&stand.server)
        .await;
    // both chunks answer the boundary event and one inside, and the first
    // also one at the very end of its chunk's span
    for job in [1, 2] {
        Mock::given(method("GET"))
            .and(path(format!("{JOBS}/job-{job}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "done": true,
                "events": [
                    {"@timestamp": midnight},
                    {"@timestamp": midnight - 1},
                    {"@timestamp": midnight + 86_400_000},
                ]
            })))
            .mount(&stand.server)
            .await;
    }
    let mut request = no_columns();
    request.span = span("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let times: Vec<i64> = rows
        .observations
        .iter()
        .map(|o| o.at.as_millisecond())
        .collect();
    // job 1 is [10:00, midnight): keeps midnight - 1; job 2 is [midnight, 10:00):
    // keeps midnight; the event a day later is in neither
    assert_eq!(times, [midnight - 1, midnight]);
}

#[tokio::test]
async fn a_job_that_counted_more_events_than_it_sent_is_truncated() {
    let stand = Stand::new().await;
    stand
        .jobs(
            1,
            serde_json::json!({"done": true, "events": [{"@timestamp": TEN}], "metaData": {"eventCount": 2}}),
        )
        .await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 1);
    assert!(rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn a_job_that_counted_what_it_sent_is_not_truncated() {
    let stand = Stand::new().await;
    stand
        .jobs(
            1,
            serde_json::json!({"done": true, "events": [{"@timestamp": TEN}, {"@timestamp": TEN}], "metaData": {"eventCount": 2}}),
        )
        .await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(!rows.truncated);
}

// --- partial and cancelled jobs -----------------------------------------------

/// What `tracing` logged on this thread at WARN or above.
#[derive(Clone, Default)]
struct Warned(Arc<Mutex<Vec<String>>>);

impl<S: tracing::Subscriber> tracing_subscriber::Layer<S> for Warned {
    fn on_event(&self, event: &tracing::Event<'_>, _: tracing_subscriber::layer::Context<'_, S>) {
        if *event.metadata().level() <= tracing::Level::WARN {
            self.0.lock().unwrap().push(format!("{event:?}"));
        }
    }
}

#[tokio::test]
async fn a_stop_is_warned_about_only_when_it_fails() {
    use tracing_subscriber::layer::SubscriberExt as _;
    for (status, warnings) in [(204, 0), (404, 0), (400, 1)] {
        let stand = Stand::new().await;
        Mock::given(method("DELETE"))
            .and(path_regex(POLLS))
            .respond_with(ResponseTemplate::new(status))
            .mount(&stand.server)
            .await;
        stand.job("cancelled").await;
        let warned = Warned::default();
        let _guard =
            tracing::subscriber::set_default(tracing_subscriber::registry().with(warned.clone()));
        stand
            .backtester()
            .rows(
                stand.cx(),
                &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
            )
            .await
            .unwrap();
        let warned = warned.0.lock().unwrap();
        assert_eq!(warned.len(), warnings, "{status}: {warned:?}");
    }
}

#[tokio::test]
async fn a_job_the_tenant_cancelled_keeps_its_events_says_partial_and_is_stopped() {
    let stand = Stand::new().await;
    stand.job("cancelled").await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(
        rows,
        Rows {
            observations: vec![
                Observation::new(at("2026-12-01T10:00:00Z")).with_group(["alice", "a1"]),
                Observation::new(at("2026-12-01T10:05:00Z")).with_group(["bob", "a2"]),
            ],
            truncated: false,
            partial: true,
        }
    );
    assert_eq!(stand.stops().await, 1);
}

#[tokio::test]
async fn a_job_with_messages_is_partial_whatever_the_messages_say() {
    let stand = Stand::new().await;
    stand.job("messages").await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    // The words say timeout and exceeded; they are never read.
    assert_eq!(rows.observations.len(), 2);
    assert!(rows.partial);
    assert!(!rows.truncated);
    assert_eq!(stand.stops().await, 0);
}

#[tokio::test]
async fn a_cancelled_job_of_rows_is_no_bin_so_it_is_refused_never_counted() {
    let stand = Stand::new().await;
    stand.job("cancelled").await;
    // The cancelled fixture's events are rows: no bin is readable, so the
    // answer is refused and never a count; the cancelled job is still stopped.
    let error = stand
        .backtester()
        .bins(
            stand.cx(),
            &bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.stops().await, 1);
}

#[tokio::test]
async fn a_chunk_that_is_partial_makes_the_whole_answer_partial() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(Starts(AtomicUsize::new(0)))
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path(format!("{JOBS}/job-1")))
        .respond_with(ResponseTemplate::new(200).set_body_json(fixture("rows")))
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path(format!("{JOBS}/job-2")))
        .respond_with(ResponseTemplate::new(200).set_body_json(fixture("messages")))
        .mount(&stand.server)
        .await;
    stand.stoppable().await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    // job 2's two events are on the 1st, outside its chunk of the 2nd
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.partial);
    assert!(!rows.truncated);
}

// --- the server's limits: time, 504 ------------------------------------------

#[tokio::test]
async fn a_job_that_outlives_its_time_is_stopped_and_truncated_with_what_it_had() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "done": false, "events": [{"@timestamp": TEN, "user": "alice", "aid": "a1"}]
        })))
        .await;
    let backtester = stand.backtester().job_timeout(Duration::from_millis(50));
    let rows = backtester
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(
        rows,
        Rows {
            observations: vec![
                Observation::new(at("2026-12-01T10:00:00Z")).with_group(["alice", "a1"])
            ],
            truncated: true,
            partial: false,
        }
    );
    assert_eq!(stand.stops().await, 1);
}

/// A tenant whose own timeout is 300 ms (so its client reads for at most
/// 600 ms: the connect limit and the timeout).
fn short_timeout() -> HttpSettings {
    HttpSettings {
        timeout: Duration::from_millis(300),
        retry: RetryPolicy::none(),
        ..HttpSettings::default()
    }
}

#[tokio::test]
async fn an_answer_slower_than_the_tenants_timeout_is_waited_for_through_the_executors_connection()
{
    // the poll answers after a second, past the 600 ms the client reads
    let stand = Stand::through_backtest_connection(short_timeout()).await;
    stand
        .polled_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("rows"))
                .set_delay(Duration::from_secs(1)),
        )
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(!rows.truncated);
    assert!(!rows.partial);
}

#[test]
fn the_backtesters_request_timeout_is_the_job_wait_and_a_margin() {
    let limits = CrowdstrikeBacktest::default().limits();
    assert_eq!(limits.request_timeout, Duration::from_secs(630));
    assert_eq!(
        read_timeout(&limits, &HttpSettings::default()),
        Duration::from_secs(630),
    );
}

#[tokio::test]
async fn a_poll_that_times_out_is_truncated_stopped_and_not_sent_again() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_settings(HttpSettings {
        retry,
        ..short_timeout()
    })
    .await;
    stand
        .polled_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("rows"))
                .set_delay(Duration::from_secs(2)),
        )
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.gets().await, 1);
    assert_eq!(stand.stops().await, 1);
}

#[tokio::test]
async fn a_start_that_times_out_is_truncated_and_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_settings(HttpSettings {
        retry,
        ..short_timeout()
    })
    .await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("start"))
                .set_delay(Duration::from_secs(2)),
        )
        .mount(&stand.server)
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.starts().await.len(), 1);
    assert_eq!(stand.gets().await, 0);
}

#[tokio::test]
async fn a_504_on_the_start_is_truncated_and_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.start_with(504, &vendor_body()).await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.starts().await.len(), 1);
    let bins = stand
        .backtester()
        .bins(
            stand.cx(),
            &bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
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
    assert_eq!(stand.starts().await.len(), 2);
    assert_eq!(stand.stops().await, 0, "no job is known to stop");
}

#[tokio::test]
async fn a_504_on_a_poll_is_truncated_stopped_and_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand
        .polled_with(ResponseTemplate::new(504).set_body_json(vendor_body()))
        .await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.gets().await, 1);
    assert_eq!(stand.stops().await, 1);
}

/// The first start starts a job and the second is a `504`.
struct SecondStartIs504(AtomicUsize);

impl Respond for SecondStartIs504 {
    fn respond(&self, _: &Request) -> ResponseTemplate {
        match self.0.fetch_add(1, Ordering::SeqCst) {
            0 => ResponseTemplate::new(200).set_body_json(fixture("start")),
            _ => ResponseTemplate::new(504),
        }
    }
}

#[tokio::test]
async fn a_504_on_one_chunk_keeps_the_rows_of_the_others() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(SecondStartIs504(AtomicUsize::new(0)))
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path(format!("{JOBS}/job-1")))
        .respond_with(ResponseTemplate::new(200).set_body_json(fixture("rows")))
        .mount(&stand.server)
        .await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.truncated);
    assert_eq!(stand.starts().await.len(), 2);
}

// --- credentials, refusals, rate limits ---------------------------------------

#[tokio::test]
async fn a_refused_credential_is_an_authentication_error_and_no_job_is_sent() {
    let stand = Stand::new().await;
    stand.server.reset().await;
    Mock::given(method("POST"))
        .and(path(TOKEN))
        .respond_with(ResponseTemplate::new(401).set_body_json(
            serde_json::json!({"error": "invalid_client", "error_description": format!("bad secret {SECRET}")}),
        ))
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_no_vendor_text(&error);
    assert_eq!(
        error.to_string(),
        "CrowdStrike refused the backtest's credentials for soc"
    );
    assert_eq!(stand.starts().await.len(), 0);
}

#[tokio::test]
async fn an_unset_credential_is_a_missing_credential_before_any_request() {
    let stand = Stand::new().await;
    let (tenant, http) = tenant(&HttpSettings::default(), false);
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &stand.cancel,
    };
    let error = stand
        .backtester()
        .rows(
            cx,
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::MissingCredential { .. }),
        "{error:?}"
    );
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn a_forbidden_start_is_refused_with_fixed_text_and_no_vendor_text() {
    let stand = Stand::new().await;
    stand.start_with(403, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_no_vendor_text(&error);
    assert_eq!(
        error.to_string(),
        "CrowdStrike refused the backtest's credentials for soc with HTTP 403"
    );
    assert_eq!(stand.starts().await.len(), 1);
}

#[tokio::test]
async fn a_forbidden_poll_is_refused_and_the_job_is_stopped() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(403).set_body_json(vendor_body()))
        .await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "CrowdStrike refused the backtest's credentials for soc with HTTP 403"
    );
    assert_no_vendor_text(&error);
    assert_eq!(stand.stops().await, 1);
}

/// A start answered `401` first, and then `200`.
async fn start_unauthorised_once(stand: &Stand) {
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(401).set_body_json(vendor_body()))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
}

fn token_hits(requests: &[(String, String)]) -> usize {
    requests.iter().filter(|(_, p)| p == TOKEN).count()
}

#[tokio::test]
async fn a_401_from_a_start_gets_one_new_token_and_one_resend() {
    let stand = Stand::new().await;
    start_unauthorised_once(&stand).await;
    stand.job("rows").await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(token_hits(&stand.requests().await), 2);
    assert_eq!(stand.starts().await.len(), 2);
}

#[tokio::test]
async fn a_401_after_the_new_token_is_an_authentication_error_with_fixed_text() {
    let stand = Stand::new().await;
    stand.start_with(401, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "CrowdStrike refused the token for soc with HTTP 401"
    );
    assert_no_vendor_text(&error);
    assert_eq!(token_hits(&stand.requests().await), 2);
    assert_eq!(stand.starts().await.len(), 2);
}

#[tokio::test]
async fn a_429_on_a_start_is_sent_again_after_its_retry_after() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.job("rows").await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.starts().await.len(), 2);
}

#[tokio::test]
async fn a_429_that_persists_is_inconclusive_429_with_fixed_text() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.start_with(429, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered HTTP 429 to the backtest's search on soc"
    );
    assert_no_vendor_text(&error);
    // the first send and its two resends, no more
    assert_eq!(stand.starts().await.len(), 3);
}

#[tokio::test]
async fn a_429_on_a_poll_is_sent_again_and_the_job_goes_on() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("GET"))
        .and(path_regex(POLLS))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.job("rows").await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.gets().await, 2);
    assert_eq!(stand.starts().await.len(), 1);
}

#[tokio::test]
async fn a_503_on_a_start_is_inconclusive_and_never_sent_again_it_may_have_started_a_job() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.start_with(503, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 503, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered HTTP 503 to the backtest's search on soc"
    );
    assert_eq!(stand.starts().await.len(), 1);
}

#[tokio::test]
async fn a_502_on_a_poll_is_sent_again_and_a_500_on_a_start_is_inconclusive() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("GET"))
        .and(path_regex(POLLS))
        .respond_with(ResponseTemplate::new(502))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.job("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.gets().await, 2);

    let stand = Stand::with_retry(retry).await;
    stand.start_with(500, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 500, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered HTTP 500 to the backtest's search on soc"
    );
    assert_eq!(stand.starts().await.len(), 1);
}

#[tokio::test]
async fn a_poll_that_is_not_found_is_refused_not_inconclusive() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(404).set_body_json(vendor_body()))
        .await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM refused the backtest's search with HTTP 404 on soc"
    );
}

#[tokio::test]
async fn a_poll_that_is_not_json_is_refused() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_string("<html>gateway</html>"))
        .await;
    let error = stand
        .backtester()
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered the backtest's search on soc with no result"
    );
    assert_eq!(stand.stops().await, 1);
}

// --- the pace: two jobs at a time, the starts, the requests -------------------

/// The index in the tenant's log of the `n`-th request that is `verb` on
/// `path`.
fn nth(requests: &[(String, String)], verb: &str, on: &str, n: usize) -> usize {
    requests
        .iter()
        .enumerate()
        .filter(|(_, (m, p))| m == verb && p == on)
        .nth(n)
        .map(|(index, _)| index)
        .unwrap()
}

async fn three_jobs(slots: usize) -> Vec<(String, String)> {
    let stand = Stand::new().await;
    // every job is polled three times before it is done
    stand.jobs(3, fixture("rows")).await;
    let backtester = stand
        .backtester()
        .polling(Duration::from_millis(20), Duration::from_millis(20))
        .paced(Pace::new(1000, 1000, Duration::from_secs(60), slots));
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let (a, b, c) = tokio::join!(
        backtester.rows(stand.cx(), &request),
        backtester.rows(stand.cx(), &request),
        backtester.rows(stand.cx(), &request)
    );
    for rows in [a, b, c] {
        assert_eq!(rows.unwrap().observations.len(), 3);
    }
    stand.requests().await
}

#[tokio::test]
async fn the_third_job_waits_while_two_run() {
    let log = three_jobs(2).await;
    let third = nth(&log, "POST", JOBS, 2);
    let finished = [1, 2].map(|job| nth(&log, "GET", &format!("{JOBS}/job-{job}"), 2));
    assert!(
        finished.iter().any(|done| *done < third),
        "the third start at {third} came before any job's last poll {finished:?}: {log:?}"
    );
}

#[tokio::test]
async fn three_slots_start_three_jobs_before_any_is_done() {
    let log = three_jobs(3).await;
    let third = nth(&log, "POST", JOBS, 2);
    let first_done = [1, 2, 3]
        .map(|job| nth(&log, "GET", &format!("{JOBS}/job-{job}"), 2))
        .into_iter()
        .min()
        .unwrap();
    assert!(third < first_done, "{log:?}");
}

#[tokio::test]
async fn the_default_pace_is_two_jobs_at_a_time() {
    let limits = Crowdstrike::new().backtester().unwrap().limits();
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, Some(30));
    assert_eq!(limits.max_rows, 500_000);
    assert_eq!(limits.max_span, Duration::from_hours(168));
    assert_eq!(limits.native_chunk, None);
    assert_eq!(crowdstrike::CONCURRENCY, 2);
}

#[tokio::test]
async fn job_starts_beyond_the_window_wait_for_it() {
    let stand = Stand::new().await;
    stand.job("empty").await;
    // two starts in 600 ms: the third waits for the first to leave the window
    let backtester = stand
        .backtester()
        .paced(Pace::new(2, 1000, Duration::from_millis(600), 2));
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-04T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let started = Instant::now();
    backtester.rows(stand.cx(), &request).await.unwrap();
    let elapsed = started.elapsed();
    assert_eq!(stand.starts().await.len(), 4);
    assert!(elapsed >= Duration::from_millis(600), "{elapsed:?}");
}

#[tokio::test]
async fn job_starts_within_the_window_do_not_wait() {
    let stand = Stand::new().await;
    stand.job("empty").await;
    let backtester = stand
        .backtester()
        .paced(Pace::new(4, 1000, Duration::from_secs(30), 2));
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-04T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let started = Instant::now();
    backtester.rows(stand.cx(), &request).await.unwrap();
    assert!(
        started.elapsed() < Duration::from_secs(5),
        "{:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn every_request_a_poll_included_takes_a_place_in_the_window() {
    let stand = Stand::new().await;
    stand.jobs(3, fixture("rows")).await;
    // the token, the start and the first poll fill the window of 2 requests...
    let backtester = stand
        .backtester()
        .polling(Duration::from_millis(1), Duration::from_millis(1))
        .paced(Pace::new(1000, 2, Duration::from_millis(600), 2));
    let started = Instant::now();
    backtester
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    // ...so the 3rd request goes at 600 ms and the 5th (the third poll) at 1200 ms
    assert!(
        started.elapsed() >= Duration::from_millis(1200),
        "{:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn a_resend_takes_a_place_for_a_start_like_the_first_send() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.job("empty").await;
    // one start per 600 ms: the resend after the 429 waits for the window
    let backtester = stand
        .backtester()
        .paced(Pace::new(1, 1000, Duration::from_millis(600), 2));
    let started = Instant::now();
    backtester
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    assert_eq!(stand.starts().await.len(), 2);
    assert!(
        started.elapsed() >= Duration::from_millis(600),
        "{:?}",
        started.elapsed()
    );
}

// --- cancelling ---------------------------------------------------------------

#[tokio::test]
async fn a_cancel_mid_poll_stops_the_job_and_says_cancelled() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("running")))
        .await;
    let backtester = stand
        .backtester()
        .polling(Duration::from_millis(50), Duration::from_millis(50));
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let cancel = stand.cancel.clone();
    let canceller = tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(200)).await;
        cancel.cancel();
    });
    let error = backtester.rows(stand.cx(), &request).await.unwrap_err();
    canceller.await.unwrap();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert_eq!(
        stand.stops().await,
        1,
        "a cancelled run leaves no job running"
    );
    let log = stand.requests().await;
    assert_eq!(
        log.last().unwrap(),
        &("DELETE".to_owned(), format!("{JOBS}/job-1"))
    );
}

#[tokio::test]
async fn a_cancelled_run_does_not_wait_for_a_slot_and_starts_nothing() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    let backtester = stand
        .backtester()
        .paced(Pace::new(1000, 1000, Duration::from_secs(30), 0));
    let cancel = stand.cancel.clone();
    let canceller = tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(100)).await;
        cancel.cancel();
    });
    let started = Instant::now();
    let error = backtester
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap_err();
    canceller.await.unwrap();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert!(started.elapsed() < Duration::from_secs(5));
    assert_eq!(stand.requests().await, []);
}

// --- through the real `execute` -----------------------------------------------

/// Held by each test that runs the executor: every stand-in is the tenant
/// `soc`, whose two permits the process shares, and two tests that each hold
/// one while they wait for a second job would wait for ever.
static EXECUTOR: tokio::sync::Mutex<()> = tokio::sync::Mutex::const_new(());

/// The executor on a plan of one row query, whose job never finishes, with
/// `cancel` and `budget`.
async fn executed(
    stand: &Stand,
    cancel: &CancellationToken,
    budget: Option<Duration>,
) -> Result<Measurement, ExecError> {
    let window = Window::new(at("2026-12-01T00:00:00Z"), at("2026-12-02T00:00:00Z")).unwrap();
    let extracted = Extracted {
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
    };
    let plan = Plan {
        kind: PlanKind::Estimate,
        fidelity: Fidelity::Estimated,
        phases: Vec::new(),
        queries: vec![PlannedQuery {
            request: PlannedRequest::Rows(rows_request(
                "2026-12-01T10:00:00Z",
                "2026-12-01T11:00:00Z",
            )),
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
    };
    let input = ExecInput {
        now: at("2026-12-04T01:00:00Z"),
        extracted: &extracted,
        window: &window,
        budget,
        cache: &NoCache,
        samples: 0,
    };
    let backtester = stand
        .backtester()
        .polling(Duration::from_millis(50), Duration::from_millis(50));
    let cx = TenantContext {
        cancel,
        ..stand.cx()
    };
    execute(&backtester, cx, &plan, input).await
}

/// How many jobs were polled.
async fn polled_jobs(stand: &Stand) -> usize {
    let polled: std::collections::BTreeSet<String> = stand
        .requests()
        .await
        .into_iter()
        .filter(|(method, path)| method == "GET" && path.starts_with(JOBS))
        .map(|(_, path)| path)
        .collect();
    polled.len()
}

/// Every job that was started was stopped, once.
async fn assert_each_job_stopped_once(stand: &Stand) {
    let requests = stand.requests().await;
    let started = stand.count("POST", JOBS).await;
    let mut stopped: Vec<&str> = requests
        .iter()
        .filter(|(method, _)| method == "DELETE")
        .map(|(_, path)| path.as_str())
        .collect();
    stopped.sort_unstable();
    stopped.dedup();
    assert!(started > 0, "a job was started");
    assert_eq!(stopped.len(), started, "no job is left running");
    assert_eq!(stand.stops().await, started, "each is stopped once");
}

/// The executor drops a request in flight when the run is cancelled: each job
/// it started (the retention's and the query's) is stopped once all the same,
/// before the run returns.
#[tokio::test]
async fn execute_cancelled_during_a_poll_stops_the_job_before_it_returns() {
    let _alone = EXECUTOR.lock().await;
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("running")))
        .await;
    let token = stand.cancel.clone();
    let canceller = async {
        // Both jobs (the retention's and the query's) are known by then: one
        // whose start is in flight cannot be stopped.
        while polled_jobs(&stand).await < 2 {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        stand.cancel.cancel();
    };
    let (ended, ()) = tokio::join!(executed(&stand, &token, None), canceller);
    assert!(
        matches!(ended.unwrap_err().cause(), ExecError::Cancelled),
        "a cancelled run is cancelled"
    );
    assert_each_job_stopped_once(&stand).await;
}

/// So it does when the run's time is up.
#[tokio::test]
async fn execute_past_its_deadline_during_a_poll_stops_the_job_before_it_returns() {
    let _alone = EXECUTOR.lock().await;
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("running")))
        .await;
    let measured = executed(&stand, &stand.cancel.clone(), Some(Duration::from_secs(3)))
        .await
        .unwrap();
    assert!(measured.lower_bound.contains(&LowerBound::TimedOut));
    assert!(stand.gets().await > 0, "the job was being polled");
    assert_each_job_stopped_once(&stand).await;
}

/// A caller that drops the whole run (a timeout around it) leaves no job
/// either, though nobody settles the run.
#[tokio::test]
async fn a_dropped_execute_stops_its_jobs() {
    let _alone = EXECUTOR.lock().await;
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("running")))
        .await;
    let token = stand.cancel.clone();
    tokio::select! {
        _ = executed(&stand, &token, None) => panic!("the job never ends"),
        () = async {
            while polled_jobs(&stand).await < 2 {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
        } => {}
    }
    let given_up = Instant::now() + Duration::from_secs(5);
    while stand.stops().await < 2 && Instant::now() < given_up {
        tokio::time::sleep(Duration::from_millis(10)).await;
    }
    assert_each_job_stopped_once(&stand).await;
}

/// The command reads the retention on its own, outside `execute`: a read that
/// runs out of time leaves no job either.
#[tokio::test]
async fn a_retention_read_past_its_deadline_stops_its_job() {
    let _alone = EXECUTOR.lock().await;
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("running")))
        .await;
    let read = read_retention(
        &stand.backtester(),
        stand.cx(),
        at("2026-12-04T01:00:00Z"),
        Some(Duration::from_secs(3)),
        &[],
    )
    .await;
    assert_eq!(read, Err(RetentionUnknown));
    assert_each_job_stopped_once(&stand).await;
}

// --- source events and retention ----------------------------------------------

fn source_request(count_query: &str) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Cql,
        filter: SourceFilter::new(["search-all"], count_query),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
    }
}

#[tokio::test]
async fn the_source_events_are_the_count_the_query_answers() {
    let stand = Stand::new().await;
    stand.job("source_count").await;
    let events = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request("#event_simpleName=ProcessRollup2 | count()"),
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
    assert_eq!(
        stand.starts().await,
        [serde_json::json!({
            "queryString": "#event_simpleName=ProcessRollup2 | count()",
            "start": TEN,
            "end": TEN + 3_600_000,
            "isLive": false,
        })]
    );
}

#[tokio::test]
async fn the_source_events_of_several_groups_are_summed_and_a_group_column_is_not_counted() {
    let stand = Stand::new().await;
    stand.job("source_count_grouped").await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("x=1 | groupBy(aid)"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 12,
            partial: false
        }
    );
}

#[tokio::test]
async fn a_count_answer_without_its_count_field_is_refused() {
    let stand = Stand::new().await;
    stand.job("source_count_missing").await;
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request("x=1 | count()"))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered the backtest's search on soc with a result that has no readable time or count"
    );
}

#[tokio::test]
async fn a_source_count_of_a_job_with_messages_or_cut_is_partial() {
    let stand = Stand::new().await;
    stand
        .jobs(
            1,
            serde_json::json!({"done": true, "events": [{"_count": "5"}], "messages": ["x"]}),
        )
        .await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("x=1 | count()"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 5,
            partial: true
        }
    );

    let stand = Stand::with_retry(RetryPolicy::none()).await;
    stand.start_with(504, &vendor_body()).await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("x=1 | count()"))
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
async fn a_source_count_over_a_long_span_is_the_sum_of_its_chunks() {
    let stand = Stand::new().await;
    stand.job("source_count").await;
    let mut request = source_request("x=1 | count()");
    request.span = span("2026-12-01T00:00:00Z", "2026-12-15T00:00:00Z");
    let events = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    // cut at multiples of 7 days since the epoch (a Thursday): 3 chunks
    assert_eq!(stand.starts().await.len(), 3);
    assert_eq!(events.events, 3 * 1_840_233);
}

#[tokio::test]
async fn a_source_count_without_a_query_or_in_another_language_or_unparsed_is_refused() {
    let stand = Stand::new().await;
    let backtester = stand.backtester();
    for request in [
        source_request("  "),
        SourceRequest {
            language: LanguageId::Kql,
            ..source_request("x=1 | count()")
        },
    ] {
        let error = backtester
            .source_events(stand.cx(), &request)
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "the backtest has no CQL count query for the sources on soc"
        );
    }
    let error = backtester
        .source_events(stand.cx(), &source_request("x=1 | groupBy("))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest cannot read the rule's query on soc: it does not parse or holds no query"
    );
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn the_retention_is_the_age_of_the_oldest_ingestion_time() {
    let stand = Stand::new().await;
    stand.job("oldest").await;
    let oldest = at("2026-09-21T14:13:20Z");
    // Its age at the instant given, not at the clock's.
    let now = oldest + Duration::from_hours(5 * 24);
    let age = stand
        .backtester()
        .retention(stand.cx(), now, &[])
        .await
        .unwrap();
    assert_eq!(age, Some(Duration::from_hours(5 * 24)));
    let starts = stand.starts().await;
    assert_eq!(
        starts[0]["queryString"],
        "min(@ingesttimestamp, as=opentide_oldest)"
    );
    let from = starts[0]["start"].as_i64().unwrap();
    let to = starts[0]["end"].as_i64().unwrap();
    assert_eq!(to - from, 400 * 24 * 3_600_000, "400 days are looked back");
}

#[tokio::test]
async fn no_oldest_event_has_no_retention_to_report() {
    for name in ["empty", "oldest_null"] {
        let stand = Stand::new().await;
        stand.job(name).await;
        assert_eq!(
            stand
                .backtester()
                .retention(stand.cx(), Timestamp::now(), &[])
                .await
                .unwrap(),
            None,
            "{name}"
        );
    }
}

#[tokio::test]
async fn an_unreadable_oldest_is_refused() {
    let stand = Stand::new().await;
    stand.job("oldest_unreadable").await;
    let error = stand
        .backtester()
        .retention(stand.cx(), Timestamp::now(), &[])
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Next-Gen SIEM answered the backtest's search on soc with a result that has no readable time or count"
    );
}

#[tokio::test]
async fn a_partial_or_cut_oldest_is_not_a_retention() {
    let stand = Stand::new().await;
    stand
        .jobs(
            1,
            serde_json::json!({"done": true, "events": [{"opentide_oldest": "1790000000000"}], "messages": ["x"]}),
        )
        .await;
    assert_eq!(
        stand
            .backtester()
            .retention(stand.cx(), Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
    let stand = Stand::new().await;
    stand.job("cancelled").await;
    assert_eq!(
        stand
            .backtester()
            .retention(stand.cx(), Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
    let stand = Stand::new().await;
    stand.start_with(504, &vendor_body()).await;
    assert_eq!(
        stand
            .backtester()
            .retention(stand.cx(), Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
}

#[tokio::test]
async fn a_429_on_a_source_count_and_on_the_retention_is_inconclusive() {
    let retry = RetryPolicy {
        max_retries: 1,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.start_with(429, &vendor_body()).await;
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request("x=1 | count()"))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
    let error = stand
        .backtester()
        .retention(stand.cx(), Timestamp::now(), &[])
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
}

// --- the platform, native, read-only ------------------------------------------

#[tokio::test]
async fn crowdstrike_has_no_native_backtest() {
    let stand = Stand::new().await;
    let request = NativeRequest {
        compiled: Json::Null,
        window: span("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = stand
        .backtester()
        .native(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "CrowdStrike has no native backtest to run on soc"
    );
}

#[tokio::test]
async fn every_request_is_the_sign_in_or_a_job_call_and_nothing_else() {
    let stand = Stand::new().await;
    stand.job("rows").await;
    stand.job("bins").await;
    let backtester = stand.backtester();
    backtester
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
        .await
        .unwrap();
    backtester
        .source_events(stand.cx(), &source_request("x=1 | count()"))
        .await
        .ok();
    for (verb, on) in stand.requests().await {
        let allowed = (verb == "POST" && (on == TOKEN || on == JOBS))
            || ((verb == "GET" || verb == "DELETE") && on.starts_with(&format!("{JOBS}/job-")));
        assert!(allowed, "{verb} {on}");
        assert!(!on.contains("correlation-rules"), "{on}");
    }
}

#[test]
fn the_texts_of_a_row_and_a_count_query_are_exact() {
    let rows = RowsRequest {
        text: "  #event_simpleName=ProcessRollup2 | user=\"é\"  \n".into(),
        columns: vec!["a".into(), "aid.id".into()],
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    assert_eq!(
        rows_text(&rows, 99).unwrap(),
        "#event_simpleName=ProcessRollup2 | user=\"é\"\n| select([@timestamp, a, aid.id])\n| head(limit=100)"
    );
    let bins = BinsRequest {
        text: "x=1 |".into(),
        columns: Vec::new(),
        bin: Duration::from_millis(1500),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    assert_eq!(
        bins_text(&bins, 99).unwrap(),
        "x=1 |\nbucket(span=1500ms, function=count(as=opentide_count))\n| head(limit=100)"
    );
}
