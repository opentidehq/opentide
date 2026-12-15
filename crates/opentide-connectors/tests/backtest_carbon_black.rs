//! Carbon Black Cloud's backtester (`opentide_connectors::backtest::carbon_black`)
//! against a stand-in tenant (wiremock): the search it sends (start, poll,
//! pages), one row per `process_guid`, a span cut into chunks and clamped to
//! them, the vendor's total and caps, partial results, a refused or unset
//! credential, a rate limit, a 5xx, the server's limits, the shared POST pace
//! and the cancel. The answers are the synthetic fixtures of
//! `tests/fixtures/backtest/carbon_black/` (see its README); the pages and
//! caps are generated.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::HashMap;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::{Clock, Observation};
use opentide_connectors::backtest::carbon_black::{self, CarbonBlackBacktest};
use opentide_connectors::backtest::slots::Pace;
use opentide_connectors::backtest::{
    Backtester, BinsRequest, Invocation, NativeRequest, Rows, RowsRequest, SourceEvents,
    SourceRequest,
};
use opentide_connectors::carbon_black::CarbonBlack;
use opentide_connectors::connector::{TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode;
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Tenant,
};
use opentide_core::LanguageId;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, path_regex};
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const SECRET: &str = "cbc-s3cr3t-api-key";
const SEARCHES: &str = "/api/investigate/v2/orgs/ORGKEY01/processes/search_jobs";
const RESULTS: &str = r"^/api/investigate/v2/orgs/ORGKEY01/processes/search_jobs/job-\d+/results$";
const QUERY: &str = "process_name:powershell.exe AND cmdline:encodedcommand";

fn fixture(name: &str) -> serde_json::Value {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/carbon_black")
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

/// A process document at `when` (RFC 3339).
fn doc(guid: &str, when: &str) -> serde_json::Value {
    serde_json::json!({"process_guid": guid, "device_timestamp": when, "threat_id": "T-1"})
}

/// What a search answers: its documents, the vendor's totals, and how it pages.
#[derive(Clone)]
struct Data {
    docs: Vec<serde_json::Value>,
    found: u64,
    available: u64,
    /// The polls before the search is complete.
    done_after: usize,
    /// The most rows a page holds, whatever is asked.
    page_cap: usize,
    /// The totals the answers leave out (`num_found`, `num_available`).
    omit: &'static [&'static str],
    /// A server that ignores `start` and serves the first page every time.
    ignore_start: bool,
}

impl Data {
    fn of(docs: Vec<serde_json::Value>) -> Self {
        let total = docs.len() as u64;
        Self {
            docs,
            found: total,
            available: total,
            done_after: 1,
            page_cap: usize::MAX,
            omit: &[],
            ignore_start: false,
        }
    }
}

/// Starts a search per `POST` (`job-1`, `job-2`, ...).
struct Starts(AtomicUsize);

impl Respond for Starts {
    fn respond(&self, _: &Request) -> ResponseTemplate {
        let n = self.0.fetch_add(1, Ordering::SeqCst) + 1;
        ResponseTemplate::new(200).set_body_json(serde_json::json!({"job_id": format!("job-{n}")}))
    }
}

/// Answers the polls and the pages of each job from its `Data` (the last one
/// serves every later job).
struct Results {
    data: Vec<Data>,
    polls: Mutex<HashMap<String, usize>>,
}

impl Respond for Results {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let job: usize = request
            .url
            .path()
            .split('/')
            .rev()
            .nth(1)
            .and_then(|id| id.strip_prefix("job-"))
            .and_then(|n| n.parse().ok())
            .unwrap();
        let data = &self.data[(job - 1).min(self.data.len() - 1)];
        let query: HashMap<String, String> = request
            .url
            .query_pairs()
            .map(|(k, v)| (k.into_owned(), v.into_owned()))
            .collect();
        let rows: usize = query["rows"].parse().unwrap();
        let start: usize = query["start"].parse().unwrap();
        if rows == 0 {
            let mut polls = self.polls.lock().unwrap();
            let n = polls.entry(request.url.path().to_owned()).or_insert(0);
            *n += 1;
            let body = if *n >= data.done_after {
                serde_json::json!({"contacted": 4, "completed": 4, "num_found": data.found,
                    "num_available": data.available, "results": []})
            } else {
                // still running: the totals so far, `completed` below `contacted`
                let mut running = fixture("running");
                running["num_found"] = data.found.into();
                running["num_available"] = data.available.into();
                running
            };
            return ResponseTemplate::new(200).set_body_json(without(body, data.omit));
        }
        let start = if data.ignore_start { 0 } else { start };
        let end = start
            .saturating_add(rows.min(data.page_cap))
            .min(data.docs.len());
        let page: Vec<_> = data.docs.get(start..end).unwrap_or_default().to_vec();
        ResponseTemplate::new(200).set_body_json(without(
            serde_json::json!({
                "num_found": data.found, "num_available": data.available, "results": page}),
            data.omit,
        ))
    }
}

/// `body` without the members `omit` names.
fn without(mut body: serde_json::Value, omit: &[&str]) -> serde_json::Value {
    for key in omit {
        body.as_object_mut().unwrap().remove(*key);
    }
    body
}

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

fn tenant(url: &str, settings: &HttpSettings, set: bool) -> (Tenant, HttpClient) {
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "ssl = true\nurl = \"{url}\"\norg_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\n\
         watchlist = \"opentide\"\n"
    ))
    .unwrap();
    let mut env = Environment::default();
    if set {
        env = env.with("CBC_TOKEN", SECRET);
    }
    let mode = if set { Mode::Required } else { Mode::Counting };
    let tenant = Tenant::from_setup(
        "carbon_black_cloud",
        "cbc-soc",
        &setup,
        &env,
        mode,
        settings,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    (tenant, http)
}

impl Stand {
    async fn new() -> Self {
        Self::with_retry(RetryPolicy::none()).await
    }

    /// A tenant whose client times out after `timeout` (the read limit is that
    /// plus the connect timeout, which the same setting gives).
    async fn with_timeout(timeout: Duration, retry: RetryPolicy) -> Self {
        Self::with_settings(HttpSettings {
            timeout,
            retry,
            ..HttpSettings::default()
        })
        .await
    }

    async fn with_retry(retry: RetryPolicy) -> Self {
        Self::with_settings(HttpSettings {
            retry,
            ..HttpSettings::default()
        })
        .await
    }

    async fn with_settings(settings: HttpSettings) -> Self {
        let server = MockServer::start().await;
        let (tenant, http) = tenant(&server.uri(), &settings, true);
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

    /// A backtester on a pace of its own, polling fast.
    fn backtester(&self) -> CarbonBlackBacktest {
        CarbonBlackBacktest::new()
            .paced(Pace::new(1000, Duration::from_secs(300), 2))
            .polling(Duration::from_millis(1))
    }

    async fn requests(&self) -> Vec<(String, String)> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|r| (r.method.to_string(), r.url.path().to_owned()))
            .collect()
    }

    async fn starts(&self) -> Vec<serde_json::Value> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|r| r.method.as_str() == "POST" && r.url.path() == SEARCHES)
            .map(|r| serde_json::from_slice(&r.body).unwrap())
            .collect()
    }

    /// The `GET`s of results: the queries of their URLs.
    async fn gets(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .filter(|r| r.method.as_str() == "GET")
            .map(|r| r.url.query().unwrap_or_default().to_owned())
            .collect()
    }

    async fn pages(&self) -> usize {
        self.gets()
            .await
            .iter()
            .filter(|q| !q.ends_with("rows=0"))
            .count()
    }

    /// Searches start as `job-N` and answer from `data`.
    async fn serve(&self, data: Vec<Data>) {
        Mock::given(method("POST"))
            .and(path(SEARCHES))
            .respond_with(Starts(AtomicUsize::new(0)))
            .mount(&self.server)
            .await;
        Mock::given(method("GET"))
            .and(path_regex(RESULTS))
            .respond_with(Results {
                data,
                polls: Mutex::default(),
            })
            .mount(&self.server)
            .await;
    }

    async fn start_with(&self, status: u16, body: &serde_json::Value) {
        Mock::given(method("POST"))
            .and(path(SEARCHES))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    async fn polled_with(&self, response: ResponseTemplate) {
        Mock::given(method("POST"))
            .and(path(SEARCHES))
            .respond_with(Starts(AtomicUsize::new(0)))
            .mount(&self.server)
            .await;
        Mock::given(method("GET"))
            .and(path_regex(RESULTS))
            .respond_with(response)
            .mount(&self.server)
            .await;
    }
}

fn rows_request(from: &str, to: &str) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: QUERY.into(),
        language: LanguageId::Lucene,
        span: span(from, to),
        columns: vec!["threat_id".into()],
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn day() -> RowsRequest {
    rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
}

fn vendor_body() -> serde_json::Value {
    serde_json::json!({"message": format!("key {SECRET} cannot search process_name:powershell.exe AND cmdline:encodedcommand")})
}

fn assert_no_vendor_text(error: &ConnectorError) {
    let shown = format!("{error:?} {error}");
    for leak in [SECRET, "cannot search", "cmdline"] {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
}

/// `count` documents with guids `g0`, `g1`, ... all at 10:00 on the 1st.
fn many(count: usize) -> Vec<serde_json::Value> {
    (0..count)
        .map(|n| doc(&format!("g{n}"), "2026-12-01T10:00:00.000Z"))
        .collect()
}

fn truncated() -> Rows {
    Rows {
        observations: Vec::new(),
        truncated: true,
        partial: false,
    }
}

// --- the request ----------------------------------------------------------------

#[tokio::test]
async fn a_search_is_started_polled_and_paged_and_validated_never() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(3))]).await;
    stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(
        stand.requests().await,
        [
            ("POST".to_owned(), SEARCHES.to_owned()),
            ("GET".to_owned(), format!("{SEARCHES}/job-1/results")),
            ("GET".to_owned(), format!("{SEARCHES}/job-1/results")),
        ]
    );
    assert_eq!(stand.gets().await, ["start=0&rows=0", "start=0&rows=500"]);
}

#[tokio::test]
async fn a_search_sends_the_query_the_span_and_the_token_and_nothing_spliced() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(1))]).await;
    stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(
        stand.starts().await,
        [serde_json::json!({
            "query": QUERY,
            "rows": 10000,
            "sort": [
                {"field": "device_timestamp", "order": "asc"},
                {"field": "process_guid", "order": "asc"},
            ],
            "time_range": {"end": "2026-12-01T11:00:00.000Z", "start": "2026-12-01T10:00:00.000Z"},
        })]
    );
    let received = stand.server.received_requests().await.unwrap();
    for request in &received {
        assert_eq!(
            request
                .headers
                .get("x-auth-token")
                .unwrap()
                .to_str()
                .unwrap(),
            SECRET
        );
    }
}

#[tokio::test]
async fn one_row_per_process_guid_with_its_time_group_and_identity() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            found: 4,
            available: 4,
            ..Data::of(fixture("rows")["results"].as_array().unwrap().clone())
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(
        rows,
        Rows {
            observations: vec![
                Observation::new(at("2026-12-01T10:00:00Z"))
                    .with_group(["T-1"])
                    .with_id("ABCD1234-0001"),
                Observation::new(at("2026-12-01T10:00:30.5Z"))
                    .with_group([""])
                    .with_id("ABCD1234-0002"),
                Observation::new(at("2026-12-01T10:05:00Z"))
                    .with_group(["T-2"])
                    .with_id("ABCD1234-0003"),
            ],
            truncated: false,
            partial: false,
        }
    );
}

#[tokio::test]
async fn a_search_that_found_nothing_is_empty_not_truncated() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(Vec::new())]).await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows, Rows::default());
    assert_eq!(stand.pages().await, 1);
}

#[tokio::test]
async fn a_search_is_polled_until_every_process_has_completed() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            done_after: 4,
            ..Data::of(many(2))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert_eq!(
        stand
            .gets()
            .await
            .iter()
            .filter(|q| q.ends_with("rows=0"))
            .count(),
        4
    );
}

#[tokio::test]
async fn a_row_with_no_readable_time_is_refused_not_dropped() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data::of(
            fixture("no_time")["results"].as_array().unwrap().clone(),
        )])
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &day())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud answered the backtest's search on cbc-soc with a row that has no readable time"
    );
}

#[tokio::test]
async fn a_text_that_does_not_parse_or_another_language_or_clock_is_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(1))]).await;
    for text in ["", "   ", "a:(b"] {
        let request = RowsRequest {
            text: text.into(),
            ..day()
        };
        let error = stand
            .backtester()
            .rows(stand.cx(), &request)
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "the backtest cannot read the rule's query on cbc-soc: it does not parse or holds no query",
            "{text:?}"
        );
    }
    let request = RowsRequest {
        language: LanguageId::Kql,
        ..day()
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest of cbc-soc reads Lucene only"
    );
    let request = RowsRequest {
        clock: Clock::Ingest,
        ..day()
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest of cbc-soc reads the event clock only"
    );
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn a_start_that_names_no_job_is_refused() {
    let stand = Stand::new().await;
    stand.start_with(200, &serde_json::json!({})).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &day())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud answered the backtest's search on cbc-soc with no job"
    );
    assert_eq!(stand.gets().await.len(), 0);
}

#[tokio::test]
async fn a_poll_that_is_not_json_is_refused() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_string("<html>gateway</html>"))
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &day())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud answered the backtest's search on cbc-soc with no result"
    );
}

// --- paging, caps, the vendor's total -----------------------------------------------

#[tokio::test]
async fn pages_are_read_until_the_vendors_total_not_until_one_is_short() {
    let stand = Stand::new().await;
    // 1,200 processes; the server gives at most 400 a page, though 500 are asked
    stand
        .serve(vec![Data {
            page_cap: 400,
            ..Data::of(many(1200))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 1200);
    assert!(!rows.truncated && !rows.partial);
    assert_eq!(
        stand.gets().await[1..],
        [
            "start=0&rows=500",
            "start=400&rows=500",
            "start=800&rows=500"
        ]
    );
}

#[tokio::test]
async fn a_total_of_exactly_one_page_is_one_page_and_one_more_is_two() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(500))]).await;
    stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(stand.pages().await, 1);
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(501))]).await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 501);
    assert_eq!(stand.pages().await, 2);
}

#[tokio::test]
async fn an_empty_page_before_the_total_is_partial() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            found: 900,
            available: 900,
            ..Data::of(many(500))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 500);
    assert!(rows.partial);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn exactly_the_cap_is_complete_and_one_past_it_is_truncated() {
    for (count, kept, truncated) in [
        (9_999, 9_999, false),
        (10_000, 10_000, false),
        (10_001, 10_000, true),
    ] {
        let stand = Stand::new().await;
        stand.serve(vec![Data::of(many(count))]).await;
        let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
        assert_eq!(rows.observations.len(), kept, "{count}");
        assert_eq!(rows.truncated, truncated, "{count}");
        assert!(!rows.partial, "{count}");
    }
}

#[tokio::test]
async fn a_vendor_that_holds_fewer_than_it_matched_is_truncated() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            found: 12_000,
            available: 10_000,
            ..Data::of(many(10_000))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 10_000);
    assert!(rows.truncated);
    let capped = fixture("capped");
    assert_eq!(capped["num_found"], 12000);
    assert_eq!(capped["num_available"], 10000);
}

#[tokio::test]
async fn a_vendor_that_holds_what_it_matched_is_not_truncated() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(10))]).await;
    assert!(
        !stand
            .backtester()
            .rows(stand.cx(), &day())
            .await
            .unwrap()
            .truncated
    );
}

#[tokio::test]
async fn without_a_total_pages_are_read_until_an_empty_one_and_the_chunk_is_partial() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            omit: &["num_available"],
            ..Data::of(many(1200))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 1200);
    assert!(
        rows.partial,
        "no vendor total: completeness cannot be judged"
    );
    assert!(!rows.truncated);
    // 500, 500, 200 and then an empty page ends the loop
    assert_eq!(
        stand.gets().await[1..],
        [
            "start=0&rows=500",
            "start=500&rows=500",
            "start=1000&rows=500",
            "start=1200&rows=500"
        ]
    );
}

#[tokio::test]
async fn without_a_total_a_single_short_page_is_read_and_an_empty_one_ends_it() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            omit: &["num_available"],
            ..Data::of(many(3))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.partial);
    assert!(!rows.truncated);
    assert_eq!(stand.pages().await, 2);
}

#[tokio::test]
async fn without_num_found_the_vendors_cap_cannot_be_compared_so_it_is_partial() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            omit: &["num_found"],
            ..Data::of(many(3))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.partial);
    assert!(!rows.truncated);
    assert_eq!(
        stand.pages().await,
        1,
        "the total is known, so one page is all"
    );
}

#[tokio::test]
async fn without_a_total_a_server_that_ignores_start_ends_on_the_repeated_page() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            omit: &["num_available"],
            ignore_start: true,
            ..Data::of(many(600))
        }])
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    // 500 are served each time: the second page brings nothing new
    assert_eq!(rows.observations.len(), 500);
    assert!(rows.partial);
    assert_eq!(stand.pages().await, 2);
}

#[tokio::test]
async fn with_both_totals_a_full_result_is_not_partial() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(3))]).await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert!(!rows.partial);
}

// --- an empty window ---------------------------------------------------------------

#[tokio::test]
async fn an_empty_window_settles_at_once_as_zero_rows() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("no_data")))
        .await;
    let started = Instant::now();
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows, Rows::default());
    assert_eq!(stand.gets().await, ["start=0&rows=0"], "one poll, no page");
    assert!(started.elapsed() < Duration::from_secs(5));
}

#[tokio::test]
async fn an_empty_source_count_is_zero_and_not_partial() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("no_data")))
        .await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("*"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 0,
            partial: false
        }
    );
}

#[tokio::test]
async fn the_no_data_message_settles_only_with_nothing_contacted_and_nothing_completed() {
    // each answer says it, and each is one condition short of settling
    for body in [
        serde_json::json!({"contacted": 4, "completed": 1, "message": "No data available", "results": []}),
        serde_json::json!({"contacted": 0, "completed": 1, "message": "No data available", "results": []}),
        serde_json::json!({"contacted": 0, "completed": 0, "message": "Searching", "results": []}),
        serde_json::json!({"contacted": 0, "completed": 0, "results": []}),
    ] {
        let stand = Stand::new().await;
        stand
            .polled_with(ResponseTemplate::new(200).set_body_json(&body))
            .await;
        let rows = stand
            .backtester()
            .job_timeout(Duration::from_millis(50))
            .rows(stand.cx(), &day())
            .await
            .unwrap();
        assert_eq!(rows.observations.len(), 0, "{body}");
        assert!(rows.truncated, "{body}: polled until its time ran out");
    }
}

// --- device_timestamp ----------------------------------------------------------------

#[tokio::test]
async fn a_row_without_device_timestamp_refuses_the_call_so_the_clamp_never_guesses() {
    let stand = Stand::new().await;
    // one good row and one with no time: the call is refused, not the row dropped
    stand
        .serve(vec![Data::of(vec![
            doc("good", "2026-12-01T10:00:00.000Z"),
            serde_json::json!({"process_guid": "bad"}),
        ])])
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &day())
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud answered the backtest's search on cbc-soc with a row that has no readable time"
    );
}

// --- chunks and the clamp -------------------------------------------------------------

#[tokio::test]
async fn a_window_of_30_days_is_30_searches_and_31_days_is_31() {
    for (days, searches) in [(30, 30), (31, 31)] {
        let stand = Stand::new().await;
        stand.serve(vec![Data::of(Vec::new())]).await;
        let from = at("2026-12-01T00:00:00Z");
        let to = from + jiff::SignedDuration::from_hours(24 * days);
        let request = rows_request("2026-12-01T00:00:00Z", &to.to_string());
        stand.backtester().rows(stand.cx(), &request).await.unwrap();
        assert_eq!(stand.starts().await.len(), searches, "{days} days");
    }
}

#[tokio::test]
async fn a_span_is_cut_at_multiples_of_the_chunk() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(Vec::new())]).await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(12));
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let windows: Vec<(String, String)> = stand
        .starts()
        .await
        .iter()
        .map(|b| {
            (
                b["time_range"]["start"].as_str().unwrap().to_owned(),
                b["time_range"]["end"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    assert_eq!(
        windows,
        [
            ("2026-12-01T10:00:00.000Z", "2026-12-01T12:00:00.000Z"),
            ("2026-12-01T12:00:00.000Z", "2026-12-02T00:00:00.000Z"),
            ("2026-12-02T00:00:00.000Z", "2026-12-02T12:00:00.000Z"),
            ("2026-12-02T12:00:00.000Z", "2026-12-03T00:00:00.000Z"),
            ("2026-12-03T00:00:00.000Z", "2026-12-03T10:00:00.000Z"),
        ]
        .map(|(a, b)| (a.to_owned(), b.to_owned()))
    );
}

#[tokio::test]
async fn an_event_on_the_boundary_between_two_chunks_is_counted_once() {
    let stand = Stand::new().await;
    // both searches answer the boundary event and two outside their chunk
    let boundary = vec![
        doc("a", "2026-12-02T00:00:00.000Z"),
        doc("b", "2026-12-01T23:59:59.999Z"),
        doc("c", "2026-12-03T00:00:00.000Z"),
    ];
    stand.serve(vec![Data::of(boundary)]).await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let kept: Vec<_> = rows
        .observations
        .iter()
        .map(|o| (o.at, o.id.clone().unwrap()))
        .collect();
    // [10:00, midnight) keeps b; [midnight, 10:00) keeps a; c is in neither
    assert_eq!(
        kept,
        [
            (at("2026-12-01T23:59:59.999Z"), "b".to_owned()),
            (at("2026-12-02T00:00:00Z"), "a".to_owned()),
        ]
    );
}

#[tokio::test]
async fn the_cap_is_judged_before_the_clamp() {
    let stand = Stand::new().await;
    // 10,001 documents, all outside the chunk: the chunk was capped
    let outside: Vec<_> = (0..10_001)
        .map(|n| doc(&format!("g{n}"), "2026-11-01T00:00:00.000Z"))
        .collect();
    stand.serve(vec![Data::of(outside)]).await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations, []);
    assert!(rows.truncated);
}

#[tokio::test]
async fn a_process_in_two_chunks_is_one_row() {
    let stand = Stand::new().await;
    // each search answers the same guid, once inside each chunk's window
    stand
        .serve(vec![
            Data::of(vec![doc("same", "2026-12-01T20:00:00.000Z")]),
            Data::of(vec![doc("same", "2026-12-02T01:00:00.000Z")]),
        ])
        .await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 1);
    assert_eq!(rows.observations[0].at, at("2026-12-01T20:00:00Z"));
}

// --- the server's limits -------------------------------------------------------------

#[tokio::test]
async fn a_search_that_outlives_its_time_keeps_the_rows_so_far_and_is_truncated() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            done_after: usize::MAX,
            ..Data::of(many(3))
        }])
        .await;
    let rows = stand
        .backtester()
        .job_timeout(Duration::from_millis(50))
        .rows(stand.cx(), &day())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn a_poll_that_times_out_is_truncated_and_not_sent_again() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_timeout(Duration::from_millis(300), retry).await;
    stand
        .polled_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("empty"))
                .set_delay(Duration::from_secs(2)),
        )
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.gets().await.len(), 1);
}

#[tokio::test]
async fn a_start_that_times_out_is_truncated_and_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_timeout(Duration::from_millis(300), retry).await;
    Mock::given(method("POST"))
        .and(path(SEARCHES))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("started"))
                .set_delay(Duration::from_secs(2)),
        )
        .mount(&stand.server)
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.starts().await.len(), 1);
    assert_eq!(stand.gets().await.len(), 0);
}

#[tokio::test]
async fn a_504_on_a_start_or_a_poll_is_truncated_and_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand.start_with(504, &vendor_body()).await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.starts().await.len(), 1);

    let stand = Stand::with_retry(retry).await;
    stand
        .polled_with(ResponseTemplate::new(504).set_body_json(vendor_body()))
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows, truncated());
    assert_eq!(stand.gets().await.len(), 1);
}

/// The first page is answered, the second is a `504`.
struct SecondPageIs504 {
    data: Data,
    seen: AtomicUsize,
}

impl Respond for SecondPageIs504 {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let paged = request.url.query().unwrap_or_default().contains("rows=500");
        if paged && self.seen.fetch_add(1, Ordering::SeqCst) >= 1 {
            return ResponseTemplate::new(504);
        }
        let rows: usize = if paged { 500 } else { 0 };
        let start: usize = request
            .url
            .query_pairs()
            .find(|(k, _)| k == "start")
            .and_then(|(_, v)| v.parse().ok())
            .unwrap();
        let end = (start + rows).min(self.data.docs.len());
        ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "contacted": 4, "completed": 4, "num_found": self.data.found,
            "num_available": self.data.available, "results": self.data.docs[start..end]}))
    }
}

#[tokio::test]
async fn a_504_on_a_later_page_keeps_the_rows_already_read() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(SEARCHES))
        .respond_with(Starts(AtomicUsize::new(0)))
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path_regex(RESULTS))
        .respond_with(SecondPageIs504 {
            data: Data::of(many(900)),
            seen: AtomicUsize::new(0),
        })
        .mount(&stand.server)
        .await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 500);
    assert!(rows.truncated);
    assert_eq!(stand.pages().await, 2, "the cut page is not sent again");
}

// --- credentials, refusals, rate limits ----------------------------------------------

#[tokio::test]
async fn a_401_or_a_403_is_an_authentication_error_with_fixed_text() {
    for status in [401_u16, 403] {
        let stand = Stand::new().await;
        stand.start_with(status, &vendor_body()).await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &day())
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{error:?}"
        );
        assert_eq!(
            error.to_string(),
            format!(
                "Carbon Black Cloud refused the backtest's API key for cbc-soc with HTTP {status}"
            )
        );
        assert_no_vendor_text(&error);
        assert_eq!(stand.starts().await.len(), 1, "{status} is not sent again");
    }
}

#[tokio::test]
async fn a_403_on_a_poll_is_an_authentication_error_too() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(403).set_body_json(vendor_body()))
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &day())
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_no_vendor_text(&error);
}

#[tokio::test]
async fn an_unset_credential_is_a_missing_credential_before_any_request() {
    let stand = Stand::new().await;
    let (tenant, http) = tenant(&stand.server.uri(), &HttpSettings::default(), false);
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &stand.cancel,
    };
    let error = stand.backtester().rows(cx, &day()).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::MissingCredential { .. }),
        "{error:?}"
    );
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn a_429_on_a_start_is_sent_again_after_its_retry_after() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(SEARCHES))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve(vec![Data::of(many(2))]).await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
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
        .rows(stand.cx(), &day())
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud answered HTTP 429 to the backtest's search on cbc-soc"
    );
    assert_no_vendor_text(&error);
    assert_eq!(stand.starts().await.len(), 3);
}

#[tokio::test]
async fn a_503_or_a_500_on_a_start_is_inconclusive_and_never_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    for status in [503_u16, 500] {
        let stand = Stand::with_retry(retry).await;
        stand.start_with(status, &vendor_body()).await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &day())
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Inconclusive { status: s, .. } if s == status),
            "{error:?}"
        );
        assert_eq!(
            error.to_string(),
            format!(
                "Carbon Black Cloud answered HTTP {status} to the backtest's search on cbc-soc"
            )
        );
        assert_eq!(stand.starts().await.len(), 1, "{status}");
    }
}

#[tokio::test]
async fn a_502_on_a_poll_is_sent_again() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("GET"))
        .and(path_regex(RESULTS))
        .respond_with(ResponseTemplate::new(502))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve(vec![Data::of(many(2))]).await;
    let rows = stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert_eq!(stand.starts().await.len(), 1);
    assert_eq!(stand.gets().await.len(), 3);
}

#[tokio::test]
async fn a_poll_that_is_not_found_is_refused_not_inconclusive() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(404).set_body_json(vendor_body()))
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &day())
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud refused the backtest's search with HTTP 404 on cbc-soc"
    );
    assert_no_vendor_text(&error);
}

// --- the pace -------------------------------------------------------------------------

#[test]
fn the_pace_keeps_a_margin_below_the_vendors_1000_posts_in_5_minutes() {
    assert_eq!(carbon_black::VENDOR_POSTS, 1000);
    assert_eq!(carbon_black::PACED_POSTS, 900);
    assert_eq!(carbon_black::PACE_WINDOW, Duration::from_mins(5));
    let limits = CarbonBlackBacktest::new().limits();
    assert_eq!(limits.per_minute, Some(180));
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.max_rows, 10_000);
    assert_eq!(limits.request_timeout, carbon_black::REQUEST_TIMEOUT);
    assert_eq!(limits.request_timeout, Duration::from_secs(60));
    assert_eq!(limits.max_span, Duration::from_hours(24));
    assert_eq!(limits.native_chunk, None);
}

#[tokio::test]
async fn the_pace_of_a_tenant_is_shared_and_another_tenants_is_its_own() {
    let stand = Stand::new().await;
    let a = carbon_black::shared_pace(&stand.tenant.label);
    let b = carbon_black::shared_pace(&stand.tenant.label);
    assert!(Arc::ptr_eq(&a, &b));
    let other = Stand::new().await;
    let (tenant2, _) = tenant(&other.server.uri(), &HttpSettings::default(), true);
    // the same label (platform and tenant name) is the same tenant
    assert!(Arc::ptr_eq(&a, &carbon_black::shared_pace(&tenant2.label)));
    let setup: opentide_core::json::Object =
        toml::from_str("ssl = true\nurl = \"https://x.invalid\"\norg_key = \"K\"\ntoken = \"t\"\n")
            .unwrap();
    let elsewhere = Tenant::from_setup(
        "carbon_black_cloud",
        "cbc-other",
        &setup,
        &Environment::default(),
        Mode::Counting,
        &HttpSettings::default(),
    )
    .unwrap();
    assert!(!Arc::ptr_eq(
        &a,
        &carbon_black::shared_pace(&elsewhere.label)
    ));
}

#[tokio::test]
async fn posts_beyond_the_window_wait_for_it_and_within_it_do_not() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(Vec::new())]).await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-04T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    // 4 searches; 3 places in 600 ms: the 4th waits for the first to leave it
    let backtester = CarbonBlackBacktest::new()
        .paced(Pace::new(3, Duration::from_millis(600), 2))
        .polling(Duration::from_millis(1));
    let started = Instant::now();
    backtester.rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.starts().await.len(), 4);
    assert!(
        started.elapsed() >= Duration::from_millis(600),
        "{:?}",
        started.elapsed()
    );

    // 4 places: all four go at once
    let backtester = CarbonBlackBacktest::new()
        .paced(Pace::new(4, Duration::from_secs(30), 2))
        .polling(Duration::from_millis(1));
    let started = Instant::now();
    backtester.rows(stand.cx(), &request).await.unwrap();
    assert!(
        started.elapsed() < Duration::from_secs(5),
        "{:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn polls_and_pages_take_no_place_only_posts_do() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            done_after: 6,
            page_cap: 100,
            ..Data::of(many(1000))
        }])
        .await;
    // one place in ten minutes: the one start fits, and some 16 GETs follow
    let backtester = CarbonBlackBacktest::new()
        .paced(Pace::new(1, Duration::from_mins(10), 2))
        .polling(Duration::from_millis(1));
    let started = Instant::now();
    let rows = backtester.rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(rows.observations.len(), 1000);
    assert_eq!(stand.gets().await.len(), 16);
    assert!(
        started.elapsed() < Duration::from_secs(5),
        "{:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn a_resend_takes_a_place_like_the_first_send() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(SEARCHES))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve(vec![Data::of(Vec::new())]).await;
    // one place per 600 ms: the resend after the 429 waits for the window
    let backtester = CarbonBlackBacktest::new()
        .paced(Pace::new(1, Duration::from_millis(600), 2))
        .polling(Duration::from_millis(1));
    let started = Instant::now();
    backtester.rows(stand.cx(), &day()).await.unwrap();
    assert_eq!(stand.starts().await.len(), 2);
    assert!(
        started.elapsed() >= Duration::from_millis(600),
        "{:?}",
        started.elapsed()
    );
}

fn nth(log: &[(String, String)], verb: &str, on: &str, n: usize) -> usize {
    log.iter()
        .enumerate()
        .filter(|(_, (m, p))| m == verb && p == on)
        .nth(n)
        .map(|(i, _)| i)
        .unwrap()
}

async fn three_searches(slots: usize) -> Vec<(String, String)> {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            done_after: 3,
            ..Data::of(many(2))
        }])
        .await;
    let backtester = CarbonBlackBacktest::new()
        .paced(Pace::new(1000, Duration::from_secs(300), slots))
        .polling(Duration::from_millis(20));
    let request = day();
    let (a, b, c) = tokio::join!(
        backtester.rows(stand.cx(), &request),
        backtester.rows(stand.cx(), &request),
        backtester.rows(stand.cx(), &request)
    );
    for rows in [a, b, c] {
        assert_eq!(rows.unwrap().observations.len(), 2);
    }
    stand.requests().await
}

#[tokio::test]
async fn the_third_search_waits_while_two_run() {
    let log = three_searches(2).await;
    let third = nth(&log, "POST", SEARCHES, 2);
    let finished = [1, 2].map(|job| nth(&log, "GET", &format!("{SEARCHES}/job-{job}/results"), 3));
    assert!(
        finished.iter().any(|done| *done < third),
        "{third} {finished:?}: {log:?}"
    );
}

#[tokio::test]
async fn three_slots_start_three_searches_before_any_is_done() {
    let log = three_searches(3).await;
    let third = nth(&log, "POST", SEARCHES, 2);
    let first_done = [1, 2, 3]
        .map(|job| nth(&log, "GET", &format!("{SEARCHES}/job-{job}/results"), 2))
        .into_iter()
        .min()
        .unwrap();
    assert!(third < first_done, "{log:?}");
}

// --- cancelling -----------------------------------------------------------------------

#[tokio::test]
async fn a_cancel_mid_poll_stops_asking() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            done_after: usize::MAX,
            ..Data::of(many(1))
        }])
        .await;
    let backtester = stand.backtester().polling(Duration::from_millis(50));
    let cancel = stand.cancel.clone();
    let canceller = tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(200)).await;
        cancel.cancel();
    });
    let error = backtester.rows(stand.cx(), &day()).await.unwrap_err();
    canceller.await.unwrap();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    let before = stand.requests().await.len();
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_eq!(
        stand.requests().await.len(),
        before,
        "no request after the cancel"
    );
    assert!(stand.requests().await.iter().all(|(m, _)| m != "DELETE"));
}

#[tokio::test]
async fn a_cancelled_run_does_not_wait_for_a_slot_and_starts_nothing() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(1))]).await;
    let backtester = CarbonBlackBacktest::new().paced(Pace::new(1000, Duration::from_secs(30), 0));
    let cancel = stand.cancel.clone();
    let canceller = tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(100)).await;
        cancel.cancel();
    });
    let started = Instant::now();
    let error = backtester.rows(stand.cx(), &day()).await.unwrap_err();
    canceller.await.unwrap();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert!(started.elapsed() < Duration::from_secs(5));
    assert_eq!(stand.requests().await, []);
}

// --- source events, retention, the rest --------------------------------------------------

fn source_request(count_query: &str) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Lucene,
        filter: SourceFilter::new(["opentide"], count_query),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
    }
}

#[tokio::test]
async fn the_source_events_are_the_vendors_num_found_and_no_page_is_read() {
    let stand = Stand::new().await;
    let found = fixture("source_count");
    stand
        .serve(vec![Data {
            found: found["num_found"].as_u64().unwrap(),
            available: found["num_available"].as_u64().unwrap(),
            ..Data::of(Vec::new())
        }])
        .await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("*"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 1_840_233,
            partial: false
        }
    );
    assert_eq!(stand.pages().await, 0);
    assert_eq!(stand.starts().await[0]["query"], "*");
}

#[tokio::test]
async fn the_source_events_of_a_long_span_are_the_sum_of_its_chunks() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            found: 7,
            available: 7,
            ..Data::of(Vec::new())
        }])
        .await;
    let mut request = source_request("*");
    request.span = span("2026-12-01T00:00:00Z", "2026-12-04T00:00:00Z");
    let events = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(events.events, 21);
    assert!(!events.partial);
}

#[tokio::test]
async fn a_source_count_that_ran_out_of_time_or_was_cut_is_partial_never_zero() {
    let stand = Stand::new().await;
    stand
        .serve(vec![Data {
            found: 5,
            available: 5,
            done_after: usize::MAX,
            ..Data::of(Vec::new())
        }])
        .await;
    let events = stand
        .backtester()
        .job_timeout(Duration::from_millis(50))
        .source_events(stand.cx(), &source_request("*"))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 5,
            partial: true
        }
    );

    let stand = Stand::new().await;
    stand.start_with(504, &vendor_body()).await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("*"))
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
async fn a_source_count_without_a_num_found_is_refused() {
    let stand = Stand::new().await;
    stand
        .polled_with(ResponseTemplate::new(200).set_body_json(fixture("no_found")))
        .await;
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request("*"))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud answered the backtest's search on cbc-soc with no result"
    );
}

#[tokio::test]
async fn a_source_count_with_no_query_or_another_language_or_unparsed_is_refused_never_zero() {
    let stand = Stand::new().await;
    for request in [
        source_request("  "),
        SourceRequest {
            language: LanguageId::Kql,
            ..source_request("*")
        },
    ] {
        let error = stand
            .backtester()
            .source_events(stand.cx(), &request)
            .await
            .unwrap_err();
        assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    }
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request("a:(b"))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest cannot read the rule's query on cbc-soc: it does not parse or holds no query"
    );
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn the_retention_is_the_platforms_30_days_and_no_request_is_sent() {
    let stand = Stand::new().await;
    let retention = stand.backtester().retention(stand.cx(), &[]).await.unwrap();
    assert_eq!(retention, Some(Duration::from_hours(720)));
    assert_eq!(stand.requests().await, []);
}

#[tokio::test]
async fn there_is_no_count_per_bin_and_no_native_backtest() {
    let stand = Stand::new().await;
    let bins = BinsRequest {
        scope: Vec::new(),
        text: QUERY.into(),
        language: LanguageId::Lucene,
        span: day().span,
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
        "Carbon Black Cloud has no count per bin to read on cbc-soc: the backtest reads rows"
    );
    let native = NativeRequest {
        compiled: Json::Null,
        window: day().span,
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = stand
        .backtester()
        .native(stand.cx(), &native)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Carbon Black Cloud has no native backtest to run on cbc-soc"
    );
    assert_eq!(stand.requests().await, []);
}

#[test]
fn the_platform_hands_out_this_backtester() {
    let limits = CarbonBlack::default().backtester().unwrap().limits();
    assert_eq!(limits.max_rows, 10_000);
    assert_eq!(limits.concurrency, 2);
}

#[tokio::test]
async fn every_request_is_a_search_start_or_a_results_read_and_nothing_else() {
    let stand = Stand::new().await;
    stand.serve(vec![Data::of(many(600))]).await;
    stand.backtester().rows(stand.cx(), &day()).await.unwrap();
    for (verb, on) in stand.requests().await {
        let allowed = (verb == "POST" && on == SEARCHES)
            || (verb == "GET" && on == format!("{SEARCHES}/job-1/results"));
        assert!(allowed, "{verb} {on}");
        for forbidden in ["watchlist", "reports", "alerts", "search_validation"] {
            assert!(!on.contains(forbidden), "{on}");
        }
    }
}
