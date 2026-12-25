//! Splunk's backtester (`opentide_connectors::backtest::splunk`) against a
//! stand-in tenant (wiremock): the request it sends (a search job with the
//! span and `now` as parameters), its polling, pages and chunks, the 500,000-row
//! cap, a finalized and a partial job, a refused credential, a rate limit, a
//! quota and a 5xx, the retention of each index, the pace, and what a failure
//! says. The answers are the synthetic fixtures of
//! `tests/fixtures/backtest/splunk/` (see its README); the pages of a large
//! result and the failures are generated.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::time::{Duration, Instant};

use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::{Clock, Observation};
use opentide_connectors::backtest::exec::read_timeout;
use opentide_connectors::backtest::splunk::{self, SplunkBacktest};
use opentide_connectors::backtest::{
    Backtester, Bin, BinsRequest, Invocation, NativeRequest, Rows, RowsRequest, SourceEvents,
    SourceRequest,
};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode;
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Tenant, backtest_connection,
};
use opentide_core::LanguageId;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

use shared::{at, window as span};

const SECRET: &str = "splunk-token-s3cr3t";
const JOBS: &str = "/servicesNS/nobody/search/search/jobs";
const JOB: &str = "/servicesNS/nobody/search/search/jobs/1796119200.42";
const RESULTS: &str = "/servicesNS/nobody/search/search/jobs/1796119200.42/results";
const SETUP: &str = "ssl = true\nurl = \"splunk.invalid\"\nport = 8089\napp = \"search\"\n\
                     token = \"$SPLUNK_TOKEN\"\n";

/// A fixture's `answer`, as the stand-in serves it.
fn fixture(name: &str) -> serde_json::Value {
    shared::answer("splunk", name)
}

/// A finished job's entry saying it holds `count` results.
fn job_of(count: usize) -> serde_json::Value {
    let mut entry = fixture("job_done");
    entry["entry"][0]["content"]["resultCount"] = serde_json::json!(count);
    entry
}

/// One request the tenant received.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    method: String,
    path: String,
    query: String,
}

/// A stand-in tenant: the management port in one server.
struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Stand {
    async fn new() -> Self {
        Self::with_retry(RetryPolicy::none()).await
    }

    async fn with_retry(retry: RetryPolicy) -> Self {
        Self::connect(
            HttpSettings {
                retry,
                ..HttpSettings::default()
            },
            false,
        )
        .await
    }

    /// A tenant on `settings`, plainly connected (a test's own timeout).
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
        let setup: opentide_core::json::Object = toml::from_str(SETUP).unwrap();
        let env = Environment::default().with("SPLUNK_TOKEN", SECRET);
        let (tenant, http) = if through {
            let (tenant, http, _) =
                backtest_connection("splunk", "soc", &setup, None, &env, &settings, None).unwrap();
            (tenant, http)
        } else {
            let tenant =
                Tenant::from_setup("splunk", "soc", &setup, &env, Mode::Required, &settings)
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

    fn backtester(&self) -> SplunkBacktest {
        // polling every 5 ms would spend the default window's 120 requests
        SplunkBacktest::new()
            .at(self.server.uri())
            .polling(Duration::from_millis(5))
            .paced(splunk::Pace::new(100_000, Duration::from_secs(60), 2))
    }

    async fn mount(&self, verb: &str, at: &str, status: u16, body: &serde_json::Value) {
        Mock::given(method(verb))
            .and(path(at))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    /// A job that is created, finished (`entry`) and has one page of results.
    async fn job(&self, entry: &serde_json::Value, page: &serde_json::Value) {
        self.mount("POST", JOBS, 201, &fixture("job_created")).await;
        self.mount("GET", JOB, 200, entry).await;
        self.mount("GET", RESULTS, 200, page).await;
    }

    /// Every request the tenant received, in order.
    async fn seen(&self) -> Vec<Seen> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .map(|request| Seen {
                method: request.method.to_string(),
                path: request.url.path().to_owned(),
                query: request.url.query().unwrap_or_default().to_owned(),
            })
            .collect()
    }

    /// The jobs created: the parser's POSTs are not jobs.
    async fn posts(&self) -> Vec<Request> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.method.as_str() == "POST" && request.url.path() != PARSER)
            .collect()
    }

    /// The requests the v2 parser received.
    async fn parser_calls(&self) -> Vec<Request> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.url.path() == PARSER)
            .collect()
    }

    async fn count(&self, verb: &str) -> usize {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .filter(|request| request.method.as_str() == verb)
            .count()
    }
}

/// The form a request carried, in order.
fn form(request: &Request) -> Vec<(String, String)> {
    url::form_urlencoded::parse(&request.body)
        .map(|(key, value)| (key.into_owned(), value.into_owned()))
        .collect()
}

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter()
        .map(|(key, value)| ((*key).to_owned(), (*value).to_owned()))
        .collect()
}

fn rows_request(from: &str, to: &str) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: "index=win EventCode=4625".into(),
        language: LanguageId::Spl,
        span: span(from, to),
        columns: vec!["user".into(), "src_ip".into()],
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn bins_request(from: &str, to: &str) -> BinsRequest {
    BinsRequest {
        scope: Vec::new(),
        text: "index=win EventCode=4625".into(),
        language: LanguageId::Spl,
        span: span(from, to),
        columns: vec!["user".into()],
        chunk_hint: None,
        bin: Duration::from_mins(5),
        clock: Clock::Event,
    }
}

/// `total` rows of a page, as a stand-in serves the page `offset` and `count`
/// ask for.
fn paged(total: usize) -> impl Fn(&Request) -> ResponseTemplate {
    move |request: &Request| {
        let ask: std::collections::HashMap<String, String> = request
            .url
            .query_pairs()
            .map(|(key, value)| (key.into_owned(), value.into_owned()))
            .collect();
        let offset: usize = ask["offset"].parse().unwrap();
        let count: usize = ask["count"].parse().unwrap();
        let rows: Vec<serde_json::Value> = (offset..total.min(offset + count))
            .map(|row| {
                serde_json::json!({
                    "opentide_at": format!("{}.000", 1_796_119_200 + (row % 3600)),
                    "user": format!("u{row}"),
                })
            })
            .collect();
        ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "preview": false, "messages": [], "results": rows,
        }))
    }
}

// --- the request ---------------------------------------------------------

#[tokio::test]
async fn a_row_search_is_one_job_with_the_span_and_now_as_parameters() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_done"), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    let posts = stand.posts().await;
    assert_eq!(posts.len(), 1);
    let post = &posts[0];
    assert_eq!(post.url.path(), JOBS);
    assert_eq!(
        post.headers.get("authorization").unwrap(),
        &format!("Splunk {SECRET}")
    );
    assert_eq!(
        post.headers.get("content-type").unwrap(),
        "application/x-www-form-urlencoded"
    );
    assert_eq!(post.headers.get("accept").unwrap(), "application/json");
    assert_eq!(
        form(post),
        pairs(&[
            (
                "search",
                "search index=win EventCode=4625\n\
                 | eval opentide_at = coalesce(_time, 1796122799.000)\n\
                 | table opentide_at, \"user\", \"src_ip\""
            ),
            ("exec_mode", "normal"),
            ("earliest_time", "1796119200.000"),
            ("latest_time", "1796122800.000"),
            ("now", "1796122800.000"),
            ("max_time", "1200"),
            ("max_count", "500001"),
            ("timeout", "600"),
            ("auto_cancel", "300"),
            ("status_buckets", "0"),
            ("output_mode", "json"),
        ])
    );
}

#[tokio::test]
async fn a_job_is_polled_until_it_is_done_and_then_read() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    Mock::given(method("GET"))
        .and(path(JOB))
        .respond_with(ResponseTemplate::new(200).set_body_json(fixture("job_running")))
        .up_to_n_times(2)
        .mount(&stand.server)
        .await;
    stand.mount("GET", JOB, 200, &fixture("job_done")).await;
    stand.mount("GET", RESULTS, 200, &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    let seen = stand.seen().await;
    let order: Vec<(&str, &str, &str)> = seen
        .iter()
        .map(|s| (s.method.as_str(), s.path.as_str(), s.query.as_str()))
        .collect();
    assert_eq!(
        order,
        vec![
            ("POST", JOBS, ""),
            ("GET", JOB, "output_mode=json"),
            ("GET", JOB, "output_mode=json"),
            ("GET", JOB, "output_mode=json"),
            ("GET", RESULTS, "output_mode=json&count=10000&offset=0"),
        ]
    );
}

#[tokio::test]
async fn the_rows_are_read_by_column_name_with_the_time_as_an_instant() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_done"), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        rows,
        Rows {
            run_time: Some(Duration::from_millis(2750)),
            observations: vec![
                Observation::new(at("2026-12-01T10:00:00Z")).with_group(["alice", "10.0.0.1"]),
                // multi-byte text kept whole, a missing field empty
                Observation::new(at("2026-12-01T10:00:30.5Z")).with_group(["Zoë—müller", ""]),
                Observation::new(at("2026-12-01T10:05:00Z")).with_group(["bob", "10.0.0.2"]),
            ],
            truncated: false,
            partial: false,
        }
    );
}

#[tokio::test]
async fn a_search_that_matches_nothing_is_empty_not_truncated_and_reads_no_page() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let empty = Rows {
        run_time: Some(Duration::from_millis(500)),
        ..Rows::default()
    };
    assert_eq!(rows, empty);
    assert_eq!(stand.seen().await.last().unwrap().path, JOB);
}

#[tokio::test]
async fn a_count_search_is_a_stats_by_bin_of_every_and_the_marker_reads_back_empty() {
    let stand = Stand::new().await;
    stand.job(&job_of(4), &fixture("bins")).await;
    let request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z");
    let bins = stand.backtester().bins(stand.cx(), &request).await.unwrap();
    let posts = stand.posts().await;
    assert_eq!(
        form(&posts[0])[0],
        (
            "search".to_owned(),
            "search index=win EventCode=4625\n\
             | eval opentide_at = coalesce(_time, 1796120099.000)\n\
             | bin opentide_at span=300s\n\
             | fillnull value=\"(opentide-null)\" \"user\"\n\
             | stats count AS opentide_count BY opentide_at, \"user\""
                .to_owned()
        )
    );
    let bin = |start: &str, count: u64, group: &str| Bin {
        start: at(start),
        count,
        group: vec![group.to_owned()],
    };
    assert_eq!(
        bins.bins,
        vec![
            bin("2026-12-01T10:00:00Z", 7, "alice"),
            bin("2026-12-01T10:00:00Z", 2, "bob"),
            bin("2026-12-01T10:05:00Z", 11, ""),
            bin("2026-12-01T10:10:00Z", 1, "alice"),
        ]
    );
    assert!(!bins.truncated && !bins.partial);
}

#[tokio::test]
async fn a_count_search_with_no_group_has_no_fillnull() {
    let stand = Stand::new().await;
    stand.job(&job_of(1), &fixture("bins")).await;
    let request = BinsRequest {
        columns: vec![],
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z")
    };
    let _ = stand.backtester().bins(stand.cx(), &request).await;
    let posts = stand.posts().await;
    assert_eq!(
        form(&posts[0])[0].1,
        "search index=win EventCode=4625\n\
         | eval opentide_at = coalesce(_time, 1796120099.000)\n\
         | bin opentide_at span=300s\n\
         | stats count AS opentide_count BY opentide_at"
    );
}

#[tokio::test]
async fn a_bin_without_a_count_is_refused_not_guessed() {
    let stand = Stand::new().await;
    stand.job(&job_of(1), &fixture("bin_without_count")).await;
    let request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z");
    let error = stand
        .backtester()
        .bins(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Splunk answered the backtest's search on soc with a row that cannot be read"
    );
}

#[tokio::test]
async fn a_row_with_no_readable_time_is_refused_not_dropped() {
    let stand = Stand::new().await;
    stand.job(&job_of(2), &fixture("no_time")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Splunk answered the backtest's search on soc with a row that cannot be read"
    );
}

#[tokio::test]
async fn a_span_with_fractional_edges_is_sent_exactly() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    // the edges of a skewed run: milliseconds, and one nanosecond
    let request = rows_request("2026-12-01T10:00:00.123Z", "2026-12-01T11:00:00.000000001Z");
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let sent = form(&stand.posts().await[0]);
    let value = |name: &str| {
        sent.iter()
            .find(|(key, _)| key == name)
            .map(|(_, value)| value.as_str())
            .unwrap()
    };
    assert_eq!(value("earliest_time"), "1796119200.123");
    assert_eq!(value("latest_time"), "1796122800.000000001");
    assert_eq!(value("now"), "1796122800.000000001");
}

#[tokio::test]
async fn an_ingest_clock_is_refused_and_nothing_is_sent() {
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
        "the backtest will not send the rule's search on soc: Splunk's span is on the event time only"
    );
    assert_eq!(stand.seen().await, vec![]);
}

// --- chunks, pages and the cap ----------------------------------------------

#[tokio::test]
async fn a_span_is_cut_at_multiples_of_the_chunk_one_job_each() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    let request = RowsRequest {
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z")
    };
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let sent: Vec<(String, String)> = stand
        .posts()
        .await
        .iter()
        .map(|post| {
            let form = form(post);
            let get = |name: &str| form.iter().find(|(key, _)| key == name).unwrap().1.clone();
            (get("earliest_time"), get("latest_time"))
        })
        .collect();
    assert_eq!(
        sent,
        vec![
            ("1796119200.000".to_owned(), "1796169600.000".to_owned()),
            ("1796169600.000".to_owned(), "1796256000.000".to_owned()),
            ("1796256000.000".to_owned(), "1796292000.000".to_owned()),
        ]
    );
}

#[tokio::test]
async fn a_result_larger_than_one_page_is_read_page_by_page() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    stand.mount("GET", JOB, 200, &job_of(25_000)).await;
    Mock::given(method("GET"))
        .and(path(RESULTS))
        .respond_with(paged(25_000))
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 25_000);
    assert_eq!(rows.observations[0].group, ["u0", ""]);
    assert_eq!(rows.observations[24_999].group, ["u24999", ""]);
    assert!(!rows.truncated && !rows.partial);
    let pages: Vec<String> = stand
        .seen()
        .await
        .into_iter()
        .filter(|seen| seen.path == RESULTS)
        .map(|seen| seen.query)
        .collect();
    assert_eq!(
        pages,
        vec![
            "output_mode=json&count=10000&offset=0",
            "output_mode=json&count=10000&offset=10000",
            "output_mode=json&count=10000&offset=20000",
        ]
    );
}

#[tokio::test]
async fn a_result_that_fills_a_page_exactly_is_not_read_past_its_count() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    stand.mount("GET", JOB, 200, &job_of(10_000)).await;
    Mock::given(method("GET"))
        .and(path(RESULTS))
        .respond_with(paged(10_000))
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 10_000);
    assert_eq!(stand.count("GET").await, 2); // one poll, one page
}

#[tokio::test]
async fn a_result_one_row_under_the_cap_is_complete() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    stand.mount("GET", JOB, 200, &job_of(499_999)).await;
    Mock::given(method("GET"))
        .and(path(RESULTS))
        .respond_with(paged(499_999))
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 499_999);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn exactly_the_cap_is_complete_and_one_more_is_truncated() {
    // (rows the job holds, complete)
    for (total, complete) in [(500_000, true), (500_001, false), (700_000, false)] {
        let stand = Stand::new().await;
        stand
            .mount("POST", JOBS, 201, &fixture("job_created"))
            .await;
        stand.mount("GET", JOB, 200, &job_of(total)).await;
        Mock::given(method("GET"))
            .and(path(RESULTS))
            .respond_with(paged(total))
            .mount(&stand.server)
            .await;
        let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
        let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
        assert_eq!(rows.observations.len(), 500_000, "{total}");
        assert_eq!(rows.truncated, !complete, "{total}");
        assert!(!rows.partial, "{total}");
        // never asked for more than the one row that shows the cut
        let last = stand
            .seen()
            .await
            .into_iter()
            .rfind(|seen| seen.path == RESULTS)
            .unwrap();
        let expected = if complete {
            "output_mode=json&count=10000&offset=490000"
        } else {
            "output_mode=json&count=1&offset=500000"
        };
        assert_eq!(last.query, expected, "{total}");
    }
}

#[tokio::test]
async fn fewer_rows_than_the_job_reports_is_truncated() {
    // the job says 5, the page holds 3 (a cap of the tenant's limits.conf)
    let stand = Stand::new().await;
    stand.job(&job_of(5), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.truncated);
    assert!(!rows.partial);
    // as many as it reports is complete
    let stand = Stand::new().await;
    stand.job(&job_of(3), &fixture("rows")).await;
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(!rows.truncated);
}

#[tokio::test]
async fn the_cap_holds_across_chunks_and_later_chunks_are_not_read() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    stand.mount("GET", JOB, 200, &job_of(300_000)).await;
    Mock::given(method("GET"))
        .and(path(RESULTS))
        .respond_with(paged(300_000))
        .mount(&stand.server)
        .await;
    let request = RowsRequest {
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-04T10:00:00Z")
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 500_000);
    assert!(rows.truncated);
    // two chunks of 300,000 reach the cap; the third is not asked
    assert_eq!(stand.posts().await.len(), 2);
}

// --- the server's limits -------------------------------------------------

#[tokio::test]
async fn a_finalized_job_keeps_its_rows_and_is_truncated_not_partial() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_finalized"), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn a_warning_on_the_job_makes_it_partial_in_either_shape() {
    for entry in ["job_warned", "job_warned_by_level"] {
        let stand = Stand::new().await;
        stand.job(&fixture(entry), &fixture("rows")).await;
        let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
        let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
        assert_eq!(rows.observations.len(), 3, "{entry}");
        assert!(rows.partial, "{entry}");
        assert!(!rows.truncated, "{entry}");
    }
}

#[tokio::test]
async fn a_warning_on_a_page_makes_it_partial() {
    let stand = Stand::new().await;
    stand.job(&job_of(1), &fixture("rows_warned")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(rows.partial);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_page_with_no_list_of_results_is_partial_never_an_empty_one() {
    let mut uncounted = job_of(1);
    uncounted["entry"][0]["content"]["resultCount"] = serde_json::Value::Null;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    for page in [
        serde_json::json!({}),
        serde_json::json!({"results": null}),
        serde_json::json!({"results": {"a": 1}}),
    ] {
        let stand = Stand::new().await;
        stand.job(&uncounted, &page).await;
        let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
        assert!(rows.partial, "{page}");
        assert!(rows.observations.is_empty(), "{page}");
    }
    let stand = Stand::new().await;
    stand
        .job(&uncounted, &serde_json::json!({"results": []}))
        .await;
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(!rows.partial && !rows.truncated);
}

#[tokio::test]
async fn an_info_message_is_not_a_warning() {
    // job_done carries an INFO message about the time range
    let stand = Stand::new().await;
    stand.job(&fixture("job_done"), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(!rows.partial);
}

#[tokio::test]
async fn a_warning_in_one_chunk_makes_the_whole_answer_partial() {
    let stand = Stand::new().await;
    stand
        .job(&fixture("job_warned"), &fixture("rows_warned"))
        .await;
    let request = RowsRequest {
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z")
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(rows.partial);
    assert_eq!(rows.observations.len(), 2);
}

#[tokio::test]
async fn a_failed_job_is_an_error_with_fixed_text_never_a_count() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_failed"), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Splunk's search for the backtest on soc failed"
    );
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    let shown = format!("{error:?} {error}");
    for leak in ["tok-secret", "ceo", "index=win"] {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
    // no page of a failed job is read
    assert_eq!(stand.count("GET").await, 1);
}

#[tokio::test]
async fn a_cancelled_job_is_an_error_not_a_count() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_cancelled"), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Splunk's search for the backtest on soc was cancelled"
    );
}

#[tokio::test]
async fn a_job_that_never_finishes_is_truncated_after_the_wait_and_runs_no_page() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    stand.mount("GET", JOB, 200, &fixture("job_running")).await;
    stand.mount("GET", RESULTS, 200, &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let backtester = stand
        .backtester()
        .waiting(Duration::from_secs(1))
        .margin(Duration::ZERO);
    let started = Instant::now();
    let rows = backtester.rows(stand.cx(), &request).await.unwrap();
    assert!(started.elapsed() >= Duration::from_secs(1));
    assert_eq!(
        rows,
        Rows {
            truncated: true,
            ..Rows::default()
        }
    );
    assert_eq!(stand.posts().await.len(), 1);
    assert!(stand.seen().await.iter().all(|seen| seen.path != RESULTS));
    // the server was asked to stop it at the same bound
    assert_eq!(
        form(&stand.posts().await[0])
            .iter()
            .find(|(key, _)| key == "max_time")
            .unwrap()
            .1,
        "1"
    );
}

#[tokio::test]
async fn a_gateway_504_creating_the_job_is_truncated_and_not_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    stand
        .mount("POST", JOBS, 504, &serde_json::json!({"error": "gateway"}))
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        rows,
        Rows {
            truncated: true,
            ..Rows::default()
        }
    );
    assert_eq!(stand.seen().await.len(), 1);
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

/// A stand-in whose job creation answers after a second (a poll the client
/// cut is asked again; a creation is never sent twice, so it is the cut that
/// shows).
async fn slow_creation(stand: &Stand) {
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(
            ResponseTemplate::new(201)
                .set_body_json(fixture("job_created"))
                .set_delay(Duration::from_secs(1)),
        )
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path(JOB))
        .respond_with(ResponseTemplate::new(200).set_body_json(fixture("job_empty")))
        .mount(&stand.server)
        .await;
}

#[tokio::test]
async fn a_creation_slower_than_the_tenants_timeout_is_waited_for_through_the_executors_connection()
{
    let stand = Stand::through_backtest_connection(short_timeout()).await;
    slow_creation(&stand).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(!rows.truncated);
    assert!(!rows.partial);
    assert_eq!(stand.posts().await.len(), 1);
}

#[test]
fn the_backtesters_request_timeout_is_a_page_of_work_and_a_margin() {
    let limits = SplunkBacktest::new().limits();
    assert_eq!(limits.request_timeout, splunk::REQUEST_TIMEOUT);
    assert_eq!(
        read_timeout(&limits, &HttpSettings::default()),
        Duration::from_mins(5),
    );
}

#[tokio::test]
async fn a_creation_that_times_out_is_truncated_and_not_sent_again() {
    let retry = RetryPolicy {
        max_retries: 3,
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
            ResponseTemplate::new(201)
                .set_body_json(fixture("job_created"))
                .set_delay(Duration::from_secs(2)),
        )
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        rows,
        Rows {
            truncated: true,
            ..Rows::default()
        }
    );
    assert_eq!(stand.posts().await.len(), 1);
}

#[tokio::test]
async fn a_poll_the_gateway_cut_is_asked_again_and_runs_nothing_twice() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    Mock::given(method("GET"))
        .and(path(JOB))
        .respond_with(ResponseTemplate::new(504))
        .up_to_n_times(2)
        .mount(&stand.server)
        .await;
    stand.mount("GET", JOB, 200, &fixture("job_done")).await;
    stand.mount("GET", RESULTS, 200, &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    assert!(!rows.truncated);
    assert_eq!(stand.posts().await.len(), 1);
}

#[tokio::test]
async fn a_page_the_gateway_cut_keeps_the_rows_before_it_and_is_truncated() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    stand.mount("GET", JOB, 200, &job_of(25_000)).await;
    Mock::given(method("GET"))
        .and(path(RESULTS))
        .respond_with(move |request: &Request| {
            let offset = request
                .url
                .query_pairs()
                .find(|(key, _)| key == "offset")
                .map(|(_, value)| value.into_owned())
                .unwrap();
            if offset == "0" {
                paged(25_000)(request)
            } else {
                ResponseTemplate::new(504)
            }
        })
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 10_000);
    assert!(rows.truncated);
    assert!(!rows.partial);
    // the cut page is not asked again
    let pages = stand
        .seen()
        .await
        .into_iter()
        .filter(|seen| seen.path == RESULTS)
        .count();
    assert_eq!(pages, 2);
}

// --- failures ---------------------------------------------------------------

/// A vendor body that quotes a secret and a search, which must never be shown.
fn vendor_body() -> serde_json::Value {
    serde_json::json!({"messages": [{
        "type": "ERROR",
        "text": format!("token {SECRET} may not run index=win | where user=\"ceo\""),
    }]})
}

#[tokio::test]
async fn a_refused_token_is_an_authentication_error_with_fixed_text() {
    let stand = Stand::new().await;
    stand.mount("POST", JOBS, 401, &vendor_body()).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Splunk refused the backtest's token for soc with HTTP 401"
    );
    let shown = format!("{error:?} {error}");
    for leak in [SECRET, "ceo", "index=win"] {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
    // a static token has no new one to try
    assert_eq!(stand.seen().await.len(), 1);
}

#[tokio::test]
async fn a_forbidden_answer_is_a_refused_credential_with_fixed_text_and_no_vendor_text() {
    let stand = Stand::new().await;
    stand.mount("POST", JOBS, 403, &vendor_body()).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    // the role lacks a capability: the credential is refused (`unreachable`),
    // not a rate or a gateway
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Splunk refused the backtest's token for soc with HTTP 403"
    );
    let shown = format!("{error:?}");
    for leak in [SECRET, "ceo", "index=win"] {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
    assert_eq!(stand.seen().await.len(), 1);
}

#[tokio::test]
async fn a_401_while_polling_is_an_authentication_error_too() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    stand.mount("GET", JOB, 401, &vendor_body()).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Authentication { .. }));
}

#[tokio::test]
async fn a_bad_search_is_refused_not_inconclusive() {
    let stand = Stand::new().await;
    stand.mount("POST", JOBS, 400, &vendor_body()).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "Splunk refused the backtest's search with HTTP 400 on soc"
    );
}

#[tokio::test]
async fn an_unset_token_is_a_missing_credential_before_any_request() {
    let stand = Stand::new().await;
    let setup: opentide_core::json::Object = toml::from_str(SETUP).unwrap();
    let env = Environment::default();
    let tenant = Tenant::from_setup(
        "splunk",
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
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand.backtester().rows(cx, &request).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::MissingCredential { ref key, .. } if key == "token"),
        "{error:?}"
    );
    assert_eq!(stand.seen().await, vec![]);
}

#[tokio::test]
async fn a_5xx_is_inconclusive_with_its_status_and_fixed_text() {
    let stand = Stand::new().await;
    stand.mount("POST", JOBS, 500, &vendor_body()).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    match &error {
        ConnectorError::Inconclusive {
            status,
            message,
            detail,
            ..
        } => {
            assert_eq!(*status, 500);
            assert_eq!(
                message,
                "Splunk answered HTTP 500 to the backtest's search on soc"
            );
            assert_eq!(*detail, None);
        }
        other => panic!("{other:?}"),
    }
    assert!(!format!("{error:?}").contains(SECRET));
}

#[tokio::test]
async fn a_rate_limit_that_persists_is_inconclusive_429() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
}

#[tokio::test]
async fn a_quota_503_is_sent_again_after_the_wait_and_then_read() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(503).insert_header("Retry-After", "1"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.job(&fixture("job_done"), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let started = Instant::now();
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(
        started.elapsed() >= Duration::from_secs(1),
        "{:?}",
        started.elapsed()
    );
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.posts().await.len(), 2);
}

#[tokio::test]
async fn a_status_200_that_is_not_json_is_refused() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(200).set_body_string("<html>sign in</html>"))
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Splunk answered the backtest's search on soc with no result"
    );
}

#[tokio::test]
async fn a_cancelled_run_sends_nothing() {
    let stand = Stand::new().await;
    stand.cancel.cancel();
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert_eq!(stand.seen().await, vec![]);
}

// --- the pace -------------------------------------------------------------

#[tokio::test]
async fn every_resend_takes_a_place_in_the_window() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(JOBS))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .mount(&stand.server)
        .await;
    // one request per 400 ms: the first send and its two resends take 800 ms
    let backtester = stand
        .backtester()
        .paced(splunk::Pace::new(1, Duration::from_millis(400), 2));
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let started = Instant::now();
    let error = backtester.rows(stand.cx(), &request).await.unwrap_err();
    assert!(matches!(
        error,
        ConnectorError::Inconclusive { status: 429, .. }
    ));
    assert_eq!(stand.posts().await.len(), 3);
    assert!(
        started.elapsed() >= Duration::from_millis(800),
        "{:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn requests_within_the_window_do_not_wait() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    let backtester = stand
        .backtester()
        .paced(splunk::Pace::new(20, Duration::from_secs(30), 2));
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let started = Instant::now();
    backtester.rows(stand.cx(), &request).await.unwrap();
    assert!(started.elapsed() < Duration::from_secs(5));
}

#[tokio::test]
async fn jobs_in_flight_are_bounded_by_the_slots() {
    let stand = Stand::new().await;
    stand
        .mount("POST", JOBS, 201, &fixture("job_created"))
        .await;
    Mock::given(method("GET"))
        .and(path(JOB))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("job_empty"))
                .set_delay(Duration::from_millis(500)),
        )
        .mount(&stand.server)
        .await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let one = stand
        .backtester()
        .paced(splunk::Pace::new(200, Duration::from_secs(30), 1));
    let started = Instant::now();
    let (a, b) = tokio::join!(
        one.rows(stand.cx(), &request),
        one.rows(stand.cx(), &request)
    );
    a.unwrap();
    b.unwrap();
    assert!(
        started.elapsed() >= Duration::from_millis(1000),
        "{:?}",
        started.elapsed()
    );

    let two = stand
        .backtester()
        .paced(splunk::Pace::new(200, Duration::from_secs(30), 2));
    let started = Instant::now();
    let (a, b) = tokio::join!(
        two.rows(stand.cx(), &request),
        two.rows(stand.cx(), &request)
    );
    a.unwrap();
    b.unwrap();
    assert!(
        started.elapsed() < Duration::from_millis(950),
        "{:?}",
        started.elapsed()
    );
}

// --- text the backtest will not send ----------------------------------------

#[tokio::test]
async fn a_text_that_does_not_parse_or_writes_is_refused_and_nothing_is_sent() {
    let refused =
        |reason: &str| format!("the backtest will not send the rule's search on soc: {reason}");
    for (text, reason) in [
        (
            "index=win \"unterminated",
            "it does not parse or holds no search",
        ),
        (
            "index=win [ search index=b",
            "it does not parse or holds no search",
        ),
        ("", "it does not parse or holds no search"),
        (
            "index=win | outputlookup users.csv",
            "it has the command outputlookup, which writes",
        ),
        (
            "index=win [ search index=b | collect index=summary ]",
            "it has the command collect, which writes",
        ),
        (
            "index=win | sendalert notable",
            "it has the command sendalert, which writes",
        ),
        (
            "index=win | delete",
            "it has the command delete, which writes",
        ),
    ] {
        let stand = Stand::new().await;
        let request = RowsRequest {
            text: text.into(),
            ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
        };
        let error = stand
            .backtester()
            .rows(stand.cx(), &request)
            .await
            .unwrap_err();
        assert_eq!(error.to_string(), refused(reason), "{text:?}");
        assert!(matches!(error, ConnectorError::Refused { .. }));
        assert_eq!(stand.seen().await, vec![], "{text:?}");
    }
}

#[tokio::test]
async fn a_column_the_search_cannot_name_is_refused_and_nothing_is_sent() {
    for column in ["", "user*", "-user", "+user", "us\ner"] {
        let stand = Stand::new().await;
        let request = RowsRequest {
            columns: vec![column.into()],
            ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
        };
        let error = stand
            .backtester()
            .rows(stand.cx(), &request)
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "the backtest will not send the rule's search on soc: a column name cannot be written into a search",
            "{column:?}"
        );
        assert_eq!(stand.seen().await, vec![], "{column:?}");
    }
}

// --- the sources ------------------------------------------------------------

fn source_request(language: LanguageId, query: &str) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language,
        filter: SourceFilter::new(["win"], query),
        span: span("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
    }
}

#[tokio::test]
async fn the_source_count_is_the_count_field_of_the_rules_count_search() {
    let stand = Stand::new().await;
    stand.job(&job_of(1), &fixture("source_count")).await;
    let counted = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(LanguageId::Spl, "index=win | stats count"),
        )
        .await
        .unwrap();
    assert_eq!(
        counted,
        SourceEvents {
            events: 1_840_233,
            partial: false
        }
    );
    let posts = stand.posts().await;
    // the count search is sent as it is: nothing is appended to it
    assert_eq!(
        form(&posts[0])[..4],
        pairs(&[
            ("search", "search index=win | stats count"),
            ("exec_mode", "normal"),
            ("earliest_time", "1796119200.000"),
            ("latest_time", "1796122800.000"),
        ])[..]
    );
}

#[tokio::test]
async fn a_count_per_source_is_summed_and_a_group_column_is_never_added_in() {
    let stand = Stand::new().await;
    stand.job(&job_of(2), &fixture("sources_counted")).await;
    let request = source_request(
        LanguageId::Spl,
        "index=win OR index=linux | stats count by index",
    );
    let counted = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(counted.events, 1_840_233);

    let stand = Stand::new().await;
    stand
        .job(&job_of(2), &fixture("source_count_grouped"))
        .await;
    let counted = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    // 7 + 11: the `count` field, not the EventCode beside it
    assert_eq!(counted.events, 18);
}

#[tokio::test]
async fn a_source_count_with_no_count_field_is_refused_not_guessed() {
    let stand = Stand::new().await;
    stand
        .job(&job_of(1), &fixture("source_count_unreadable"))
        .await;
    let error = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(LanguageId::Spl, "index=win | stats count"),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Splunk answered the backtest's search on soc with a row that cannot be read"
    );
}

#[tokio::test]
async fn a_source_count_that_was_cut_or_warned_is_partial() {
    for entry in ["job_finalized", "job_warned"] {
        let stand = Stand::new().await;
        stand.job(&fixture(entry), &fixture("source_count")).await;
        let counted = stand
            .backtester()
            .source_events(
                stand.cx(),
                &source_request(LanguageId::Spl, "index=win | stats count"),
            )
            .await
            .unwrap();
        assert_eq!(counted.events, 1_840_233, "{entry}");
        assert!(counted.partial, "{entry}");
    }
}

#[tokio::test]
async fn a_source_count_in_another_language_or_with_no_query_is_refused() {
    for (language, query) in [
        (LanguageId::Kql, "T | count"),
        (LanguageId::Spl, ""),
        (LanguageId::Spl, "   "),
    ] {
        let stand = Stand::new().await;
        let error = stand
            .backtester()
            .source_events(stand.cx(), &source_request(language, query))
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "the backtest has no SPL count query for the sources on soc"
        );
        assert_eq!(stand.seen().await, vec![]);
    }
}

#[tokio::test]
async fn a_count_search_that_writes_is_refused() {
    let stand = Stand::new().await;
    let error = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(LanguageId::Spl, "index=win | collect index=x"),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest will not send the rule's search on soc: it has the command collect, which writes"
    );
    assert_eq!(stand.seen().await, vec![]);
}

// --- retention --------------------------------------------------------------

const DAY: u64 = 86_400;

#[tokio::test]
async fn retention_is_read_per_index_the_shortest_of_each_ones_servers() {
    let stand = Stand::new().await;
    stand.job(&job_of(6), &fixture("indexes")).await;
    let held = stand
        .backtester()
        .retention_by_index(stand.cx())
        .await
        .unwrap()
        .unwrap();
    // `main` on two servers keeps 90 and 180 days: 90; the disabled index and
    // the internal one are not listed
    let held: Vec<(String, Duration)> = held.into_iter().collect();
    assert_eq!(
        held,
        vec![
            ("main".to_owned(), Duration::from_secs(90 * DAY)),
            ("web".to_owned(), Duration::from_secs(30 * DAY)),
            ("win".to_owned(), Duration::from_secs(365 * DAY)),
        ]
    );
    let post = &stand.posts().await[0];
    assert_eq!(
        form(post)[0],
        (
            "search".to_owned(),
            "| rest /services/data/indexes splunk_server=* count=0\n| table title, frozenTimePeriodInSecs, disabled, isInternal"
                .to_owned()
        )
    );
}

#[tokio::test]
async fn the_trait_answers_the_shortest_retention_so_no_quiet_day_is_counted_without_data() {
    let stand = Stand::new().await;
    stand.job(&job_of(6), &fixture("indexes")).await;
    let kept = stand
        .backtester()
        .retention(stand.cx(), jiff::Timestamp::now(), &[])
        .await
        .unwrap();
    // 30 days (`web`), not the 90 of `main` or the 365 of `win`
    assert_eq!(kept, Some(Duration::from_secs(30 * DAY)));
}

#[tokio::test]
async fn a_partial_list_of_indexes_cannot_say() {
    let stand = Stand::new().await;
    stand.job(&job_of(1), &fixture("indexes_partial")).await;
    assert_eq!(
        stand
            .backtester()
            .retention(stand.cx(), jiff::Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
}

#[tokio::test]
async fn a_finalized_list_of_indexes_cannot_say() {
    let stand = Stand::new().await;
    stand
        .job(&fixture("job_finalized"), &fixture("indexes"))
        .await;
    assert_eq!(
        stand
            .backtester()
            .retention(stand.cx(), jiff::Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
}

#[tokio::test]
async fn no_enabled_index_cannot_say() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    assert_eq!(
        stand
            .backtester()
            .retention(stand.cx(), jiff::Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
}

#[tokio::test]
async fn a_retention_that_is_not_a_number_is_refused() {
    let stand = Stand::new().await;
    stand.job(&job_of(1), &fixture("indexes_unreadable")).await;
    let error = stand
        .backtester()
        .retention(stand.cx(), jiff::Timestamp::now(), &[])
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Splunk answered the backtest's search on soc with a row that cannot be read"
    );
}

// --- what it is ---------------------------------------------------------

#[tokio::test]
async fn there_is_no_native_backtest() {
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
        "Splunk has no native backtest to run on soc"
    );
    assert_eq!(stand.seen().await, vec![]);
}

#[test]
fn the_platform_hands_out_this_backtester_with_its_limits() {
    let splunk = opentide_connectors::splunk::Splunk::new();
    let limits = splunk.backtester().unwrap().limits();
    assert_eq!(limits.max_span, Duration::from_hours(720));
    assert_eq!(limits.max_rows, 500_000);
    assert_eq!(limits.native_chunk, None);
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, None);
}

#[tokio::test]
async fn a_whole_replay_sends_only_search_jobs_and_reads() {
    let rows = Stand::new().await;
    rows.job(&job_of(3), &fixture("rows")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    rows.backtester().rows(rows.cx(), &request).await.unwrap();
    let indexes = Stand::new().await;
    indexes.job(&job_of(6), &fixture("indexes")).await;
    indexes
        .backtester()
        .retention(indexes.cx(), jiff::Timestamp::now(), &[])
        .await
        .unwrap();
    let mut seen = rows.seen().await;
    seen.extend(indexes.seen().await);
    assert_eq!(seen.len(), 6);
    for seen in seen {
        let forbidden = [
            "saved/searches",
            "fired_alerts",
            "notable_update",
            "receivers",
            "data/inputs",
            "storage/collections",
            "/control",
        ];
        assert!(
            forbidden.iter().all(|name| !seen.path.contains(name)),
            "{seen:?}"
        );
        // every path is under the jobs, and the one POST creates a job
        assert!(seen.path.starts_with(JOBS), "{seen:?}");
        assert!(
            seen.method == "GET" || (seen.method == "POST" && seen.path == JOBS),
            "{seen:?}"
        );
    }
}

#[tokio::test]
async fn a_zero_wait_asks_the_server_for_a_second_not_for_no_limit() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    stand
        .backtester()
        .waiting(Duration::ZERO)
        .rows(stand.cx(), &request)
        .await
        .unwrap();
    let sent = form(&stand.posts().await[0]);
    let max_time = &sent.iter().find(|(key, _)| key == "max_time").unwrap().1;
    assert_eq!(max_time, "1");
}

#[tokio::test]
async fn a_row_with_no_time_is_read_inside_the_last_bin_of_the_span() {
    let stand = Stand::new().await;
    stand.job(&job_of(4), &fixture("bins")).await;
    let request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z");
    stand.backtester().bins(stand.cx(), &request).await.unwrap();
    let search = form(&stand.posts().await[0])[0].1.clone();
    // the literal is the last second of [10:00, 10:15): the bin of 10:10
    assert!(
        search.contains("| eval opentide_at = coalesce(_time, 1796120099.000)\n"),
        "{search}"
    );
    assert!(!search.contains("now()"), "{search}");
    let literal = 1_796_120_099_i64;
    assert_eq!(literal / 300 * 300, 1_796_119_800); // the bin of 10:10
    assert!(literal < 1_796_120_100); // before the end of the span
    // a span shorter than a second keeps the literal inside it
    let short = rows_request("2026-12-01T10:00:00Z", "2026-12-01T10:00:00.5Z");
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    stand.backtester().rows(stand.cx(), &short).await.unwrap();
    let search = form(&stand.posts().await[0])[0].1.clone();
    assert!(
        search.contains("coalesce(_time, 1796119200.000)"),
        "{search}"
    );
}

#[tokio::test]
async fn a_rule_naming_its_indexes_is_read_on_exactly_those_internal_ones_included() {
    let named = |names: &[&str]| -> Vec<String> { names.iter().map(|n| (*n).to_owned()).collect() };
    let cases: [(Vec<String>, Option<u64>); 7] = [
        // `main` keeps 90 days on its shortest server
        (named(&["main"]), Some(90 * DAY)),
        (named(&["main", "web"]), Some(30 * DAY)),
        // an internal index named by the rule is read
        (named(&["_internal"]), Some(30 * DAY)),
        (named(&["main", "win", "_internal"]), Some(30 * DAY)),
        // a disabled index, an unlisted one, and one unlisted among listed
        // ones: every enabled non-internal index, the conservative answer
        (named(&["old"]), Some(30 * DAY)),
        (named(&["nowhere"]), Some(30 * DAY)),
        (named(&["main", "nowhere"]), Some(30 * DAY)),
    ];
    for (indexes, expected) in cases {
        let stand = Stand::new().await;
        stand.job(&job_of(6), &fixture("indexes")).await;
        let held = stand
            .backtester()
            .retention_for(stand.cx(), &indexes)
            .await
            .unwrap();
        assert_eq!(held, expected.map(Duration::from_secs), "{indexes:?}");
    }
    // none named: every enabled non-internal index, the shortest
    let stand = Stand::new().await;
    stand.job(&job_of(6), &fixture("indexes")).await;
    let held = stand
        .backtester()
        .retention_for(stand.cx(), &[])
        .await
        .unwrap();
    assert_eq!(held, Some(Duration::from_secs(30 * DAY)));
    // `win` alone is the longest of them
    let stand = Stand::new().await;
    stand.job(&job_of(6), &fixture("indexes")).await;
    let held = stand
        .backtester()
        .retention_for(stand.cx(), &named(&["win"]))
        .await
        .unwrap();
    assert_eq!(held, Some(Duration::from_secs(365 * DAY)));
}

/// The trait's `retention` answers for the indexes the rule reads: a rule that
/// reads only a long-retention index is not held to a short one's.
#[tokio::test]
async fn the_backtesters_retention_is_the_shortest_over_the_rules_own_indexes() {
    use opentide_connectors::backtest::Backtester;
    let named = |names: &[&str]| -> Vec<String> { names.iter().map(|n| (*n).to_owned()).collect() };
    // (what the rule reads, the retention asked of the tenant)
    // The fixture: `main` 90 days (and 180 on another server), `web` 30, `win` 365,
    // `old` 730 but disabled, `_internal` 30. Every enabled non-internal index: 30.
    let cases: [(Vec<String>, u64); 16] = [
        // `win` keeps a year, the longest of them: the rule is not held to `web`'s 30 days
        (named(&["win"]), 365 * DAY),
        // the shortest over the servers that hold it
        (named(&["main"]), 90 * DAY),
        (named(&["main", "win"]), 90 * DAY),
        (named(&["main", "web"]), 30 * DAY),
        // a pattern that matches: the shortest over the indexes it fits
        (named(&["wi*"]), 365 * DAY),
        (named(&["ma*"]), 90 * DAY),
        (named(&["w*"]), 30 * DAY),
        (named(&["*in"]), 90 * DAY),
        (named(&["m*n"]), 90 * DAY),
        // a pattern that matches none: every enabled index
        (named(&["zz*"]), 30 * DAY),
        // a name in another case is the same index (Splunk's are lowercase)
        (named(&["WIN"]), 365 * DAY),
        (named(&["Wi*"]), 365 * DAY),
        // no index named: every enabled index
        (named(&[]), 30 * DAY),
        // a disabled index, an unlisted one, and one unlisted among listed: every enabled index
        (named(&["old"]), 30 * DAY),
        (named(&["nowhere"]), 30 * DAY),
        (named(&["win", "nowhere"]), 30 * DAY),
    ];
    for (sources, expected) in cases {
        let stand = Stand::new().await;
        stand.job(&job_of(6), &fixture("indexes")).await;
        let backtester = stand.backtester();
        let held = backtester
            .retention(stand.cx(), jiff::Timestamp::now(), &sources)
            .await
            .unwrap();
        assert_eq!(held, Some(Duration::from_secs(expected)), "{sources:?}");
    }
}

#[test]
fn splunk_says_its_retention_depends_on_the_sources() {
    use opentide_connectors::backtest::Backtester;
    assert!(SplunkBacktest::new().retention_reads_sources());
}

#[tokio::test]
async fn a_period_of_zero_or_less_is_unknown_for_that_index_not_a_retention_of_nothing() {
    let stand = Stand::new().await;
    stand.job(&job_of(3), &fixture("indexes_unbounded")).await;
    let held = stand
        .backtester()
        .retention_by_index(stand.cx())
        .await
        .unwrap()
        .unwrap();
    // `zero` and `negative` are left out
    assert_eq!(
        held.into_iter().collect::<Vec<_>>(),
        vec![("kept".to_owned(), Duration::from_secs(10 * DAY))]
    );
    let stand = Stand::new().await;
    stand.job(&job_of(3), &fixture("indexes_unbounded")).await;
    let one = stand
        .backtester()
        .retention_for(stand.cx(), &["zero".to_owned()])
        .await
        .unwrap();
    // `zero` has no period: every enabled index, here `kept`'s ten days
    assert_eq!(one, Some(Duration::from_secs(10 * DAY)));
    // all of them unknown: cannot say
    let stand = Stand::new().await;
    stand
        .job(&job_of(1), &fixture("indexes_all_unbounded"))
        .await;
    assert_eq!(
        stand
            .backtester()
            .retention(stand.cx(), jiff::Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
}

#[tokio::test]
async fn no_index_named_is_the_shortest_enabled_non_internal_one_whatever_a_disabled_or_internal_one_keeps()
 {
    let mut answer = fixture("indexes");
    let row = |title: &str, days: u64, disabled: &str, internal: &str| {
        serde_json::json!({
            "title": title,
            "frozenTimePeriodInSecs": (days * DAY).to_string(),
            "disabled": disabled,
            "isInternal": internal,
        })
    };
    answer["results"] = serde_json::json!([
        row("kept", 20, "0", "0"),
        row("longer", 40, "0", "0"),
        // shorter than every enabled index, and neither one counts
        row("retired", 1, "1", "0"),
        row("_audit", 2, "0", "1"),
        row("_retired_audit", 3, "1", "1"),
    ]);
    let stand = Stand::new().await;
    stand.job(&job_of(5), &answer).await;
    let held = stand
        .backtester()
        .retention_for(stand.cx(), &[])
        .await
        .unwrap();
    assert_eq!(held, Some(Duration::from_secs(20 * DAY)));
}

// --- macros, expanded through the tenant --------------------------------

/// The v2 parser, which the live check calls and Splunk 10.6 keeps (#4015).
const PARSER: &str = "/servicesNS/nobody/search/search/v2/parser";
/// The v1 parser, which Splunk 10.6 answers HTTP 405 and a tenant before 9.0.2
/// has alone.
const PARSER_V1: &str = "/servicesNS/nobody/search/search/parser";

/// The parser's answer: the events search, macros expanded.
fn expansion(events: &str) -> serde_json::Value {
    serde_json::json!({"eventsSearch": events, "reportsSearch": "", "commands": [{"command": "search"}]})
}

fn macro_request(text: &str) -> RowsRequest {
    RowsRequest {
        text: text.into(),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    }
}

#[tokio::test]
async fn a_macro_that_expands_to_a_writer_is_refused_and_no_job_is_created() {
    let stand = Stand::new().await;
    stand
        .mount(
            "POST",
            PARSER,
            200,
            &expansion("search index=a | outputlookup x.csv"),
        )
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &macro_request("index=a `exfiltrate(1)`"))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest will not send the rule's search on soc: it has the command outputlookup, which writes"
    );
    assert!(matches!(error, ConnectorError::Refused { .. }));
    // the parser was asked, nothing else: by POST to the v2 route, the
    // search in the form (Splunk 10.6 answers the v1 route's GET with 405)
    let seen = stand.seen().await;
    assert_eq!(seen.len(), 1);
    assert_eq!(
        (seen[0].method.as_str(), seen[0].path.as_str()),
        ("POST", PARSER)
    );
    assert_eq!(seen[0].query, "", "the search is the form's, not the URL's");
    let asked = form(&stand.parser_calls().await[0]);
    assert_eq!(
        asked,
        [
            ("q".to_owned(), "search index=a `exfiltrate(1)`".to_owned()),
            ("parse_only".to_owned(), "t".to_owned()),
            ("output_mode".to_owned(), "json".to_owned()),
        ]
    );
}

#[tokio::test]
async fn a_macro_expanding_to_a_rest_that_is_not_a_get_is_refused() {
    let stand = Stand::new().await;
    stand
        .mount(
            "POST",
            PARSER,
            200,
            &expansion("| rest /services/x method=post"),
        )
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &macro_request("`m`"))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest will not send the rule's search on soc: its rest command is not a GET"
    );
    assert_eq!(stand.posts().await.len(), 0);
}

#[tokio::test]
async fn a_writer_in_the_commands_the_parser_lists_is_refused_too() {
    let stand = Stand::new().await;
    let mut answer = expansion("search index=a");
    answer["commands"] = serde_json::json!([{"command": "search"}, {"command": "SendAlert"}]);
    stand.mount("POST", PARSER, 200, &answer).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &macro_request("index=a `m`"))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the backtest will not send the rule's search on soc: it has the command sendalert, which writes"
    );
    assert_eq!(stand.posts().await.len(), 0);
}

#[tokio::test]
async fn a_clean_macro_is_sent_as_written_for_the_server_to_expand() {
    let stand = Stand::new().await;
    stand
        .mount(
            "POST",
            PARSER,
            200,
            &expansion("search index=win EventCode=4625"),
        )
        .await;
    stand.job(&fixture("job_done"), &fixture("rows")).await;
    let rows = stand
        .backtester()
        .rows(
            stand.cx(),
            &macro_request("index=win `windows_failed_logons`"),
        )
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 3);
    let search = form(&stand.posts().await[0])[0].1.clone();
    assert!(
        search.starts_with("search index=win `windows_failed_logons`\n| eval"),
        "{search}"
    );
    // the parser is asked once, with the rule's text
    let asked: Vec<_> = stand
        .seen()
        .await
        .into_iter()
        .filter(|seen| seen.path == PARSER)
        .collect();
    assert_eq!(asked.len(), 1);
}

#[tokio::test]
async fn a_text_without_a_macro_never_asks_the_parser() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_done"), &fixture("rows")).await;
    stand
        .backtester()
        .rows(stand.cx(), &macro_request("index=win"))
        .await
        .unwrap();
    assert!(stand.seen().await.iter().all(|seen| seen.path != PARSER));
}

#[tokio::test]
async fn a_nested_macro_is_expanded_again_and_a_writer_at_the_second_level_is_refused() {
    // the first expansion still holds a macro; the second is clean or not
    for (second, writes) in [
        ("search index=win", false),
        ("search index=win | collect index=x", true),
    ] {
        let stand = Stand::new().await;
        Mock::given(method("POST"))
            .and(path(PARSER))
            .respond_with(move |request: &Request| {
                let q = form(request)
                    .into_iter()
                    .find(|(key, _)| key == "q")
                    .unwrap()
                    .1;
                if q.contains("`outer`") {
                    ResponseTemplate::new(200).set_body_json(expansion("search index=win `inner`"))
                } else {
                    ResponseTemplate::new(200).set_body_json(expansion(second))
                }
            })
            .mount(&stand.server)
            .await;
        stand.job(&fixture("job_done"), &fixture("rows")).await;
        let result = stand
            .backtester()
            .rows(stand.cx(), &macro_request("`outer`"))
            .await;
        let asked = stand
            .seen()
            .await
            .into_iter()
            .filter(|seen| seen.path == PARSER)
            .count();
        assert_eq!(asked, 2, "{second}");
        if writes {
            assert_eq!(
                result.unwrap_err().to_string(),
                "the backtest will not send the rule's search on soc: it has the command collect, which writes"
            );
            assert_eq!(stand.posts().await.len(), 0);
        } else {
            assert_eq!(result.unwrap().observations.len(), 3);
        }
    }
}

#[tokio::test]
async fn a_macro_still_there_after_eight_expansions_is_refused_naming_it() {
    let stand = Stand::new().await;
    let calls = std::sync::atomic::AtomicUsize::new(0);
    Mock::given(method("POST"))
        .and(path(PARSER))
        .respond_with(move |_: &Request| {
            // every answer holds a new macro
            let n = calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1;
            ResponseTemplate::new(200).set_body_json(expansion(&format!("search index=win `m{n}`")))
        })
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &macro_request("`m0`"))
        .await
        .unwrap_err();
    assert!(
        error
            .to_string()
            .starts_with("the backtest will not send the rule's search on soc: its macro m8 "),
        "{error}"
    );
    assert!(
        error
            .to_string()
            .ends_with("cannot be expanded through the tenant")
    );
    let asked = stand.seen().await.len();
    assert_eq!(asked, 8);
    assert_eq!(stand.posts().await.len(), 0);
}

#[tokio::test]
async fn a_parser_that_fails_or_expands_nothing_refuses_the_text_naming_the_macro() {
    let refused = "the backtest will not send the rule's search on soc: its macro get_notable_index cannot be expanded through the tenant";
    let bad_request = serde_json::json!({"messages": [{"type": "FATAL", "text": format!("macro {SECRET} unknown")}]});
    let cases: Vec<(u16, serde_json::Value)> = vec![
        (400, bad_request.clone()),
        (404, bad_request),
        // no expansion at all
        (200, serde_json::json!({"commands": []})),
        (
            200,
            serde_json::json!({"eventsSearch": "", "reportsSearch": ""}),
        ),
        // the text it was given: nothing was expanded
        (200, expansion("search index=a `get_notable_index`")),
        // not JSON
        (200, serde_json::json!("sign in")),
    ];
    for (status, body) in cases {
        let stand = Stand::new().await;
        stand.mount("POST", PARSER, status, &body).await;
        let error = stand
            .backtester()
            .rows(stand.cx(), &macro_request("index=a `get_notable_index`"))
            .await
            .unwrap_err();
        assert_eq!(error.to_string(), refused, "{status} {body}");
        assert!(matches!(error, ConnectorError::Refused { .. }));
        let shown = format!("{error:?}");
        assert!(!shown.contains(SECRET), "{shown}");
        assert_eq!(stand.posts().await.len(), 0);
    }
}

#[tokio::test]
async fn a_parser_that_is_cut_refuses_the_text() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(PARSER))
        .respond_with(ResponseTemplate::new(504))
        .mount(&stand.server)
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &macro_request("index=a `m`"))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.seen().await.len(), 1);
}

#[tokio::test]
async fn a_parser_that_refuses_the_token_is_an_authentication_error() {
    let stand = Stand::new().await;
    stand.mount("POST", PARSER, 403, &vendor_body()).await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &macro_request("index=a `m`"))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
}

#[tokio::test]
async fn a_count_search_and_a_bins_request_with_a_macro_are_expanded_too() {
    let stand = Stand::new().await;
    stand
        .mount(
            "POST",
            PARSER,
            200,
            &expansion("search index=a | outputlookup x.csv"),
        )
        .await;
    let error = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(LanguageId::Spl, "index=win `m` | stats count"),
        )
        .await
        .unwrap_err();
    assert!(error.to_string().contains("outputlookup"), "{error}");
    let bins = BinsRequest {
        text: "index=win `m`".into(),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z")
    };
    let error = stand
        .backtester()
        .bins(stand.cx(), &bins)
        .await
        .unwrap_err();
    assert!(error.to_string().contains("outputlookup"), "{error}");
    assert_eq!(stand.posts().await.len(), 0);
}

/// Splunk 10.6 answers the v1 parser's GET with HTTP 405 (#4015): the macro is
/// expanded by the v2 route's POST, as the live check calls it, and the v1
/// route is never asked.
#[tokio::test]
async fn a_tenant_that_refuses_the_v1_parser_still_expands_a_macro() {
    let stand = Stand::new().await;
    stand
        .mount(
            "GET",
            PARSER_V1,
            405,
            &serde_json::json!({"messages": [{"type": "ERROR", "text": "Method Not Allowed"}]}),
        )
        .await;
    stand
        .mount(
            "POST",
            PARSER,
            200,
            &expansion("search index=win EventCode=4688"),
        )
        .await;
    stand.job(&fixture("job_done"), &fixture("rows")).await;
    let result = stand
        .backtester()
        .rows(stand.cx(), &macro_request("index=win `ps`"))
        .await
        .unwrap();
    assert_eq!(result.observations.len(), 3);
    let seen = stand.seen().await;
    assert!(seen.iter().all(|seen| seen.path != PARSER_V1), "{seen:?}");
    assert_eq!(stand.parser_calls().await.len(), 1);
    // the parser only vetted the text: the job is the rule's own
    assert_eq!(stand.posts().await.len(), 1);
}

/// A tenant without the v2 routes (before 9.0.2) answers the v2 parser 404:
/// the macro is expanded the v1 way, by GET.
#[tokio::test]
async fn a_tenant_without_the_v2_parser_is_asked_the_v1_way() {
    let stand = Stand::new().await;
    stand
        .mount(
            "POST",
            PARSER,
            404,
            &serde_json::json!({"messages": [{"type": "ERROR", "text": "Not Found"}]}),
        )
        .await;
    stand
        .mount(
            "GET",
            PARSER_V1,
            200,
            &expansion("search index=win | outputlookup x.csv"),
        )
        .await;
    let error = stand
        .backtester()
        .rows(stand.cx(), &macro_request("index=win `ps`"))
        .await
        .unwrap_err();
    assert!(error.to_string().contains("outputlookup"), "{error}");
    let seen = stand.seen().await;
    assert_eq!(
        seen.iter()
            .map(|seen| (seen.method.as_str(), seen.path.as_str()))
            .collect::<Vec<_>>(),
        [("POST", PARSER), ("GET", PARSER_V1)]
    );
    let v1 = &seen[1].query;
    assert!(
        v1.contains("parse_only=t") && v1.contains("output_mode=json"),
        "{v1}"
    );
}

// --- the run time -----------------------------------------------------------

/// The job's `runDuration` is the run time, of the jobs together when the span
/// was cut, and unknown when a job did not say.
#[tokio::test]
async fn the_run_time_is_the_jobs_run_duration() {
    let stand = Stand::new().await;
    stand.job(&fixture("job_empty"), &fixture("empty")).await;
    let days = RowsRequest {
        chunk_hint: Some(Duration::from_hours(24)),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z")
    };
    let rows = stand.backtester().rows(stand.cx(), &days).await.unwrap();
    assert_eq!(rows.run_time, Some(Duration::from_millis(1500)));

    let stand = Stand::new().await;
    stand.job(&fixture("job_done"), &fixture("bins")).await;
    let request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let bins = stand.backtester().bins(stand.cx(), &request).await.unwrap();
    assert_eq!(bins.run_time, Some(Duration::from_millis(2750)));

    let stand = Stand::new().await;
    stand.job(&fixture("job_warned"), &fixture("rows")).await;
    let hour = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &hour).await.unwrap();
    assert_eq!(rows.run_time, None);
}
