//! Datadog's backtester against a stand-in tenant (wiremock): the counts of
//! Logs Aggregate per bin and per group, the source count, the retention, the
//! lower bounds and every way a tenant answers badly (`specs/backtest.md`,
//! Platforms; issue 11i of epic #3632).
//!
//! The answers are `tests/fixtures/backtest/datadog/*.json`: `{synthetic,
//! status, body}`. Every one is `synthetic` (shaped from the vendor's
//! documentation, not recorded from a tenant), so Datadog's `backtest`
//! capability stays `no` until issue 18 records them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::sync::Arc;
use std::time::Duration;

use opentide_analysis::backtest::SourceFilter;
use opentide_compile::backtest::{Clock, Observation};
use opentide_connectors::backtest::datadog::{
    AGGREGATE_WAIT, DatadogBacktest, GROUP_LIMIT, MAX_ROWS, MAX_SPAN, MULTI_GROUP_LIMIT, Pace,
};
use opentide_connectors::backtest::exec;
use opentide_connectors::backtest::{
    Backtester, Bin, Bins, BinsRequest, Invocation, NativeRequest, Rows, RowsRequest, SourceRequest,
};
use opentide_connectors::connector::{TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::error::ConnectorError;
use opentide_connectors::{
    Environment, HttpClient, Platform, Tenant, backtest_connection, datadog,
};
use opentide_core::LanguageId;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_partial_json, header, method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

use shared::{Recorded, at, window as span};

const AGGREGATE: &str = "/api/v2/logs/analytics/aggregate";
const INDEXES: &str = "/api/v1/logs/config/indexes";
/// Text only the tenant's answers carry: it must never reach a result.
const VENDOR_WORDS: &str = "vendor-words-must-not-reach-a-result";
const QUERY: &str = "source:okta @evt.name:\"user.login\" status:error";

fn fixture(name: &str) -> (u16, Value) {
    shared::reply("datadog", name)
}

fn answer(name: &str) -> ResponseTemplate {
    let (status, body) = fixture(name);
    ResponseTemplate::new(status).set_body_json(body)
}

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    clock: Arc<Recorded>,
    backtest: DatadogBacktest,
}

impl Stand {
    async fn new() -> Self {
        Self::build(30, true, None, false).await
    }

    /// A tenant whose client gives up after `seconds`.
    async fn timed(seconds: u64) -> Self {
        Self::build(seconds, true, None, false).await
    }

    /// A tenant connected as the executor connects one: `backtest_connection`
    /// with a client that reads for [`exec::read_timeout`] of a tenant timeout of
    /// `seconds` and the backtester's own limits, so a request may wait
    /// [`Limits::request_timeout`].
    async fn through_backtest_connection(seconds: u64) -> Self {
        Self::build(seconds, true, None, true).await
    }

    /// A tenant whose keys are unset, in a command that sends nothing.
    async fn unset() -> Self {
        Self::build(30, false, None, false).await
    }

    /// A backtester holding at most `rows` points.
    async fn capped(rows: usize) -> Self {
        Self::build(30, true, Some(rows), false).await
    }

    async fn build(seconds: u64, keys_set: bool, cap: Option<usize>, through: bool) -> Self {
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
        let settings = opentide_connectors::HttpSettings {
            timeout: Duration::from_secs(seconds),
            ..datadog::http_defaults()
        };
        let (tenant, http) = if through {
            let (tenant, http, _) =
                backtest_connection("datadog", "datadog-eu", &setup, None, &env, &settings, None)
                    .unwrap();
            (tenant, http)
        } else {
            let tenant =
                Tenant::from_setup("datadog", "datadog-eu", &setup, &env, mode, &settings).unwrap();
            let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
            (tenant, http)
        };
        let clock = Arc::new(Recorded::default());
        let mut backtest = DatadogBacktest::new(clock.clone());
        if let Some(rows) = cap {
            backtest = backtest.capped(rows);
        }
        Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            clock,
            backtest,
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    async fn post(&self, name: &str) {
        Mock::given(method("POST"))
            .and(path(AGGREGATE))
            .respond_with(answer(name))
            .mount(&self.server)
            .await;
    }

    /// The answer `name` to the aggregate whose `filter.from` is `from`.
    async fn post_from(&self, from: &str, name: &str) {
        Mock::given(method("POST"))
            .and(path(AGGREGATE))
            .and(body_partial_json(json!({ "filter": { "from": from } })))
            .respond_with(answer(name))
            .with_priority(1)
            .mount(&self.server)
            .await;
    }

    async fn get_indexes(&self, name: &str) {
        Mock::given(method("GET"))
            .and(path(INDEXES))
            .respond_with(answer(name))
            .mount(&self.server)
            .await;
    }

    /// Every request the tenant took, `METHOD path`.
    async fn received(&self) -> Vec<String> {
        shared::received(&self.server).await
    }

    /// The bodies of the aggregates the tenant took, in order.
    async fn bodies(&self) -> Vec<Value> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .filter(|request| request.url.path() == AGGREGATE)
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }

    async fn bins(
        &self,
        request: &BinsRequest,
    ) -> Result<opentide_connectors::backtest::Bins, ConnectorError> {
        self.backtest.bins(self.cx(), request).await
    }

    async fn rows(
        &self,
        request: &RowsRequest,
    ) -> Result<opentide_connectors::backtest::Rows, ConnectorError> {
        self.backtest.rows(self.cx(), request).await
    }

    async fn events(
        &self,
        request: &SourceRequest,
    ) -> Result<opentide_connectors::backtest::SourceEvents, ConnectorError> {
        self.backtest.source_events(self.cx(), request).await
    }

    async fn retention(&self) -> Result<Option<Duration>, ConnectorError> {
        self.backtest
            .retention(self.cx(), jiff::Timestamp::now(), &[])
            .await
    }
}

fn bins_request(from: &str, to: &str) -> BinsRequest {
    BinsRequest {
        scope: Vec::new(),
        text: QUERY.into(),
        language: LanguageId::Datadog,
        span: span(from, to),
        columns: Vec::new(),
        chunk_hint: None,
        bin: Duration::from_mins(5),
        clock: Clock::Event,
    }
}

fn grouped(from: &str, to: &str) -> BinsRequest {
    BinsRequest {
        columns: vec!["@usr.name".into()],
        ..bins_request(from, to)
    }
}

fn rows_request(from: &str, to: &str, columns: &[&str]) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: QUERY.into(),
        language: LanguageId::Datadog,
        span: span(from, to),
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn source_request(count_query: &str, from: &str, to: &str) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Datadog,
        filter: SourceFilter::new(["okta"], count_query),
        span: span(from, to),
    }
}

fn bin(start: &str, count: u64, group: &[&str]) -> Bin {
    Bin {
        start: at(start),
        count,
        group: group.iter().map(|value| (*value).to_owned()).collect(),
    }
}

/// A fixed-text error: it names no vendor text and no secret.
fn assert_fixed(error: &ConnectorError) {
    let text = format!("{error} {error:?}");
    assert!(!text.contains(VENDOR_WORDS), "{text}");
    assert!(!text.contains("api-key"), "{text}");
    assert!(!text.contains("app-key"), "{text}");
}

// --- the request ---------------------------------------------------------

#[tokio::test]
async fn a_count_query_is_one_post_with_the_rules_text_untouched_and_the_window() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    let mut request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z");
    request.text = format!("  {QUERY}  ");
    stand.bins(&request).await.unwrap();
    assert_eq!(stand.received().await, [format!("POST {AGGREGATE}")]);
    assert_eq!(
        stand.bodies().await,
        [json!({
            "compute": [{ "aggregation": "count", "type": "timeseries", "interval": "5m" }],
            // The text as the rule sends it, spaces and all; `to` is the
            // last millisecond, so adjacent chunks share no instant.
            "filter": {
                "query": format!("  {QUERY}  "),
                "from": "2026-12-01T10:00:00.000Z",
                "to": "2026-12-01T10:14:59.999Z",
            },
            "options": { "timezone": "UTC" },
        })]
    );
}

#[tokio::test]
async fn the_keys_travel_in_their_headers_and_nowhere_else() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    let requests = stand.server.received_requests().await.unwrap();
    let request = &requests[0];
    assert_eq!(request.headers["dd-api-key"], "api-key");
    assert_eq!(request.headers["dd-application-key"], "app-key");
    assert_eq!(request.headers["content-type"], "application/json");
    assert_eq!(request.url.query(), None);
    assert!(
        !String::from_utf8_lossy(&request.body).contains("api-key"),
        "a key is in the body"
    );
}

#[tokio::test]
async fn a_group_by_column_is_a_facet_with_the_limit_of_one_facet() {
    let stand = Stand::new().await;
    stand.post("bins_grouped").await;
    stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(
        stand.bodies().await[0]["group_by"],
        json!([{
            "facet": "@usr.name",
            "limit": GROUP_LIMIT,
            "sort": { "aggregation": "count", "order": "desc", "type": "measure" },
        }])
    );
    assert_eq!(GROUP_LIMIT, 1_000);
}

#[tokio::test]
async fn several_facets_are_asked_for_one_hundred_values_each() {
    let stand = Stand::new().await;
    stand.post("rows_minutes").await;
    stand
        .rows(&rows_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:05:00Z",
            &["@usr.name", "host"],
        ))
        .await
        .unwrap();
    let body = &stand.bodies().await[0];
    assert_eq!(body["group_by"][0]["limit"], MULTI_GROUP_LIMIT);
    assert_eq!(body["group_by"][1]["limit"], MULTI_GROUP_LIMIT);
    assert_eq!(body["group_by"][1]["facet"], "host");
    assert_eq!(MULTI_GROUP_LIMIT, 100);
}

#[tokio::test]
async fn the_interval_is_the_bin_in_the_largest_whole_unit() {
    let cases = [
        (Duration::from_mins(5), "5m"),
        (Duration::from_mins(90), "90m"),
        (Duration::from_hours(1), "1h"),
        (Duration::from_hours(36), "36h"),
        (Duration::from_hours(24), "1d"),
        (Duration::from_secs(90), "90s"),
        (Duration::from_secs(61), "61s"),
    ];
    for (bin, interval) in cases {
        let stand = Stand::new().await;
        stand.post("bins_ungrouped").await;
        let request = BinsRequest {
            bin,
            ..bins_request("2026-12-01T00:00:00Z", "2026-12-01T01:00:00Z")
        };
        stand.bins(&request).await.unwrap();
        assert_eq!(
            stand.bodies().await[0]["compute"][0]["interval"],
            interval,
            "{bin:?}"
        );
    }
}

#[tokio::test]
async fn a_bin_of_zero_or_of_fractions_of_a_second_is_refused_and_nothing_is_sent() {
    for bin in [Duration::ZERO, Duration::from_millis(1_500)] {
        let stand = Stand::new().await;
        let request = BinsRequest {
            bin,
            ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z")
        };
        let error = stand.bins(&request).await.unwrap_err();
        assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
        assert_eq!(stand.received().await, Vec::<String>::new());
    }
}

#[tokio::test]
async fn the_ingestion_clock_is_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    let request = BinsRequest {
        clock: Clock::Ingest,
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z")
    };
    let error = stand.bins(&request).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    let rows = RowsRequest {
        clock: Clock::Ingest,
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z", &[])
    };
    let error = stand.rows(&rows).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

// --- the counts ----------------------------------------------------------

#[tokio::test]
async fn a_count_query_answers_the_counts_by_bin_and_leaves_out_the_empty_ones() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T10:00:00Z", 3, &[]),
            bin("2026-12-01T10:10:00Z", 7, &[]),
        ]
    );
    assert!(!bins.truncated && !bins.partial);
}

#[tokio::test]
async fn two_groups_are_two_series_in_time_order() {
    let stand = Stand::new().await;
    stand.post("bins_grouped").await;
    let bins = stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T10:00:00Z", 5, &["alice"]),
            bin("2026-12-01T10:05:00Z", 6, &["alice"]),
            bin("2026-12-01T10:05:00Z", 2, &["bob"]),
        ]
    );
    assert!(!bins.truncated && !bins.partial);
}

#[tokio::test]
async fn a_time_in_milliseconds_a_whole_float_and_a_null_value_are_read() {
    let stand = Stand::new().await;
    stand.post("bins_epoch_millis").await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    // The null had no events: it is not a bin, and not an error.
    assert_eq!(bins.bins, [bin("2026-12-01T10:00:00Z", 4, &[])]);
    assert!(!bins.partial);
}

#[tokio::test]
async fn the_cursor_is_followed_and_the_pages_are_joined() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .and(body_partial_json(
            json!({ "page": { "cursor": "cursor-2" } }),
        ))
        .respond_with(answer("bins_page_2"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.post("bins_page_1").await;
    let bins = stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T10:00:00Z", 5, &["alice"]),
            bin("2026-12-01T10:00:00Z", 9, &["bob"]),
        ]
    );
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 2);
    assert_eq!(bodies[0].get("page"), None);
    assert_eq!(bodies[1]["page"], json!({ "cursor": "cursor-2" }));
    // Two pages, far under the page cap: the count is whole.
    assert!(!bins.truncated && !bins.partial);
}

/// A chunk reads at most a thousand pages (`MAX_PAGES`): the last one that still
/// names a cursor makes the bins `truncated`, and no page after it is asked for.
#[tokio::test]
async fn a_chunk_stops_at_the_page_cap_and_is_truncated() {
    let stand = Stand::new().await;
    // Every page names the next.
    stand.post("bins_page_1").await;
    let bins = stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(stand.bodies().await.len(), 1_000);
    assert!(bins.truncated);
    assert!(!bins.partial);
}

#[tokio::test]
async fn a_row_is_a_minute_of_a_group_with_the_columns_in_order() {
    let stand = Stand::new().await;
    stand.post("rows_minutes").await;
    let rows = stand
        .rows(&rows_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:05:00Z",
            &["@usr.name", "host"],
        ))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [
            Observation::new(at("2026-12-01T10:00:00Z")).with_group(["alice", "web-1"]),
            // A group with no host: its value is empty, not missing.
            Observation::new(at("2026-12-01T10:01:00Z")).with_group(["bob", ""]),
            Observation::new(at("2026-12-01T10:02:00Z")).with_group(["alice", "web-1"]),
        ]
    );
    assert!(!rows.truncated && !rows.partial);
    assert_eq!(
        stand.bodies().await[0]["compute"],
        json!([{ "aggregation": "count", "type": "timeseries", "interval": "1m" }])
    );
}

#[tokio::test]
async fn a_row_query_with_no_columns_has_no_facet() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    let rows = stand
        .rows(&rows_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
            &[],
        ))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert_eq!(rows.observations[0].group, Vec::<String>::new());
    assert_eq!(stand.bodies().await[0].get("group_by"), None);
}

#[tokio::test]
async fn the_count_is_read_by_its_name_not_by_position() {
    let stand = Stand::new().await;
    stand.post("bins_wrong_compute").await;
    let error = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_fixed(&error);
}

#[tokio::test]
async fn an_answer_that_cannot_be_read_is_refused_never_a_zero() {
    for name in ["bins_bad_time", "bins_not_an_answer"] {
        let stand = Stand::new().await;
        stand.post(name).await;
        let error = stand
            .bins(&bins_request(
                "2026-12-01T10:00:00Z",
                "2026-12-01T10:15:00Z",
            ))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. }),
            "{name}: {error:?}"
        );
        assert_fixed(&error);
        assert_eq!(stand.received().await.len(), 1, "{name} was sent again");
    }
}

// --- windows -------------------------------------------------------------

#[tokio::test]
async fn a_long_span_is_cut_at_the_multiples_of_the_chunk_since_the_epoch() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    // 2026-12-01 00:00Z is a multiple of seven days? It is not: the cuts are
    // at the epoch's multiples, so the first chunk is shorter.
    stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-20T00:00:00Z",
        ))
        .await
        .unwrap();
    let windows: Vec<(String, String)> = stand
        .bodies()
        .await
        .iter()
        .map(|body| {
            (
                body["filter"]["from"].as_str().unwrap().to_owned(),
                body["filter"]["to"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    // The epoch's weeks end on Thursdays, 00:00 UTC.
    assert_eq!(
        windows,
        [
            (
                "2026-12-01T10:00:00.000Z".to_owned(),
                "2026-12-02T23:59:59.999Z".to_owned()
            ),
            (
                "2026-12-03T00:00:00.000Z".to_owned(),
                "2026-12-09T23:59:59.999Z".to_owned()
            ),
            (
                "2026-12-10T00:00:00.000Z".to_owned(),
                "2026-12-16T23:59:59.999Z".to_owned()
            ),
            (
                "2026-12-17T00:00:00.000Z".to_owned(),
                "2026-12-19T23:59:59.999Z".to_owned()
            ),
        ]
    );
    assert_eq!(MAX_SPAN, Duration::from_hours(168));
}

#[tokio::test]
async fn a_span_of_exactly_one_chunk_is_one_query() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    // 2026-12-03 00:00Z to 2026-12-10 00:00Z: one chunk of seven days.
    stand
        .bins(&bins_request(
            "2026-12-03T00:00:00Z",
            "2026-12-10T00:00:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(stand.bodies().await.len(), 1);
}

#[tokio::test]
async fn a_chunk_hint_is_rounded_down_to_a_whole_number_of_bins() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    let request = BinsRequest {
        chunk_hint: Some(Duration::from_mins(7)),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z")
    };
    stand.bins(&request).await.unwrap();
    let froms: Vec<String> = stand
        .bodies()
        .await
        .iter()
        .map(|body| body["filter"]["from"].as_str().unwrap().to_owned())
        .collect();
    // Seven minutes is one 5-minute bin; the chunks are at its multiples.
    assert_eq!(
        froms,
        [
            "2026-12-01T10:00:00.000Z",
            "2026-12-01T10:05:00.000Z",
            "2026-12-01T10:10:00.000Z"
        ]
    );
}

#[tokio::test]
async fn a_hint_shorter_than_a_bin_is_one_bin() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    let request = BinsRequest {
        chunk_hint: Some(Duration::from_mins(1)),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:10:00Z")
    };
    stand.bins(&request).await.unwrap();
    assert_eq!(stand.bodies().await.len(), 2);
}

#[tokio::test]
async fn adjacent_chunks_count_a_bucket_at_their_boundary_once() {
    let stand = Stand::new().await;
    stand
        .post_from("2026-12-01T10:00:00.000Z", "bins_edge_first")
        .await;
    stand
        .post_from("2026-12-01T10:10:00.000Z", "bins_edge_second")
        .await;
    let request = BinsRequest {
        chunk_hint: Some(Duration::from_mins(10)),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:20:00Z")
    };
    let bins = stand.bins(&request).await.unwrap();
    // The first chunk's 50 at 10:10 and the second's 99 at 10:20 are the
    // neighbours', which each chunk's own answer carries as a margin.
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T10:00:00Z", 1, &[]),
            bin("2026-12-01T10:05:00Z", 2, &[]),
            bin("2026-12-01T10:10:00Z", 4, &[]),
            bin("2026-12-01T10:15:00Z", 8, &[]),
        ]
    );
    assert!(!bins.partial && !bins.truncated);
    let bodies = stand.bodies().await;
    assert_eq!(bodies[0]["filter"]["to"], "2026-12-01T10:09:59.999Z");
    assert_eq!(bodies[1]["filter"]["from"], "2026-12-01T10:10:00.000Z");
}

#[tokio::test]
async fn a_bucket_that_begins_before_the_window_is_dropped_and_says_partial() {
    let stand = Stand::new().await;
    stand.post("bins_before_start").await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:10:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(bins.bins, [bin("2026-12-01T10:00:00Z", 1, &[])]);
    assert!(bins.partial);
    assert!(!bins.truncated);
}

// --- caps and lower bounds ----------------------------------------------

#[tokio::test]
async fn more_points_than_the_cap_are_cut_and_truncated() {
    // Two groups in one chunk have three points; a cap of two keeps the
    // first two in time order and says so.
    let stand = Stand::capped(2).await;
    stand.post("bins_grouped").await;
    let bins = stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 2);
    assert!(bins.truncated);
    assert!(!bins.partial);
}

#[tokio::test]
async fn exactly_the_cap_is_not_truncated() {
    let stand = Stand::capped(3).await;
    stand.post("bins_grouped").await;
    let bins = stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 3);
    assert!(!bins.truncated);
}

#[tokio::test]
async fn the_cap_holds_across_chunks_and_stops_reading() {
    let stand = Stand::capped(1).await;
    stand.post("bins_ungrouped").await;
    // Chunks of two bins: the first holds one point (10:00), the second one
    // more (10:10), which takes the total past one; the third is not read.
    let request = BinsRequest {
        chunk_hint: Some(Duration::from_mins(10)),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:30:00Z")
    };
    let bins = stand.bins(&request).await.unwrap();
    assert_eq!(bins.bins, [bin("2026-12-01T10:00:00Z", 3, &[])]);
    assert!(bins.truncated);
    assert_eq!(stand.bodies().await.len(), 2, "the third chunk was read");
    assert_eq!(MAX_ROWS, 500_000);
}

#[tokio::test]
async fn a_facet_that_comes_back_full_may_have_lost_values_and_is_truncated() {
    // Two facets: a hundred distinct groups is the limit, and ninety-nine is
    // not.
    for (groups, truncated) in [(99_usize, false), (100, true)] {
        let stand = Stand::new().await;
        let buckets: Vec<Value> = (0..groups)
            .map(|n| {
                json!({
                    "by": { "@usr.name": format!("user-{n}"), "host": "web-1" },
                    "computes": { "c0": [{ "time": "2026-12-01T10:00:00.000Z", "value": 1 }] },
                })
            })
            .collect();
        Mock::given(method("POST"))
            .and(path(AGGREGATE))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                json!({ "data": { "buckets": buckets }, "meta": { "status": "done" } }),
            ))
            .mount(&stand.server)
            .await;
        let request = BinsRequest {
            columns: vec!["@usr.name".into(), "host".into()],
            ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:05:00Z")
        };
        let bins = stand.bins(&request).await.unwrap();
        assert_eq!(bins.bins.len(), groups);
        assert_eq!(bins.truncated, truncated, "{groups} groups");
        assert!(!bins.partial, "{groups} groups");
    }
}

#[tokio::test]
async fn a_status_of_timeout_keeps_the_counts_and_is_partial_and_truncated() {
    let stand = Stand::new().await;
    stand.post("bins_timeout_status").await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(bins.bins, [bin("2026-12-01T10:00:00Z", 3, &[])]);
    assert!(bins.partial);
    assert!(bins.truncated);
}

#[tokio::test]
async fn a_warning_is_partial_by_its_field_and_not_truncated() {
    let stand = Stand::new().await;
    stand.post("bins_warning").await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    // No bins (the count is zero), and not a complete zero.
    assert_eq!(bins.bins, Vec::<Bin>::new());
    assert!(bins.partial);
    assert!(!bins.truncated);
}

#[tokio::test]
async fn an_answer_with_no_status_is_not_known_to_be_complete() {
    let stand = Stand::new().await;
    stand.post("bins_no_status").await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 1);
    assert!(bins.partial);
}

#[tokio::test]
async fn a_partial_chunk_makes_the_whole_answer_partial() {
    let stand = Stand::new().await;
    stand
        .post_from("2026-12-01T10:00:00.000Z", "bins_edge_first")
        .await;
    stand
        .post_from("2026-12-01T10:10:00.000Z", "bins_timeout_status")
        .await;
    let request = BinsRequest {
        chunk_hint: Some(Duration::from_mins(10)),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:20:00Z")
    };
    let bins = stand.bins(&request).await.unwrap();
    assert!(bins.partial);
    assert!(bins.truncated);
    // The rows of the complete chunk are still there.
    assert_eq!(bins.bins[0], bin("2026-12-01T10:00:00Z", 1, &[]));
}

// --- timeouts and gateway errors ----------------------------------------

#[tokio::test]
async fn a_request_that_times_out_is_inconclusive_with_no_counts_and_never_sent_again() {
    let stand = Stand::timed(1).await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .respond_with(answer("bins_ungrouped").set_delay(Duration::from_secs(4)))
        .mount(&stand.server)
        .await;
    let error = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap_err();
    let ConnectorError::Inconclusive { status, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 504);
    assert_fixed(&error);
    assert_eq!(stand.received().await.len(), 1, "sent again");
}

#[tokio::test]
async fn a_chunk_that_times_out_is_truncated_and_the_others_are_kept() {
    let stand = Stand::timed(1).await;
    stand
        .post_from("2026-12-01T10:00:00.000Z", "bins_edge_first")
        .await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .and(body_partial_json(
            json!({ "filter": { "from": "2026-12-01T10:10:00.000Z" } }),
        ))
        .respond_with(answer("bins_edge_second").set_delay(Duration::from_secs(4)))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    let request = BinsRequest {
        chunk_hint: Some(Duration::from_mins(10)),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:20:00Z")
    };
    let bins = stand.bins(&request).await.unwrap();
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T10:00:00Z", 1, &[]),
            bin("2026-12-01T10:05:00Z", 2, &[]),
        ]
    );
    assert!(bins.truncated);
    assert!(!bins.partial);
    assert_eq!(stand.received().await.len(), 2, "a chunk was sent again");
}

#[tokio::test]
async fn a_gateway_error_is_a_cut_chunk_never_sent_again_and_never_unreachable() {
    for (name, status) in [
        ("error_gateway_timeout", 504_u16),
        ("error_bad_gateway", 502),
    ] {
        // Alone: no counts at all.
        let stand = Stand::new().await;
        stand.post(name).await;
        let error = stand
            .bins(&bins_request(
                "2026-12-01T10:00:00Z",
                "2026-12-01T10:15:00Z",
            ))
            .await
            .unwrap_err();
        let ConnectorError::Inconclusive { status: got, .. } = &error else {
            panic!("{name}: {error:?}");
        };
        assert_eq!(*got, status);
        assert_fixed(&error);
        assert_eq!(stand.received().await.len(), 1, "{name} was sent again");
        // Beside a chunk that answered: truncated, with its counts.
        let stand = Stand::new().await;
        stand
            .post_from("2026-12-01T10:00:00.000Z", "bins_edge_first")
            .await;
        stand.post_from("2026-12-01T10:10:00.000Z", name).await;
        let request = BinsRequest {
            chunk_hint: Some(Duration::from_mins(10)),
            ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:20:00Z")
        };
        let bins = stand.bins(&request).await.unwrap();
        assert_eq!(bins.bins.len(), 2, "{name}");
        assert!(bins.truncated, "{name}");
        assert!(!bins.partial, "{name}");
        assert_eq!(stand.received().await.len(), 2, "{name} was sent again");
    }
}

#[tokio::test]
async fn a_page_that_is_cut_keeps_the_pages_before_it() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .and(body_partial_json(
            json!({ "page": { "cursor": "cursor-2" } }),
        ))
        .respond_with(answer("error_gateway_timeout"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.post("bins_page_1").await;
    let bins = stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(bins.bins, [bin("2026-12-01T10:00:00Z", 5, &["alice"])]);
    assert!(bins.truncated);
    assert_eq!(stand.received().await.len(), 2);
}

#[tokio::test]
async fn a_server_error_is_inconclusive_with_its_status_and_is_not_sent_again() {
    let stand = Stand::new().await;
    stand.post("error_server").await;
    let error = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap_err();
    let ConnectorError::Inconclusive {
        status, message, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 500);
    assert_eq!(
        message,
        "Datadog answered the count query on datadog-eu with HTTP 500"
    );
    assert_fixed(&error);
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn a_bad_request_is_refused_not_inconclusive_with_fixed_text() {
    let stand = Stand::new().await;
    stand.post("error_bad_request").await;
    let error = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap_err();
    let ConnectorError::Refused {
        message, detail, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(
        message,
        "Datadog refused the count query on datadog-eu (HTTP 400)"
    );
    assert_eq!(*detail, None);
    assert_fixed(&error);
}

// --- credentials ---------------------------------------------------------

#[tokio::test]
async fn a_refused_credential_is_an_authentication_error_with_fixed_text_sent_once() {
    for name in ["error_forbidden", "error_unauthorized"] {
        let stand = Stand::new().await;
        stand.post(name).await;
        let error = stand
            .bins(&bins_request(
                "2026-12-01T10:00:00Z",
                "2026-12-01T10:15:00Z",
            ))
            .await
            .unwrap_err();
        let ConnectorError::Authentication {
            message, detail, ..
        } = &error
        else {
            panic!("{name}: {error:?}");
        };
        let status = if name == "error_forbidden" { 403 } else { 401 };
        assert_eq!(
            message,
            &format!(
                "Datadog refused the credential for the count query on datadog-eu (HTTP {status})"
            )
        );
        assert_eq!(*detail, None);
        assert_fixed(&error);
        assert_eq!(stand.received().await.len(), 1, "{name} was sent again");
        // And for a source count.
        let error = stand
            .events(&source_request(
                "source:okta",
                "2026-12-01T00:00:00Z",
                "2026-12-02T00:00:00Z",
            ))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{error:?}"
        );
        assert_fixed(&error);
    }
}

#[tokio::test]
async fn an_unset_key_is_the_tenants_missing_credential_through_each_method() {
    let stand = Stand::unset().await;
    let errors = [
        stand
            .bins(&bins_request(
                "2026-12-01T10:00:00Z",
                "2026-12-01T10:15:00Z",
            ))
            .await
            .unwrap_err(),
        stand
            .rows(&rows_request(
                "2026-12-01T10:00:00Z",
                "2026-12-01T10:15:00Z",
                &[],
            ))
            .await
            .unwrap_err(),
        stand
            .events(&source_request(
                "source:okta",
                "2026-12-01T00:00:00Z",
                "2026-12-02T00:00:00Z",
            ))
            .await
            .unwrap_err(),
        stand.retention().await.unwrap_err(),
    ];
    for error in &errors {
        let ConnectorError::MissingCredential { key, variable, .. } = error else {
            panic!("{error:?}");
        };
        assert_eq!((key.as_str(), variable.as_str()), ("api_key", "DD_API_KEY"));
    }
    // Nothing was sent.
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn an_unset_application_key_alone_is_the_missing_credential_too() {
    let server = MockServer::start().await;
    let setup = format!(
        "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
         app_key = \"$DD_APP_KEY\"\napi_url = \"{}/\"\n",
        server.uri()
    );
    let env = Environment::default().with("DD_API_KEY", "api-key");
    let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
    let tenant = Tenant::from_setup(
        "datadog",
        "datadog-eu",
        &setup,
        &env,
        Resolve::Counting,
        &datadog::http_defaults(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let backtest = DatadogBacktest::new(Arc::new(Recorded::default()));
    let error = backtest
        .bins(
            cx,
            &bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"),
        )
        .await
        .unwrap_err();
    let ConnectorError::MissingCredential { key, variable, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!((key.as_str(), variable.as_str()), ("app_key", "DD_APP_KEY"));
    assert_eq!(server.received_requests().await.unwrap().len(), 0);
}

// --- the rate limit ------------------------------------------------------

#[tokio::test]
async fn a_429_is_sent_again_after_the_wait_its_reset_asks() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "7"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.post("bins_ungrouped").await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 2);
    assert_eq!(*stand.clock.slept.lock().unwrap(), [Duration::from_secs(7)]);
    assert_eq!(stand.received().await.len(), 2);
}

#[tokio::test]
async fn a_retry_after_is_honoured_before_the_reset() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .respond_with(
            ResponseTemplate::new(429)
                .insert_header("Retry-After", "3")
                .insert_header("X-RateLimit-Reset", "50"),
        )
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.post("bins_ungrouped").await;
    stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(*stand.clock.slept.lock().unwrap(), [Duration::from_secs(3)]);
}

#[tokio::test]
async fn a_rate_limit_that_persists_is_inconclusive_429_after_three_resends() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .respond_with(answer("error_rate_limited").insert_header("X-RateLimit-Reset", "600"))
        .mount(&stand.server)
        .await;
    let error = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap_err();
    let ConnectorError::Inconclusive {
        status, message, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 429);
    assert_eq!(
        message,
        "Datadog answered the count query on datadog-eu with HTTP 429"
    );
    assert_fixed(&error);
    // The first send and three resends; each wait is at most two minutes,
    // whatever the reset asks.
    assert_eq!(stand.received().await.len(), 4);
    assert_eq!(
        *stand.clock.slept.lock().unwrap(),
        [Duration::from_secs(120); 3]
    );
}

#[tokio::test]
async fn a_429_on_a_source_count_and_on_the_retention_is_inconclusive() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .respond_with(ResponseTemplate::new(429))
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path(INDEXES))
        .respond_with(ResponseTemplate::new(429))
        .mount(&stand.server)
        .await;
    let error = stand
        .events(&source_request(
            "source:okta",
            "2026-12-01T00:00:00Z",
            "2026-12-02T00:00:00Z",
        ))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
    let error = stand.retention().await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
}

#[tokio::test]
async fn a_resend_takes_a_place_in_the_window_like_the_first_send() {
    let server_stand = Stand::new().await;
    let clock = Arc::new(Recorded::default());
    let pace = Pace::new(2, Duration::from_secs(60), 2, clock.clone());
    let backtest = DatadogBacktest::paced(pace);
    server_stand.post("bins_ungrouped").await;
    // Three chunks: two sends fit the window, the third waits for it.
    let request = BinsRequest {
        chunk_hint: Some(Duration::from_mins(5)),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z")
    };
    backtest.bins(server_stand.cx(), &request).await.unwrap();
    assert_eq!(server_stand.received().await.len(), 3);
    let slept = clock.slept.lock().unwrap().clone();
    assert_eq!(slept.len(), 1, "{slept:?}");
    assert!(
        slept[0] > Duration::ZERO && slept[0] <= Duration::from_secs(60),
        "{slept:?}"
    );
}

#[tokio::test]
async fn a_cancelled_run_does_not_wait_for_a_slot() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    let backtest = DatadogBacktest::paced(Pace::new(
        10,
        Duration::from_secs(60),
        0,
        Arc::new(Recorded::default()),
    ));
    let cancel = stand.cancel.clone();
    let canceller = tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(50)).await;
        cancel.cancel();
    });
    let error = backtest
        .bins(
            stand.cx(),
            &bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"),
        )
        .await
        .unwrap_err();
    canceller.await.unwrap();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

// --- the source count ----------------------------------------------------

#[tokio::test]
async fn the_source_count_is_the_total_of_the_filter_alone() {
    let stand = Stand::new().await;
    stand.post("total_count").await;
    let events = stand
        .events(&source_request(
            "index:main source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-04T00:00:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(events.events, 1_840_233);
    assert!(!events.partial);
    assert_eq!(
        stand.bodies().await,
        [json!({
            "compute": [{ "aggregation": "count", "type": "total" }],
            "filter": {
                "query": "index:main source:okta",
                "from": "2026-12-03T00:00:00.000Z",
                "to": "2026-12-03T23:59:59.999Z",
            },
            "options": { "timezone": "UTC" },
        })]
    );
}

#[tokio::test]
async fn the_source_counts_of_the_chunks_are_summed() {
    let stand = Stand::new().await;
    stand
        .post_from("2026-12-03T00:00:00.000Z", "total_count")
        .await;
    stand
        .post_from("2026-12-10T00:00:00.000Z", "total_second")
        .await;
    let events = stand
        .events(&source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-17T00:00:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(events.events, 1_840_233 + 7);
    assert!(!events.partial);
    assert_eq!(stand.bodies().await.len(), 2);
}

#[tokio::test]
async fn a_source_with_no_events_is_zero_and_not_partial() {
    let stand = Stand::new().await;
    stand.post("total_empty").await;
    let events = stand
        .events(&source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-04T00:00:00Z",
        ))
        .await
        .unwrap();
    assert_eq!((events.events, events.partial), (0, false));
}

#[tokio::test]
async fn a_source_count_that_timed_out_is_partial() {
    let stand = Stand::new().await;
    stand.post("total_partial").await;
    let events = stand
        .events(&source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-04T00:00:00Z",
        ))
        .await
        .unwrap();
    assert_eq!((events.events, events.partial), (12, true));
}

#[tokio::test]
async fn a_cut_source_chunk_is_partial_beside_one_that_answered_and_an_error_alone() {
    let stand = Stand::new().await;
    stand
        .post_from("2026-12-03T00:00:00.000Z", "total_count")
        .await;
    stand
        .post_from("2026-12-10T00:00:00.000Z", "error_gateway_timeout")
        .await;
    let events = stand
        .events(&source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-17T00:00:00Z",
        ))
        .await
        .unwrap();
    assert_eq!((events.events, events.partial), (1_840_233, true));
    // Alone, a cut count has no events to report: never a zero.
    let stand = Stand::new().await;
    stand.post("error_gateway_timeout").await;
    let error = stand
        .events(&source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-04T00:00:00Z",
        ))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn an_unreadable_total_is_refused_not_counted() {
    let stand = Stand::new().await;
    stand.post("total_unreadable").await;
    let error = stand
        .events(&source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-04T00:00:00Z",
        ))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn a_source_count_with_no_query_or_in_another_language_is_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    for count_query in ["", "   "] {
        let error = stand
            .events(&source_request(
                count_query,
                "2026-12-03T00:00:00Z",
                "2026-12-04T00:00:00Z",
            ))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. }),
            "{count_query:?}: {error:?}"
        );
    }
    let request = SourceRequest {
        language: LanguageId::Kql,
        ..source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-04T00:00:00Z",
        )
    };
    let error = stand.events(&request).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

// --- the retention -------------------------------------------------------

#[tokio::test]
async fn the_retention_is_the_longest_the_indexes_state_with_their_flex_tier() {
    let stand = Stand::new().await;
    stand.get_indexes("indexes").await;
    // 15, 30 + 365 and 3 days: the longest is 395.
    assert_eq!(
        stand.retention().await.unwrap(),
        Some(Duration::from_hours(395 * 24))
    );
    let requests = stand.server.received_requests().await.unwrap();
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].method.as_str(), "GET");
    assert_eq!(requests[0].url.path(), INDEXES);
    assert_eq!(requests[0].headers["dd-api-key"], "api-key");
    assert_eq!(requests[0].headers["dd-application-key"], "app-key");
    assert!(requests[0].body.is_empty());
}

#[tokio::test]
async fn an_index_listing_that_states_no_retention_is_unknown_not_a_guess() {
    for name in ["indexes_no_retention", "indexes_empty"] {
        let stand = Stand::new().await;
        stand.get_indexes(name).await;
        assert_eq!(stand.retention().await.unwrap(), None, "{name}");
    }
}

#[tokio::test]
async fn a_key_that_cannot_read_the_configuration_leaves_the_retention_unknown() {
    for status in [403_u16, 404] {
        let stand = Stand::new().await;
        Mock::given(method("GET"))
            .and(path(INDEXES))
            .respond_with(ResponseTemplate::new(status))
            .mount(&stand.server)
            .await;
        assert_eq!(stand.retention().await.unwrap(), None, "{status}");
    }
    // The fixture of a 403 is the same answer.
    let stand = Stand::new().await;
    stand.get_indexes("error_forbidden").await;
    assert_eq!(stand.retention().await.unwrap(), None);
}

#[tokio::test]
async fn an_index_answer_that_is_not_a_listing_is_unknown() {
    let stand = Stand::new().await;
    Mock::given(method("GET"))
        .and(path(INDEXES))
        .respond_with(ResponseTemplate::new(200).set_body_string("not json"))
        .mount(&stand.server)
        .await;
    assert_eq!(stand.retention().await.unwrap(), None);
}

#[tokio::test]
async fn a_refused_retention_read_is_an_error_when_the_key_is_unauthorized_and_a_cut_when_late() {
    let stand = Stand::new().await;
    stand.get_indexes("error_unauthorized").await;
    let error = stand.retention().await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_fixed(&error);
    let stand = Stand::new().await;
    stand.get_indexes("error_server").await;
    let error = stand.retention().await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 500, .. }),
        "{error:?}"
    );
    let stand = Stand::new().await;
    stand.get_indexes("error_gateway_timeout").await;
    let error = stand.retention().await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(stand.received().await.len(), 1, "sent again");
}

// --- the platform --------------------------------------------------------

#[tokio::test]
async fn the_native_plan_is_refused_for_a_tenant_that_did_not_opt_in() {
    let stand = Stand::new().await;
    let request = NativeRequest {
        compiled: serde_json::from_value(json!({})).unwrap(),
        window: span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = stand
        .backtest
        .native(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[test]
fn the_platform_hands_out_this_backtester_with_the_vendors_limits() {
    let platform = datadog::Datadog::new();
    let limits = platform.backtester().unwrap().limits();
    assert_eq!(limits.max_span, Duration::from_hours(7 * 24));
    assert_eq!(limits.max_rows, 500_000);
    assert_eq!(limits.native_chunk, Some(Duration::from_hours(7 * 24)));
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, Some(4));
    assert_eq!(limits.request_timeout, Duration::from_secs(90));
    assert_eq!(limits.request_timeout, AGGREGATE_WAIT);
    assert!(platform.alert_store().is_none());
}

#[test]
fn a_backtest_tenant_waits_longer_than_the_servers_own_limit() {
    assert_eq!(AGGREGATE_WAIT, Duration::from_secs(90));
    // Longer than the 30 seconds a deploy waits.
    assert!(AGGREGATE_WAIT > datadog::REQUEST_TIMEOUT);
}

/// A mock that answers the aggregate after three seconds.
async fn slow_aggregate(stand: &Stand) {
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .respond_with(answer("bins_ungrouped").set_delay(Duration::from_secs(3)))
        .mount(&stand.server)
        .await;
}

#[tokio::test]
async fn a_query_longer_than_the_tenants_read_timeout_is_waited_for_through_the_executors_connection()
 {
    // The tenant's client gives up on a silent answer after twice its timeout
    // (the connect timeout and the read timeout): 2 s at a timeout of 1 s. The
    // query takes 3 s, which only the executor's connection waits for.
    let stand = Stand::through_backtest_connection(1).await;
    slow_aggregate(&stand).await;
    let bins = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 2);
    assert!(!bins.truncated);
}

#[tokio::test]
async fn the_same_query_on_a_connection_that_was_not_raised_is_cut() {
    let stand = Stand::timed(1).await;
    slow_aggregate(&stand).await;
    let error = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(stand.received().await.len(), 1, "sent again");
}

#[test]
fn the_backtesters_request_timeout_is_the_aggregate_wait() {
    let limits = DatadogBacktest::new(Arc::new(Recorded::default())).limits();
    assert_eq!(limits.request_timeout, AGGREGATE_WAIT);
    assert_eq!(
        exec::read_timeout(&limits, &datadog::http_defaults()),
        Duration::from_secs(90),
    );
}

#[tokio::test]
async fn every_request_is_an_aggregate_or_the_index_read_and_nothing_else() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .and(body_partial_json(
            json!({ "compute": [{ "type": "total" }] }),
        ))
        .respond_with(answer("total_count"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.post("bins_grouped").await;
    stand.get_indexes("indexes").await;
    stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    stand
        .rows(&rows_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
            &["@usr.name"],
        ))
        .await
        .unwrap();
    stand
        .events(&source_request(
            "source:okta",
            "2026-12-03T00:00:00Z",
            "2026-12-04T00:00:00Z",
        ))
        .await
        .unwrap();
    stand.retention().await.unwrap();
    // None of the estimate's requests writes: none is counted as a write.
    assert_eq!(stand.http.writes_taken(), 0);
    let mut seen = stand.received().await;
    seen.sort();
    seen.dedup();
    assert_eq!(
        seen,
        [format!("GET {INDEXES}"), format!("POST {AGGREGATE}")]
    );
}

#[tokio::test]
async fn the_header_matcher_the_stand_in_uses_sees_the_keys() {
    // A sanity check of the stand-in itself: a mock that needs the keys is
    // matched only by a request that carries them.
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .and(header("DD-API-KEY", "api-key"))
        .and(header("DD-APPLICATION-KEY", "app-key"))
        .respond_with(answer("bins_ungrouped"))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
}

#[tokio::test]
async fn an_answer_with_no_buckets_is_unreadable_never_a_complete_zero() {
    for body in [
        json!({ "data": {}, "meta": { "status": "done" } }),
        json!({ "meta": { "status": "done" } }),
    ] {
        let stand = Stand::new().await;
        Mock::given(method("POST"))
            .and(path(AGGREGATE))
            .respond_with(ResponseTemplate::new(200).set_body_json(body.clone()))
            .mount(&stand.server)
            .await;
        let error = stand
            .events(&source_request(
                "source:okta",
                "2026-12-03T00:00:00Z",
                "2026-12-04T00:00:00Z",
            ))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. }),
            "{body}: {error:?}"
        );
        assert_fixed(&error);
        let error = stand
            .bins(&bins_request(
                "2026-12-01T10:00:00Z",
                "2026-12-01T10:15:00Z",
            ))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. }),
            "{body}: {error:?}"
        );
    }
}

#[tokio::test]
async fn a_span_with_no_width_settles_as_nothing_without_a_request() {
    let stand = Stand::new().await;
    let at = "2026-12-01T10:00:00Z";
    assert_eq!(
        stand.bins(&bins_request(at, at)).await.unwrap(),
        Bins::default()
    );
    assert_eq!(
        stand
            .rows(&rows_request(at, at, &["@usr.name"]))
            .await
            .unwrap(),
        Rows::default()
    );
    let events = stand
        .events(&source_request("source:okta", at, at))
        .await
        .unwrap();
    assert_eq!((events.events, events.partial), (0, false));
    // And a span that ends before it starts.
    let before = stand
        .bins(&bins_request(
            "2026-12-01T10:05:00Z",
            "2026-12-01T10:00:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(before, Bins::default());
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_span_one_millisecond_wide_is_still_asked() {
    let stand = Stand::new().await;
    stand.post("bins_ungrouped").await;
    let request = BinsRequest {
        span: TimeWindow {
            start: at("2026-12-01T10:00:00Z"),
            end: at("2026-12-01T10:00:00.001Z"),
        },
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:00:00Z")
    };
    stand.bins(&request).await.unwrap();
    assert_eq!(stand.received().await.len(), 1);
}

/// A pace prints its name and nothing of its pacer or clock.
#[test]
fn a_pace_prints_its_name_only() {
    let pace = Pace::new(2, Duration::from_secs(60), 2, Arc::new(Recorded::default()));
    assert_eq!(format!("{pace:?}"), "Pace { .. }");
}

// ---- the run time ----

/// `meta.elapsed` is the run time: of the pages of a chunk and of the chunks
/// together, and unknown when a page did not say or a chunk was cut.
#[tokio::test]
async fn the_run_time_is_what_the_answers_say_elapsed() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .and(body_partial_json(
            json!({ "page": { "cursor": "cursor-2" } }),
        ))
        .respond_with(answer("bins_page_2"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.post("bins_page_1").await;
    let pages = stand
        .bins(&grouped("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"))
        .await
        .unwrap();
    assert_eq!(pages.run_time, Some(Duration::from_millis(24)));

    let stand = Stand::new().await;
    stand.post("rows_minutes").await;
    let mut days = rows_request(
        "2026-12-01T10:00:00Z",
        "2026-12-03T10:00:00Z",
        &["@usr.name", "host"],
    );
    days.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.rows(&days).await.unwrap();
    assert_eq!(rows.run_time, Some(Duration::from_millis(36)));

    let stand = Stand::new().await;
    stand.post("bins_no_status").await;
    let unsaid = stand
        .bins(&bins_request(
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:15:00Z",
        ))
        .await
        .unwrap();
    assert_eq!(unsaid.run_time, None);
}

#[tokio::test]
async fn a_chunk_that_was_cut_leaves_the_run_time_unknown() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(AGGREGATE))
        .respond_with(answer("rows_minutes"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.post("error_gateway_timeout").await;
    let mut days = rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z", &[]);
    days.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.rows(&days).await.unwrap();
    assert!(rows.truncated);
    assert_eq!(rows.run_time, None);
}
