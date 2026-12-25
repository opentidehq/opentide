//! Graylog's backtester against a stand-in tenant (wiremock): the rows of
//! `/api/search/messages`, the counts of `/api/search/aggregate`, paging,
//! truncation, partial answers, timeouts, refused credentials and rate limits
//! (`specs/backtest.md`, Platforms; issue 11f of epic #3632).
//!
//! The answers are `tests/fixtures/backtest/graylog/*.json`: `{synthetic,
//! status, headers?, body}`. Every one is `synthetic` (shaped from the
//! vendor's documentation, not recorded from a tenant), so Graylog's
//! `backtest` capability stays `no` until issue 18 records them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::time::{Duration, Instant};

use opentide_analysis::backtest::SourceFilter;
use opentide_compile::backtest::{Clock, Observation};
use opentide_connectors::backtest::exec::read_timeout;
use opentide_connectors::backtest::graylog::{
    Caps, GraylogBacktest, MAX_BINS, MAX_ROWS, REQUEST_TIMEOUT, SERVER_WAIT,
};
use opentide_connectors::backtest::{
    Backtester, Bin, BinsRequest, Invocation, NativeRequest, RowsRequest, SourceEvents,
    SourceRequest,
};
use opentide_connectors::connector::{TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::error::ConnectorError;
use opentide_connectors::graylog::{Graylog, http_defaults};
use opentide_connectors::pace::Pacer;
use opentide_connectors::{
    Environment, HttpClient, HttpSettings, Platform, Tenant, backtest_connection,
};
use opentide_core::LanguageId;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_partial_json, method, path};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

use shared::{at, window};

const MESSAGES: &str = "/api/search/messages";
const AGGREGATE: &str = "/api/search/aggregate";
const SEARCH: &str = "/api/views/search/sync";
const STREAM_ID: &str = "65f0c0ffee0123456789abce";
const OTHER_STREAM_ID: &str = "65f0c0ffee0123456789abcd";
/// Text only the tenant's answers carry: it must never reach a result.
const VENDOR_WORDS: &str = "vendor-words-must-not-reach-a-result";
const TOKEN: &str = "graylog-token-value";

fn fixture(name: &str) -> ResponseTemplate {
    let value = shared::synthetic("graylog", name);
    let mut template =
        ResponseTemplate::new(u16::try_from(value["status"].as_u64().unwrap()).unwrap())
            .set_body_json(value["body"].clone());
    if let Some(headers) = value["headers"].as_object() {
        for (name, value) in headers {
            template = template.insert_header(name.as_str(), value.as_str().unwrap());
        }
    }
    template
}

fn span() -> TimeWindow {
    window("2026-12-01T10:00:00Z", "2026-12-01T10:10:00Z")
}

/// A span that starts off the grid of a 10-minute bin, so that each bin is a
/// request of its own.
fn off_grid_span() -> TimeWindow {
    window("2026-12-01T10:03:00Z", "2026-12-01T10:13:00Z")
}

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Stand {
    async fn new() -> Self {
        Self::build(true).await
    }

    /// A tenant whose `token` variable is unset, in a command that sends
    /// nothing (a placeholder).
    async fn unset() -> Self {
        Self::build(false).await
    }

    async fn build(token_set: bool) -> Self {
        Self::with_streams(token_set, "streams = [\"sysmon\"]\n").await
    }

    /// A tenant that sets no default streams.
    async fn without_streams() -> Self {
        Self::with_streams(true, "").await
    }

    async fn with_streams(token_set: bool, streams: &str) -> Self {
        Self::connect(token_set, streams, &http_defaults(), false).await
    }

    /// A tenant on `settings`, plainly connected (a test's own timeout).
    async fn with_settings(settings: &HttpSettings) -> Self {
        Self::connect(true, "streams = [\"sysmon\"]\n", settings, false).await
    }

    /// A tenant connected as the executor connects one: `backtest_connection`
    /// on the settings [`http_settings`] makes of `base` and the backtester's
    /// own limits, so a request may wait [`Limits::request_timeout`].
    async fn through_backtest_connection(base: &HttpSettings) -> Self {
        Self::connect(true, "streams = [\"sysmon\"]\n", base, true).await
    }

    async fn connect(
        token_set: bool,
        streams: &str,
        settings: &HttpSettings,
        through: bool,
    ) -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nurl = \"{}\"\ntoken = \"${{GL_TOKEN}}\"\n{streams}\n\
             [stream_ids]\nsysmon = \"{STREAM_ID}\"\nwinlogs = \"{OTHER_STREAM_ID}\"\n",
            server.uri()
        );
        let mut env = Environment::default();
        if token_set {
            env = env.with("GL_TOKEN", TOKEN);
        }
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let mode = if token_set {
            Resolve::Required
        } else {
            Resolve::Counting
        };
        let (tenant, http) = if through {
            let (tenant, http, _) = backtest_connection(
                "graylog",
                "graylog-prod",
                &setup,
                None,
                &env,
                settings,
                None,
            )
            .unwrap();
            (tenant, http)
        } else {
            let tenant =
                Tenant::from_setup("graylog", "graylog-prod", &setup, &env, mode, settings)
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

    async fn serve(&self, at: &str, name: &str) {
        Mock::given(method("POST"))
            .and(path(at))
            .respond_with(fixture(name))
            .mount(&self.server)
            .await;
    }

    /// The first page of a message search is `name`; any later page is empty.
    async fn serve_rows(&self, name: &str) {
        self.serve_when(MESSAGES, json!({"from": 0}), name).await;
        self.serve(MESSAGES, "rows_empty").await;
    }

    /// `name` for a request whose body holds `partial`.
    async fn serve_when(&self, at: &str, partial: Value, name: &str) {
        Mock::given(method("POST"))
            .and(path(at))
            .and(body_partial_json(partial))
            .respond_with(fixture(name))
            .mount(&self.server)
            .await;
    }

    /// Every request the tenant took, `METHOD path`.
    async fn received(&self) -> Vec<String> {
        self.requests()
            .await
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    }

    async fn requests(&self) -> Vec<Request> {
        self.server.received_requests().await.unwrap()
    }

    async fn bodies(&self) -> Vec<Value> {
        self.requests()
            .await
            .iter()
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }
}

/// A backtester whose pacer never waits, within `caps`.
fn backtester(caps: Caps) -> GraylogBacktest {
    GraylogBacktest::on(Pacer::new(100_000, Duration::from_secs(1)), caps)
}

fn rows_request(text: &str, columns: &[&str], span: TimeWindow) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: text.to_owned(),
        language: LanguageId::Lucene,
        span,
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn bins_request(columns: &[&str], span: TimeWindow, bin_minutes: u64) -> BinsRequest {
    BinsRequest {
        scope: Vec::new(),
        text: "action:deny".to_owned(),
        language: LanguageId::Lucene,
        span,
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
        chunk_hint: None,
        bin: Duration::from_mins(bin_minutes),
        clock: Clock::Event,
    }
}

fn source_request(sources: &[&str], span: TimeWindow) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Lucene,
        filter: SourceFilter::new(sources.iter().copied(), "source:fw*"),
        span,
    }
}

fn caps_of(page: usize, result_window: usize) -> Caps {
    Caps {
        page,
        result_window,
        ..Caps::default()
    }
}

fn error_text(error: &ConnectorError) -> String {
    format!("{error} | {error:?}")
}

// ---- the platform ----

#[test]
fn graylog_hands_out_its_backtester_with_its_limits() {
    let limits = Graylog::new().backtester().unwrap().limits();
    assert_eq!(limits.max_span, Duration::from_hours(24));
    assert_eq!(limits.max_rows, 500_000);
    assert_eq!(limits.max_rows, MAX_ROWS);
    assert_eq!(limits.native_chunk, None);
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, Some(120));
    assert!(Graylog::new().alert_store().is_none());
}

#[test]
fn the_request_outlasts_the_servers_wait() {
    assert_eq!(SERVER_WAIT, Duration::from_secs(60));
    assert_eq!(REQUEST_TIMEOUT, Duration::from_secs(90));
    assert_eq!(MAX_BINS, 1_500);
}

#[test]
fn a_backtest_tenant_keeps_its_connect_timeout_and_reads_past_the_servers_wait() {
    let limits = backtester(Caps::default()).limits();
    assert_eq!(http_defaults().timeout, Duration::from_secs(30));
    assert_eq!(read_timeout(&limits, &http_defaults()), REQUEST_TIMEOUT);
    assert!(REQUEST_TIMEOUT > SERVER_WAIT);
}

#[tokio::test]
async fn there_is_no_native_plan() {
    let stand = Stand::new().await;
    let backtest = backtester(Caps::default());
    let request = NativeRequest {
        compiled: opentide_compile::Json::Null,
        window: span(),
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = backtest.native(stand.cx(), &request).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Graylog has no native backtest: its definitions are replayed from the search API \
         (graylog 'graylog-prod')"
    );
    assert!(matches!(error, ConnectorError::Refused { .. }));
    assert!(stand.received().await.is_empty());
}

// ---- rows ----

#[tokio::test]
async fn rows_are_asked_for_in_the_shape_the_api_takes() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "rows_empty").await;
    let request = rows_request("action:deny AND NOT user:root", &["source", "user"], span());
    backtester(Caps::default())
        .rows(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(
        stand.bodies().await,
        [json!({
            "query": "action:deny AND NOT user:root",
            "streams": [STREAM_ID],
            "timerange": {
                "type": "absolute",
                "from": "2026-12-01T10:00:00.000Z",
                "to": "2026-12-01T10:09:59.999Z",
            },
            "fields": ["timestamp", "source", "user"],
            "sort": "gl2_message_id",
            "sort_order": "asc",
            "from": 0,
            "size": 1000,
        })]
    );
    let requests = stand.requests().await;
    assert_eq!(
        requests[0].headers.get("x-requested-by").unwrap(),
        "opentide"
    );
    assert!(
        requests[0]
            .headers
            .get("authorization")
            .unwrap()
            .to_str()
            .unwrap()
            .starts_with("Basic ")
    );
}

#[tokio::test]
async fn a_column_named_twice_or_as_the_timestamp_is_asked_for_once() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "rows_empty").await;
    let request = rows_request("x", &["timestamp", "user", "user"], span());
    backtester(Caps::default())
        .rows(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(
        stand.bodies().await[0]["fields"],
        json!(["timestamp", "user"])
    );
}

#[tokio::test]
async fn the_rows_are_the_messages_with_their_group_values() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_two").await;
    let request = rows_request("x", &["source"], span());
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [
            Observation::new(at("2026-12-01T10:01:00Z")).with_group(["host-a"]),
            Observation::new(at("2026-12-01T10:02:30.500Z")).with_group(["host-b"]),
        ]
    );
    assert!(!rows.truncated && !rows.partial);
}

#[tokio::test]
async fn a_tenant_with_no_rows_has_none_and_is_not_truncated() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "rows_empty").await;
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap();
    assert_eq!(rows, opentide_connectors::backtest::Rows::default());
    assert_eq!(stand.received().await, ["POST /api/search/messages"]);
}

#[tokio::test]
async fn a_message_on_the_end_of_the_window_is_the_next_windows() {
    let stand = Stand::new().await;
    // Graylog includes `to`, and even if it did not, the window is half open.
    stand.serve_rows("rows_at_edges").await;
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [
            Observation::new(at("2026-12-01T10:00:00Z")).with_group(["a"]),
            Observation::new(at("2026-12-01T10:09:59.999Z")).with_group(["b"]),
        ]
    );
}

#[tokio::test]
async fn adjacent_windows_count_a_message_on_their_boundary_once() {
    let stand = Stand::new().await;
    // The stand-in answers both windows with the same three messages, as a
    // server that includes both ends of a range would.
    stand.serve_rows("rows_at_edges").await;
    let backtest = backtester(Caps::default());
    let first = backtest
        .rows(
            stand.cx(),
            &rows_request(
                "x",
                &["source"],
                window("2026-12-01T10:00:00Z", "2026-12-01T10:10:00Z"),
            ),
        )
        .await
        .unwrap();
    let second = backtest
        .rows(
            stand.cx(),
            &rows_request(
                "x",
                &["source"],
                window("2026-12-01T10:10:00Z", "2026-12-01T10:20:00Z"),
            ),
        )
        .await
        .unwrap();
    // [10:00, 10:10) keeps 10:00:00 and 10:09:59.999; [10:10, 10:20) keeps
    // the one at 10:10:00 alone.
    assert_eq!(first.observations.len(), 2);
    assert_eq!(
        second.observations,
        [Observation::new(at("2026-12-01T10:10:00Z")).with_group(["c"])]
    );
    let bodies = stand.bodies().await;
    assert_eq!(bodies[0]["timerange"]["to"], "2026-12-01T10:09:59.999Z");
    // The second window's first page follows the first's two.
    assert_eq!(bodies[2]["timerange"]["from"], "2026-12-01T10:10:00.000Z");
}

#[tokio::test]
async fn a_page_of_exactly_the_page_size_is_followed_by_one_more_request() {
    let stand = Stand::new().await;
    stand
        .serve_when(MESSAGES, json!({"from": 0, "size": 2}), "rows_two")
        .await;
    stand
        .serve_when(MESSAGES, json!({"from": 2, "size": 2}), "rows_empty")
        .await;
    let rows = backtester(caps_of(2, 100))
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(!rows.truncated);
    assert_eq!(stand.received().await.len(), 2);
}

#[tokio::test]
async fn a_short_page_is_not_the_last_only_an_empty_one_is() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_two").await;
    let rows = backtester(caps_of(3, 100))
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 2);
    assert_eq!(
        (bodies[1]["from"].clone(), bodies[1]["size"].clone()),
        (json!(2), json!(3))
    );
}

#[tokio::test]
async fn a_server_that_caps_its_pages_below_the_size_asked_loses_no_rows() {
    let stand = Stand::new().await;
    // 4 asked, 2 then 1 given: the server's own cap on `size`.
    stand
        .serve_when(MESSAGES, json!({"from": 0, "size": 4}), "rows_two")
        .await;
    stand
        .serve_when(MESSAGES, json!({"from": 2, "size": 4}), "rows_one_early")
        .await;
    stand.serve(MESSAGES, "rows_empty").await;
    let rows = backtester(caps_of(4, 100))
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [
            Observation::new(at("2026-12-01T10:01:00Z")).with_group(["host-a"]),
            Observation::new(at("2026-12-01T10:02:30.500Z")).with_group(["host-b"]),
            Observation::new(at("2026-12-01T10:03:00Z")).with_group(["host-c"]),
        ]
    );
    assert!(!rows.truncated);
    assert_eq!(stand.received().await.len(), 3);
}

#[tokio::test]
async fn two_messages_of_one_millisecond_split_by_a_page_are_each_read_once() {
    let stand = Stand::new().await;
    stand
        .serve_when(
            MESSAGES,
            json!({"from": 0, "size": 1}),
            "rows_same_ms_first",
        )
        .await;
    stand
        .serve_when(
            MESSAGES,
            json!({"from": 1, "size": 1}),
            "rows_same_ms_second",
        )
        .await;
    stand.serve(MESSAGES, "rows_empty").await;
    let rows = backtester(caps_of(1, 100))
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [
            Observation::new(at("2026-12-01T10:05:00Z")).with_group(["host-x"]),
            Observation::new(at("2026-12-01T10:05:00Z")).with_group(["host-y"]),
        ]
    );
    // The sort is the message id, a total order: the offsets cannot skip or
    // repeat a message that shares its timestamp.
    assert!(
        stand
            .bodies()
            .await
            .iter()
            .all(|body| body["sort"] == "gl2_message_id")
    );
}

#[tokio::test]
async fn a_message_without_a_group_by_field_is_in_no_group() {
    let stand = Stand::new().await;
    // `rows_two`'s second message has no `user` (`-`): Graylog's own
    // aggregation leaves it out of every group.
    stand.serve_rows("rows_two").await;
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &["source", "user"], span()))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [Observation::new(at("2026-12-01T10:01:00Z")).with_group(["host-a", "alice"])]
    );
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_window_that_fills_the_result_window_is_split_and_each_half_read() {
    let stand = Stand::new().await;
    // The whole span: two full pages of 2 fill a result window of 4.
    stand
        .serve_when(
            MESSAGES,
            json!({"timerange": {"from": "2026-12-01T10:00:00.000Z", "to": "2026-12-01T10:09:59.999Z"}}),
            "rows_two",
        )
        .await;
    stand
        .serve_when(
            MESSAGES,
            json!({"timerange": {"from": "2026-12-01T10:00:00.000Z", "to": "2026-12-01T10:04:59.999Z"}, "from": 0}),
            "rows_one_early",
        )
        .await;
    stand
        .serve_when(
            MESSAGES,
            json!({"timerange": {"from": "2026-12-01T10:05:00.000Z", "to": "2026-12-01T10:09:59.999Z"}, "from": 0}),
            "rows_one_late",
        )
        .await;
    stand.serve(MESSAGES, "rows_empty").await;
    let rows = backtester(caps_of(2, 4))
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    // The first window's rows are dropped for its halves': in time order.
    assert_eq!(
        rows.observations,
        [
            Observation::new(at("2026-12-01T10:03:00Z")).with_group(["host-c"]),
            Observation::new(at("2026-12-01T10:07:00Z")).with_group(["host-d"]),
        ]
    );
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_window_under_two_milliseconds_is_cut_a_millisecond_past_its_start() {
    let stand = Stand::new().await;
    // Two full first pages, then empty ones: a split that never narrows asks
    // a third time, reads nothing and ends at once instead of looping.
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .and(body_partial_json(json!({"from": 0})))
        .respond_with(fixture("rows_two"))
        .up_to_n_times(2)
        .mount(&stand.server)
        .await;
    stand.serve(MESSAGES, "rows_empty").await;
    // 1.5 ms: its middle, to the millisecond, is its start. The cut is a
    // millisecond later, so each half is narrower and the split ends.
    let narrow = window("2026-12-01T10:01:00Z", "2026-12-01T10:01:00.0015Z");
    let rows = backtester(caps_of(2, 2))
        .rows(stand.cx(), &rows_request("x", &["source"], narrow))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [Observation::new(at("2026-12-01T10:01:00Z")).with_group(["host-a"])]
    );
    assert!(rows.truncated);
    // The whole window, then its first millisecond; the half past it holds
    // no millisecond of its own and is not asked.
    assert_eq!(stand.received().await.len(), 2);
}

#[tokio::test]
async fn a_window_of_a_millisecond_that_overflows_keeps_what_it_has_and_is_truncated() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_two").await;
    let one_ms = window("2026-12-01T10:01:00Z", "2026-12-01T10:01:00.001Z");
    let rows = backtester(caps_of(2, 2))
        .rows(stand.cx(), &rows_request("x", &["source"], one_ms))
        .await
        .unwrap();
    // `rows_two` answers with messages outside that millisecond: clamped.
    assert_eq!(
        rows.observations,
        [Observation::new(at("2026-12-01T10:01:00Z")).with_group(["host-a"])]
    );
    assert!(rows.truncated);
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn more_rows_than_the_cap_are_cut_and_truncated() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_two").await;
    let caps = Caps {
        max_rows: 1,
        ..Caps::default()
    };
    let rows = backtester(caps)
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [Observation::new(at("2026-12-01T10:01:00Z")).with_group(["host-a"])]
    );
    assert!(rows.truncated);
}

#[tokio::test]
async fn exactly_the_cap_is_not_truncated() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_two").await;
    let caps = Caps {
        max_rows: 2,
        ..Caps::default()
    };
    let rows = backtester(caps)
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn an_answer_with_errors_is_partial() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_partial").await;
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 1);
    assert!(rows.partial);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_field_graylog_did_not_return_is_refused_not_read_as_empty() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_missing_column").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &["user"], span()))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Graylog did not return the field \"user\" (graylog 'graylog-prod')"
    );
}

#[tokio::test]
async fn a_row_without_a_time_is_refused_not_dropped() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_bad_time").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &["user"], span()))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Graylog answered the message search on graylog-prod with a body that cannot be read"
    );
}

#[tokio::test]
async fn a_query_in_another_language_or_on_the_ingest_clock_is_refused_unsent() {
    let stand = Stand::new().await;
    let backtest = backtester(Caps::default());
    let mut request = rows_request("x", &[], span());
    request.language = LanguageId::Kql;
    let error = backtest.rows(stand.cx(), &request).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Graylog's backtest replays Lucene queries only (graylog 'graylog-prod')"
    );
    let mut request = rows_request("x", &[], span());
    request.clock = Clock::Ingest;
    let error = backtest.rows(stand.cx(), &request).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Graylog's backtest reads on the message's timestamp only (graylog 'graylog-prod')"
    );
    assert!(stand.received().await.is_empty());
}

// ---- failures ----

#[tokio::test]
async fn an_unset_credential_is_a_missing_credential_and_nothing_is_sent() {
    let stand = Stand::unset().await;
    let backtest = backtester(Caps::default());
    let error = backtest
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(
        matches!(
            &error,
            ConnectorError::MissingCredential { key, variable, .. }
                if key == "token" && variable == "GL_TOKEN"
        ),
        "{error:?}"
    );
    let error = backtest
        .bins(stand.cx(), &bins_request(&[], span(), 5))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::MissingCredential { .. }));
    let error = backtest
        .source_events(stand.cx(), &source_request(&[], span()))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::MissingCredential { .. }));
    assert!(stand.received().await.is_empty());
}

#[tokio::test]
async fn a_refused_token_is_an_authentication_error_in_fixed_words() {
    for (name, status) in [("unauthorized", 401), ("forbidden", 403)] {
        let stand = Stand::new().await;
        stand.serve(MESSAGES, name).await;
        let error = backtester(Caps::default())
            .rows(stand.cx(), &rows_request("x", &[], span()))
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{status}: {error:?}"
        );
        assert_eq!(
            error.to_string(),
            format!(
                "Graylog refused the credential for the message search on graylog-prod \
                 (HTTP {status})"
            )
        );
        let text = error_text(&error);
        assert!(
            !text.contains(VENDOR_WORDS) && !text.contains(TOKEN),
            "{text}"
        );
        // Never sent again.
        assert_eq!(stand.received().await.len(), 1, "{status}");
    }
}

/// A `403` that says which stream the credential may not read names that
/// stream's id (24 hex digits, nothing else of the answer), so a role that
/// lacks `streams:read` is told apart from a token Graylog does not know.
#[tokio::test]
async fn a_forbidden_stream_is_named_by_its_id_and_nothing_else_of_the_answer() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "missing_stream_permission").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        opentide_connectors::backtest::graylog::denied_streams(&error),
        [STREAM_ID]
    );
    assert_eq!(
        error.to_string(),
        format!(
            "Graylog refused the message search: the credential has no read permission on \
             stream {STREAM_ID} (HTTP 403)"
        )
    );
    let text = error_text(&error);
    assert!(
        !text.contains(VENDOR_WORDS) && !text.contains(TOKEN),
        "{text}"
    );
    // A plain 403 names none.
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "forbidden").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(opentide_connectors::backtest::graylog::denied_streams(&error).is_empty());
}

#[tokio::test]
async fn a_rate_limit_is_sent_again_after_its_wait_and_then_read() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .respond_with(fixture("rate_limited"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve_rows("rows_two").await;
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert_eq!(stand.received().await.len(), 3);
}

#[tokio::test]
async fn a_rate_limit_that_stays_is_inconclusive_after_the_retry_policy_and_in_fixed_words() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "rate_limited").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Graylog answered the message search on graylog-prod with HTTP 429"
    );
    assert!(!error_text(&error).contains(VENDOR_WORDS));
    // The first send and the policy's three resends, no more.
    assert_eq!(stand.received().await.len(), 4);
}

#[tokio::test]
async fn a_bad_gateway_is_sent_again_like_a_rate_limit_and_a_gateway_timeout_is_not() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .respond_with(fixture("bad_gateway"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve_rows("rows_two").await;
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert_eq!(stand.received().await.len(), 3);
}

#[tokio::test]
async fn a_gateway_timeout_with_nothing_read_is_inconclusive_never_unreachable_and_sent_once() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "gateway_timeout").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Graylog did not answer the message search on graylog-prod in time"
    );
    assert!(!error_text(&error).contains(VENDOR_WORDS));
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn a_gateway_timeout_after_a_read_keeps_the_table_and_is_truncated() {
    let stand = Stand::new().await;
    stand
        .serve_when(
            MESSAGES,
            json!({"timerange": {"from": "2026-12-01T10:00:00.000Z", "to": "2026-12-01T10:09:59.999Z"}, "from": 0}),
            "rows_two",
        )
        .await;
    stand
        .serve_when(
            MESSAGES,
            json!({"timerange": {"from": "2026-12-01T10:00:00.000Z", "to": "2026-12-01T10:09:59.999Z"}, "from": 2}),
            "rows_two",
        )
        .await;
    // The left half reads, the right half times out.
    stand
        .serve_when(
            MESSAGES,
            json!({"timerange": {"to": "2026-12-01T10:04:59.999Z"}, "from": 0}),
            "rows_one_early",
        )
        .await;
    stand
        .serve_when(
            MESSAGES,
            json!({"timerange": {"from": "2026-12-01T10:05:00.000Z", "to": "2026-12-01T10:09:59.999Z"}, "from": 0}),
            "gateway_timeout",
        )
        .await;
    stand.serve(MESSAGES, "rows_empty").await;
    let rows = backtester(caps_of(2, 4))
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    assert_eq!(
        rows.observations,
        [Observation::new(at("2026-12-01T10:03:00Z")).with_group(["host-c"])]
    );
    assert!(rows.truncated);
}

/// A tenant whose own timeout is 300 ms (so its client reads for at most
/// 600 ms: the connect limit and the timeout).
fn short_timeout() -> HttpSettings {
    HttpSettings {
        timeout: Duration::from_millis(300),
        ..http_defaults()
    }
}

async fn slow(stand: &Stand, seconds: u64) {
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .respond_with(fixture("rows_two").set_delay(Duration::from_secs(seconds)))
        .mount(&stand.server)
        .await;
}

#[tokio::test]
async fn no_answer_in_time_is_a_cut_search_not_an_unreachable_tenant() {
    let stand = Stand::with_settings(&short_timeout()).await;
    slow(&stand, 3).await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    // And it was not sent again.
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn an_answer_slower_than_the_tenants_timeout_is_waited_for_through_the_executors_connection()
{
    // 300 ms of timeout reads for 600 ms; the answer takes a second
    let stand = Stand::through_backtest_connection(&short_timeout()).await;
    // the first page answers after a second, the next is empty
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .respond_with(fixture("rows_two").set_delay(Duration::from_secs(1)))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve(MESSAGES, "rows_empty").await;
    let rows = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 2);
    assert!(!rows.truncated);
}

#[test]
fn the_backtesters_request_timeout_is_the_servers_wait_and_a_margin() {
    let limits = backtester(Caps::default()).limits();
    assert_eq!(limits.request_timeout, Duration::from_secs(90));
    assert_eq!(
        read_timeout(&limits, &short_timeout()),
        Duration::from_secs(90),
    );
}

#[tokio::test]
async fn a_server_error_and_a_bad_request_are_told_by_status_in_fixed_words() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "server_error").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { status: 500, .. }),
        "{error:?}"
    );
    assert!(!error_text(&error).contains(VENDOR_WORDS));
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "bad_request").await;
    let error = backtester(Caps::default())
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "Graylog refused the message search on graylog-prod (HTTP 400)"
    );
    assert!(!error_text(&error).contains(VENDOR_WORDS));
}

#[tokio::test]
async fn requests_are_paced_and_so_is_each_retry() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .respond_with(fixture("rate_limited"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve(MESSAGES, "rows_empty").await;
    // One request in each 400 ms: the resend after the 429 waits for its place.
    let backtest = GraylogBacktest::on(Pacer::new(1, Duration::from_millis(400)), Caps::default());
    let started = Instant::now();
    backtest
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap();
    assert!(
        started.elapsed() >= Duration::from_millis(350),
        "{:?}",
        started.elapsed()
    );
    assert_eq!(stand.received().await.len(), 2);
}

#[tokio::test]
async fn a_cancelled_run_stops_waiting_for_its_place() {
    let stand = Stand::new().await;
    stand.serve(MESSAGES, "rows_empty").await;
    let backtest = GraylogBacktest::on(Pacer::new(1, Duration::from_hours(1)), Caps::default());
    backtest
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap();
    stand.cancel.cancel();
    let error = backtest
        .rows(stand.cx(), &rows_request("x", &[], span()))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert_eq!(stand.received().await.len(), 1);
}

// ---- bins ----

#[tokio::test]
async fn bins_are_counted_per_bin_window_and_group() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_request(
                &["src_ip"],
                window("2026-12-01T10:00:00Z", "2026-12-01T10:10:00Z"),
                5,
            ),
        )
        .await
        .unwrap();
    let bin = |start: &str, count: u64, ip: &str| Bin {
        start: at(start),
        count,
        group: vec![ip.to_owned()],
    };
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T10:00:00Z", 3, "10.0.0.1"),
            bin("2026-12-01T10:00:00Z", 12, "10.0.0.2"),
            bin("2026-12-01T10:05:00Z", 3, "10.0.0.1"),
            bin("2026-12-01T10:05:00Z", 12, "10.0.0.2"),
        ]
    );
    assert!(!bins.truncated && !bins.partial);
    assert_eq!(
        stand.bodies().await,
        [
            json!({
                "query": "action:deny",
                "streams": [STREAM_ID],
                "timerange": {"type": "absolute", "from": "2026-12-01T10:00:00.000Z",
                              "to": "2026-12-01T10:04:59.999Z"},
                "group_by": [{"field": "src_ip", "limit": 10000}],
                "metrics": [{"function": "count"}],
            }),
            json!({
                "query": "action:deny",
                "streams": [STREAM_ID],
                "timerange": {"type": "absolute", "from": "2026-12-01T10:05:00.000Z",
                              "to": "2026-12-01T10:09:59.999Z"},
                "group_by": [{"field": "src_ip", "limit": 10000}],
                "metrics": [{"function": "count"}],
            }),
        ]
    );
}

#[tokio::test]
async fn the_last_bin_is_cut_at_the_span() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_one_group").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_request(
                &["src_ip"],
                window("2026-12-01T10:00:00Z", "2026-12-01T10:07:00Z"),
                5,
            ),
        )
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 2);
    assert_eq!(bins.bins[1].start, at("2026-12-01T10:05:00Z"));
    let bodies = stand.bodies().await;
    assert_eq!(bodies[1]["timerange"]["to"], "2026-12-01T10:06:59.999Z");
}

#[tokio::test]
async fn an_aggregation_of_zero_buckets_is_no_bin_and_not_truncated() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_empty").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 10))
        .await
        .unwrap();
    assert_eq!(bins, opentide_connectors::backtest::Bins::default());
}

#[tokio::test]
async fn a_count_of_the_whole_query_is_a_bin_even_at_zero() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_zero").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&[], off_grid_span(), 10))
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [Bin {
            start: at("2026-12-01T10:03:00Z"),
            count: 0,
            group: Vec::new(),
        }]
    );
    // Graylog refuses an empty `group_by` (`400`); a count of the whole is
    // grouped by the `timestamp` every message has, in day buckets.
    assert_eq!(
        stand.bodies().await[0]["group_by"],
        json!([{"field": "timestamp", "timeunit": "1d"}])
    );
}

/// Graylog 6.3 answers `group_by: []` with `400` (`groupings must not be
/// empty`), which every filter-only rule's folded replay sent: the rule was
/// `unreachable` with `query_rejected` and nothing was counted. No request of
/// the backtester may carry an empty grouping, and the day buckets of a count
/// of the whole are one bin and one source count.
#[tokio::test]
async fn no_count_is_asked_with_an_empty_grouping_and_its_day_buckets_are_summed() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_two_rows").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&[], off_grid_span(), 10))
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [Bin {
            start: at("2026-12-01T10:03:00Z"),
            count: 12,
            group: Vec::new(),
        }]
    );
    let events = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&["winlogs"], span()))
        .await
        .unwrap();
    assert_eq!(events.events, 12);
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 2);
    for body in bodies {
        assert_eq!(
            body["group_by"],
            json!([{"field": "timestamp", "timeunit": "1d"}]),
            "{body}"
        );
    }
}

/// One request counts every bin of a span when the bin's width divides a day
/// and the span starts on a multiple of it from a UTC midnight (#3811): the
/// buckets Graylog keys on multiples of `timeunit` are the bins, across a
/// midnight too, and a bucket with no message is no bin.
#[tokio::test]
async fn an_aligned_span_is_one_request_and_its_buckets_are_the_bins_across_a_midnight() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_midnight").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_request(
                &[],
                window("2026-12-01T23:30:00Z", "2026-12-02T00:30:00Z"),
                5,
            ),
        )
        .await
        .unwrap();
    let bin = |start: &str, count: u64| Bin {
        start: at(start),
        count,
        group: Vec::new(),
    };
    assert_eq!(
        bins.bins,
        [
            bin("2026-12-01T23:55:00Z", 3),
            bin("2026-12-02T00:00:00Z", 5),
            bin("2026-12-02T00:10:00Z", 2),
        ]
    );
    assert!(!bins.truncated && !bins.partial);
    assert_eq!(
        stand.bodies().await,
        [json!({
            "query": "action:deny",
            "streams": [STREAM_ID],
            "timerange": {"type": "absolute", "from": "2026-12-01T23:30:00.000Z",
                          "to": "2026-12-02T00:29:59.999Z"},
            "group_by": [{"field": "timestamp", "timeunit": "5m"}],
            "metrics": [{"function": "count"}],
        })]
    );
}

/// A 14-day window of 5-minute bins is 4,032 bins; with the five minutes of
/// lookback that start the span before a midnight it is 15 chunks of a day:
/// 15 requests, not one per bin.
#[tokio::test]
async fn fourteen_days_of_five_minute_bins_and_a_lookback_are_fifteen_requests() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_request(
                &[],
                window("2026-11-30T23:55:00Z", "2026-12-15T00:00:00Z"),
                5,
            ),
        )
        .await;
    let bins = bins.unwrap();
    assert!(bins.bins.is_empty() && !bins.truncated);
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 15, "{bodies:?}");
    assert!(
        bodies
            .iter()
            .all(|body| body["group_by"] == json!([{"field": "timestamp", "timeunit": "5m"}]))
    );
}

/// A width that does not divide a day, a span that does not start on the grid
/// and a bin with columns each keep a request per bin.
#[tokio::test]
async fn a_bin_off_the_days_grid_is_one_request_per_bin() {
    // 7 minutes does not divide a day.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_request(
                &[],
                window("2026-12-01T10:00:00Z", "2026-12-01T10:21:00Z"),
                7,
            ),
        )
        .await
        .unwrap();
    assert_eq!(stand.bodies().await.len(), 3);
    // A span that starts between two 5-minute bins.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_request(
                &[],
                window("2026-12-01T10:02:00Z", "2026-12-01T10:17:00Z"),
                5,
            ),
        )
        .await
        .unwrap();
    assert_eq!(stand.bodies().await.len(), 3);
    for body in stand.bodies().await {
        assert_eq!(
            body["group_by"],
            json!([{"field": "timestamp", "timeunit": "1d"}])
        );
    }
}

#[tokio::test]
async fn a_grouping_at_its_limit_is_truncated_and_one_below_is_not() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    let at_limit = Caps {
        group_limit: 2,
        ..Caps::default()
    };
    let bins = backtester(at_limit)
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 10))
        .await
        .unwrap();
    assert!(bins.truncated);
    let below = Caps {
        group_limit: 3,
        ..Caps::default()
    };
    let bins = backtester(below)
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 10))
        .await
        .unwrap();
    assert!(!bins.truncated);
    // A count of the whole query has no grouping to cut.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_two_rows").await;
    let bins = backtester(at_limit)
        .bins(stand.cx(), &bins_request(&[], span(), 10))
        .await
        .unwrap();
    assert!(!bins.truncated);
}

#[tokio::test]
async fn more_bins_than_the_cap_are_cut_after_the_last_sent_and_truncated() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_one_group").await;
    let caps = Caps {
        max_bins: 2,
        ..Caps::default()
    };
    let bins = backtester(caps)
        .bins(
            stand.cx(),
            &bins_request(
                &["src_ip"],
                window("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z"),
                5,
            ),
        )
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 2);
    assert!(bins.truncated);
    assert_eq!(stand.received().await.len(), 2);
    // Exactly the cap is complete.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_one_group").await;
    let bins = backtester(caps)
        .bins(
            stand.cx(),
            &bins_request(
                &["src_ip"],
                window("2026-12-01T10:00:00Z", "2026-12-01T10:10:00Z"),
                5,
            ),
        )
        .await
        .unwrap();
    assert!(!bins.truncated);
}

#[tokio::test]
async fn more_bins_than_max_rows_are_cut_and_truncated() {
    // Each bin answers 2 groups; 3 bins of 5 minutes are 6 in all.
    let three_bins = window("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z");
    for (cap, count, truncated) in [(7, 6, false), (6, 6, false), (5, 5, true), (3, 3, true)] {
        let stand = Stand::new().await;
        stand.serve(AGGREGATE, "agg_grouped").await;
        let caps = Caps {
            max_rows: cap,
            ..Caps::default()
        };
        let bins = backtester(caps)
            .bins(stand.cx(), &bins_request(&["src_ip"], three_bins, 5))
            .await
            .unwrap();
        assert_eq!(
            (bins.bins.len(), bins.truncated),
            (count, truncated),
            "cap {cap}"
        );
    }
}

#[tokio::test]
async fn a_partial_aggregation_is_partial() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_partial").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 10))
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 1);
    assert!(bins.partial);
}

#[tokio::test]
async fn only_the_count_column_by_name_is_a_count() {
    let unreadable =
        "Graylog answered the aggregation on graylog-prod with a body that cannot be read";
    for name in ["agg_no_count_column", "agg_bad_count"] {
        let stand = Stand::new().await;
        stand.serve(AGGREGATE, name).await;
        let error = backtester(Caps::default())
            .bins(stand.cx(), &bins_request(&["src_ip"], span(), 10))
            .await
            .unwrap_err();
        assert_eq!(error.to_string(), unreadable, "{name}");
    }
    // A group column the answer does not hold.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_no_group_column").await;
    let error = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 10))
        .await
        .unwrap_err();
    assert_eq!(error.to_string(), unreadable);
}

#[tokio::test]
async fn a_bin_cut_short_first_is_inconclusive_and_later_keeps_the_bins_read() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "gateway_timeout").await;
    let error = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 5))
        .await
        .unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Graylog did not answer the aggregation on graylog-prod in time"
    );
    assert_eq!(stand.received().await.len(), 1);

    let stand = Stand::new().await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"timerange": {"from": "2026-12-01T10:00:00.000Z"}}),
            "agg_one_group",
        )
        .await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"timerange": {"from": "2026-12-01T10:05:00.000Z"}}),
            "gateway_timeout",
        )
        .await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 5))
        .await
        .unwrap();
    assert_eq!(bins.bins.len(), 1);
    assert!(bins.truncated);
    assert_eq!(stand.received().await.len(), 2);
}

#[tokio::test]
async fn a_bin_shorter_than_a_second_is_refused_unsent() {
    let stand = Stand::new().await;
    let mut request = bins_request(&[], span(), 1);
    request.bin = Duration::from_millis(500);
    let error = backtester(Caps::default())
        .bins(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "a bin must be at least a second (graylog 'graylog-prod')"
    );
    assert!(stand.received().await.is_empty());
}

// ---- source events ----

#[tokio::test]
async fn source_events_are_counted_on_the_rules_streams() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_events").await;
    let events = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&["winlogs", "sysmon"], span()))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 1_840_233,
            partial: false,
        }
    );
    assert_eq!(
        stand.bodies().await,
        [json!({
            "query": "*",
            "streams": [OTHER_STREAM_ID, STREAM_ID],
            "timerange": {"type": "absolute", "from": "2026-12-01T10:00:00.000Z",
                          "to": "2026-12-01T10:09:59.999Z"},
            "group_by": [{"field": "timestamp", "timeunit": "1d"}],
            "metrics": [{"function": "count"}],
        })]
    );
}

/// A default `streams` written as one string is the one stream, as compile reads
/// it (#3782): a replay's rows and the data-presence count name its id, never
/// `[]`, which Graylog reads as every stream.
#[tokio::test]
async fn a_default_stream_written_as_one_string_is_replayed_and_counted_as_one_stream() {
    let stand = Stand::with_streams(true, "streams = \"sysmon\"\n").await;
    stand.serve(MESSAGES, "rows_empty").await;
    backtester(Caps::default())
        .rows(
            stand.cx(),
            &rows_request("action:deny", &["source"], span()),
        )
        .await
        .unwrap();
    assert_eq!(stand.bodies().await[0]["streams"], json!([STREAM_ID]));

    let stand = Stand::with_streams(true, "streams = \"sysmon\"\n").await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    backtester(Caps::default())
        .source_events(stand.cx(), &default_request(&[]))
        .await
        .unwrap();
    assert_eq!(stand.bodies().await[0]["streams"], json!([STREAM_ID]));
}

#[tokio::test]
async fn a_source_count_without_sources_is_on_the_tenants_streams() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_events").await;
    backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&[], span()))
        .await
        .unwrap();
    assert_eq!(stand.bodies().await[0]["streams"], json!([STREAM_ID]));
}

#[tokio::test]
async fn a_source_count_sums_its_rows_and_says_when_it_is_partial() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_two_rows").await;
    let events = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&[], span()))
        .await
        .unwrap();
    assert_eq!(events.events, 12);
    assert!(!events.partial);
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_partial").await;
    let events = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&[], span()))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 9,
            partial: true,
        }
    );
}

#[tokio::test]
async fn a_stream_alias_the_tenant_does_not_define_is_refused_unsent() {
    let stand = Stand::new().await;
    let error = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&["nope"], span()))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert!(
        error
            .to_string()
            .starts_with("graylog_alias_unknown: stream alias(es) nope"),
        "{error}"
    );
    assert!(stand.received().await.is_empty());
}

#[tokio::test]
async fn a_source_count_filters_by_stream_alone_never_by_the_rules_query() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "count_events").await;
    let mut request = source_request(&[], span());
    request.filter = SourceFilter::new(["sysmon"], "user:root AND action:deny");
    backtester(Caps::default())
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(stand.bodies().await[0]["query"], "*");
}

#[tokio::test]
async fn a_rule_with_no_stream_and_a_tenant_with_none_cannot_be_counted_and_is_not_zero() {
    let stand = Stand::without_streams().await;
    let error = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&[], span()))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "the rule names no stream and the tenant has none, so its source cannot be counted \
         (graylog 'graylog-prod')"
    );
    assert!(stand.received().await.is_empty());
}

fn default_request(filter_sources: &[&str]) -> SourceRequest {
    let mut request = source_request(filter_sources, span());
    request.origin = opentide_connectors::backtest::SourceOrigin::TenantDefault;
    request.scope = Vec::new();
    // What the query adds: the planner sends none, and the default is the
    // tenant's whatever sources a filter names.
    request.filter = SourceFilter::new(filter_sources.iter().copied(), "");
    request
}

#[tokio::test]
async fn a_rule_that_reads_the_tenants_default_is_counted_over_the_tenants_streams() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    let backtest = backtester(Caps::default());
    backtest
        .source_events(stand.cx(), &default_request(&[]))
        .await
        .unwrap();
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 1);
    // The tenant's default (`sysmon`), never a filter and never a stream the
    // rule did not name.
    assert_eq!(bodies[0]["streams"], json!([STREAM_ID]));
    assert_eq!(bodies[0]["query"], json!("*"));
}

#[tokio::test]
async fn the_tenants_default_is_read_even_if_the_filter_names_other_sources() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    backtester(Caps::default())
        .source_events(stand.cx(), &default_request(&["winlogs"]))
        .await
        .unwrap();
    assert_eq!(stand.bodies().await[0]["streams"], json!([STREAM_ID]));
}

#[tokio::test]
async fn a_tenant_with_no_default_streams_leaves_the_default_count_unanswered_and_unsent() {
    let stand = Stand::without_streams().await;
    let error = backtester(Caps::default())
        .source_events(stand.cx(), &default_request(&[]))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert!(stand.received().await.is_empty());
}

#[tokio::test]
async fn a_source_count_that_is_cut_has_no_count() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "gateway_timeout").await;
    let error = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&[], span()))
        .await
        .unwrap_err();
    assert!(
        matches!(&error, ConnectorError::Inconclusive { status: 504, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Graylog did not answer the source count on graylog-prod in time"
    );
}

#[tokio::test]
async fn an_empty_span_counts_nothing_and_sends_nothing() {
    let stand = Stand::new().await;
    let start = "2026-12-01T10:00:00Z";
    let events = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&[], window(start, start)))
        .await
        .unwrap();
    assert_eq!(events, SourceEvents::default());
    assert!(stand.received().await.is_empty());
}

// ---- read-only ----

#[tokio::test]
async fn a_whole_backtest_sends_only_the_two_search_posts() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_two").await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    let backtest = backtester(Caps::default());
    backtest
        .rows(stand.cx(), &rows_request("x", &["source"], span()))
        .await
        .unwrap();
    backtest
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 5))
        .await
        .unwrap();
    backtest
        .source_events(stand.cx(), &source_request(&["sysmon"], span()))
        .await
        .unwrap();
    let mut received = stand.received().await;
    received.sort();
    received.dedup();
    assert_eq!(
        received,
        ["POST /api/search/aggregate", "POST /api/search/messages"]
    );
    assert_eq!(stand.received().await.len(), 5);
    assert_eq!(stand.http.writes_taken(), 0);
}

// ---- the rule's own streams (#3719) ----

fn scoped(streams: &[&str]) -> Vec<String> {
    streams.iter().map(|stream| (*stream).to_owned()).collect()
}

#[tokio::test]
async fn rows_bins_and_counts_read_the_streams_the_block_names_not_the_tenants() {
    let stand = Stand::new().await;
    stand.serve_rows("rows_two").await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    let backtest = backtester(Caps::default());
    let mut rows = rows_request("x", &["source"], span());
    rows.scope = scoped(&["winlogs"]);
    backtest.rows(stand.cx(), &rows).await.unwrap();
    let mut bins = bins_request(&["src_ip"], span(), 10);
    bins.scope = scoped(&["winlogs", "sysmon"]);
    backtest.bins(stand.cx(), &bins).await.unwrap();
    let mut source = source_request(&["sysmon"], span());
    source.scope = scoped(&["winlogs"]);
    backtest.source_events(stand.cx(), &source).await.unwrap();
    let streams: Vec<Value> = stand
        .bodies()
        .await
        .iter()
        .map(|body| body["streams"].clone())
        .collect();
    // The rows' two requests, the bins' one, the count's one. The tenant's
    // default (`sysmon`) and the filter's sources are not read beside a scope.
    assert_eq!(
        streams,
        [
            json!([OTHER_STREAM_ID]),
            json!([OTHER_STREAM_ID]),
            json!([OTHER_STREAM_ID, STREAM_ID]),
            json!([OTHER_STREAM_ID]),
        ]
    );
}

#[tokio::test]
async fn a_streams_only_count_reads_the_blocks_streams_with_no_query_filter() {
    // The planner's request for a Graylog rule: the streams are the block's,
    // the Lucene query names none, so the filter is empty.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "agg_grouped").await;
    let backtest = backtester(Caps::default());
    assert!(backtest.counts_scope_source());
    let mut source = source_request(&[], span());
    source.origin = opentide_connectors::backtest::SourceOrigin::Scope;
    source.scope = scoped(&["winlogs"]);
    source.filter = SourceFilter::default();
    backtest.source_events(stand.cx(), &source).await.unwrap();
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 1);
    assert_eq!(bodies[0]["streams"], json!([OTHER_STREAM_ID]));
    assert_eq!(bodies[0]["query"], json!("*"));
}

#[tokio::test]
async fn an_alias_the_block_names_that_the_tenant_does_not_define_is_refused_unsent() {
    let stand = Stand::new().await;
    let backtest = backtester(Caps::default());
    let mut rows = rows_request("x", &[], span());
    rows.scope = scoped(&["nope"]);
    let error = backtest.rows(stand.cx(), &rows).await.unwrap_err();
    assert!(
        error
            .to_string()
            .starts_with("graylog_alias_unknown: stream alias(es) nope"),
        "{error}"
    );
    let mut bins = bins_request(&[], span(), 10);
    bins.scope = scoped(&["nope"]);
    assert!(matches!(
        backtest.bins(stand.cx(), &bins).await.unwrap_err(),
        ConnectorError::Refused { .. }
    ));
    assert!(stand.received().await.is_empty());
}

#[tokio::test]
async fn a_raw_stream_id_is_refused_as_deploy_refuses_it() {
    let stand = Stand::new().await;
    let backtest = backtester(Caps::default());
    // 24 hex digits: the query runner takes it as an id, deploy refuses it.
    let raw = "65f0c0ffee0123456789ffff";
    let mut rows = rows_request("x", &[], span());
    rows.scope = scoped(&[raw]);
    let error = backtest.rows(stand.cx(), &rows).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        format!(
            "graylog_alias_unknown: stream alias(es) {raw} are not in tenant graylog-prod's \
             stream_ids table"
        )
    );
    // The id of a table entry named by its id is not its alias either.
    let mut source = source_request(&[], span());
    source.scope = scoped(&[STREAM_ID]);
    assert!(matches!(
        backtest
            .source_events(stand.cx(), &source)
            .await
            .unwrap_err(),
        ConnectorError::Refused { .. }
    ));
    assert!(stand.received().await.is_empty());
}

// ---- where the data starts: the retention of the rule's streams (#3818) ---

/// An answer to the message search whose oldest message is `age` old.
fn oldest_answered(age: Duration) -> ResponseTemplate {
    let at = jiff::Timestamp::now() - jiff::SignedDuration::try_from(age).unwrap();
    ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "timestamp"}],
        "datarows": [[at.to_string()]],
    }))
}

async fn mount_oldest(stand: &Stand, template: ResponseTemplate) {
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .respond_with(template)
        .mount(&stand.server)
        .await;
}

/// The age is counted, and the oldest message looked for, back from the instant
/// given, not from the clock.
#[tokio::test]
async fn the_retention_is_counted_back_from_the_instant_given() {
    let stand = Stand::new().await;
    mount_oldest(&stand, oldest_answered(Duration::from_hours(30 * 24))).await;
    let now = jiff::Timestamp::now() - Duration::from_hours(25 * 24);
    let kept = backtester(Caps::default())
        .retention(stand.cx(), now, &["sysmon".to_owned()])
        .await
        .unwrap()
        .unwrap();
    let five_days = Duration::from_hours(5 * 24);
    assert!(
        kept >= five_days && kept <= five_days + Duration::from_hours(1),
        "{kept:?}"
    );
    let to = stand.bodies().await[0]["timerange"]["to"]
        .as_str()
        .unwrap()
        .parse::<jiff::Timestamp>()
        .unwrap();
    assert!(to <= now, "{to} is after {now}");
}

/// How old the oldest message of the rule's streams is: its streams, no query
/// filter, sorted by time, a page of one.
#[tokio::test]
async fn the_retention_is_the_age_of_the_oldest_message_of_the_rules_streams() {
    let stand = Stand::new().await;
    mount_oldest(&stand, oldest_answered(Duration::from_hours(5 * 24))).await;
    let kept = backtester(Caps::default())
        .retention(stand.cx(), jiff::Timestamp::now(), &["sysmon".to_owned()])
        .await
        .unwrap()
        .unwrap();
    let five_days = Duration::from_hours(5 * 24);
    // Rounded up to the hour: never before the data (a start that is early
    // loses no alert, one that is late does).
    assert!(
        kept >= five_days && kept <= five_days + Duration::from_hours(1),
        "{kept:?}"
    );
    assert_eq!(kept.as_secs() % 3_600, 0, "{kept:?}");
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 1);
    let body = &bodies[0];
    assert_eq!(body["query"], "*");
    assert_eq!(body["streams"], json!([STREAM_ID]));
    assert_eq!(body["fields"], json!(["timestamp"]));
    assert_eq!(
        (
            &body["sort"],
            &body["sort_order"],
            &body["from"],
            &body["size"]
        ),
        (&json!("timestamp"), &json!("asc"), &json!(0), &json!(1))
    );
    assert_eq!(body["timerange"]["type"], "absolute");
    // The start of the data is looked for over the longest window, 91 days,
    // to the last millisecond before now.
    let stamp = |key: &str| {
        body["timerange"][key]
            .as_str()
            .unwrap()
            .parse::<jiff::Timestamp>()
            .unwrap()
    };
    assert_eq!(
        stamp("to").duration_since(stamp("from")),
        jiff::SignedDuration::from_hours(91 * 24) - jiff::SignedDuration::from_millis(1)
    );
    assert!(backtester(Caps::default()).retention_reads_sources());
}

/// With no stream named the tenant's default streams are the rule's.
#[tokio::test]
async fn a_rule_with_no_stream_asks_for_the_tenants_default_streams() {
    let stand = Stand::new().await;
    mount_oldest(&stand, oldest_answered(Duration::from_hours(48))).await;
    backtester(Caps::default())
        .retention(stand.cx(), jiff::Timestamp::now(), &[])
        .await
        .unwrap();
    assert_eq!(stand.bodies().await[0]["streams"], json!([STREAM_ID]));
}

/// No message in the horizon is no start of data to report; with no stream to
/// ask nothing is sent.
#[tokio::test]
async fn streams_with_no_message_and_no_stream_at_all_have_no_start() {
    let stand = Stand::new().await;
    mount_oldest(
        &stand,
        ResponseTemplate::new(200).set_body_json(json!({
            "schema": [{"column_type": "field", "field": "timestamp"}],
            "datarows": [],
        })),
    )
    .await;
    assert_eq!(
        backtester(Caps::default())
            .retention(stand.cx(), jiff::Timestamp::now(), &["sysmon".to_owned()])
            .await
            .unwrap(),
        None
    );
    let stand = Stand::with_streams(true, "").await;
    assert_eq!(
        backtester(Caps::default())
            .retention(stand.cx(), jiff::Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
    assert!(stand.requests().await.is_empty());
}

/// An answer in part, a cut search, a refusal and a body that is not a
/// message answer leave the retention unknown (an error the caller treats as
/// "unknown", and measures the rule all the same), never a start.
#[tokio::test]
async fn a_partial_cut_or_unreadable_answer_leaves_the_retention_unknown() {
    let partial = ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "timestamp"}],
        "datarows": [["2026-12-01T10:00:00.000Z"]],
        "errors": [{"description": VENDOR_WORDS}],
    }));
    let no_time = ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "source"}],
        "datarows": [["a"]],
    }));
    let bad_time = ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "timestamp"}],
        "datarows": [["yesterday"]],
    }));
    for (name, template) in [
        ("partial", partial),
        ("cut", ResponseTemplate::new(504)),
        ("refused", ResponseTemplate::new(403)),
        ("no timestamp column", no_time),
        ("a time that is not one", bad_time),
    ] {
        let stand = Stand::new().await;
        mount_oldest(&stand, template).await;
        let error = backtester(Caps::default())
            .retention(stand.cx(), jiff::Timestamp::now(), &["sysmon".to_owned()])
            .await
            .unwrap_err();
        assert!(!error_text(&error).contains(VENDOR_WORDS), "{name}");
    }
}

/// What the command reads the start of the data through (`read_retention`)
/// says `RetentionUnknown` for each answer Graylog cannot be read a start
/// from, so the executor measures the rule with the note `retention_unknown`
/// and no clip (specs/backtest.md 1.10); a good answer is the age.
#[tokio::test]
async fn each_start_of_data_that_cannot_be_read_is_retention_unknown_to_the_command() {
    use opentide_connectors::backtest::exec::{RetentionUnknown, read_retention};
    let in_part = ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "timestamp"}],
        "datarows": [["2026-12-01T10:00:00.000Z"]],
        "errors": [{"description": VENDOR_WORDS}],
    }));
    let no_column = ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "source"}],
        "datarows": [["a"]],
    }));
    let no_time = ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "timestamp"}],
        "datarows": [["yesterday"]],
    }));
    let not_json = ResponseTemplate::new(200).set_body_string("not json");
    let sources = ["sysmon".to_owned()];
    for (name, template) in [
        ("partial", in_part),
        ("cut", ResponseTemplate::new(504)),
        ("refused", ResponseTemplate::new(403)),
        ("failed", ResponseTemplate::new(500)),
        ("no timestamp column", no_column),
        ("a time that is not one", no_time),
        ("not json", not_json),
    ] {
        let stand = Stand::new().await;
        mount_oldest(&stand, template).await;
        let read = read_retention(
            &backtester(Caps::default()),
            stand.cx(),
            jiff::Timestamp::now(),
            None,
            &sources,
        )
        .await;
        assert_eq!(read, Err(RetentionUnknown), "{name}");
    }
    let stand = Stand::new().await;
    mount_oldest(&stand, oldest_answered(Duration::from_hours(5 * 24))).await;
    let kept = read_retention(
        &backtester(Caps::default()),
        stand.cx(),
        jiff::Timestamp::now(),
        None,
        &sources,
    )
    .await
    .unwrap()
    .unwrap();
    assert!(kept >= Duration::from_hours(5 * 24), "{kept:?}");
}

/// The age is rounded up to the hour, never down: 10 minutes is an hour, an
/// exact hour stays, an hour and a second is two.
#[tokio::test]
async fn the_age_is_rounded_up_to_the_hour_never_down() {
    for (age, hours) in [
        (Duration::from_mins(10), 1),
        (Duration::from_hours(3) + Duration::from_mins(1), 4),
        (Duration::from_hours(48) + Duration::from_secs(30), 49),
    ] {
        let stand = Stand::new().await;
        mount_oldest(&stand, oldest_answered(age)).await;
        let kept = backtester(Caps::default())
            .retention(stand.cx(), jiff::Timestamp::now(), &["sysmon".to_owned()])
            .await
            .unwrap()
            .unwrap();
        assert_eq!(kept, Duration::from_hours(hours), "{age:?}");
    }
}

// ---- the bucketed count of bins (#3811) ----------------------------------

fn bins_over(bin_seconds: u64, span: TimeWindow) -> BinsRequest {
    BinsRequest {
        bin: Duration::from_secs(bin_seconds),
        ..bins_request(&[], span, 5)
    }
}

fn bin_at(start: &str, count: u64) -> Bin {
    Bin {
        start: at(start),
        count,
        group: Vec::new(),
    }
}

/// A width that divides a day but a start that is not a multiple of it, and
/// the reverse: a width that does not divide a day on a start that is.
/// Either alone is a request per bin.
#[tokio::test]
async fn each_condition_of_the_grid_alone_keeps_a_request_per_bin() {
    // 7 minutes, from 1796083200 + 420 - (1796083200 % 420): a multiple of
    // 420 seconds, which does not divide a day.
    let on_grid = jiff::Timestamp::from_second(1_796_083_200 + 420 - 1_796_083_200 % 420).unwrap();
    assert_eq!(on_grid.as_second() % 420, 0);
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(
                420,
                TimeWindow {
                    start: on_grid,
                    end: on_grid + jiff::SignedDuration::from_secs(21 * 60),
                },
            ),
        )
        .await
        .unwrap();
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 3);
    assert!(
        bodies
            .iter()
            .all(|body| body["group_by"][0]["timeunit"] == "1d")
    );
    // 5 minutes divides a day; the start is a minute past the grid.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(300, window("2026-12-01T10:01:00Z", "2026-12-01T10:16:00Z")),
        )
        .await
        .unwrap();
    assert_eq!(stand.bodies().await.len(), 3);
}

/// The half-open chunk: a bucket at the chunk's first instant and one at its
/// last bin are in it; one at its end, or before its start, is another clock's
/// and sends the chunk's bins a request each.
#[tokio::test]
async fn a_bucket_at_the_chunks_start_and_last_bin_is_in_one_at_its_end_or_before_it_is_not() {
    let day = window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
    let stand = Stand::new().await;
    stand
        .serve(AGGREGATE, "buckets_at_chunk_start_and_last")
        .await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_over(300, day))
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [
            bin_at("2026-12-01T00:00:00Z", 3),
            bin_at("2026-12-01T23:55:00Z", 2)
        ]
    );
    assert_eq!(stand.bodies().await.len(), 1);
    for name in ["buckets_at_chunk_end", "buckets_before_chunk"] {
        let stand = Stand::new().await;
        // The bucketed request is the one with a `5m` grouping; every per-bin
        // request counts 5 and none is dropped.
        stand
            .serve_when(AGGREGATE, json!({"group_by": [{"timeunit": "5m"}]}), name)
            .await;
        stand.serve(AGGREGATE, "count_events").await;
        let bins = backtester(Caps::default())
            .bins(stand.cx(), &bins_over(300, day))
            .await
            .unwrap();
        // One bucketed request, then a request for each of the day's 288 bins.
        assert_eq!(stand.bodies().await.len(), 1 + 288, "{name}");
        assert_eq!(bins.bins.len(), 288, "{name}");
        assert!(bins.bins.iter().all(|bin| bin.count == 1_840_233), "{name}");
    }
}

/// Graylog's buckets on another clock (+05:30: the half hours) are not
/// dropped: the chunk is read a request per bin, whose counts are the answer.
#[tokio::test]
async fn buckets_on_another_clock_send_the_chunk_to_a_request_per_bin_and_are_never_dropped() {
    let stand = Stand::new().await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"group_by": [{"timeunit": "1h"}]}),
            "buckets_kolkata",
        )
        .await;
    stand.serve(AGGREGATE, "count_two_rows").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(3600, window("2026-12-01T10:00:00Z", "2026-12-01T12:00:00Z")),
        )
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [
            bin_at("2026-12-01T10:00:00Z", 12),
            bin_at("2026-12-01T11:00:00Z", 12)
        ]
    );
    assert_eq!(stand.bodies().await.len(), 3);
}

/// An off-grid bucket with no message (at 10:15 of a half-hour grid, and at the
/// window's own end) is nothing to drop: no fallback, one request.
#[tokio::test]
async fn an_off_grid_bucket_with_no_message_is_ignored() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_zero_off_grid").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(1800, window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")),
        )
        .await
        .unwrap();
    assert_eq!(bins.bins, [bin_at("2026-12-01T10:00:00Z", 5)]);
    assert_eq!(stand.bodies().await.len(), 1);
}

/// A key with a fraction of a second is not on the grid, whatever the second.
#[tokio::test]
async fn a_bucket_keyed_at_a_fraction_of_a_second_is_off_the_grid() {
    let stand = Stand::new().await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"group_by": [{"timeunit": "30m"}]}),
            "buckets_fractional_second",
        )
        .await;
    stand.serve(AGGREGATE, "count_events").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(1800, window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")),
        )
        .await
        .unwrap();
    // The bucketed request, then a request for each of the two bins.
    assert_eq!(stand.bodies().await.len(), 3);
    assert_eq!(bins.bins.len(), 2);
}

/// Buckets across a chunk boundary of a 14-day span are each mapped to the
/// bin they start, and each chunk is asked for its own day.
#[tokio::test]
async fn buckets_across_a_chunk_boundary_are_mapped_to_their_bins() {
    let stand = Stand::new().await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"timerange": {"from": "2026-12-01T00:00:00.000Z"}}),
            "buckets_day_one",
        )
        .await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"timerange": {"from": "2026-12-02T00:00:00.000Z"}}),
            "buckets_day_two",
        )
        .await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(300, window("2026-12-01T00:00:00Z", "2026-12-15T00:00:00Z")),
        )
        .await
        .unwrap();
    assert_eq!(
        bins.bins,
        [
            bin_at("2026-12-01T23:55:00Z", 6),
            bin_at("2026-12-02T00:00:00Z", 7),
            bin_at("2026-12-02T00:05:00Z", 8),
        ]
    );
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 14);
    assert_eq!(bodies[0]["timerange"]["to"], "2026-12-01T23:59:59.999Z");
}

/// The bucketed path says when its read was cut or partial, as a per-bin one
/// does: partial is kept, a cut after a read is `truncated`, and a cut first
/// is no answer.
#[tokio::test]
async fn a_partial_or_cut_bucketed_read_says_so() {
    let two_days = window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z");
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_partial").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_over(300, two_days))
        .await
        .unwrap();
    assert!(bins.partial);
    // A partial answer in the window of its only chunk: one request, partial,
    // its bucket kept (not a per-bin read that says it for it).
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_partial_in_window").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(300, window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z")),
        )
        .await
        .unwrap();
    assert!(bins.partial && !bins.truncated);
    assert_eq!(bins.bins, [bin_at("2026-12-01T10:00:00Z", 5)]);
    assert_eq!(stand.bodies().await.len(), 1);
    // The second chunk is cut by the gateway: what was read is kept.
    let stand = Stand::new().await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"timerange": {"from": "2026-12-02T00:00:00.000Z"}}),
            "gateway_timeout",
        )
        .await;
    stand.serve(AGGREGATE, "buckets_day_one").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_over(300, two_days))
        .await
        .unwrap();
    assert!(bins.truncated);
    assert_eq!(bins.bins, [bin_at("2026-12-01T23:55:00Z", 6)]);
    // The first chunk is cut: nothing was read.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "gateway_timeout").await;
    let error = backtester(Caps::default())
        .bins(stand.cx(), &bins_over(300, two_days))
        .await
        .unwrap_err();
    assert!(
        opentide_connectors::error::is_inconclusive(504)
            && matches!(error, ConnectorError::Inconclusive { .. }),
        "{error:?}"
    );
    // More chunks than the cap are `truncated` after the last one sent.
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    let capped = Caps {
        max_bins: 1,
        ..Caps::default()
    };
    let bins = backtester(capped)
        .bins(stand.cx(), &bins_over(300, two_days))
        .await
        .unwrap();
    assert!(bins.truncated);
    assert_eq!(stand.bodies().await.len(), 1);
}

/// A bin so narrow that a day of it would be more buckets than a grouping
/// holds asks for fewer whole bins a request: 9,000 one-second buckets.
#[tokio::test]
async fn a_chunk_never_asks_for_more_buckets_than_a_grouping_holds() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "buckets_empty").await;
    backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_over(1, window("2026-12-01T00:00:00Z", "2026-12-01T05:00:00Z")),
        )
        .await
        .unwrap();
    let bodies = stand.bodies().await;
    // 5 hours are 18,000 seconds: two chunks of 9,000.
    assert_eq!(bodies.len(), 2);
    assert_eq!(bodies[0]["timerange"]["to"], "2026-12-01T02:29:59.999Z");
    assert_eq!(
        bodies[0]["group_by"],
        json!([{"field": "timestamp", "timeunit": "1s"}])
    );
}

/// A rule has data from the day every stream it reads has some: the start is
/// the youngest of the streams' oldest messages, so an old stream does not hide
/// a young one. One search a stream.
#[tokio::test]
async fn the_start_of_a_rule_with_two_streams_is_the_younger_ones() {
    let stand = Stand::new().await;
    // `sysmon` holds ten days, `winlogs` two.
    for (id, age) in [(STREAM_ID, 10 * 24), (OTHER_STREAM_ID, 2 * 24)] {
        Mock::given(method("POST"))
            .and(path(MESSAGES))
            .and(body_partial_json(json!({"streams": [id]})))
            .respond_with(oldest_answered(Duration::from_hours(age)))
            .mount(&stand.server)
            .await;
    }
    for aliases in [["sysmon", "winlogs"], ["winlogs", "sysmon"]] {
        let aliases: Vec<String> = aliases.iter().map(|alias| (*alias).to_owned()).collect();
        let kept = backtester(Caps::default())
            .retention(stand.cx(), jiff::Timestamp::now(), &aliases)
            .await
            .unwrap()
            .unwrap();
        let two_days = Duration::from_hours(2 * 24);
        assert!(
            kept >= two_days && kept <= two_days + Duration::from_hours(1),
            "{kept:?}"
        );
    }
    // Two searches a call, each over one stream.
    let bodies = stand.bodies().await;
    assert_eq!(bodies.len(), 4);
    assert!(
        bodies
            .iter()
            .all(|body| body["streams"].as_array().unwrap().len() == 1)
    );
}

/// A stream with no message has no start to wait for; every stream empty has
/// none at all; an error of any stream leaves the whole unknown.
#[tokio::test]
async fn an_empty_stream_is_left_out_and_a_failing_one_leaves_the_retention_unknown() {
    let empty = ResponseTemplate::new(200).set_body_json(json!({
        "schema": [{"column_type": "field", "field": "timestamp"}],
        "datarows": [],
    }));
    let both = ["sysmon".to_owned(), "winlogs".to_owned()];
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .and(body_partial_json(json!({"streams": [STREAM_ID]})))
        .respond_with(empty)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .and(body_partial_json(json!({"streams": [OTHER_STREAM_ID]})))
        .respond_with(oldest_answered(Duration::from_hours(3 * 24)))
        .mount(&stand.server)
        .await;
    let kept = backtester(Caps::default())
        .retention(stand.cx(), jiff::Timestamp::now(), &both)
        .await
        .unwrap()
        .unwrap();
    assert!(
        kept >= Duration::from_hours(3 * 24) && kept <= Duration::from_hours(3 * 24 + 1),
        "{kept:?}"
    );
    // Every stream empty: no start.
    let stand = Stand::new().await;
    mount_oldest(
        &stand,
        ResponseTemplate::new(200).set_body_json(json!({
            "schema": [{"column_type": "field", "field": "timestamp"}],
            "datarows": [],
        })),
    )
    .await;
    assert_eq!(
        backtester(Caps::default())
            .retention(stand.cx(), jiff::Timestamp::now(), &both)
            .await
            .unwrap(),
        None
    );
    // One stream's answer is cut: unknown, however old the other is.
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .and(body_partial_json(json!({"streams": [STREAM_ID]})))
        .respond_with(oldest_answered(Duration::from_hours(48)))
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(MESSAGES))
        .and(body_partial_json(json!({"streams": [OTHER_STREAM_ID]})))
        .respond_with(ResponseTemplate::new(504))
        .mount(&stand.server)
        .await;
    let cut = backtester(Caps::default())
        .retention(stand.cx(), jiff::Timestamp::now(), &both)
        .await
        .unwrap_err();
    assert_eq!(cut.status(), Some(504), "{cut:?}");
}

// ---- Graylog 6.3: groupings without a `timeunit` (#4020) ----

/// A tenant of Graylog 6.3, whose aggregate endpoint refuses `timeunit`.
async fn graylog_6_3() -> Stand {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "timeunit_unmapped").await;
    stand
}

fn bin_of(start: &str, count: u64) -> Bin {
    Bin {
        start: at(start),
        count,
        group: Vec::new(),
    }
}

/// The search a pivot is: the rule's query on its streams, one `count()`
/// series, `row_groups` as given.
fn pivot_body(from: &str, to: &str, row_groups: Value) -> Value {
    json!({
        "queries": [{
            "id": "q",
            "query": {"type": "elasticsearch", "query_string": "action:deny"},
            "timerange": {"type": "absolute", "from": from, "to": to},
            "filter": {"type": "or", "filters": [{"type": "stream", "id": STREAM_ID}]},
            "search_types": [{
                "id": "count",
                "type": "pivot",
                "series": [{"type": "count", "id": "count()"}],
                "row_groups": row_groups,
                "column_groups": [],
                "rollup": true,
                "sort": [],
            }],
        }],
    })
}

/// Graylog 6.3.5 answers the `timeunit` grouping with HTTP 400, "Unable to map
/// property timeunit": the buckets are then asked of the search API, one
/// request for the span, with a `time` row grouping of the same width. The
/// tenant is not asked the grouping again.
#[tokio::test]
async fn a_tenant_that_refuses_timeunit_counts_the_buckets_with_a_pivot() {
    let stand = graylog_6_3().await;
    stand.serve(SEARCH, "pivot_buckets").await;
    let request = bins_request(
        &[],
        window("2026-12-01T23:30:00Z", "2026-12-02T00:30:00Z"),
        5,
    );
    let backtester = backtester(Caps::default());
    for _ in 0..2 {
        let bins = backtester.bins(stand.cx(), &request).await.unwrap();
        assert_eq!(
            bins.bins,
            [
                bin_of("2026-12-01T23:55:00Z", 3),
                bin_of("2026-12-02T00:00:00Z", 5),
                bin_of("2026-12-02T00:10:00Z", 2),
            ]
        );
        assert!(!bins.truncated && !bins.partial);
    }
    // One refused try, then a search a read.
    assert_eq!(
        stand.received().await,
        [
            format!("POST {AGGREGATE}"),
            format!("POST {SEARCH}"),
            format!("POST {SEARCH}"),
        ]
    );
    let bodies = stand.bodies().await;
    let row_groups = json!([{
        "type": "time",
        "fields": ["timestamp"],
        "interval": {"type": "timeunit", "timeunit": "5m"},
    }]);
    assert_eq!(
        bodies[1],
        pivot_body(
            "2026-12-01T23:30:00.000Z",
            "2026-12-02T00:29:59.999Z",
            row_groups
        )
    );
    assert_eq!(bodies[1], bodies[2]);
}

/// A span off the bin's grid is a request a bin even on Graylog 6.3: each is
/// the count of its window, a pivot with no row grouping, `0` for no message.
#[tokio::test]
async fn a_tenant_that_refuses_timeunit_counts_each_bin_with_a_pivot_without_grouping() {
    let stand = graylog_6_3().await;
    stand.serve(SEARCH, "pivot_count").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&[], off_grid_span(), 10))
        .await
        .unwrap();
    assert_eq!(bins.bins, [bin_of("2026-12-01T10:03:00Z", 42)]);
    // Off the grid: the one refused try is the day grouping, then a pivot.
    assert_eq!(
        stand.received().await,
        [format!("POST {AGGREGATE}"), format!("POST {SEARCH}")]
    );
    assert_eq!(
        stand.bodies().await[1],
        pivot_body(
            "2026-12-01T10:03:00.000Z",
            "2026-12-01T10:12:59.999Z",
            json!([])
        )
    );

    let stand = graylog_6_3().await;
    stand.serve(SEARCH, "pivot_count_zero").await;
    let bins = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&[], span(), 10))
        .await
        .unwrap();
    assert!(bins.bins.is_empty());
}

#[tokio::test]
async fn a_tenant_that_refuses_timeunit_counts_its_source_with_a_pivot() {
    let stand = graylog_6_3().await;
    stand.serve(SEARCH, "pivot_count").await;
    let events = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&["winlogs", "sysmon"], span()))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 42,
            partial: false,
        }
    );
    assert_eq!(
        stand.bodies().await[1]["queries"][0]["filter"],
        json!({"type": "or", "filters": [
            {"type": "stream", "id": OTHER_STREAM_ID},
            {"type": "stream", "id": STREAM_ID},
        ]})
    );
    assert_eq!(
        stand.bodies().await[1]["queries"][0]["query"]["query_string"],
        "*"
    );
}

/// A count of a rule with `group_by` fields never meets the refusal: its
/// groupings are `field` and `limit`, which 6.3 takes, and stay the aggregate
/// endpoint's, whether or not the tenant is known to refuse `timeunit`.
#[tokio::test]
async fn a_grouped_count_is_the_aggregate_endpoint_on_graylog_6_3_too() {
    let stand = Stand::new().await;
    stand
        .serve_when(
            AGGREGATE,
            json!({"group_by": [{"field": "src_ip"}]}),
            "agg_grouped",
        )
        .await;
    stand.serve(AGGREGATE, "timeunit_unmapped").await;
    stand.serve(SEARCH, "pivot_count").await;
    let backtester = backtester(Caps::default());
    backtester
        .source_events(stand.cx(), &source_request(&["sysmon"], span()))
        .await
        .unwrap();
    let bins = backtester
        .bins(stand.cx(), &bins_request(&["src_ip"], span(), 10))
        .await
        .unwrap();
    assert!(!bins.bins.is_empty());
    assert_eq!(
        stand.received().await,
        [
            format!("POST {AGGREGATE}"),
            format!("POST {SEARCH}"),
            format!("POST {AGGREGATE}"),
        ]
    );
}

/// What the pivot says of a search: a `200` with `errors` and no result is the
/// refusal a `400` of the aggregate endpoint is; with a result it is partial.
#[tokio::test]
async fn a_pivot_that_failed_is_refused_and_one_with_errors_and_a_count_is_partial() {
    let stand = graylog_6_3().await;
    stand.serve(SEARCH, "pivot_failed").await;
    let error = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&[], span(), 10))
        .await
        .unwrap_err();
    assert!(
        matches!(
            &error,
            ConnectorError::Refused {
                status: Some(400),
                ..
            }
        ),
        "{error:?}"
    );
    assert!(!error_text(&error).contains("OpenSearch"), "{error:?}");

    let stand = graylog_6_3().await;
    stand.serve(SEARCH, "pivot_partial").await;
    let events = backtester(Caps::default())
        .source_events(stand.cx(), &source_request(&["sysmon"], span()))
        .await
        .unwrap();
    assert_eq!(
        events,
        SourceEvents {
            events: 7,
            partial: true,
        }
    );
}

/// Only the refusal of `timeunit` makes a tenant a 6.3: any other `400` stays
/// the refusal, and the search API is not tried.
#[tokio::test]
async fn another_bad_request_is_not_a_reason_to_search_another_way() {
    let stand = Stand::new().await;
    stand.serve(AGGREGATE, "bad_request").await;
    let error = backtester(Caps::default())
        .bins(stand.cx(), &bins_request(&[], span(), 10))
        .await
        .unwrap_err();
    assert!(
        matches!(
            &error,
            ConnectorError::Refused {
                status: Some(400),
                detail: None,
                ..
            }
        ),
        "{error:?}"
    );
    assert_eq!(stand.received().await, [format!("POST {AGGREGATE}")]);
}

/// A pivot over a window with no message is no bucket at all.
#[tokio::test]
async fn a_pivot_of_buckets_over_no_message_is_no_bin() {
    let stand = graylog_6_3().await;
    stand.serve(SEARCH, "pivot_buckets_empty").await;
    let bins = backtester(Caps::default())
        .bins(
            stand.cx(),
            &bins_request(
                &[],
                window("2026-12-01T23:30:00Z", "2026-12-02T00:30:00Z"),
                5,
            ),
        )
        .await
        .unwrap();
    assert!(bins.bins.is_empty() && !bins.truncated);
}
