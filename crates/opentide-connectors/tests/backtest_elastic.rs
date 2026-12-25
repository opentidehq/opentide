//! Elastic's backtester against a stand-in tenant (wiremock): the native
//! rule preview, chunk by chunk, and the replay a read-only credential falls
//! back to (`specs/backtest.md`, Platforms; issue 11b of epic #3632).
//!
//! The answers are `tests/fixtures/backtest/elastic/*.json`: `{synthetic,
//! status, body}`. Every one is `synthetic` (shaped from the vendor's
//! documentation, not recorded from a tenant), so Elastic's `backtest`
//! capability stays `no` until issue 18 records them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::path::Path;
use std::time::Duration;

use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::{Clock, Observation};
use opentide_connectors::backtest::elastic::{
    MAX_ROWS, PREVIEW_TIMEOUT, calls_needed, invocations_per_call,
};
use opentide_connectors::backtest::exec::ExecError;
use opentide_connectors::backtest::{
    Bin, BinsRequest, Invocation, NativeAlerts, NativeRequest, RowsRequest, SourceEvents,
    SourceRequest, UnsupportedScope,
};
use opentide_connectors::connector::{TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::error::ConnectorError;
use opentide_connectors::{Environment, HttpClient, Platform, Tenant, elastic};
use opentide_core::LanguageId;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_partial_json, header, method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

use shared::{at, window};

const PREVIEW: &str = "/api/detection_engine/rules/preview";
const ALERTS: &str = "/.preview.alerts-security.alerts-default/_search";
/// Text only the tenant's answers carry: it must never reach a result.
const VENDOR_WORDS: &str = "vendor-words-must-not-reach-a-result";

fn fixture(name: &str) -> (u16, Value) {
    shared::reply("elastic", name)
}

fn answer(name: &str) -> ResponseTemplate {
    let (status, body) = fixture(name);
    ResponseTemplate::new(status).set_body_json(body)
}

fn compiled(value: Value) -> Json {
    serde_json::from_value(value).unwrap()
}

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Stand {
    async fn new() -> Self {
        Self::with_index("index = [\"logs-*\", \"winlogbeat-*\"]\n").await
    }

    async fn with_index(index: &str) -> Self {
        Self::build(index, 30, true).await
    }

    /// A tenant whose client gives up after `seconds`.
    async fn timed(seconds: u64) -> Self {
        Self::build("index = [\"logs-*\"]\n", seconds, true).await
    }

    /// A tenant whose `api_key` variable is unset, in a command that sends
    /// nothing (a placeholder).
    async fn unset() -> Self {
        Self::build("index = [\"logs-*\"]\n", 30, false).await
    }

    async fn build(index: &str, seconds: u64, key_set: bool) -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nurl = \"{0}\"\nelasticsearch_url = \"{0}\"\n\
             api_key = \"$ELASTIC_API_KEY\"\n{index}",
            server.uri()
        );
        let mut env = Environment::default();
        if key_set {
            env = env.with("ELASTIC_API_KEY", "elastic-key");
        }
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let mode = if key_set {
            Resolve::Required
        } else {
            Resolve::Counting
        };
        let tenant = Tenant::from_setup(
            "elastic",
            "elastic-soc",
            &setup,
            &env,
            mode,
            &elastic::http_settings(Duration::from_secs(seconds)),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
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

    async fn post(&self, at: &str, name: &str) {
        Mock::given(method("POST"))
            .and(path(at))
            .respond_with(answer(name))
            .mount(&self.server)
            .await;
    }

    async fn post_body(&self, at: &str, body: Value) {
        Mock::given(method("POST"))
            .and(path(at))
            .respond_with(ResponseTemplate::new(200).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    /// Every request the tenant took, `METHOD path`.
    async fn received(&self) -> Vec<String> {
        shared::received(&self.server).await
    }

    async fn body_of(&self, at: &str) -> Value {
        let requests = self.server.received_requests().await.unwrap();
        let request = requests
            .iter()
            .find(|request| request.url.path() == at)
            .unwrap();
        serde_json::from_slice(&request.body).unwrap()
    }

    async fn native(
        &self,
        request: &NativeRequest,
    ) -> Result<opentide_connectors::backtest::NativeAlerts, ConnectorError> {
        elastic::Elastic
            .backtester()
            .unwrap()
            .native(self.cx(), request)
            .await
    }
}

fn rule() -> Value {
    json!({
        "type": "query", "language": "kuery", "query": "process.name: cmd.exe",
        "name": "cmd", "risk_score": 21, "severity": "low",
        "interval": "5m", "from": "now-6m", "max_signals": 100,
    })
}

fn native_request(rule: Value, chunk: u32) -> NativeRequest {
    NativeRequest {
        compiled: compiled(rule),
        window: window("2026-12-01T10:00:00Z", "2026-12-01T10:30:00Z"),
        invocation: Invocation { chunk, of: 3 },
    }
}

/// The alerts a native answer counted, over every day.
fn total(got: &NativeAlerts) -> u64 {
    got.counted.iter().map(|day| day.alerts).sum()
}

/// The days a native answer counted, as `(day, alerts)`.
fn days(got: &NativeAlerts) -> Vec<(jiff::Timestamp, u64)> {
    got.counted
        .iter()
        .map(|day| (day.day, day.alerts))
        .collect()
}

/// Mounts a preview answered `preview` and its alerts answered `alerts`.
async fn preview_with(stand: &Stand, preview: &str, alerts: &str) {
    stand.post(PREVIEW, preview).await;
    stand.post(ALERTS, alerts).await;
}

// ---- native: what it sends ----

#[tokio::test]
async fn the_preview_is_sent_with_the_compiled_rule_the_end_and_the_run_count() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(PREVIEW))
        .and(header("kbn-xsrf", "true"))
        .and(header("authorization", "ApiKey elastic-key"))
        .and(body_partial_json(json!({
            "name": "cmd", "interval": "5m", "max_signals": 100,
            // 30 minutes at a 5-minute interval: 6 runs, the last at 10:25.
            "invocationCount": 6, "timeframeEnd": "2026-12-01T10:25:00.000Z",
        })))
        .respond_with(answer("preview_ok"))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.post(ALERTS, "alerts_three").await;
    stand.native(&native_request(rule(), 0)).await.unwrap();
}

/// A tenant in a non-default Kibana space (#3877): the preview is
/// `POST /s/<space>/api/detection_engine/rules/preview`, as Kibana's API
/// documents, and its alerts are read from the space's own preview index.
#[tokio::test]
async fn a_preview_in_a_non_default_space_is_sent_to_the_spaces_path_and_index() {
    let stand = Stand::with_index("space = \"soc\"\nindex = [\"logs-*\"]\n").await;
    stand
        .post("/s/soc/api/detection_engine/rules/preview", "preview_ok")
        .await;
    stand
        .post(
            "/.preview.alerts-security.alerts-soc/_search",
            "alerts_three",
        )
        .await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(total(&got), 3);
    assert_eq!(
        stand.received().await,
        [
            "POST /s/soc/api/detection_engine/rules/preview",
            "POST /.preview.alerts-security.alerts-soc/_search"
        ]
    );
}

/// A space that never previewed a rule has no preview index yet (Kibana makes
/// it with the first alert a preview raises): Elasticsearch's 404 for the
/// space's own index is no alerts, not a refusal (#3877).
#[tokio::test]
async fn a_new_spaces_missing_preview_index_is_no_alerts_not_a_refusal() {
    let stand = Stand::with_index("space = \"soc\"\nindex = [\"logs-*\"]\n").await;
    stand
        .post("/s/soc/api/detection_engine/rules/preview", "preview_ok")
        .await;
    Mock::given(method("POST"))
        .and(path("/.preview.alerts-security.alerts-soc/_search"))
        .respond_with(ResponseTemplate::new(404).set_body_json(json!({
            "error": {
                "type": "index_not_found_exception",
                "reason": "no such index [.preview.alerts-security.alerts-soc]",
            },
            "status": 404,
        })))
        .mount(&stand.server)
        .await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert!(got.counted.is_empty());
    assert!(!got.truncated);
}

#[tokio::test]
async fn the_alerts_are_counted_by_preview_id_within_the_calls_runs_per_utc_day() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    stand.native(&native_request(rule(), 0)).await.unwrap();
    let body = stand.body_of(ALERTS).await;
    // A count, no document: the rule's alerts in the call's half-open span.
    assert_eq!(body["size"], 0);
    assert_eq!(
        body["query"]["bool"]["filter"],
        json!([
            {"term": {"kibana.alert.rule.uuid": "prev-0001"}},
            {"range": {"@timestamp": {
                "gte": "2026-12-01T10:00:00.000Z",
                "lt": "2026-12-01T10:30:00.000Z",
                "format": "strict_date_optional_time",
            }}},
        ])
    );
    // Per UTC day. Building blocks stay in the query (they count toward the
    // per-run cap) and a filter leaves them out of the day's count.
    assert_eq!(
        body["aggs"]["days"]["date_histogram"],
        json!({"field": "@timestamp", "calendar_interval": "day", "time_zone": "UTC"})
    );
    assert!(body["query"]["bool"].get("must_not").is_none());
    assert_eq!(
        stand.received().await,
        [format!("POST {PREVIEW}"), format!("POST {ALERTS}")]
    );
}

/// The whole request, held as a file: a change to the search is a change to a
/// golden that a person reads. It pins two choices that only the request shows:
/// `shard_size` (the busiest run's count is exact on one shard, and on several
/// while a call has fewer alert-raising runs than it), and `missing: "(none)"`
/// (an alert with no execution id shares one bucket, so a false `truncated` at
/// the cap is the worst it does: a lower bound said, never a cap hidden).
#[tokio::test]
async fn the_alerts_search_is_the_request_the_golden_holds() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    stand.native(&native_request(rule(), 0)).await.unwrap();
    let golden = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/elastic/request_alerts_search.json");
    let expected: Value = serde_json::from_str(&std::fs::read_to_string(golden).unwrap()).unwrap();
    assert_eq!(stand.body_of(ALERTS).await, expected);
}

/// The `invocationCount` of each preview call, in order.
async fn run_counts(stand: &Stand) -> Vec<i64> {
    let mut counts = Vec::new();
    for request in stand.server.received_requests().await.unwrap() {
        if request.url.path() == PREVIEW {
            let body: Value = serde_json::from_slice(&request.body).unwrap();
            counts.push(body["invocationCount"].as_i64().unwrap());
        }
    }
    counts
}

#[tokio::test]
async fn the_run_count_follows_the_interval_and_is_at_least_one() {
    // 30 minutes: every interval, the run count it implies, in calls of at
    // most 6 runs first (the rest follow in one call at this speed).
    for (interval, runs) in [
        ("5m", 6),
        ("1m", 30),
        ("90s", 20),
        ("1h", 1),
        ("31m", 1),
        ("29m", 2),
        // No interval, or one that is not a duration: Kibana's 5 minutes.
        ("", 6),
        ("soon", 6),
        ("0s", 6),
        ("0m", 6),
    ] {
        let stand = Stand::new().await;
        preview_with(&stand, "preview_ok", "alerts_three").await;
        let mut rule = rule();
        if interval.is_empty() {
            rule.as_object_mut().unwrap().remove("interval");
        } else {
            rule["interval"] = json!(interval);
        }
        stand.native(&native_request(rule, 0)).await.unwrap();
        let counts = run_counts(&stand).await;
        assert_eq!(counts.iter().sum::<i64>(), runs, "interval {interval:?}");
        assert_eq!(counts[0], runs.min(6), "interval {interval:?}");
    }
}

#[tokio::test]
async fn a_long_window_is_split_into_calls_and_each_boundary_resets_state() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut rule = rule();
    rule["interval"] = json!("1m");
    // Runs 0..=5, then 6..=29: the second call's grid ends at run 29.
    let got = stand
        .native(&native_request(rule.clone(), 0))
        .await
        .unwrap();
    assert_eq!(run_counts(&stand).await, [6, 24]);
    let ends: Vec<Value> = stand
        .server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .filter(|request| request.url.path() == PREVIEW)
        .map(|request| {
            serde_json::from_slice::<Value>(&request.body).unwrap()["timeframeEnd"].clone()
        })
        .collect();
    assert_eq!(
        ends,
        [
            json!("2026-12-01T10:05:00.000Z"),
            json!("2026-12-01T10:29:00.000Z")
        ]
    );
    assert_eq!(got.state_resets, [at("2026-12-01T10:06:00Z")]);
    // A later chunk adds its own start before the internal boundary.
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let got = stand.native(&native_request(rule, 1)).await.unwrap();
    assert_eq!(
        got.state_resets,
        [at("2026-12-01T10:00:00Z"), at("2026-12-01T10:06:00Z")]
    );
    // Each call counts its own half-open span, so the window's alerts are the
    // sum of the calls' (the stand answers each with the same 3).
    assert_eq!(got.counted.len(), 2);
    assert_eq!(total(&got), 6);
    let spans: Vec<Value> = stand
        .server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .filter(|request| request.url.path() == ALERTS)
        .map(|request| {
            serde_json::from_slice::<Value>(&request.body).unwrap()["query"]["bool"]["filter"][1]
                ["range"]["@timestamp"]
                .clone()
        })
        .collect();
    // runs 0..=5 are read in [10:00, 10:06), runs 6..=29 in [10:06, 10:30)
    assert_eq!(spans[0]["gte"], "2026-12-01T10:00:00.000Z");
    assert_eq!(spans[0]["lt"], spans[1]["gte"]);
    assert_eq!(spans[0]["lt"], "2026-12-01T10:06:00.000Z");
    assert_eq!(spans[1]["lt"], "2026-12-01T10:30:00.000Z");
}

#[tokio::test]
async fn an_abort_in_the_second_call_keeps_the_first_calls_counts() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(PREVIEW))
        .respond_with(answer("preview_ok"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.post(PREVIEW, "preview_aborted").await;
    stand.post(ALERTS, "alerts_three").await;
    let mut rule = rule();
    rule["interval"] = json!("1m");
    let got = stand.native(&native_request(rule, 0)).await.unwrap();
    assert!(got.aborted);
    // Both calls were counted before the second said it was aborted.
    assert_eq!(total(&got), 6);
    assert_eq!(run_counts(&stand).await, [6, 24]);
}

#[tokio::test]
async fn a_window_shorter_than_the_interval_is_one_run() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut request = native_request(rule(), 0);
    request.window = window("2026-12-01T10:00:00Z", "2026-12-01T10:00:01Z");
    stand.native(&request).await.unwrap();
    assert_eq!(stand.body_of(PREVIEW).await["invocationCount"], 1);
}

// ---- native: what it counts ----

#[tokio::test]
async fn the_alerts_of_a_preview_are_counted_in_the_utc_day_they_were_raised() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(days(&got), [(at("2026-12-01T00:00:00Z"), 3)]);
    assert!(got.alerts.is_empty());
    assert!(!got.aborted && !got.truncated);
    assert!(got.state_resets.is_empty());
}

/// More than the 1,000 documents a search reads: counted complete, since a
/// count has no document cap (#3703).
#[tokio::test]
async fn a_preview_of_more_than_a_thousand_alerts_is_counted_complete() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_over_a_thousand").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(days(&got), [(at("2026-12-01T00:00:00Z"), 1500)]);
    // the busiest run raised 50, under the rule's cap of 100
    assert!(!got.truncated);
}

/// An alert at 23:59:59.999 and one at 00:00:00.000 are in the two UTC days
/// either side of midnight, which the histogram's keys name.
#[tokio::test]
async fn the_alerts_either_side_of_midnight_utc_are_in_two_days() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_day_boundary").await;
    // one run a day: the window is one call, its search spans midnight
    let mut daily = rule();
    daily["interval"] = json!("1d");
    let mut request = native_request(daily, 0);
    request.window = window("2026-12-01T12:00:00Z", "2026-12-02T12:00:00Z");
    let got = stand.native(&request).await.unwrap();
    assert_eq!(
        days(&got),
        [
            (at("2026-12-01T00:00:00Z"), 1),
            (at("2026-12-02T00:00:00Z"), 1)
        ]
    );
    // and the search buckets by UTC whatever the tenant's zone
    assert_eq!(
        stand.body_of(ALERTS).await["aggs"]["days"]["date_histogram"]["time_zone"],
        "UTC"
    );
}

/// A day with no alert is a quiet day, 0, never an unknown one: a bucket of 0, a
/// day left out and no bucket at all are each a complete count.
#[tokio::test]
async fn an_empty_bucket_is_a_quiet_day_not_an_unknown_one() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_quiet_day").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(
        days(&got),
        [
            (at("2026-12-01T00:00:00Z"), 0),
            (at("2026-12-02T00:00:00Z"), 1)
        ]
    );
    assert!(!got.truncated && !got.aborted);
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_empty_buckets").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert!(got.counted.is_empty());
    assert_eq!(total(&got), 0);
    assert!(!got.truncated && !got.aborted);
}

#[tokio::test]
async fn a_rule_that_is_a_building_block_counts_nothing_and_sends_nothing() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut rule = rule();
    rule["building_block_type"] = json!("default");
    let got = stand.native(&native_request(rule, 0)).await.unwrap();
    assert!(got.counted.is_empty());
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn an_empty_building_block_type_is_not_a_building_block() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut rule = rule();
    rule["building_block_type"] = json!("");
    let got = stand.native(&native_request(rule, 0)).await.unwrap();
    assert_eq!(total(&got), 3);
}

#[tokio::test]
async fn a_preview_that_raised_nothing_on_a_tenant_with_no_preview_index_is_no_alerts() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_missing_index").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert!(got.counted.is_empty());
    assert!(!got.truncated);
}

#[tokio::test]
async fn another_404_is_a_refusal_not_no_alerts() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_other_404").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic refused the preview alerts on elastic-soc: \
         POST /.preview.alerts-security.alerts-default/_search answered HTTP 404"
    );
    assert_eq!(
        error.text(),
        "Elastic refused the preview alerts on elastic-soc: \
         POST /.preview.alerts-security.alerts-default/_search answered HTTP 404: \
         {\"error\":{\"reason\":\"vendor-words\",\"type\":\"resource_not_found_exception\"},\"status\":404}"
    );
}

#[tokio::test]
async fn a_day_with_no_readable_key_is_an_error_not_a_dropped_day() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_bad_time").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic answered the preview alerts on elastic-soc with a body that cannot be read: \
         POST /.preview.alerts-security.alerts-default/_search answered HTTP 200"
    );
}

#[tokio::test]
async fn a_preview_with_no_id_is_an_error() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_no_id", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic answered the rule preview on elastic-soc with a body that cannot be read: \
         POST /api/detection_engine/rules/preview answered HTTP 200"
    );
}

// ---- native: lower bounds ----

#[tokio::test]
async fn an_aborted_preview_keeps_what_it_raised_and_says_aborted() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_aborted", "alerts_three").await;
    let got = stand.native(&native_request(rule(), 1)).await.unwrap();
    assert!(got.aborted);
    assert_eq!(total(&got), 3);
    assert!(!got.truncated);
}

#[tokio::test]
async fn a_run_at_the_rules_own_cap_is_complete_without_kibanas_warning_and_one_past_it_is_not() {
    // `alerts_one_run_two`: run-1 raised 2 alerts, run-2 raised 1. A run at the
    // cap raised what matched, and Kibana warned of nothing: complete (live:
    // exactly 100 matches under a cap of 100 raise 100 alerts and no warning).
    for (cap, truncated) in [(1, true), (2, false), (3, false), (100, false)] {
        let stand = Stand::new().await;
        preview_with(&stand, "preview_ok", "alerts_one_run_two").await;
        let mut rule = rule();
        rule["max_signals"] = json!(cap);
        let got = stand.native(&native_request(rule, 0)).await.unwrap();
        assert_eq!(got.truncated, truncated, "cap {cap}");
        assert_eq!(total(&got), 3, "cap {cap}");
    }
}

/// The answer of a preview's alerts search: `count` alerts on one day, in runs
/// whose busiest raised `busiest`.
fn counted_answer(count: u64, busiest: u64) -> Value {
    json!({
        "hits": {"hits": []},
        "aggregations": {
            "days": {"buckets": [{
                "key": 1_796_083_200_000_i64,
                "doc_count": count,
                "counted": {"doc_count": count},
            }]},
            "busiest_run": {"buckets": [{"key": "run-1", "doc_count": busiest}]},
        },
    })
}

/// A search that did not count everything is not a count: a timeout, a failed
/// shard and a skipped or failed remote cluster are each `Inconclusive`, never
/// a complete count and never a count of 0 (the replay reads them the same way).
#[tokio::test]
async fn a_partial_search_of_the_alerts_is_inconclusive_never_a_complete_count() {
    for (name, partial) in [
        ("timed_out", json!({"timed_out": true})),
        (
            "failed shard",
            json!({"_shards": {"total": 3, "failed": 1}}),
        ),
        (
            "skipped cluster",
            json!({"_clusters": {"total": 2, "skipped": 1, "failed": 0}}),
        ),
        (
            "failed cluster",
            json!({"_clusters": {"total": 2, "skipped": 0, "failed": 1}}),
        ),
    ] {
        let stand = Stand::new().await;
        stand
            .post_body(
                PREVIEW,
                json!({"previewId": "p", "logs": [], "isAborted": false}),
            )
            .await;
        let mut answer = counted_answer(5, 5);
        answer
            .as_object_mut()
            .unwrap()
            .extend(partial.as_object().unwrap().clone());
        stand.post_body(ALERTS, answer).await;
        let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
        let ConnectorError::Inconclusive { status, .. } = &error else {
            panic!("{name}: {error:?}");
        };
        assert_eq!(*status, 200, "{name}");
        assert_eq!(
            error.to_string(),
            "Elastic's search of the preview alerts on elastic-soc timed out or lost a shard, \
             so its count is not known",
            "{name}"
        );
    }
    // and a search that says it counted everything is counted
    let stand = Stand::new().await;
    stand
        .post_body(
            PREVIEW,
            json!({"previewId": "p", "logs": [], "isAborted": false}),
        )
        .await;
    let mut answer = counted_answer(5, 5);
    answer["timed_out"] = json!(false);
    answer["_shards"] = json!({"total": 3, "failed": 0});
    stand.post_body(ALERTS, answer).await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(total(&got), 5);
}

#[tokio::test]
async fn a_rule_with_no_cap_has_kibanas_100() {
    // A run of 100 alerts is at the default cap and complete (Kibana's warning
    // says otherwise: `the_maximum_alert_warning_is_truncated_and_keeps_the_alerts`);
    // one past it cannot be, and is a lower bound.
    for (busiest, truncated) in [(99, false), (100, false), (101, true)] {
        let stand = Stand::new().await;
        stand
            .post_body(
                PREVIEW,
                json!({"previewId": "p", "logs": [], "isAborted": false}),
            )
            .await;
        stand
            .post_body(ALERTS, counted_answer(busiest, busiest))
            .await;
        let mut rule = rule();
        rule.as_object_mut().unwrap().remove("max_signals");
        let got = stand.native(&native_request(rule, 0)).await.unwrap();
        assert_eq!(got.truncated, truncated, "{busiest}");
        assert_eq!(total(&got), busiest, "{busiest}");
    }
}

#[tokio::test]
async fn a_noisy_preview_is_counted_complete_whatever_the_number_of_alerts() {
    // There is no document cap on a count: a thousand alerts or more, spread
    // over runs below the rule's own cap (11, ten to a run), are complete.
    for count in [999_u64, 1000, 1001, 100_000] {
        let stand = Stand::new().await;
        stand
            .post_body(
                PREVIEW,
                json!({"previewId": "p", "logs": [], "isAborted": false}),
            )
            .await;
        stand.post_body(ALERTS, counted_answer(count, 10)).await;
        let mut rule = rule();
        rule["max_signals"] = json!(11);
        let got = stand.native(&native_request(rule, 0)).await.unwrap();
        assert!(!got.truncated, "{count} alerts");
        assert_eq!(total(&got), count, "{count} alerts");
    }
}

// ---- native: chunk boundaries ----

#[tokio::test]
async fn the_first_chunk_resets_nothing_and_each_later_one_resets_at_its_start() {
    for (chunk, resets) in [
        (0, vec![]),
        (1, vec![at("2026-12-01T10:00:00Z")]),
        (2, vec![at("2026-12-01T10:00:00Z")]),
    ] {
        let stand = Stand::new().await;
        preview_with(&stand, "preview_ok", "alerts_three").await;
        let got = stand.native(&native_request(rule(), chunk)).await.unwrap();
        assert_eq!(got.state_resets, resets, "chunk {chunk}");
    }
}

#[test]
fn a_call_is_sized_from_the_one_before_it_at_59_and_61_seconds() {
    // 4 invocations took 59 s: 4.06 fit in a minute. 61 s: 3.93 do.
    assert_eq!(invocations_per_call(4, Duration::from_secs(59)), 4);
    assert_eq!(invocations_per_call(4, Duration::from_secs(60)), 4);
    assert_eq!(invocations_per_call(4, Duration::from_secs(61)), 3);
    // Twice as fast, twice as many; slower than the whole budget, one.
    assert_eq!(invocations_per_call(4, Duration::from_secs(30)), 8);
    assert_eq!(invocations_per_call(4, Duration::from_secs(600)), 1);
    assert_eq!(invocations_per_call(1, Duration::from_secs(61)), 1);
    // No measurable time says nothing: the call keeps its count; and a call of
    // none is a call of one.
    assert_eq!(invocations_per_call(4, Duration::ZERO), 4);
    assert_eq!(invocations_per_call(0, Duration::ZERO), 1);
    assert_eq!(invocations_per_call(0, Duration::from_secs(5)), 1);
    assert_eq!(PREVIEW_TIMEOUT, Duration::from_secs(60));
}

#[test]
fn the_calls_a_backtest_takes_are_the_runs_over_what_a_call_holds_rounded_up() {
    assert_eq!(calls_needed(10, 3), 4);
    assert_eq!(calls_needed(9, 3), 3);
    assert_eq!(calls_needed(1, 3), 1);
    assert_eq!(calls_needed(0, 3), 0);
    assert_eq!(calls_needed(5, 0), 5);
    assert_eq!(calls_needed(5, 1), 5);
}

// ---- native: failures say the class and the status, in fixed words ----

fn assert_no_vendor_words(error: &ConnectorError) {
    for text in [error.to_string(), error.text(), format!("{error:?}")] {
        assert!(!text.contains(VENDOR_WORDS), "{text}");
        assert!(!text.contains("elastic-key"), "{text}");
    }
}

#[tokio::test]
async fn a_credential_the_preview_forbids_is_forbidden_and_says_only_the_status() {
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_forbidden").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Forbidden { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Elastic refused the credential for the rule preview on elastic-soc (HTTP 403)"
    );
    assert_no_vendor_words(&error);
    // Nothing else was asked of the tenant.
    assert_eq!(stand.received().await, [format!("POST {PREVIEW}")]);
}

#[tokio::test]
async fn a_rate_limit_is_inconclusive_with_its_status_and_the_preview_is_sent_once() {
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_rate_limited").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    let ConnectorError::Inconclusive { status, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 429);
    assert_eq!(
        error.to_string(),
        "Elastic answered the rule preview on elastic-soc with HTTP 429"
    );
    assert_no_vendor_words(&error);
    // A preview writes: it is never sent twice.
    assert_eq!(stand.received().await, [format!("POST {PREVIEW}")]);
}

#[tokio::test]
async fn a_server_error_is_inconclusive_with_its_status() {
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_server_error").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    let ConnectorError::Inconclusive { status, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 500);
    assert_no_vendor_words(&error);
}

#[tokio::test]
async fn a_rule_the_preview_refuses_is_a_refusal_in_fixed_words() {
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_bad_request").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "Elastic refused the rule preview on elastic-soc: \
         POST /api/detection_engine/rules/preview answered HTTP 400"
    );
    // Kibana's own reason, which names what it refused, is the detail.
    let ConnectorError::Refused { detail, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(
        detail.as_deref(),
        Some(
            "{\"message\":\"vendor-words-must-not-reach-a-result: invalid rule\",\"status_code\":400}"
        )
    );
}

#[tokio::test]
async fn a_credential_that_cannot_write_the_preview_index_is_forbidden() {
    // The preview answered 200 and its log carries the security exception:
    // the case a backtest falls back to the replay from (spec 1.9).
    let stand = Stand::new().await;
    preview_with(&stand, "preview_privilege_error", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Forbidden { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Elastic's rule preview on elastic-soc needs `read` on the preview indices \
         `.preview.alerts-security.alerts-default` and \
         `.internal.preview.alerts-security.alerts-default-*`, and `create_index` and `write` \
         on the first, which the credential lacks"
    );
    assert_no_vendor_words(&error);
    assert!(!error.to_string().contains("security_exception"));
    // Its alerts were not read.
    assert_eq!(stand.received().await, [format!("POST {PREVIEW}")]);
}

#[tokio::test]
async fn an_error_in_the_previews_log_is_a_refusal_not_a_count() {
    // A `machine_learning` rule whose job does not exist, for one.
    let stand = Stand::new().await;
    preview_with(&stand, "preview_rule_error", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.to_string(),
        "Elastic reported an error running the rule preview on elastic-soc: \
         POST /api/detection_engine/rules/preview answered HTTP 200"
    );
    let ConnectorError::Refused { detail, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(detail.as_deref(), Some("Error: ml job shadow-1 not found"));
}

/// The refused call is named for a space too (#3877): the preview's path has
/// the space's prefix, and the quote is Kibana's own reason.
#[tokio::test]
async fn a_400_on_the_preview_in_a_space_names_the_spaces_path_and_kibanas_reason() {
    let stand = Stand::with_index("space = \"soc\"\nindex = [\"logs-*\"]\n").await;
    Mock::given(method("POST"))
        .and(path("/s/soc/api/detection_engine/rules/preview"))
        .respond_with(ResponseTemplate::new(400).set_body_json(json!({
            "statusCode": 400,
            "error": "Bad Request",
            "message": "[request body]: invalid value for \"from\"",
        })))
        .mount(&stand.server)
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    let ConnectorError::Refused { detail, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(
        detail.as_deref(),
        Some(
            "{\"error\":\"Bad Request\",\"message\":\"[request body]: invalid value for \\\"from\\\"\",\"statusCode\":400}"
        )
    );
    assert_eq!(
        error.text(),
        "Elastic refused the rule preview on elastic-soc: \
         POST /s/soc/api/detection_engine/rules/preview answered HTTP 400: \
         {\"error\":\"Bad Request\",\"message\":\"[request body]: invalid value for \\\"from\\\"\",\"statusCode\":400}"
    );
    // The host, the scheme and the key are in no word of it.
    for text in [error.text(), format!("{error:?}")] {
        assert!(!text.contains("127.0.0.1"), "{text}");
        assert!(!text.contains("http://"), "{text}");
        assert!(!text.contains("elastic-key"), "{text}");
    }
}

/// A 400 on the alerts' `_search` names that search, in the space's preview
/// index, and masks the key an answer echoes.
#[tokio::test]
async fn a_400_on_the_alert_search_in_a_space_names_the_search_and_masks_the_key() {
    let stand = Stand::with_index("space = \"soc\"\nindex = [\"logs-*\"]\n").await;
    stand
        .post("/s/soc/api/detection_engine/rules/preview", "preview_ok")
        .await;
    Mock::given(method("POST"))
        .and(path("/.preview.alerts-security.alerts-soc/_search"))
        .respond_with(ResponseTemplate::new(400).set_body_string(
            "{\"error\": {\"type\": \"parsing_exception\",\n   \"reason\": \"bad header ApiKey elastic-key\"}}",
        ))
        .mount(&stand.server)
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(
        error.text(),
        "Elastic refused the preview alerts on elastic-soc: \
         POST /.preview.alerts-security.alerts-soc/_search answered HTTP 400: \
         {\"error\": {\"type\": \"parsing_exception\", \"reason\": \"bad header ApiKey ***\"}}"
    );
    assert!(!format!("{error:?}").contains("elastic-key"));
}

/// A body that is not JSON is named by its request, its status and what it
/// says, on one line.
#[tokio::test]
async fn an_unreadable_body_on_the_preview_names_the_request_and_quotes_the_page() {
    let stand = Stand::with_index("space = \"soc\"\nindex = [\"logs-*\"]\n").await;
    Mock::given(method("POST"))
        .and(path("/s/soc/api/detection_engine/rules/preview"))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_string("<html>\n  <title>Sign in</title>\n</html>\n"),
        )
        .mount(&stand.server)
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.text(),
        "Elastic answered the rule preview on elastic-soc with a body that cannot be read: \
         POST /s/soc/api/detection_engine/rules/preview answered HTTP 200: \
         <html> <title>Sign in</title> </html>"
    );
}

/// An excerpt is bounded: 300 characters (never a cut character) and a mark
/// of the cut; a body of exactly 300 is whole, and an empty one has no detail.
#[tokio::test]
async fn the_quote_of_a_refusal_is_bounded_and_an_empty_answer_has_none() {
    let long = "é".repeat(301);
    let exact = "é".repeat(300);
    for (body, quoted) in [
        (long, Some(format!("{}…", "é".repeat(300)))),
        (exact.clone(), Some(exact)),
        (String::new(), None),
    ] {
        let stand = Stand::new().await;
        Mock::given(method("POST"))
            .and(path(PREVIEW))
            .respond_with(ResponseTemplate::new(400).set_body_string(body))
            .mount(&stand.server)
            .await;
        let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
        let ConnectorError::Refused { detail, .. } = &error else {
            panic!("{error:?}");
        };
        assert_eq!(detail, &quoted);
    }
}

#[tokio::test]
async fn an_alert_search_that_fails_is_the_same_class_with_its_status() {
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_ok").await;
    Mock::given(method("POST"))
        .and(path(ALERTS))
        .respond_with(answer("preview_forbidden"))
        .mount(&stand.server)
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic refused the credential for the preview alerts on elastic-soc (HTTP 403)"
    );
}

// ---- read-only: every request is a search or a preview ----

#[tokio::test]
async fn a_backtest_sends_only_the_preview_and_searches() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    stand
        .post("/logs-*,winlogbeat-*/_search", "lucene_rows")
        .await;
    stand
        .post("/logs-*,winlogbeat-*/_count", "count_lucene")
        .await;
    stand.post("/_query", "esql_rows").await;
    stand
        .post("/logs-*,winlogbeat-*/_eql/search", "eql_events")
        .await;
    get_view(&stand, "data_view_ok").await;
    stand.native(&native_request(rule(), 0)).await.unwrap();
    let backtester = elastic::Elastic;
    let backtester = backtester.backtester().unwrap();
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    // The one other read: a data view, by its id (`validate --live` sends it).
    backtester
        .scope(stand.cx(), &["#data_view:dv-1".to_owned()])
        .await
        .unwrap()
        .unwrap();
    backtester
        .rows(stand.cx(), &rows_request(LanguageId::Lucene, "a:b", &[]))
        .await
        .unwrap();
    backtester
        .rows(
            stand.cx(),
            &rows_request(LanguageId::Esql, "FROM logs-*", &[]),
        )
        .await
        .unwrap();
    backtester
        .rows(
            stand.cx(),
            &rows_request(LanguageId::Eql, "process where true", &[]),
        )
        .await
        .unwrap();
    backtester
        .source_events(
            stand.cx(),
            &SourceRequest {
                origin: opentide_connectors::backtest::SourceOrigin::Query,
                scope: Vec::new(),
                language: LanguageId::Lucene,
                filter: SourceFilter::new(["logs-*", "winlogbeat-*"], "a:b"),
                span,
            },
        )
        .await
        .unwrap();
    let received = stand.received().await;
    assert_eq!(received.len(), 7, "{received:?}");
    for request in &received {
        for forbidden in [
            "_bulk",
            "_doc",
            "_reindex",
            "_ml/",
            "saved_objects",
            "/api/detection_engine/signals",
            "/api/cases",
            "fill_gaps",
            "/api/actions",
            "/api/alerting",
            "_run_soon",
            "_update_by_query",
            "_delete_by_query",
        ] {
            assert!(!request.contains(forbidden), "{request}");
        }
        // Nor the rules endpoint itself, which creates, replaces and deletes.
        assert!(
            !request.ends_with("/api/detection_engine/rules"),
            "{request}"
        );
    }
    // The only request that is not a search or a count is the preview, and the
    // read of the data view: a `GET`.
    let writes: Vec<_> = received
        .iter()
        .filter(|request| {
            !["search", "_count", "_query"]
                .iter()
                .any(|read| request.ends_with(read))
        })
        .filter(|request| **request != format!("GET {VIEW_GET}"))
        .collect();
    assert_eq!(writes, [&format!("POST {PREVIEW}")]);
}

// ---- the replay ----

fn rows_request(language: LanguageId, text: &str, columns: &[&str]) -> RowsRequest {
    RowsRequest {
        scope: Vec::new(),
        text: text.to_owned(),
        language,
        span: window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn bins_request(
    language: LanguageId,
    columns: &[&str],
    span: TimeWindow,
    bin: Duration,
) -> BinsRequest {
    BinsRequest {
        scope: Vec::new(),
        text: "process.name: cmd.exe".to_owned(),
        language,
        span,
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
        chunk_hint: None,
        clock: Clock::Event,
        bin,
    }
}

async fn rows(
    stand: &Stand,
    request: &RowsRequest,
) -> Result<opentide_connectors::backtest::Rows, ConnectorError> {
    elastic::Elastic
        .backtester()
        .unwrap()
        .rows(stand.cx(), request)
        .await
}

async fn bins(
    stand: &Stand,
    request: &BinsRequest,
) -> Result<opentide_connectors::backtest::Bins, ConnectorError> {
    elastic::Elastic
        .backtester()
        .unwrap()
        .bins(stand.cx(), request)
        .await
}

const LOGS_SEARCH: &str = "/logs-*,winlogbeat-*/_search";

#[tokio::test]
async fn lucene_rows_are_read_with_their_group_id_and_time() {
    let stand = Stand::new().await;
    stand.post(LOGS_SEARCH, "lucene_rows").await;
    let got = rows(
        &stand,
        &rows_request(
            LanguageId::Lucene,
            "process.name: cmd.exe",
            &["host.name", "user.name"],
        ),
    )
    .await
    .unwrap();
    let mut first = Observation::new(at("2026-12-01T10:00:01Z")).with_group(["web-01", "alice"]);
    first.id = Some("d1".into());
    // A nested `_source` is read, and a missing column is empty.
    let mut second = Observation::new(at("2026-12-01T10:00:02.500Z")).with_group(["web-02", ""]);
    second.id = Some("d2".into());
    assert_eq!(got.observations, [first, second]);
    assert!(!got.truncated && !got.partial);
    let body = stand.body_of(LOGS_SEARCH).await;
    // Elasticsearch refuses a `size` past `max_result_window` (10,000) with a
    // `400`, which a live cluster answered every Lucene replay with.
    assert_eq!(body["size"], MAX_ROWS);
    assert_eq!(body["track_total_hits"], MAX_ROWS + 1);
    assert_eq!(
        body["query"]["bool"]["filter"],
        json!([
            {"range": {"@timestamp": {
                "gte": "2026-12-01T10:00:00.000Z",
                "lt": "2026-12-01T11:00:00.000Z",
                "format": "strict_date_optional_time",
            }}},
            {"query_string": {"query": "process.name: cmd.exe", "analyze_wildcard": true}},
        ])
    );
    assert_eq!(
        body["_source"],
        json!(["@timestamp", "host.name", "user.name"])
    );
}

#[tokio::test]
async fn rows_at_the_limit_are_not_truncated_and_one_past_it_are() {
    // A search holds at most `MAX_ROWS` hits; its total, counted to one more,
    // says whether there were more.
    for (total, truncated, kept) in [
        (MAX_ROWS - 1, false, MAX_ROWS - 1),
        (MAX_ROWS, false, MAX_ROWS),
        (MAX_ROWS + 1, true, MAX_ROWS),
    ] {
        let stand = Stand::new().await;
        let hits: Vec<Value> = (0..total.min(MAX_ROWS))
            .map(|i| json!({"_id": format!("d{i}"), "_source": {"@timestamp": "2026-12-01T10:00:00Z"}}))
            .collect();
        stand
            .post_body(
                LOGS_SEARCH,
                json!({"hits": {"total": {"value": total, "relation": "eq"}, "hits": hits}}),
            )
            .await;
        let got = rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
            .await
            .unwrap();
        assert_eq!(got.truncated, truncated, "{total}");
        assert_eq!(got.observations.len() as u64, kept, "{total}");
    }
}

#[tokio::test]
async fn a_search_with_a_failed_shard_or_a_timeout_is_partial() {
    for name in ["lucene_rows_partial", "lucene_rows_timed_out"] {
        let stand = Stand::new().await;
        stand.post(LOGS_SEARCH, name).await;
        let got = rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
            .await
            .unwrap();
        assert!(got.partial, "{name}");
    }
    let stand = Stand::new().await;
    stand.post(LOGS_SEARCH, "lucene_rows").await;
    let got = rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
        .await
        .unwrap();
    assert!(!got.partial);
}

#[tokio::test]
async fn esql_rows_keep_an_id_only_when_the_query_kept_it() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_rows").await;
    let got = rows(
        &stand,
        &rows_request(
            LanguageId::Esql,
            "FROM logs-* METADATA _id",
            &["host.name", "absent"],
        ),
    )
    .await
    .unwrap();
    let mut first = Observation::new(at("2026-12-01T10:00:01Z")).with_group(["web-01", ""]);
    first.id = Some("d1".into());
    // A null `_id` is no id: no document dedup for that row.
    let second = Observation::new(at("2026-12-01T10:00:02Z")).with_group(["web-02", ""]);
    assert_eq!(got.observations, [first, second]);
    let body = stand.body_of("/_query").await;
    assert_eq!(body["query"], "FROM logs-* METADATA _id\n| LIMIT 10001");
    assert_eq!(
        body["filter"]["range"]["@timestamp"]["lt"],
        "2026-12-01T11:00:00.000Z"
    );
}

#[tokio::test]
async fn an_esql_query_with_its_own_limit_keeps_it() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_rows").await;
    rows(
        &stand,
        &rows_request(LanguageId::Esql, "FROM logs-* | LIMIT 5", &[]),
    )
    .await
    .unwrap();
    assert_eq!(
        stand.body_of("/_query").await["query"],
        "FROM logs-* | LIMIT 5"
    );
}

#[tokio::test]
async fn esql_rows_past_the_limit_are_truncated() {
    for (count, truncated, kept) in [(MAX_ROWS, false, MAX_ROWS), (MAX_ROWS + 1, true, MAX_ROWS)] {
        let stand = Stand::new().await;
        let values: Vec<Value> = (0..count)
            .map(|_| json!(["2026-12-01T10:00:00Z"]))
            .collect();
        stand
            .post_body(
                "/_query",
                json!({"columns": [{"name": "@timestamp"}], "values": values}),
            )
            .await;
        let got = rows(&stand, &rows_request(LanguageId::Esql, "FROM logs-*", &[]))
            .await
            .unwrap();
        assert_eq!(got.truncated, truncated, "{count}");
        assert_eq!(got.observations.len() as u64, kept, "{count}");
    }
}

#[tokio::test]
async fn esql_rows_without_a_time_column_are_refused_not_guessed() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_rows_no_time").await;
    let error = rows(&stand, &rows_request(LanguageId::Esql, "FROM logs-*", &[]))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the ES|QL query does not keep `@timestamp`, so its rows have no time (elastic 'elastic-soc')"
    );
}

#[tokio::test]
async fn eql_events_at_the_limit_are_a_lower_bound_and_fewer_are_not() {
    // An EQL answer's total is the events it returned: a full one is all the
    // sign there is that more matched.
    for (count, truncated) in [(MAX_ROWS - 1, false), (MAX_ROWS, true)] {
        let stand = Stand::new().await;
        let events: Vec<Value> = (0..count)
            .map(|i| json!({"_id": format!("e{i}"), "_source": {"@timestamp": "2026-12-01T10:00:00Z"}}))
            .collect();
        stand
            .post_body(
                "/logs-*,winlogbeat-*/_eql/search",
                json!({"hits": {"events": events}}),
            )
            .await;
        let got = rows(
            &stand,
            &rows_request(LanguageId::Eql, "process where true", &[]),
        )
        .await
        .unwrap();
        assert_eq!(got.truncated, truncated, "{count}");
        assert_eq!(got.observations.len() as u64, count, "{count}");
    }
}

#[tokio::test]
async fn eql_events_are_rows_and_a_sequence_is_not() {
    let stand = Stand::new().await;
    stand
        .post("/logs-*,winlogbeat-*/_eql/search", "eql_events")
        .await;
    let got = rows(
        &stand,
        &rows_request(LanguageId::Eql, "process where true", &["process.name"]),
    )
    .await
    .unwrap();
    let mut event = Observation::new(at("2026-12-01T10:00:03Z")).with_group(["cmd.exe"]);
    event.id = Some("e1".into());
    assert_eq!(got.observations, [event]);
    assert!(!got.truncated);
    // What a live cluster accepts: `fields` (not `fetch_fields`, which it
    // refuses as an unknown field) and a `size` within `max_result_window`.
    let body = stand.body_of("/logs-*,winlogbeat-*/_eql/search").await;
    assert_eq!(body["fields"], json!(["@timestamp", "process.name"]));
    assert!(body.get("fetch_fields").is_none());
    assert_eq!(body["size"], MAX_ROWS);

    let stand = Stand::new().await;
    stand
        .post("/logs-*,winlogbeat-*/_eql/search", "eql_sequences")
        .await;
    let error = rows(
        &stand,
        &rows_request(LanguageId::Eql, "sequence [a] [b]", &[]),
    )
    .await
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        "an EQL sequence is replayed by a rule preview only (elastic 'elastic-soc')"
    );
}

#[tokio::test]
async fn kibana_kql_and_other_languages_are_not_replayed() {
    let stand = Stand::new().await;
    let error = rows(&stand, &rows_request(LanguageId::Kuery, "a: b", &[]))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Kibana KQL runs only inside Kibana: only a rule preview measures it (elastic 'elastic-soc')"
    );
    let error = rows(&stand, &rows_request(LanguageId::Spl, "index=x", &[]))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "this query language has no replay on Elasticsearch (elastic 'elastic-soc')"
    );
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_replay_with_no_index_has_nothing_to_read() {
    let stand = Stand::with_index("").await;
    let error = rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "the tenant sets no `index`, so a replay has nothing to read (elastic 'elastic-soc')"
    );
}

#[tokio::test]
async fn a_replay_failure_is_the_class_and_the_status() {
    let stand = Stand::new().await;
    stand.post(LOGS_SEARCH, "preview_rate_limited").await;
    let error = rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { status: 429, .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Elastic answered the Lucene replay on elastic-soc with HTTP 429"
    );
    assert_no_vendor_words(&error);
}

// ---- bins ----

#[tokio::test]
async fn lucene_bins_are_the_histogram_aligned_to_the_span() {
    let stand = Stand::new().await;
    stand.post(LOGS_SEARCH, "lucene_bins").await;
    // The span starts 2 minutes past a 5-minute boundary of the epoch.
    let span = window("2026-12-01T10:02:00Z", "2026-12-01T11:02:00Z");
    let got = bins(
        &stand,
        &bins_request(LanguageId::Lucene, &[], span, Duration::from_secs(300)),
    )
    .await
    .unwrap();
    assert_eq!(
        got.bins,
        [
            Bin {
                start: at("2026-12-01T10:00:00Z"),
                count: 7,
                group: vec![]
            },
            Bin {
                start: at("2026-12-01T10:05:00Z"),
                count: 2,
                group: vec![]
            },
        ]
    );
    assert!(!got.truncated && !got.partial);
    let histogram = &stand.body_of(LOGS_SEARCH).await["aggs"]["bins"]["date_histogram"];
    assert_eq!(histogram["fixed_interval"], "300s");
    assert_eq!(histogram["offset"], "120s");
    assert_eq!(histogram["min_doc_count"], 1);
}

#[tokio::test]
async fn grouped_lucene_bins_carry_their_group_and_say_when_buckets_were_left_out() {
    let stand = Stand::new().await;
    stand.post(LOGS_SEARCH, "lucene_bins_grouped").await;
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let got = bins(
        &stand,
        &bins_request(
            LanguageId::Lucene,
            &["host.name", "user.name"],
            span,
            Duration::from_secs(300),
        ),
    )
    .await
    .unwrap();
    let group = |host: &str, user: &str| vec![host.to_owned(), user.to_owned()];
    assert_eq!(
        got.bins,
        [
            Bin {
                start: at("2026-12-01T10:00:00Z"),
                count: 6,
                group: group("web-01", "alice")
            },
            Bin {
                start: at("2026-12-01T10:00:00Z"),
                count: 3,
                group: group("web-02", "bob")
            },
            Bin {
                start: at("2026-12-01T10:05:00Z"),
                count: 1,
                group: group("web-01", "alice")
            },
        ]
    );
    // The second bin's groups left 3 documents out.
    assert!(got.truncated);
    let aggs = &stand.body_of(LOGS_SEARCH).await["aggs"]["bins"]["aggs"]["groups"]["multi_terms"];
    assert_eq!(
        aggs["terms"],
        json!([{"field": "host.name"}, {"field": "user.name"}])
    );
}

/// Grouped bins are truncated when a bin's groups left one document out or
/// more, and not when every bin's groups left none.
#[tokio::test]
async fn grouped_lucene_bins_that_left_nothing_out_are_whole() {
    for (other, truncated) in [(0, false), (1, true)] {
        let stand = Stand::new().await;
        let (_, mut body) = fixture("lucene_bins_grouped");
        body["aggregations"]["bins"]["buckets"][1]["groups"]["sum_other_doc_count"] = json!(other);
        stand.post_body(LOGS_SEARCH, body).await;
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
        let got = bins(
            &stand,
            &bins_request(
                LanguageId::Lucene,
                &["host.name", "user.name"],
                span,
                Duration::from_secs(300),
            ),
        )
        .await
        .unwrap();
        assert_eq!(got.bins.len(), 3, "left out {other}");
        assert_eq!(got.truncated, truncated, "left out {other}");
    }
}

/// More bins than a search keeps are cut to it and truncated; exactly as
/// many are whole.
#[tokio::test]
async fn lucene_bins_past_the_limit_are_truncated() {
    for (count, truncated) in [(MAX_ROWS, false), (MAX_ROWS + 1, true)] {
        let stand = Stand::new().await;
        let buckets: Vec<Value> = (0..count)
            .map(|i| json!({"key": 1_796_119_200_000_u64 + i * 300_000, "doc_count": 1}))
            .collect();
        stand
            .post_body(
                LOGS_SEARCH,
                json!({"aggregations": {"bins": {"buckets": buckets}}}),
            )
            .await;
        let span = window("2026-12-01T10:00:00Z", "2027-02-01T10:00:00Z");
        let got = bins(
            &stand,
            &bins_request(LanguageId::Lucene, &[], span, Duration::from_secs(300)),
        )
        .await
        .unwrap();
        assert_eq!(got.truncated, truncated, "{count}");
        assert_eq!(got.bins.len() as u64, MAX_ROWS, "{count}");
    }
}

/// An ES|QL count keeps as many bins as a search does; more are cut to it and
/// truncated, exactly as many are whole, fewer are whole.
#[tokio::test]
async fn esql_bins_past_the_limit_are_truncated() {
    for (count, truncated, kept) in [
        (MAX_ROWS - 1, false, MAX_ROWS - 1),
        (MAX_ROWS, false, MAX_ROWS),
        (MAX_ROWS + 1, true, MAX_ROWS),
    ] {
        let stand = Stand::new().await;
        // Each bin starts five minutes after the one before it.
        let values: Vec<Value> = (0..count)
            .map(|i| {
                let start = at("2026-12-01T10:00:00Z")
                    .checked_add(Duration::from_secs(300 * i))
                    .unwrap();
                json!([1, start.to_string()])
            })
            .collect();
        stand
            .post_body(
                "/_query",
                json!({
                    "columns": [{"name": "count"}, {"name": "bucket"}],
                    "values": values,
                }),
            )
            .await;
        let span = window("2026-12-01T10:00:00Z", "2027-02-01T10:00:00Z");
        let got = bins(
            &stand,
            &bins_request(LanguageId::Esql, &[], span, Duration::from_secs(300)),
        )
        .await
        .unwrap();
        assert_eq!(got.truncated, truncated, "{count}");
        assert_eq!(got.bins.len() as u64, kept, "{count}");
    }
}

#[tokio::test]
async fn esql_bins_count_per_bucket_and_group() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_bins").await;
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let mut request = bins_request(
        LanguageId::Esql,
        &["host.name"],
        span,
        Duration::from_secs(300),
    );
    request.text = "FROM logs-* | WHERE process.name == \"cmd.exe\"\n".to_owned();
    let got = bins(&stand, &request).await.unwrap();
    assert_eq!(
        got.bins,
        [
            Bin {
                start: at("2026-12-01T10:00:00Z"),
                count: 4,
                group: vec!["web-01".into()]
            },
            Bin {
                start: at("2026-12-01T10:05:00Z"),
                count: 1,
                group: vec!["web-02".into()]
            },
        ]
    );
    assert_eq!(
        stand.body_of("/_query").await["query"],
        "FROM logs-* | WHERE process.name == \"cmd.exe\"\n| STATS count = COUNT(*) BY bucket = BUCKET(@timestamp, 300 seconds), `host.name`"
    );
}

#[tokio::test]
async fn esql_bins_from_a_span_that_starts_inside_a_bin_are_refused() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_bins").await;
    let aligned = window("2026-12-01T10:05:00Z", "2026-12-01T11:00:00Z");
    bins(
        &stand,
        &bins_request(LanguageId::Esql, &[], aligned, Duration::from_secs(300)),
    )
    .await
    .unwrap();
    let inside = window("2026-12-01T10:05:01Z", "2026-12-01T11:00:00Z");
    let error = bins(
        &stand,
        &bins_request(LanguageId::Esql, &[], inside, Duration::from_secs(300)),
    )
    .await
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        "an ES|QL count bins from the epoch: the span must start on a bin (elastic 'elastic-soc')"
    );
}

#[tokio::test]
async fn esql_bins_of_a_query_that_lost_its_time_are_refused_before_any_request() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_bins").await;
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    for text in [
        "FROM logs-* | KEEP host.name",
        "FROM logs-* | KEEP host.*",
        "FROM logs-* | DROP @timestamp",
        "FROM logs-* | DROP @time*",
        "FROM logs-* | RENAME @timestamp AS t",
        "FROM logs-* | WHERE process.name == \"cmd.exe\" | EVAL x = 1 | DROP *",
    ] {
        let mut request = bins_request(LanguageId::Esql, &[], span, Duration::from_secs(300));
        request.text = text.to_owned();
        let error = bins(&stand, &request).await.unwrap_err();
        assert_eq!(
            error.to_string(),
            "the ES|QL query does not keep `@timestamp`, so its rows have no time (elastic 'elastic-soc')",
            "{text}"
        );
    }
    assert!(stand.received().await.is_empty());
    // A query that still has it, or whose columns are unknown, is counted.
    for text in [
        "FROM logs-* | KEEP @timestamp, host.name",
        "FROM logs-* | KEEP *",
        "FROM logs-* | DROP host.name",
        "FROM logs-* | RENAME host.name AS h",
        "FROM logs-* | WHERE m == \"DROP @timestamp\"",
    ] {
        let mut request = bins_request(LanguageId::Esql, &[], span, Duration::from_secs(300));
        request.text = text.to_owned();
        bins(&stand, &request)
            .await
            .unwrap_or_else(|e| panic!("{text}: {e}"));
    }
}

#[tokio::test]
async fn a_bin_is_a_whole_number_of_seconds_and_not_zero() {
    let stand = Stand::new().await;
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    for bin in [
        Duration::ZERO,
        Duration::from_millis(1500),
        Duration::from_millis(300_500),
    ] {
        let error = bins(&stand, &bins_request(LanguageId::Lucene, &[], span, bin))
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "a bin is a whole number of seconds (elastic 'elastic-soc')",
            "{bin:?}"
        );
    }
}

// ---- source events ----

async fn source_events(
    stand: &Stand,
    request: &SourceRequest,
) -> Result<SourceEvents, ConnectorError> {
    elastic::Elastic
        .backtester()
        .unwrap()
        .source_events(stand.cx(), request)
        .await
}

fn source_request(language: LanguageId, sources: &[&str], count_query: &str) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language,
        filter: SourceFilter::new(sources.iter().copied(), count_query),
        span: window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
    }
}

#[tokio::test]
async fn source_events_are_counted_over_the_rules_sources() {
    let stand = Stand::new().await;
    stand
        .post("/winlogbeat-*,logs-wineventlog/_count", "count_lucene")
        .await;
    let got = source_events(
        &stand,
        &source_request(
            LanguageId::Lucene,
            &["winlogbeat-*", "logs-wineventlog"],
            "event.code: 4688",
        ),
    )
    .await
    .unwrap();
    assert_eq!(
        got,
        SourceEvents {
            events: 1_840_233,
            partial: false
        }
    );
    assert_eq!(
        stand.body_of("/winlogbeat-*,logs-wineventlog/_count").await["query"]["bool"]["filter"][1],
        json!({"query_string": {"query": "event.code: 4688", "analyze_wildcard": true}})
    );
}

#[tokio::test]
async fn source_events_with_no_sources_use_the_tenants_index_and_no_query_counts_all() {
    let stand = Stand::new().await;
    stand
        .post("/logs-*,winlogbeat-*/_count", "count_lucene_partial")
        .await;
    let got = source_events(&stand, &source_request(LanguageId::Lucene, &[], "  "))
        .await
        .unwrap();
    assert_eq!(
        got,
        SourceEvents {
            events: 10,
            partial: true
        }
    );
    let filter = &stand.body_of("/logs-*,winlogbeat-*/_count").await["query"]["bool"]["filter"];
    assert_eq!(filter.as_array().unwrap().len(), 1);
}

#[tokio::test]
async fn esql_source_events_are_the_first_cell_of_the_count() {
    let stand = Stand::new().await;
    stand.post("/_query", "count_esql").await;
    let got = source_events(
        &stand,
        &source_request(LanguageId::Esql, &["logs-*"], "FROM logs-*"),
    )
    .await
    .unwrap();
    assert_eq!(
        got,
        SourceEvents {
            events: 552,
            partial: false
        }
    );
    assert_eq!(
        stand.body_of("/_query").await["query"],
        "FROM logs-*\n| STATS events = COUNT(*)"
    );

    let stand = Stand::new().await;
    stand.post("/_query", "count_esql_empty").await;
    let error = source_events(
        &stand,
        &source_request(LanguageId::Esql, &[], "FROM logs-*"),
    )
    .await
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic answered the ES|QL source count on elastic-soc with a body that cannot be read"
    );
}

#[tokio::test]
async fn source_events_of_a_language_with_no_count_are_refused() {
    let stand = Stand::new().await;
    for (language, message) in [
        (LanguageId::Eql, "no count of this language's source events"),
        (
            LanguageId::Kuery,
            "Kibana KQL runs only inside Kibana: only a rule preview measures it",
        ),
    ] {
        let error = source_events(&stand, &source_request(language, &[], "x"))
            .await
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            format!("{message} (elastic 'elastic-soc')")
        );
    }
}

// ---- the platform's own answers ----

#[tokio::test]
async fn the_limits_and_retention_are_elastics() {
    let platform = elastic::Elastic;
    let backtester = platform.backtester().unwrap();
    let limits = backtester.limits();
    assert_eq!(limits.max_span, Duration::from_hours(24));
    assert_eq!(limits.max_rows, MAX_ROWS);
    assert_eq!(limits.max_rows, 10_000);
    assert_eq!(limits.native_chunk, Some(Duration::from_hours(24)));
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, None);
    // The retention is read from the data: an index that holds no event has none.
    let stand = Stand::new().await;
    stand
        .post_body("/logs-*/_search", json!({"hits": {"hits": []}}))
        .await;
    stand
        .post_body("/winlogbeat-*/_search", json!({"hits": {"hits": []}}))
        .await;
    assert_eq!(
        backtester
            .retention(stand.cx(), jiff::Timestamp::now(), &[])
            .await
            .unwrap(),
        None
    );
    assert!(backtester.retention_reads_sources());
}

// ---- where the data starts (retention) ----

/// An answer whose one hit is `days` and 30 minutes old: rounded up to the hour,
/// it is `days` and an hour.
fn oldest(days: u64) -> Value {
    let at = jiff::Timestamp::now() - Duration::from_secs(days * 86_400 + 30 * 60);
    json!({"hits": {"hits": [{"_source": {"@timestamp": at.to_string()}}]}})
}

async fn data_age(stand: &Stand, sources: &[&str]) -> Result<Option<Duration>, ConnectorError> {
    let sources: Vec<String> = sources.iter().map(|source| (*source).to_owned()).collect();
    elastic::Elastic
        .backtester()
        .unwrap()
        .retention(stand.cx(), jiff::Timestamp::now(), &sources)
        .await
}

/// The age is counted back from the instant given, not from the clock.
#[tokio::test]
async fn the_data_age_is_counted_back_from_the_instant_given() {
    let stand = Stand::new().await;
    stand.post_body("/old-*/_search", oldest(30)).await;
    let now = jiff::Timestamp::now() - Duration::from_hours(25 * 24);
    let kept = elastic::Elastic
        .backtester()
        .unwrap()
        .retention(stand.cx(), now, &["old-*".to_owned()])
        .await
        .unwrap();
    assert_eq!(kept, Some(Duration::from_hours(5 * 24 + 1)));
}

#[tokio::test]
async fn the_data_starts_where_the_youngest_patterns_oldest_event_is_rounded_up_to_the_hour() {
    // In either order of the patterns.
    for sources in [["old-*", "young-*"], ["young-*", "old-*"]] {
        let stand = Stand::new().await;
        stand.post_body("/old-*/_search", oldest(20)).await;
        stand.post_body("/young-*/_search", oldest(5)).await;
        let got = data_age(&stand, &sources).await.unwrap();
        // The rule's data starts where the last pattern's does, and the hour above.
        assert_eq!(got, Some(Duration::from_hours(5 * 24 + 1)), "{sources:?}");
        // One size-1 search sorted ascending on `@timestamp` for each pattern, and
        // nothing else is asked.
        let mut asked = stand.received().await;
        asked.sort();
        assert_eq!(
            asked,
            ["POST /old-*/_search", "POST /young-*/_search"].map(str::to_owned)
        );
    }
    let stand = Stand::new().await;
    stand.post_body("/old-*/_search", oldest(20)).await;
    let _ = data_age(&stand, &["old-*"]).await;
    let body = stand.body_of("/old-*/_search").await;
    assert_eq!(body["size"], 1);
    assert_eq!(
        body["sort"],
        json!([{"@timestamp": {"order": "asc", "unmapped_type": "date"}}])
    );
    assert_eq!(body["_source"], json!(["@timestamp"]));
    // Bounded by a horizon of 91 days back from now, and no further than now.
    let range = &body["query"]["range"]["@timestamp"];
    let gte: jiff::Timestamp = range["gte"].as_str().unwrap().parse().unwrap();
    let lte: jiff::Timestamp = range["lte"].as_str().unwrap().parse().unwrap();
    let horizon = lte.duration_since(gte).as_secs();
    assert_eq!(horizon, 91 * 86_400, "{range}");
}

#[tokio::test]
async fn a_pattern_with_no_event_does_not_move_the_start_and_a_rule_naming_none_reads_the_tenants_index()
 {
    let stand = Stand::new().await;
    // The tenant's `index` list is `logs-*` and `winlogbeat-*`; one holds nothing.
    stand.post_body("/logs-*/_search", oldest(9)).await;
    stand
        .post_body("/winlogbeat-*/_search", json!({"hits": {"hits": []}}))
        .await;
    let got = data_age(&stand, &[]).await.unwrap();
    assert_eq!(got, Some(Duration::from_hours(9 * 24 + 1)));
}

#[tokio::test]
async fn a_search_that_is_partial_refused_or_unreadable_leaves_the_data_start_unknown() {
    // Never an error that halts the run (`execute` reads the retention as part of
    // the run), and never a start guessed from another pattern's answer.
    let answers: [(u16, Value); 5] = [
        (200, json!({"timed_out": true, "hits": {"hits": []}})),
        (200, json!({"_shards": {"failed": 1}, "hits": {"hits": []}})),
        (200, json!({"nothing": "of a search"})),
        (403, json!({"statusCode": 403, "message": "vendor-words"})),
        (503, json!({"message": "vendor-words"})),
    ];
    for (status, body) in answers {
        let stand = Stand::new().await;
        stand.post_body("/ok-*/_search", oldest(5)).await;
        Mock::given(method("POST"))
            .and(path("/bad-*/_search"))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&stand.server)
            .await;
        let got = data_age(&stand, &["ok-*", "bad-*"]).await;
        assert!(matches!(got, Ok(None)), "{status}: {got:?}");
    }
}

#[tokio::test]
async fn the_start_is_read_from_fields_or_from_an_epoch_and_a_future_start_is_unknown() {
    let now = jiff::Timestamp::now();
    let ago = |seconds: u64| now - Duration::from_secs(seconds);
    let fields = |at: jiff::Timestamp| json!({"hits": {"hits": [{"fields": {"@timestamp": [at.to_string()]}}]}});
    let millis = |at: jiff::Timestamp| json!({"hits": {"hits": [{"_source": {"@timestamp": at.as_millisecond()}}]}});
    for (name, body, expected) in [
        // `fields`, an array as Elasticsearch writes it, with no `_source`.
        ("fields", fields(ago(2 * 86_400 + 1_800)), Some(2 * 24 + 1)),
        // an epoch in milliseconds.
        ("millis", millis(ago(3 * 86_400 + 1_800)), Some(3 * 24 + 1)),
        // a start after now cannot be where the data begins.
        ("future", millis(now + Duration::from_secs(3_600)), None),
    ] {
        let stand = Stand::new().await;
        stand.post_body("/p-*/_search", body).await;
        let got = data_age(&stand, &["p-*"]).await.unwrap();
        assert_eq!(got, expected.map(Duration::from_hours), "{name}");
    }
}
// ---- native: a preview's logs, all of them ----

#[tokio::test]
async fn a_warning_that_the_source_is_missing_is_not_a_complete_zero() {
    let stand = Stand::new().await;
    preview_with(
        &stand,
        "preview_warning_missing_index",
        "alerts_missing_index",
    )
    .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    let ConnectorError::Inconclusive { status, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 200);
    assert_eq!(
        error.to_string(),
        "Elastic's rule preview on elastic-soc reported warnings, so its count may be incomplete"
    );
    assert!(!error.to_string().contains("winlogbeat"));
    // The alerts were not read as a count.
    assert_eq!(stand.received().await, [format!("POST {PREVIEW}")]);
}

#[tokio::test]
async fn a_warning_in_any_log_not_only_the_first_is_read() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_warning_partial", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { .. }),
        "{error:?}"
    );
}

#[tokio::test]
async fn the_maximum_alert_warning_is_truncated_and_keeps_the_alerts() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_warning_max_alerts", "alerts_three").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert!(got.truncated);
    assert_eq!(total(&got), 3);
}

#[tokio::test]
async fn blank_warnings_are_nothing_and_a_warning_that_is_not_text_is_one() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_warning_blank", "alerts_three").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert!(!got.truncated);
    assert_eq!(total(&got), 3);

    let stand = Stand::new().await;
    stand
        .post_body(
            PREVIEW,
            json!({"previewId": "p", "logs": [{"warnings": [7]}], "isAborted": false}),
        )
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Inconclusive { .. }),
        "{error:?}"
    );
}

#[tokio::test]
async fn an_error_in_an_earlier_log_is_not_lost_to_a_later_log_without_errors() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_errors_first_log", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, [format!("POST {PREVIEW}")]);
}

#[tokio::test]
async fn a_log_error_that_is_not_text_is_a_rule_error() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_error_not_text", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn a_rule_error_that_names_the_preview_index_is_not_a_privilege_error() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_error_names_alias_only", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn an_unauthorized_error_that_does_not_name_the_index_is_a_rule_error() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_error_unauthorized_unnamed", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn a_privilege_error_in_a_later_log_wins_over_a_rule_error_in_an_earlier_one() {
    let stand = Stand::new().await;
    stand
        .post_body(
            PREVIEW,
            json!({"previewId": "p", "isAborted": false, "logs": [
                {"errors": ["Error: boom"]},
                {"errors": ["security_exception: unauthorized on .preview.alerts-security.alerts-default"]},
            ]}),
        )
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Forbidden { .. }),
        "{error:?}"
    );
}

/// Kibana 9.2 checks `read` on the preview alias and on its `.internal`
/// backing indices before it previews, and answers `200` with this log, and no
/// `previewId`, when either is missing (#3877). It is a privilege the
/// credential lacks, not a rule the preview refused: the backtest falls back
/// to the replay, and does not report `query_rejected`.
#[tokio::test]
async fn kibanas_missing_preview_privileges_answer_is_forbidden_not_a_rule_error() {
    let stand = Stand::with_index("space = \"soc\"\nindex = [\"logs-*\"]\n").await;
    stand
        .post_body(
            "/s/soc/api/detection_engine/rules/preview",
            json!({"logs": [{
                "errors": [
                    "Missing \"read\" privileges for the \".preview.alerts-security.alerts\" or \".internal.preview.alerts-security.alerts\" indices. Without these privileges you cannot use the Rule Preview feature."
                ],
                "warnings": [],
                "duration": 0
            }]}),
        )
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Forbidden { .. }),
        "{error:?}"
    );
    // The message names both indices of the tenant's space.
    let text = error.to_string();
    assert!(
        text.contains("`.preview.alerts-security.alerts-soc`")
            && text.contains("`.internal.preview.alerts-security.alerts-soc-*`"),
        "{text}"
    );
    assert_no_vendor_words(&error);
    assert!(!text.contains("Missing"), "{text}");
    // No alert was read: the preview had no id.
    assert_eq!(
        stand.received().await,
        ["POST /s/soc/api/detection_engine/rules/preview"]
    );
}

#[tokio::test]
async fn a_rule_error_that_only_says_missing_without_the_preview_index_stays_a_rule_error() {
    let stand = Stand::new().await;
    stand
        .post_body(
            PREVIEW,
            json!({"previewId": "p", "isAborted": false, "logs": [
                {"errors": ["Missing \"read\" privileges for the \"logs-*\" index"]},
            ]}),
        )
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

// ---- native: refusals of its own ----

#[tokio::test]
async fn a_machine_learning_rule_is_refused_and_sends_nothing() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut rule = rule();
    rule["type"] = json!("machine_learning");
    let error = stand.native(&native_request(rule, 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "a machine_learning rule is not previewed: its backtest is unsupported (elastic 'elastic-soc')"
    );
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn an_eql_sequences_building_blocks_count_toward_the_cap_and_not_as_alerts() {
    // Three documents in one run, two of them building blocks: past a cap of 2,
    // and not past a cap of 3.
    for (cap, truncated) in [(2, true), (3, false), (4, false)] {
        let stand = Stand::new().await;
        preview_with(&stand, "preview_ok", "alerts_sequence_building_blocks").await;
        let mut rule = rule();
        rule["max_signals"] = json!(cap);
        let got = stand.native(&native_request(rule, 0)).await.unwrap();
        assert_eq!(total(&got), 1, "cap {cap}");
        assert_eq!(got.truncated, truncated, "cap {cap}");
    }
}

// ---- native: chunk edges ----

fn chunk(start: &str, end: &str, index: u32) -> NativeRequest {
    NativeRequest {
        compiled: compiled(rule()),
        window: window(start, end),
        invocation: Invocation {
            chunk: index,
            of: 2,
        },
    }
}

#[tokio::test]
async fn an_alert_on_the_boundary_of_two_adjacent_chunks_counts_once_and_none_is_lost() {
    // 7-minute chunks at a 5-minute interval: [10:00, 10:07) has runs at 10:00
    // and 10:05, [10:07, 10:14) at 10:07 and 10:12. The tenant answers both
    // with the alerts at 10:06:59.999 and at 10:07:00.000.
    let first = Stand::new().await;
    preview_with(&first, "preview_ok", "alerts_chunk_edge").await;
    let a = first
        .native(&chunk("2026-12-01T10:00:00Z", "2026-12-01T10:07:00Z", 0))
        .await
        .unwrap();
    let second = Stand::new().await;
    preview_with(&second, "preview_ok", "alerts_chunk_edge").await;
    let b = second
        .native(&chunk("2026-12-01T10:07:00Z", "2026-12-01T10:14:00Z", 1))
        .await
        .unwrap();
    // Each side is counted once, in the call whose runs it is: the search's own
    // half-open range keeps an alert at the boundary to one of them.
    assert_eq!(days(&a), [(at("2026-12-01T00:00:00Z"), 1)]);
    assert_eq!(days(&b), [(at("2026-12-01T00:00:00Z"), 1)]);
    // Each asked for its own half-open range, and ended its grid on its last run.
    let range = |body: &Value| body["query"]["bool"]["filter"][1]["range"]["@timestamp"].clone();
    assert_eq!(
        range(&first.body_of(ALERTS).await)["gte"],
        "2026-12-01T10:00:00.000Z"
    );
    assert_eq!(
        range(&first.body_of(ALERTS).await)["lt"],
        "2026-12-01T10:07:00.000Z"
    );
    assert_eq!(
        range(&second.body_of(ALERTS).await)["gte"],
        "2026-12-01T10:07:00.000Z"
    );
    assert_eq!(
        range(&second.body_of(ALERTS).await)["lt"],
        "2026-12-01T10:14:00.000Z"
    );
    assert_eq!(
        first.body_of(PREVIEW).await["timeframeEnd"],
        "2026-12-01T10:05:00.000Z"
    );
    assert_eq!(
        second.body_of(PREVIEW).await["timeframeEnd"],
        "2026-12-01T10:12:00.000Z"
    );
    assert_eq!(first.body_of(PREVIEW).await["invocationCount"], 2);
    assert_eq!(b.state_resets, [at("2026-12-01T10:07:00Z")]);
}

// ---- native: credentials, timeouts, gateways ----

#[tokio::test]
async fn a_401_is_authentication_through_each_method() {
    let backtester = elastic::Elastic;
    let backtester = backtester.backtester().unwrap();
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_unauthorized").await;
    stand.post(LOGS_SEARCH, "preview_unauthorized").await;
    stand
        .post("/logs-*,winlogbeat-*/_count", "preview_unauthorized")
        .await;
    let errors = [
        stand.native(&native_request(rule(), 0)).await.unwrap_err(),
        backtester
            .rows(stand.cx(), &rows_request(LanguageId::Lucene, "a:b", &[]))
            .await
            .unwrap_err(),
        backtester
            .source_events(stand.cx(), &source_request(LanguageId::Lucene, &[], "a:b"))
            .await
            .unwrap_err(),
    ];
    let words = [
        "Elastic refused the credential for the rule preview on elastic-soc (HTTP 401)",
        "Elastic refused the credential for the Lucene replay on elastic-soc (HTTP 401)",
        "Elastic refused the credential for the source count on elastic-soc (HTTP 401)",
    ];
    for (error, words) in errors.iter().zip(words) {
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{error:?}"
        );
        assert_eq!(error.to_string(), words);
        assert_no_vendor_words(error);
    }
}

#[tokio::test]
async fn an_unset_credential_is_the_tenants_missing_credential_through_each_method() {
    let backtester = elastic::Elastic;
    let backtester = backtester.backtester().unwrap();
    let stand = Stand::unset().await;
    let errors = [
        stand.native(&native_request(rule(), 0)).await.unwrap_err(),
        backtester
            .rows(stand.cx(), &rows_request(LanguageId::Lucene, "a:b", &[]))
            .await
            .unwrap_err(),
        backtester
            .source_events(stand.cx(), &source_request(LanguageId::Lucene, &[], "a:b"))
            .await
            .unwrap_err(),
    ];
    for error in &errors {
        assert!(
            matches!(error, ConnectorError::MissingCredential { .. }),
            "{error:?}"
        );
        assert!(error.to_string().contains("ELASTIC_API_KEY"), "{error}");
    }
    // Nothing was sent.
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_gateway_that_cuts_a_long_preview_is_inconclusive_not_a_dead_tenant() {
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_gateway_timeout").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    let ConnectorError::Inconclusive { status, .. } = &error else {
        panic!("{error:?}");
    };
    assert_eq!(*status, 504);
    assert_eq!(
        error.to_string(),
        "Elastic answered the rule preview on elastic-soc with HTTP 504"
    );
    assert_no_vendor_words(&error);
    // The preview writes: it is sent once.
    assert_eq!(stand.received().await, [format!("POST {PREVIEW}")]);
}

#[test]
fn elastics_backtester_lets_a_request_wait_longer_than_kibana_runs_a_preview() {
    // The transport gives every call the tenant's read timeout, so a backtest
    // connection (`backtest_connection`, which reads this) must exceed the
    // preview's 60 s.
    let registry = opentide_connectors::builtin();
    let limits = registry
        .get("elastic")
        .unwrap()
        .backtester()
        .unwrap()
        .limits();
    assert_eq!(limits.request_timeout, Duration::from_secs(75));
    assert!(limits.request_timeout > PREVIEW_TIMEOUT);
    assert_eq!(
        limits.request_timeout,
        opentide_connectors::backtest::elastic::PREVIEW_WAIT
    );
}

#[tokio::test]
async fn a_preview_that_outlives_the_clients_timeout_is_a_typed_timeout_sent_once() {
    let stand = Stand::timed(1).await;
    let (_, body) = fixture("preview_ok");
    Mock::given(method("POST"))
        .and(path(PREVIEW))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(body)
                .set_delay(Duration::from_secs(3)),
        )
        .mount(&stand.server)
        .await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Timeout { .. }), "{error:?}");
    assert_eq!(stand.received().await, [format!("POST {PREVIEW}")]);
}

#[tokio::test]
async fn a_read_that_outlives_the_clients_timeout_is_a_typed_timeout_sent_once() {
    let stand = Stand::timed(1).await;
    let (_, body) = fixture("lucene_rows");
    Mock::given(method("POST"))
        .and(path("/logs-*/_search"))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(body)
                .set_delay(Duration::from_secs(3)),
        )
        .mount(&stand.server)
        .await;
    let error = rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Timeout { .. }), "{error:?}");
    // The transport did not send the read again: its pacer owns that.
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn a_replay_read_that_is_rate_limited_is_sent_once() {
    let stand = Stand::new().await;
    stand.post(LOGS_SEARCH, "preview_rate_limited").await;
    rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
        .await
        .unwrap_err();
    assert_eq!(stand.received().await, [format!("POST {LOGS_SEARCH}")]);
}

// ---- the replay: partial answers ----

#[tokio::test]
async fn partial_esql_and_eql_answers_are_partial() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_rows_partial").await;
    let got = rows(&stand, &rows_request(LanguageId::Esql, "FROM logs-*", &[]))
        .await
        .unwrap();
    assert!(got.partial);

    let stand = Stand::new().await;
    stand.post("/_query", "esql_bins_partial").await;
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let got = bins(
        &stand,
        &bins_request(LanguageId::Esql, &[], span, Duration::from_secs(300)),
    )
    .await
    .unwrap();
    assert!(got.partial);

    let stand = Stand::new().await;
    stand.post("/_query", "count_esql_partial").await;
    let got = source_events(
        &stand,
        &source_request(LanguageId::Esql, &[], "FROM logs-*"),
    )
    .await
    .unwrap();
    assert_eq!(
        got,
        SourceEvents {
            events: 552,
            partial: true
        }
    );

    for name in ["eql_events_partial", "eql_events_running"] {
        let stand = Stand::new().await;
        stand.post("/logs-*,winlogbeat-*/_eql/search", name).await;
        let got = rows(
            &stand,
            &rows_request(LanguageId::Eql, "process where true", &[]),
        )
        .await
        .unwrap();
        assert!(got.partial, "{name}");
    }
}

#[tokio::test]
async fn an_ingest_clock_is_refused_for_rows_and_bins() {
    let stand = Stand::new().await;
    let mut request = rows_request(LanguageId::Lucene, "a:b", &[]);
    request.clock = Clock::Ingest;
    let error = rows(&stand, &request).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic rules read `@timestamp`, not the ingest time (elastic 'elastic-soc')"
    );
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let mut request = bins_request(LanguageId::Lucene, &[], span, Duration::from_secs(300));
    request.clock = Clock::Ingest;
    let error = bins(&stand, &request).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic rules read `@timestamp`, not the ingest time (elastic 'elastic-soc')"
    );
    assert_eq!(stand.received().await, Vec::<String>::new());
}

// ---- the rule's own index (#3719) ----

fn scoped(patterns: &[&str]) -> Vec<String> {
    patterns
        .iter()
        .map(|pattern| (*pattern).to_owned())
        .collect()
}

#[tokio::test]
async fn the_index_a_block_names_is_the_one_queried_not_the_tenants() {
    // The tenant's index is `logs-*,winlogbeat-*`: nothing is mounted there, so
    // a read of it is a 404 and a failure.
    let stand = Stand::new().await;
    stand.post("/sysmon-*,audit-*/_search", "lucene_rows").await;
    let mut request = rows_request(LanguageId::Lucene, "a:b", &["host.name"]);
    request.scope = scoped(&["sysmon-*", "audit-*"]);
    assert_eq!(rows(&stand, &request).await.unwrap().observations.len(), 2);
    assert_eq!(stand.received().await, ["POST /sysmon-*,audit-*/_search"]);

    let stand = Stand::new().await;
    stand.post("/sysmon-*,audit-*/_search", "lucene_bins").await;
    let mut request = bins_request(
        LanguageId::Lucene,
        &[],
        span_of_an_hour(),
        Duration::from_mins(5),
    );
    request.scope = scoped(&["sysmon-*", "audit-*"]);
    bins(&stand, &request).await.unwrap();
    assert_eq!(stand.received().await, ["POST /sysmon-*,audit-*/_search"]);

    // The scope is read beside the filter's sources.
    let stand = Stand::new().await;
    stand.post("/sysmon-*,audit-*/_count", "count_lucene").await;
    let mut request = source_request(LanguageId::Lucene, &["logs-*"], "a:b");
    request.scope = scoped(&["sysmon-*", "audit-*"]);
    elastic::Elastic
        .backtester()
        .unwrap()
        .source_events(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(stand.received().await, ["POST /sysmon-*,audit-*/_count"]);
}

#[tokio::test]
async fn a_rules_index_is_counted_whatever_language_its_query_is_in() {
    assert!(elastic::Elastic.backtester().unwrap().counts_scope_source());
    // Kibana KQL and EQL name no source in the query: the block's index is
    // counted, with the span alone. A count query they carry is Kibana KQL or
    // EQL, which `query_string` would read as Lucene, so it is not sent.
    for language in [LanguageId::Kuery, LanguageId::Eql] {
        let stand = Stand::new().await;
        stand.post("/sysmon-*,audit-*/_count", "count_lucene").await;
        let mut request = source_request(language, &[], "event.code: 4688");
        request.origin = opentide_connectors::backtest::SourceOrigin::Scope;
        request.scope = scoped(&["sysmon-*", "audit-*"]);
        let got = source_events(&stand, &request).await.unwrap();
        assert_eq!(got.events, 1_840_233, "{language:?}");
        assert_eq!(
            stand.received().await,
            ["POST /sysmon-*,audit-*/_count"],
            "{language:?}"
        );
        let body = stand.body_of("/sysmon-*,audit-*/_count").await;
        let filter = body["query"]["bool"]["filter"].as_array().unwrap();
        assert_eq!(filter.len(), 1, "{language:?}: the span alone");
        let range = &filter[0]["range"]["@timestamp"];
        assert!(
            range["gte"]
                .as_str()
                .unwrap()
                .starts_with("2026-12-01T10:00:00")
        );
        assert!(
            range["lt"]
                .as_str()
                .unwrap()
                .starts_with("2026-12-01T11:00:00")
        );
    }
    // A Lucene rule's own source filter is kept beside the span.
    let stand = Stand::new().await;
    stand.post("/sysmon-*,audit-*/_count", "count_lucene").await;
    let mut request = source_request(LanguageId::Lucene, &[], "event.code: 4688");
    request.origin = opentide_connectors::backtest::SourceOrigin::Scope;
    request.scope = scoped(&["sysmon-*", "audit-*"]);
    source_events(&stand, &request).await.unwrap();
    let body = stand.body_of("/sysmon-*,audit-*/_count").await;
    let filter = body["query"]["bool"]["filter"].as_array().unwrap();
    assert_eq!(filter.len(), 2);
    assert_eq!(filter[1]["query_string"]["query"], "event.code: 4688");
}

#[tokio::test]
async fn a_scope_count_needs_both_the_scope_origin_and_a_scope() {
    // Query origin with a scope (a Kibana KQL count by its query), and Scope
    // origin with none: neither is a count of the block's index.
    for (origin, scope) in [
        (
            opentide_connectors::backtest::SourceOrigin::Query,
            scoped(&["sysmon-*"]),
        ),
        (
            opentide_connectors::backtest::SourceOrigin::Scope,
            Vec::new(),
        ),
    ] {
        let stand = Stand::new().await;
        let mut request = source_request(LanguageId::Kuery, &[], "");
        request.origin = origin;
        request.scope = scope;
        let error = source_events(&stand, &request).await.unwrap_err();
        assert!(refused(&error), "{origin:?}: {error:?}");
        assert_eq!(stand.received().await, Vec::<String>::new(), "{origin:?}");
    }
}

#[tokio::test]
async fn a_count_that_skipped_or_lost_a_remote_cluster_is_partial_so_a_zero_is_not_no_data() {
    for (clusters, partial) in [
        (
            json!({"total": 2, "successful": 1, "skipped": 1, "failed": 0}),
            true,
        ),
        (
            json!({"total": 2, "successful": 1, "skipped": 0, "failed": 1}),
            true,
        ),
        (
            json!({"total": 2, "successful": 2, "skipped": 0, "failed": 0}),
            false,
        ),
    ] {
        let stand = Stand::new().await;
        stand
            .post_body(
                "/remote:logs-*/_count",
                json!({"count": 0, "_shards": {"total": 3, "failed": 0}, "_clusters": clusters}),
            )
            .await;
        let mut request = source_request(LanguageId::Lucene, &[], "");
        request.origin = opentide_connectors::backtest::SourceOrigin::Scope;
        request.scope = scoped(&["remote:logs-*"]);
        let got = source_events(&stand, &request).await.unwrap();
        assert_eq!(got, SourceEvents { events: 0, partial }, "{clusters}");
    }
}

fn default_request(language: LanguageId) -> SourceRequest {
    // As the planner sends it: no scope, and no filter.
    let mut request = source_request(language, &[], "");
    request.origin = opentide_connectors::backtest::SourceOrigin::TenantDefault;
    request
}

fn refused(error: &ConnectorError) -> bool {
    matches!(error, ConnectorError::Unsupported { .. })
}

#[tokio::test]
async fn a_rule_that_reads_the_tenants_default_index_is_counted_over_it_whatever_its_language() {
    // The tenant's `index` list, as deploy falls back on it: `logs-*` and
    // `winlogbeat-*`, with the span alone.
    for language in [LanguageId::Kuery, LanguageId::Eql, LanguageId::Lucene] {
        let stand = Stand::new().await;
        stand
            .post("/logs-*,winlogbeat-*/_count", "count_lucene")
            .await;
        let got = source_events(&stand, &default_request(language))
            .await
            .unwrap();
        assert_eq!(got.events, 1_840_233, "{language:?}");
        assert_eq!(
            stand.received().await,
            ["POST /logs-*,winlogbeat-*/_count"],
            "{language:?}"
        );
        let body = stand.body_of("/logs-*,winlogbeat-*/_count").await;
        let filter = body["query"]["bool"]["filter"].as_array().unwrap();
        assert_eq!(filter.len(), 1, "{language:?}: the span alone");
    }
}

#[tokio::test]
async fn a_tenant_that_sets_no_index_leaves_the_default_count_unanswered_and_unsent() {
    for language in [LanguageId::Kuery, LanguageId::Eql, LanguageId::Lucene] {
        let stand = Stand::with_index("").await;
        let error = source_events(&stand, &default_request(language))
            .await
            .unwrap_err();
        assert!(refused(&error), "{language:?}: {error:?}");
        assert_eq!(stand.received().await, Vec::<String>::new(), "{language:?}");
    }
}

#[tokio::test]
async fn an_es_ql_default_count_is_refused_and_so_is_a_default_that_carries_a_scope() {
    let stand = Stand::new().await;
    let error = source_events(&stand, &default_request(LanguageId::Esql))
        .await
        .unwrap_err();
    assert!(refused(&error), "{error:?}");
    // A default request that carries a scope is not the tenant's default, in
    // any language.
    for language in [LanguageId::Kuery, LanguageId::Eql, LanguageId::Lucene] {
        let mut request = default_request(language);
        request.scope = scoped(&["sysmon-*"]);
        let error = source_events(&stand, &request).await.unwrap_err();
        assert!(refused(&error), "{language:?}: {error:?}");
    }
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn an_es_ql_scope_count_is_refused_and_nothing_is_sent() {
    // ES|QL names its index in its FROM: a block's scope has no query to run.
    let stand = Stand::new().await;
    let mut request = source_request(LanguageId::Esql, &[], "");
    request.origin = opentide_connectors::backtest::SourceOrigin::Scope;
    request.scope = scoped(&["sysmon-*"]);
    let error = source_events(&stand, &request).await.unwrap_err();
    assert!(refused(&error), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_scope_count_of_a_rule_on_a_data_view_is_refused_and_nothing_is_sent() {
    // The view's indices are Kibana's: the presence stays unknown, never 0.
    for language in [LanguageId::Kuery, LanguageId::Eql, LanguageId::Lucene] {
        let stand = Stand::new().await;
        let mut request = source_request(language, &[], "");
        request.origin = opentide_connectors::backtest::SourceOrigin::Scope;
        request.scope = scoped(&["#data_view:dv-1"]);
        let error = source_events(&stand, &request).await.unwrap_err();
        assert!(refused(&error), "{language:?}: {error:?}");
        assert_eq!(stand.received().await, Vec::<String>::new(), "{language:?}");
    }
}

#[tokio::test]
async fn a_query_count_of_a_kibana_kql_rule_is_still_refused() {
    // ES|QL names its index in its FROM, never in the block's scope.
    let stand = Stand::new().await;
    let mut request = source_request(LanguageId::Kuery, &[], "");
    request.origin = opentide_connectors::backtest::SourceOrigin::Query;
    request.scope = Vec::new();
    let error = source_events(&stand, &request).await.unwrap_err();
    assert!(refused(&error), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

fn span_of_an_hour() -> TimeWindow {
    window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
}

#[tokio::test]
async fn a_request_that_still_carries_the_data_view_marker_is_refused_unsent_as_a_guard() {
    let stand = Stand::new().await;
    let words = "the rule reads a data view, whose indices are Kibana's and cannot be read, so it \
                 cannot be replayed (elastic 'elastic-soc')";
    let marker = scoped(&["#data_view:dv-1"]);
    let mut request = rows_request(LanguageId::Lucene, "a:b", &[]);
    request.scope = marker.clone();
    let error = rows(&stand, &request).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Unsupported { .. }),
        "{error:?}"
    );
    assert_eq!(error.to_string(), words);
    let mut request = bins_request(
        LanguageId::Lucene,
        &[],
        span_of_an_hour(),
        Duration::from_mins(5),
    );
    request.scope = marker.clone();
    assert_eq!(bins(&stand, &request).await.unwrap_err().to_string(), words);
    let mut request = source_request(LanguageId::Lucene, &["logs-*"], "a:b");
    request.scope = marker;
    let error = elastic::Elastic
        .backtester()
        .unwrap()
        .source_events(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(error.to_string(), words);
    assert!(stand.received().await.is_empty());
}

/// The native preview runs the rule as deployed, data view and all: it has no
/// scope to refuse.
#[tokio::test]
async fn a_rule_on_a_data_view_is_previewed_natively() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut view = rule();
    view["data_view_id"] = json!("dv-1");
    let got = stand.native(&native_request(view, 0)).await.unwrap();
    assert_eq!(total(&got), 3);
}

// ---- a data view: `Backtester::scope` ----

const VIEW_GET: &str = "/api/data_views/data_view/dv-1";

async fn resolved(
    stand: &Stand,
    scope: &[&str],
) -> Result<Result<Vec<String>, UnsupportedScope>, ConnectorError> {
    let scope: Vec<String> = scope.iter().map(|entry| (*entry).to_owned()).collect();
    elastic::Elastic
        .backtester()
        .unwrap()
        .scope(stand.cx(), &scope)
        .await
}

async fn get_view(stand: &Stand, name: &str) {
    Mock::given(method("GET"))
        .and(path(VIEW_GET))
        .respond_with(answer(name))
        .mount(&stand.server)
        .await;
}

#[tokio::test]
async fn a_view_without_runtime_fields_is_replayed_over_its_title() {
    for name in ["data_view_ok", "data_view_no_runtime_map"] {
        let stand = Stand::new().await;
        get_view(&stand, name).await;
        let got = resolved(&stand, &["#data_view:dv-1"])
            .await
            .unwrap()
            .unwrap();
        let want: &[&str] = if name == "data_view_ok" {
            &["sysmon-*", "audit-*"]
        } else {
            &["sysmon-*"]
        };
        assert_eq!(got, want, "{name}");
        // The one request: the read of the view, by its id, a `GET`.
        assert_eq!(
            stand.received().await,
            [format!("GET {VIEW_GET}")],
            "{name}"
        );
    }
}

#[tokio::test]
async fn the_title_is_what_the_replay_searches() {
    let stand = Stand::new().await;
    get_view(&stand, "data_view_ok").await;
    stand.post("/sysmon-*,audit-*/_search", "lucene_rows").await;
    let patterns = resolved(&stand, &["#data_view:dv-1"])
        .await
        .unwrap()
        .unwrap();
    let mut request = rows_request(LanguageId::Lucene, "a:b", &["host.name"]);
    request.scope = patterns;
    assert_eq!(rows(&stand, &request).await.unwrap().observations.len(), 2);
    assert_eq!(
        stand.received().await,
        [
            format!("GET {VIEW_GET}"),
            "POST /sysmon-*,audit-*/_search".to_owned()
        ]
    );
}

#[tokio::test]
async fn a_view_with_runtime_fields_is_unsupported_and_nothing_is_searched() {
    let stand = Stand::new().await;
    get_view(&stand, "data_view_runtime_fields").await;
    assert_eq!(
        resolved(&stand, &["#data_view:dv-1"]).await.unwrap(),
        Err(UnsupportedScope::DataViewRuntimeFields)
    );
    assert_eq!(stand.received().await, [format!("GET {VIEW_GET}")]);
}

#[tokio::test]
async fn a_view_refused_or_not_a_view_is_unsupported_and_read_once() {
    for name in [
        "data_view_forbidden",
        "data_view_not_found",
        "data_view_bad_request",
        "data_view_no_title",
        "data_view_not_a_view",
    ] {
        let stand = Stand::new().await;
        get_view(&stand, name).await;
        assert_eq!(
            resolved(&stand, &["#data_view:dv-1"]).await.unwrap(),
            Err(UnsupportedScope::DataViewUnreadable),
            "{name}"
        );
        assert_eq!(stand.received().await.len(), 1, "{name}");
    }
}

/// A rate limit, a gateway answer and a server error did not answer: they are
/// the errors a search's would be, and the transport does not resend the read
/// (the executor's pacer owns the resends), so each is one `GET`.
#[tokio::test]
async fn a_view_the_tenant_did_not_answer_is_sent_once_and_is_an_inconclusive_error() {
    for (name, status) in [
        ("data_view_rate_limited", 429),
        ("data_view_unavailable", 503),
        ("data_view_bad_gateway", 502),
        ("data_view_request_timeout", 408),
        ("data_view_gateway_timeout", 504),
        ("data_view_server_error", 500),
    ] {
        let stand = Stand::new().await;
        get_view(&stand, name).await;
        let error = resolved(&stand, &["#data_view:dv-1"]).await.unwrap_err();
        assert!(
            matches!(&error, ConnectorError::Inconclusive { status: found, .. } if *found == status),
            "{name}: {error:?}"
        );
        assert_eq!(
            error.to_string(),
            format!("Elastic answered the data view read on elastic-soc with HTTP {status}"),
            "{name}"
        );
        assert!(!format!("{error:?}").contains(VENDOR_WORDS), "{name}");
        assert_eq!(stand.received().await.len(), 1, "{name}: sent again");
    }
}

#[tokio::test]
async fn a_refused_key_is_a_credential_not_an_unsupported_rule() {
    let stand = Stand::new().await;
    get_view(&stand, "data_view_unauthorized").await;
    let error = resolved(&stand, &["#data_view:dv-1"]).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Elastic refused the credential for the data view read on elastic-soc (HTTP 401)"
    );
    assert!(!format!("{error:?}").contains(VENDOR_WORDS));
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn a_view_that_is_not_answered_in_time_is_the_reads_timeout_sent_once() {
    let stand = Stand::timed(1).await;
    Mock::given(method("GET"))
        .and(path(VIEW_GET))
        .respond_with(answer("data_view_ok").set_delay(Duration::from_secs(4)))
        .mount(&stand.server)
        .await;
    let error = resolved(&stand, &["#data_view:dv-1"]).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Timeout { .. }), "{error:?}");
    assert_eq!(stand.received().await.len(), 1);
}

#[tokio::test]
async fn a_cancelled_run_passes_through_resolving_a_view_and_sends_nothing() {
    let stand = Stand::new().await;
    stand.cancel.cancel();
    let error = resolved(&stand, &["#data_view:dv-1"]).await.unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert!(stand.received().await.is_empty());
}

#[tokio::test]
async fn an_unset_credential_is_the_tenants_error_not_an_unsupported_view() {
    let stand = Stand::unset().await;
    let error = resolved(&stand, &["#data_view:dv-1"]).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::MissingCredential { .. }),
        "{error:?}"
    );
    assert!(stand.received().await.is_empty());
}

#[tokio::test]
async fn patterns_the_block_names_are_resolved_to_themselves_and_send_nothing() {
    let stand = Stand::new().await;
    assert_eq!(
        resolved(&stand, &["sysmon-*", "audit-*"])
            .await
            .unwrap()
            .unwrap(),
        ["sysmon-*", "audit-*"]
    );
    assert_eq!(
        resolved(&stand, &[]).await.unwrap().unwrap(),
        Vec::<String>::new()
    );
    assert!(stand.received().await.is_empty());
}

#[tokio::test]
async fn the_views_answer_never_reaches_a_result() {
    // The vendor's words of a refused read are not in any result.
    let stand = Stand::new().await;
    get_view(&stand, "data_view_forbidden").await;
    let unsupported = resolved(&stand, &["#data_view:dv-1"])
        .await
        .unwrap()
        .unwrap_err();
    assert!(!format!("{unsupported:?} {unsupported}").contains(VENDOR_WORDS));
}

// ---- through the executor: the status of a data-view rule on a replay plan ----

fn replay_plan() -> opentide_connectors::backtest::plan::Plan {
    use opentide_compile::backtest::{Fidelity, PlanKind, Window};
    use opentide_connectors::backtest::plan::{Phase, Plan, PlannedQuery, PlannedRequest};
    let effective = Window::ending_before(at("2026-12-04T01:00:00Z"), 14);
    let mut request = rows_request(LanguageId::Lucene, "a:b", &[]);
    request.scope = vec!["#data_view:dv-1".to_owned()];
    Plan {
        kind: PlanKind::Folded,
        fidelity: Fidelity::Replayed,
        phases: vec![Phase {
            anchor: Duration::ZERO,
            runs: Vec::new(),
            population: 0,
            population_by_day: Vec::new(),
            folded_runs: Vec::new(),
        }],
        queries: vec![PlannedQuery {
            request: PlannedRequest::Rows(request),
            label: None,
            run: None,
        }],
        required: TimeWindow {
            start: effective.from,
            end: effective.to,
        },
        notes: Vec::new(),
        fallback: None,
        runs: 0,
        effective,
        retention_needed: Duration::ZERO,
        retention: None,
        chunks: Vec::new(),
        sample: None,
        self_check: Vec::new(),
        incomplete: false,
        warnings: Vec::new(),
    }
}

async fn run_replay(stand: &Stand) -> Result<opentide_compile::backtest::Measurement, ExecError> {
    use opentide_compile::backtest::Window;
    run_replay_over(stand, Window::ending_before(at("2026-12-04T01:00:00Z"), 14)).await
}

async fn run_replay_over(
    stand: &Stand,
    window: opentide_compile::backtest::Window,
) -> Result<opentide_compile::backtest::Measurement, ExecError> {
    use opentide_compile::backtest::{AlertModel, Extracted, Schedule};
    use opentide_connectors::backtest::cache::NoCache;
    use opentide_connectors::backtest::exec::{ExecInput, execute};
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
        scope: vec!["#data_view:dv-1".to_owned()],
        reads_tenant_default: false,
    };
    let plan = replay_plan();
    let input = ExecInput {
        now: jiff::Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
    };
    execute(&elastic::Elastic, stand.cx(), &plan, input).await
}

/// A data start that cannot be read is `retention_unknown`, and the rule is
/// still measured, through the executor as through the command (as Graylog's is).
#[tokio::test]
async fn a_refused_or_partial_data_start_is_retention_unknown_and_the_rule_is_measured() {
    use opentide_compile::backtest::{Note, Window};
    for (status, body) in [
        (403, json!({"statusCode": 403, "message": "vendor-words"})),
        (200, json!({"timed_out": true, "hits": {"hits": []}})),
    ] {
        let stand = Stand::new().await;
        get_view(&stand, "data_view_ok").await;
        stand.post("/sysmon-*,audit-*/_search", "lucene_rows").await;
        Mock::given(method("POST"))
            .and(path("/logs-*/_search"))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&stand.server)
            .await;
        let measured = run_replay_over(&stand, Window::ending_before(jiff::Timestamp::now(), 14))
            .await
            .unwrap();
        assert!(
            measured.notes.contains(&Note::RetentionUnknown),
            "{status}: {:?}",
            measured.notes
        );
        assert!(!measured.notes.contains(&Note::Clipped), "{status}");
        assert_eq!(measured.window.days(), 14, "{status}");
    }
}

/// A credential the tenant does not accept on the data-start search halts the
/// tenant: `unreachable`, `credentials`, never `retention_unknown` with the rule
/// measured as if the credential were fine.
#[tokio::test]
async fn an_unaccepted_credential_on_the_data_start_halts_the_tenant() {
    use opentide_compile::backtest::Window;
    let stand = Stand::new().await;
    get_view(&stand, "data_view_ok").await;
    stand.post("/sysmon-*,audit-*/_search", "lucene_rows").await;
    Mock::given(method("POST"))
        .and(path("/logs-*/_search"))
        .respond_with(ResponseTemplate::new(401).set_body_json(json!({"error": "vendor-words"})))
        .mount(&stand.server)
        .await;
    let error = run_replay_over(&stand, Window::ending_before(jiff::Timestamp::now(), 14))
        .await
        .unwrap_err();
    assert!(
        matches!(
            &error,
            ExecError::Connector(ConnectorError::Authentication { .. })
        ),
        "{error:?}"
    );
    assert_eq!(error.reason(), "credentials");
    // The data-start search was sent once and its 401 was the answer of the run
    // (not `retention_unknown`); the rule's search goes beside it, as the source
    // count's does, and nothing is sent again after the halt.
    let received = stand.received().await;
    let starts = received
        .iter()
        .filter(|request| request.ends_with("/logs-*/_search"))
        .count();
    assert_eq!(starts, 1, "{received:?}");
}

/// The window is clipped to where the data starts: the youngest of the tenant's
/// index patterns' oldest events, through the executor, with the note `clipped`.
/// (The plan here is built by hand with no source of its own, so the rule reads
/// the tenant's `index` list: a rule's own scope and a data view are the
/// command's, `retention_names` of `measure.rs`.)
#[tokio::test]
async fn a_window_longer_than_the_data_is_clipped_and_says_so() {
    use opentide_compile::backtest::{Note, Window};
    let stand = Stand::new().await;
    get_view(&stand, "data_view_ok").await;
    stand.post("/sysmon-*,audit-*/_search", "lucene_rows").await;
    // The plan names no source of its own, so the tenant's `index` list is where
    // the data is asked about: one pattern holds data from 20 days ago, the other
    // from 3 days and 30 minutes ago.
    stand.post_body("/logs-*/_search", oldest(20)).await;
    stand.post_body("/winlogbeat-*/_search", oldest(3)).await;
    let measured = run_replay_over(&stand, Window::ending_before(jiff::Timestamp::now(), 14))
        .await
        .unwrap();
    assert!(
        measured.notes.contains(&Note::Clipped),
        "{:?}",
        measured.notes
    );
    assert!(
        measured.window.days() <= 4,
        "the window is not clipped to the data: {:?}",
        measured.window
    );
    assert!(
        !measured.notes.contains(&Note::RetentionUnknown),
        "{:?}",
        measured.notes
    );
}

/// A data-view rule that cannot be replayed is `unsupported` whatever the read
/// of the view answers, and nothing is searched: under a read-only credential
/// (which Kibana may refuse the view) it must never be `unreachable`.
#[tokio::test]
async fn a_data_view_rule_on_a_replay_plan_is_unsupported_through_the_executor() {
    for (name, why) in [
        ("data_view_forbidden", UnsupportedScope::DataViewUnreadable),
        ("data_view_not_found", UnsupportedScope::DataViewUnreadable),
        (
            "data_view_runtime_fields",
            UnsupportedScope::DataViewRuntimeFields,
        ),
    ] {
        let stand = Stand::new().await;
        get_view(&stand, name).await;
        let error = run_replay(&stand).await.unwrap_err();
        assert!(
            matches!(&error, ExecError::Unsupported(found) if *found == why),
            "{name}: {error:?}"
        );
        assert_eq!(error.reason(), why.as_str(), "{name}");
        assert!(!error.to_string().contains(VENDOR_WORDS));
        assert_eq!(
            stand.received().await,
            [format!("GET {VIEW_GET}")],
            "{name}"
        );
    }
}

#[tokio::test]
async fn a_data_view_without_runtime_fields_is_searched_over_its_title_through_the_executor() {
    let stand = Stand::new().await;
    get_view(&stand, "data_view_ok").await;
    stand.post("/sysmon-*,audit-*/_search", "lucene_rows").await;
    run_replay(&stand).await.unwrap();
    // Beside the view and the replay's search, the executor asks where the
    // tenant's data starts (`logs-*`, its default `index`; this stand does not
    // answer it, so the retention stays unknown and the rule is measured all the
    // same).
    let mut asked = stand.received().await;
    asked.sort();
    assert_eq!(
        asked,
        [
            format!("GET {VIEW_GET}"),
            "POST /logs-*/_search".to_owned(),
            "POST /sysmon-*,audit-*/_search".to_owned()
        ]
    );
}

/// The read of the view that did not answer is mapped as a search that did not:
/// a rate limit is the quota and a gateway answer a timeout, each an
/// `incomplete` measurement with nothing searched, and one `GET`; a refused key
/// is the credential (`unreachable`, `credentials`), never an unsupported rule.
#[tokio::test]
async fn a_view_the_tenant_did_not_answer_ends_the_execution_as_a_search_would() {
    use opentide_compile::backtest::LowerBound;
    for (name, bound) in [
        ("data_view_rate_limited", LowerBound::QuotaExhausted),
        ("data_view_unavailable", LowerBound::TimedOut),
        ("data_view_bad_gateway", LowerBound::TimedOut),
    ] {
        let stand = Stand::new().await;
        get_view(&stand, name).await;
        let measured = run_replay(&stand).await.unwrap();
        assert!(
            measured.lower_bound.contains(&bound),
            "{name}: {measured:?}"
        );
        assert_eq!(measured.queries_sent, 0, "{name}");
        assert_eq!(
            stand.received().await,
            [format!("GET {VIEW_GET}")],
            "{name}"
        );
    }
    // A server error on the view is the tenant's, not a fact about the rule.
    let stand = Stand::new().await;
    get_view(&stand, "data_view_server_error").await;
    let error = run_replay(&stand).await.unwrap_err();
    assert!(
        matches!(
            &error,
            ExecError::Connector(ConnectorError::Inconclusive { status: 500, .. })
        ),
        "{error:?}"
    );
    assert_eq!(error.reason(), "server_error");
    assert_eq!(stand.received().await, [format!("GET {VIEW_GET}")]);
    let stand = Stand::new().await;
    get_view(&stand, "data_view_unauthorized").await;
    let error = run_replay(&stand).await.unwrap_err();
    assert!(
        matches!(
            &error,
            ExecError::Connector(ConnectorError::Authentication { .. })
        ),
        "{error:?}"
    );
    assert_eq!(error.reason(), "credentials");
    assert_eq!(stand.received().await, [format!("GET {VIEW_GET}")]);
}

// ---- the alert store (`--calibrate`) ----

fn alert_window() -> TimeWindow {
    TimeWindow {
        start: at("2026-12-15T00:00:00Z"),
        end: at("2026-12-16T00:00:00Z"),
    }
}

async fn real_count(stand: &Stand, rule_id: &str) -> Result<u64, ConnectorError> {
    elastic::Elastic
        .alert_store()
        .unwrap()
        .count(stand.cx(), rule_id, &alert_window())
        .await
}

/// The real alerts are the tenant's own detection alerts of the rule, by its
/// `rule_id`, over the window's `@timestamp`: one `_count`, with the
/// `[tenants.backtest]` credential, on the space's index.
#[tokio::test]
async fn the_alert_store_counts_a_rules_alerts_in_the_spaces_index_over_the_window() {
    let stand = Stand::with_index("space = \"soc\"\n").await;
    Mock::given(method("POST"))
        .and(path("/.alerts-security.alerts-soc/_count"))
        .and(header("authorization", "ApiKey elastic-key"))
        .respond_with(ResponseTemplate::new(200).set_body_json(json!({
            "count": 120,
            "_shards": {"total": 1, "successful": 1, "skipped": 0, "failed": 0},
        })))
        .mount(&stand.server)
        .await;
    assert_eq!(real_count(&stand, "rule-uuid").await.unwrap(), 120);
    assert_eq!(
        stand.received().await,
        ["POST /.alerts-security.alerts-soc/_count"]
    );
    let body = stand.body_of("/.alerts-security.alerts-soc/_count").await;
    assert_eq!(
        body.pointer("/query/bool/filter/0/term/kibana.alert.rule.rule_id"),
        Some(&json!("rule-uuid"))
    );
    assert_eq!(
        body.pointer("/query/bool/filter/1/range/@timestamp/gte"),
        Some(&json!("2026-12-15T00:00:00.000Z"))
    );
    // The window is half open: the next day's first instant is not in it.
    assert_eq!(
        body.pointer("/query/bool/filter/1/range/@timestamp/lt"),
        Some(&json!("2026-12-16T00:00:00.000Z"))
    );
}

#[tokio::test]
async fn the_default_space_reads_the_default_alerts_index() {
    let stand = Stand::new().await;
    stand
        .post_body(
            "/.alerts-security.alerts-default/_count",
            json!({"count": 0}),
        )
        .await;
    assert_eq!(real_count(&stand, "rule-uuid").await.unwrap(), 0);
}

/// The variant an error is, by name.
fn kind(error: &ConnectorError) -> &'static str {
    match error {
        ConnectorError::Forbidden { .. } => "forbidden",
        ConnectorError::Unsupported { .. } => "unsupported",
        ConnectorError::Authentication { .. } => "authentication",
        ConnectorError::Inconclusive { .. } => "inconclusive",
        ConnectorError::Refused { .. } => "refused",
        ConnectorError::Timeout { .. } => "timeout",
        ConnectorError::Gateway { .. } => "gateway",
        _ => "other",
    }
}

/// A credential that may not read the alerts index is no store this credential
/// can count in (`Forbidden`); a missing index is no store (`Unsupported`); a
/// credential the tenant does not accept is the credential's (`Authentication`);
/// a count that may be partial or a tenant that did not answer is `Inconclusive`,
/// an answer that cannot be read is `Refused`: never a zero. None carries the
/// tenant's words, and each is one request, never resent.
#[tokio::test]
async fn the_alert_stores_failures_are_each_their_own_class_and_never_a_zero() {
    let missing = json!({"error": {"type": "index_not_found_exception", "reason": "vendor-words"}});
    let words = json!({"error": "vendor-words"});
    let lost_shard =
        json!({"count": 7, "_shards": {"total": 2, "successful": 1, "skipped": 0, "failed": 1}});
    for (status, body, expected) in [
        (
            403,
            json!({"error": {"type": "security_exception", "reason": "vendor-words"}}),
            "forbidden",
        ),
        (401, words.clone(), "authentication"),
        (404, missing, "unsupported"),
        (404, words.clone(), "refused"),
        (400, words.clone(), "refused"),
        (500, words.clone(), "inconclusive"),
        (408, words.clone(), "inconclusive"),
        (429, words.clone(), "inconclusive"),
        (502, words.clone(), "inconclusive"),
        (503, words.clone(), "inconclusive"),
        (504, words.clone(), "inconclusive"),
        (200, lost_shard, "inconclusive"),
        (200, json!({"unexpected": true}), "refused"),
    ] {
        let stand = Stand::new().await;
        Mock::given(method("POST"))
            .and(path("/.alerts-security.alerts-default/_count"))
            .respond_with(ResponseTemplate::new(status).set_body_json(body.clone()))
            .mount(&stand.server)
            .await;
        let error = real_count(&stand, "rule-uuid").await.unwrap_err();
        assert_eq!(kind(&error), expected, "{status} {body}: {error:?}");
        assert!(
            !error.to_string().contains("vendor-words"),
            "{status}: {error}"
        );
        assert_eq!(stand.received().await.len(), 1, "{status}: sent once");
    }
}

/// A tenant that does not answer within the client's timeout is `Timeout`, sent
/// once.
#[tokio::test]
async fn an_alert_store_that_does_not_answer_in_time_is_a_timeout_not_a_zero() {
    let stand = Stand::timed(1).await;
    Mock::given(method("POST"))
        .and(path("/.alerts-security.alerts-default/_count"))
        .respond_with(
            ResponseTemplate::new(200)
                .set_delay(Duration::from_secs(4))
                .set_body_json(json!({"count": 0})),
        )
        .mount(&stand.server)
        .await;
    let error = real_count(&stand, "rule-uuid").await.unwrap_err();
    assert_eq!(kind(&error), "timeout", "{error:?}");
    assert_eq!(stand.received().await.len(), 1);
}

/// The query holds what the backtest's own count holds: the rule's `rule_id`,
/// the window's half-open `@timestamp`, and no building-block alert.
#[tokio::test]
async fn the_alert_store_leaves_out_building_block_alerts_as_the_backtests_count_does() {
    let stand = Stand::new().await;
    stand
        .post_body(
            "/.alerts-security.alerts-default/_count",
            json!({"count": 4}),
        )
        .await;
    assert_eq!(real_count(&stand, "rule-uuid").await.unwrap(), 4);
    let body = stand
        .body_of("/.alerts-security.alerts-default/_count")
        .await;
    assert_eq!(
        body.pointer("/query/bool/must_not"),
        Some(&json!([{"exists": {"field": "kibana.alert.building_block_type"}}]))
    );
    assert_eq!(
        body.pointer("/query/bool/filter/0"),
        Some(&json!({"term": {"kibana.alert.rule.rule_id": "rule-uuid"}}))
    );
}

// ---- how the alerts were closed (`--calibrate`, #3878) ----

async fn real_closures(
    stand: &Stand,
    rule_id: &str,
) -> Result<Option<opentide_connectors::backtest::Closures>, ConnectorError> {
    elastic::Elastic
        .alert_store()
        .unwrap()
        .closures(stand.cx(), rule_id, &alert_window())
        .await
}

/// What Elasticsearch answers the closing read: the alerts' total and the
/// fullest bucket of each of the two histograms (`null` for no bucket).
fn closing_answer(total: u64, even: Value, shifted: Value) -> Value {
    json!({
        "took": 3,
        "timed_out": false,
        "_shards": {"total": 1, "successful": 1, "skipped": 0, "failed": 0},
        "hits": {"total": {"value": total, "relation": "eq"}, "hits": []},
        "aggregations": {
            "even": {"doc_count": 0, "when": {"buckets": []}, "peak": {"value": even}},
            "shifted": {"doc_count": 0, "when": {"buckets": []}, "peak": {"value": shifted}},
        },
    })
}

const STORE_SEARCH: &str = "/.alerts-security.alerts-default/_search";

/// The read is one `_search` with no hits, on the alerts the count counts (the
/// rule, the half-open window, no building block), and groups the **closed**
/// alerts' `workflow_status_updated_at` in two histograms of the closing span,
/// the second shifted by half of it.
#[tokio::test]
async fn the_closing_read_asks_for_the_closed_alerts_of_the_count_in_two_shifted_histograms() {
    let stand = Stand::new().await;
    stand
        .post_body(STORE_SEARCH, closing_answer(40, json!(30.0), json!(12.0)))
        .await;
    real_closures(&stand, "rule-uuid").await.unwrap();
    assert_eq!(stand.received().await, [format!("POST {STORE_SEARCH}")]);
    let body = stand.body_of(STORE_SEARCH).await;
    assert_eq!(body.pointer("/size"), Some(&json!(0)));
    assert_eq!(body.pointer("/track_total_hits"), Some(&json!(true)));
    assert_eq!(
        body.pointer("/query/bool/filter/0"),
        Some(&json!({"term": {"kibana.alert.rule.rule_id": "rule-uuid"}}))
    );
    assert_eq!(
        body.pointer("/query/bool/filter/1/range/@timestamp/gte"),
        Some(&json!("2026-12-15T00:00:00.000Z"))
    );
    assert_eq!(
        body.pointer("/query/bool/filter/1/range/@timestamp/lt"),
        Some(&json!("2026-12-16T00:00:00.000Z"))
    );
    assert_eq!(
        body.pointer("/query/bool/must_not"),
        Some(&json!([{"exists": {"field": "kibana.alert.building_block_type"}}]))
    );
    for (name, offset) in [("even", "0s"), ("shifted", "60s")] {
        let aggregation = body.pointer(&format!("/aggs/{name}")).unwrap();
        assert_eq!(
            aggregation.pointer("/filter"),
            Some(&json!({"term": {"kibana.alert.workflow_status": "closed"}})),
            "{name}"
        );
        assert_eq!(
            aggregation.pointer("/aggs/when/date_histogram"),
            Some(&json!({
                "field": "kibana.alert.workflow_status_updated_at",
                "fixed_interval": "120s",
                "offset": offset,
                "min_doc_count": 1,
            })),
            "{name}"
        );
        assert_eq!(
            aggregation.pointer("/aggs/peak/max_bucket/buckets_path"),
            Some(&json!("when>_count")),
            "{name}"
        );
    }
}

/// The peak is the fuller of the two histograms, and the total is the
/// alerts the rule raised; a histogram with no bucket has no peak (`null`).
#[tokio::test]
async fn the_closings_peak_is_the_fuller_histogram_and_a_missing_one_is_zero() {
    for (even, shifted, peak) in [
        (json!(30.0), json!(12.0), 30),
        (json!(12.0), json!(30.0), 30),
        (json!(7.0), json!(7.0), 7),
        (json!(null), json!(5.0), 5),
        (json!(5.0), json!(null), 5),
        (json!(null), json!(null), 0),
    ] {
        let stand = Stand::new().await;
        stand
            .post_body(
                STORE_SEARCH,
                closing_answer(40, even.clone(), shifted.clone()),
            )
            .await;
        let closures = real_closures(&stand, "rule-uuid").await.unwrap().unwrap();
        assert_eq!(closures.alerts, 40, "{even} {shifted}");
        assert_eq!(closures.peak, peak, "{even} {shifted}");
    }
}

/// The definition of a bulk close, at each boundary: at least 10 alerts closed
/// together **and** more than half of the alerts raised.
#[test]
fn a_bulk_close_is_ten_together_and_more_than_half_of_the_alerts() {
    use opentide_connectors::backtest::Closures;
    let bulk = |alerts, peak| Closures { alerts, peak }.bulk_closed();
    // 10 together, all of 10: a bulk close; 9 of 9 is below the floor.
    assert!(bulk(10, 10));
    assert!(!bulk(9, 9));
    // The floor is the count, not the share: 10 of 19 is more than half, 10 of
    // 20 is exactly half (not most), 10 of 21 is less.
    assert!(bulk(19, 10));
    assert!(!bulk(20, 10));
    assert!(!bulk(21, 10));
    // A large rule with a large close that is not most of it.
    assert!(!bulk(1_000, 500));
    assert!(bulk(1_000, 501));
    // Nothing closed, nothing raised.
    assert!(!bulk(0, 0));
    assert!(!bulk(500, 0));
}

/// A closing read that fails is the store's failure, as the count's is, and
/// never a rule that was not closed in bulk.
#[tokio::test]
async fn the_closing_reads_failures_are_classed_as_the_counts_are() {
    let missing = json!({"error": {"type": "index_not_found_exception", "reason": "vendor-words"}});
    let words = json!({"error": "vendor-words"});
    let lost_shard = {
        let mut answer = closing_answer(40, json!(30.0), json!(0.0));
        answer["_shards"] = json!({"total": 2, "successful": 1, "skipped": 0, "failed": 1});
        answer
    };
    let without_total = {
        let mut answer = closing_answer(40, json!(30.0), json!(0.0));
        answer["hits"] = json!({});
        answer
    };
    let without_peak = {
        let mut answer = closing_answer(40, json!(30.0), json!(0.0));
        answer["aggregations"] = json!({});
        answer
    };
    let fractional = closing_answer(40, json!(30.5), json!(0.0));
    let negative = closing_answer(40, json!(-3.0), json!(0.0));
    let text = closing_answer(40, json!("30"), json!(0.0));
    for (status, body, expected) in [
        (
            403,
            json!({"error": {"type": "security_exception", "reason": "vendor-words"}}),
            "forbidden",
        ),
        (401, words.clone(), "authentication"),
        (404, missing, "unsupported"),
        (404, words.clone(), "refused"),
        (400, words.clone(), "refused"),
        (500, words.clone(), "inconclusive"),
        (200, lost_shard, "inconclusive"),
        (200, without_total, "refused"),
        (200, without_peak, "refused"),
        (200, fractional, "refused"),
        (200, negative, "refused"),
        (200, text, "refused"),
    ] {
        let stand = Stand::new().await;
        stand_answers(&stand, status, body.clone()).await;
        let error = real_closures(&stand, "rule-uuid").await.unwrap_err();
        assert_eq!(kind(&error), expected, "{status} {body}: {error:?}");
        assert!(
            !error.to_string().contains("vendor-words"),
            "{status}: {error}"
        );
        assert_eq!(stand.received().await.len(), 1, "{status}: sent once");
    }
}

async fn stand_answers(stand: &Stand, status: u16, body: Value) {
    Mock::given(method("POST"))
        .and(path(STORE_SEARCH))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(&stand.server)
        .await;
}

// ---- the run time ----

/// `took` is the run time of a replay, in each language and request.
#[tokio::test]
async fn the_run_time_of_a_replay_is_what_the_answer_took() {
    let stand = Stand::new().await;
    stand.post("/_query", "esql_rows").await;
    stand
        .post("/logs-*,winlogbeat-*/_eql/search", "eql_events")
        .await;
    stand.post(LOGS_SEARCH, "lucene_rows").await;
    for (language, text, took) in [
        (LanguageId::Esql, "FROM logs-*", 41),
        (LanguageId::Eql, "process where true", 42),
        (LanguageId::Lucene, "a:b", 43),
    ] {
        let got = rows(&stand, &rows_request(language, text, &[]))
            .await
            .unwrap();
        assert_eq!(got.run_time, Some(Duration::from_millis(took)), "{text}");
    }
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    for (name, at, language, columns, took) in [
        (
            "esql_bins",
            "/_query",
            LanguageId::Esql,
            &["host.name"][..],
            44,
        ),
        ("lucene_bins", LOGS_SEARCH, LanguageId::Lucene, &[], 45),
        (
            "lucene_bins_grouped",
            LOGS_SEARCH,
            LanguageId::Lucene,
            &["host.name"],
            46,
        ),
    ] {
        let stand = Stand::new().await;
        stand.post(at, name).await;
        let got = bins(
            &stand,
            &bins_request(language, columns, span, Duration::from_secs(300)),
        )
        .await
        .unwrap();
        assert_eq!(got.run_time, Some(Duration::from_millis(took)), "{name}");
    }
}

/// A preview's `logs` time each run of the rule: the slowest of them counts,
/// over every call the preview takes, never their sum.
#[tokio::test]
async fn the_slowest_run_of_a_preview_is_the_longest_duration_in_its_logs() {
    let stand = Stand::new().await;
    let (_, mut slow) = fixture("preview_ok");
    slow["logs"] = json!([{"duration": 812}, {"duration": 2400}, {"duration": 30}]);
    Mock::given(method("POST"))
        .and(path(PREVIEW))
        .respond_with(ResponseTemplate::new(200).set_body_json(slow))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let first = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(first.slowest_run, Some(Duration::from_millis(2400)));
    let next = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(next.slowest_run, Some(Duration::from_millis(812)));
}
