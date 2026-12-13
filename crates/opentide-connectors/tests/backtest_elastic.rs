//! Elastic's backtester against a stand-in tenant (wiremock): the native
//! rule preview, chunk by chunk, and the replay a read-only credential falls
//! back to (`specs/backtest.md`, Platforms; issue 11b of epic #3632).
//!
//! The answers are `tests/fixtures/backtest/elastic/*.json`: `{synthetic,
//! status, body}`. Every one is `synthetic` (shaped from the vendor's
//! documentation, not recorded from a tenant), so Elastic's `backtest`
//! capability stays `no` until issue 18 records them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::time::Duration;

use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::Observation;
use opentide_connectors::backtest::elastic::{
    MAX_ROWS, PREVIEW_TIMEOUT, calls_needed, invocations_per_call,
};
use opentide_connectors::backtest::{
    Bin, BinsRequest, Invocation, NativeRequest, RowsRequest, SourceEvents, SourceRequest,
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

const PREVIEW: &str = "/api/detection_engine/rules/preview";
const ALERTS: &str = "/.preview.alerts-security.alerts-default/_search";
/// Text only the tenant's answers carry: it must never reach a result.
const VENDOR_WORDS: &str = "vendor-words-must-not-reach-a-result";

fn fixture(name: &str) -> (u16, Value) {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/elastic")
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
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nurl = \"{0}\"\nelasticsearch_url = \"{0}\"\n\
             api_key = \"$ELASTIC_API_KEY\"\n{index}",
            server.uri()
        );
        let env = Environment::default().with("ELASTIC_API_KEY", "elastic-key");
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let tenant = Tenant::from_setup(
            "elastic",
            "elastic-soc",
            &setup,
            &env,
            Resolve::Required,
            &elastic::http_settings(Duration::from_secs(30)),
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
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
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
            // 30 minutes at a 5-minute interval: 6 runs, ending at the window's end.
            "invocationCount": 6, "timeframeEnd": "2026-12-01T10:30:00.000Z",
        })))
        .respond_with(answer("preview_ok"))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.post(ALERTS, "alerts_three").await;
    stand.native(&native_request(rule(), 0)).await.unwrap();
}

#[tokio::test]
async fn the_alerts_are_read_by_preview_id_without_building_blocks() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    stand.native(&native_request(rule(), 0)).await.unwrap();
    let body = stand.body_of(ALERTS).await;
    assert_eq!(
        body["query"]["bool"]["filter"],
        json!([{"term": {"kibana.alert.rule.uuid": "prev-0001"}}])
    );
    assert_eq!(
        body["query"]["bool"]["must_not"],
        json!([{"exists": {"field": "kibana.alert.building_block_type"}}])
    );
    assert_eq!(body["size"], 1001);
    assert_eq!(
        stand.received().await,
        [format!("POST {PREVIEW}"), format!("POST {ALERTS}")]
    );
}

#[tokio::test]
async fn the_run_count_follows_the_interval_and_is_at_least_one() {
    // 30 minutes: every interval, the run count it implies.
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
        assert_eq!(
            stand.body_of(PREVIEW).await["invocationCount"],
            runs,
            "interval {interval:?}"
        );
    }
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
async fn the_alerts_of_a_preview_are_counted_at_their_timestamp() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    let times: Vec<_> = got.alerts.iter().map(|alert| alert.at).collect();
    assert_eq!(
        times,
        [
            at("2026-12-01T10:05:00Z"),
            at("2026-12-01T10:10:00Z"),
            at("2026-12-02T01:15:00.250Z"),
        ]
    );
    assert!(got.alerts.iter().all(|alert| alert.key.is_empty()));
    assert!(!got.aborted && !got.truncated);
    assert!(got.state_resets.is_empty());
}

#[tokio::test]
async fn a_rule_that_is_a_building_block_counts_nothing_and_sends_nothing() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut rule = rule();
    rule["building_block_type"] = json!("default");
    let got = stand.native(&native_request(rule, 0)).await.unwrap();
    assert!(got.alerts.is_empty());
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn an_empty_building_block_type_is_not_a_building_block() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_three").await;
    let mut rule = rule();
    rule["building_block_type"] = json!("");
    let got = stand.native(&native_request(rule, 0)).await.unwrap();
    assert_eq!(got.alerts.len(), 3);
}

#[tokio::test]
async fn two_alerts_with_one_id_are_one() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_same_id").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(got.alerts.len(), 1);
}

#[tokio::test]
async fn two_alerts_with_no_id_are_two() {
    // An ES|QL result without `_id` is not deduplicated across overlapping
    // runs: the preview holds one alert per run, and each counts.
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_no_id").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(got.alerts.len(), 2);
}

#[tokio::test]
async fn a_preview_that_raised_nothing_on_a_tenant_with_no_preview_index_is_no_alerts() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_missing_index").await;
    let got = stand.native(&native_request(rule(), 0)).await.unwrap();
    assert_eq!(got.alerts, []);
    assert!(!got.truncated);
}

#[tokio::test]
async fn another_404_is_a_refusal_not_no_alerts() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_other_404").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic refused the preview alerts on elastic-soc (HTTP 404)"
    );
}

#[tokio::test]
async fn an_alert_with_no_readable_time_is_an_error_not_a_dropped_alert() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_ok", "alerts_bad_time").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic answered the preview alerts on elastic-soc with a body that cannot be read"
    );
}

#[tokio::test]
async fn a_preview_with_no_id_is_an_error() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_no_id", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert_eq!(
        error.to_string(),
        "Elastic answered the rule preview on elastic-soc with a body that cannot be read"
    );
}

// ---- native: lower bounds ----

#[tokio::test]
async fn an_aborted_preview_keeps_what_it_raised_and_says_aborted() {
    let stand = Stand::new().await;
    preview_with(&stand, "preview_aborted", "alerts_three").await;
    let got = stand.native(&native_request(rule(), 1)).await.unwrap();
    assert!(got.aborted);
    assert_eq!(got.alerts.len(), 3);
    assert!(!got.truncated);
}

#[tokio::test]
async fn a_run_at_the_rules_own_cap_is_truncated_and_one_below_it_is_not() {
    // `alerts_one_run_two`: run-1 raised 2 alerts, run-2 raised 1.
    for (cap, truncated) in [(1, true), (2, true), (3, false), (100, false)] {
        let stand = Stand::new().await;
        preview_with(&stand, "preview_ok", "alerts_one_run_two").await;
        let mut rule = rule();
        rule["max_signals"] = json!(cap);
        let got = stand.native(&native_request(rule, 0)).await.unwrap();
        assert_eq!(got.truncated, truncated, "cap {cap}");
        assert_eq!(got.alerts.len(), 3, "cap {cap}");
    }
}

#[tokio::test]
async fn a_rule_with_no_cap_has_kibanas_100() {
    // 100 alerts in one run are at the default cap; 99 are one below it.
    for (count, truncated) in [(99, false), (100, true)] {
        let stand = Stand::new().await;
        stand
            .post_body(
                PREVIEW,
                json!({"previewId": "p", "logs": [], "isAborted": false}),
            )
            .await;
        stand
            .post_body(ALERTS, json!({"hits": {"hits": hits(count, "run-1")}}))
            .await;
        let mut rule = rule();
        rule.as_object_mut().unwrap().remove("max_signals");
        let got = stand.native(&native_request(rule, 0)).await.unwrap();
        assert_eq!(got.truncated, truncated, "{count}");
        assert_eq!(got.alerts.len(), count, "{count}");
    }
}

fn hits(count: usize, run: &str) -> Vec<Value> {
    (0..count)
        .map(|i| {
            json!({
                "_id": format!("a{i}"),
                "_source": {
                    "@timestamp": "2026-12-01T10:05:00.000Z",
                    "kibana.alert.rule.execution.uuid": run,
                },
            })
        })
        .collect()
}

#[tokio::test]
async fn more_alerts_than_a_preview_reads_are_truncated_at_the_limit() {
    // The limit is 1,000; the read asks for 1,001. Spread over runs so no
    // run is at its own cap (cap 50 per run, one alert short).
    for (count, truncated, kept) in [(999, false, 999), (1000, false, 1000), (1001, true, 1000)] {
        let stand = Stand::new().await;
        stand
            .post_body(
                PREVIEW,
                json!({"previewId": "p", "logs": [], "isAborted": false}),
            )
            .await;
        let spread: Vec<Value> = (0..count)
            .map(|i| {
                json!({
                    "_id": format!("a{i}"),
                    "_source": {
                        "@timestamp": "2026-12-01T10:05:00.000Z",
                        "kibana.alert.rule.execution.uuid": format!("run-{}", i / 10),
                    },
                })
            })
            .collect();
        stand
            .post_body(ALERTS, json!({"hits": {"hits": spread}}))
            .await;
        let mut rule = rule();
        rule["max_signals"] = json!(11);
        let got = stand.native(&native_request(rule, 0)).await.unwrap();
        assert_eq!(got.truncated, truncated, "{count} alerts");
        assert_eq!(got.alerts.len(), kept, "{count} alerts");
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
async fn a_refused_credential_is_authentication_and_says_only_the_status() {
    let stand = Stand::new().await;
    stand.post(PREVIEW, "preview_forbidden").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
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
        "Elastic refused the rule preview on elastic-soc (HTTP 400)"
    );
    assert_no_vendor_words(&error);
}

#[tokio::test]
async fn a_credential_that_cannot_write_the_preview_index_is_authentication() {
    // The preview answered 200 and its log carries the security exception:
    // the read-only credential's case, which falls back to the replay.
    let stand = Stand::new().await;
    preview_with(&stand, "preview_privilege_error", "alerts_three").await;
    let error = stand.native(&native_request(rule(), 0)).await.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Elastic's rule preview on elastic-soc needs the preview index privilege, which the credential lacks"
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
        "Elastic reported an error running the rule preview on elastic-soc"
    );
    assert!(!error.to_string().contains("shadow-1"));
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
    stand.native(&native_request(rule(), 0)).await.unwrap();
    let backtester = elastic::Elastic;
    let backtester = backtester.backtester().unwrap();
    let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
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
        .source_events(
            stand.cx(),
            &SourceRequest {
                language: LanguageId::Lucene,
                filter: SourceFilter::new(["logs-*", "winlogbeat-*"], "a:b"),
                span,
            },
        )
        .await
        .unwrap();
    let received = stand.received().await;
    assert_eq!(received.len(), 5, "{received:?}");
    for request in &received {
        for forbidden in [
            "_bulk",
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
    // The only `POST` that is not a search or a count is the preview.
    let writes: Vec<_> = received
        .iter()
        .filter(|request| {
            !["_search", "_count", "_query"]
                .iter()
                .any(|read| request.ends_with(read))
        })
        .collect();
    assert_eq!(writes, [&format!("POST {PREVIEW}")]);
}

// ---- the replay ----

fn rows_request(language: LanguageId, text: &str, columns: &[&str]) -> RowsRequest {
    RowsRequest {
        text: text.to_owned(),
        language,
        span: window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
        chunk_hint: None,
    }
}

fn bins_request(
    language: LanguageId,
    columns: &[&str],
    span: TimeWindow,
    bin: Duration,
) -> BinsRequest {
    BinsRequest {
        text: "process.name: cmd.exe".to_owned(),
        language,
        span,
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
        chunk_hint: None,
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
    assert_eq!(body["size"], MAX_ROWS + 1);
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
    for (count, truncated, kept) in [
        (MAX_ROWS - 1, false, MAX_ROWS - 1),
        (MAX_ROWS, false, MAX_ROWS),
        (MAX_ROWS + 1, true, MAX_ROWS),
    ] {
        let stand = Stand::new().await;
        let hits: Vec<Value> = (0..count)
            .map(|i| json!({"_id": format!("d{i}"), "_source": {"@timestamp": "2026-12-01T10:00:00Z"}}))
            .collect();
        stand
            .post_body(LOGS_SEARCH, json!({"hits": {"hits": hits}}))
            .await;
        let got = rows(&stand, &rows_request(LanguageId::Lucene, "a:b", &[]))
            .await
            .unwrap();
        assert_eq!(got.truncated, truncated, "{count}");
        assert_eq!(got.observations.len() as u64, kept, "{count}");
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
    assert_eq!(limits.native_chunk, Some(Duration::from_secs(60)));
    assert_eq!(limits.concurrency, 2);
    assert_eq!(limits.per_minute, None);
    let stand = Stand::new().await;
    assert_eq!(backtester.retention(stand.cx()).await.unwrap(), None);
}
