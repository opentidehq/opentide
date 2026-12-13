//! Sentinel's backtester (`opentide_connectors::backtest::sentinel`) against a
//! stand-in tenant (wiremock): the request it sends, a span cut into chunks,
//! the 500,000-record cap, partial results, a refused credential, a rate limit
//! and a 5xx, the pace, and what a failure says. The answers are the synthetic
//! fixtures of `tests/fixtures/backtest/sentinel/` (see its README); the two
//! record caps are generated.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::Observation;
use opentide_connectors::backtest::sentinel::{
    self, Clock, Endpoints, Pace, SentinelBacktest, bins_text, rows_text,
};
use opentide_connectors::backtest::{
    Backtester, Bin, BinsRequest, Invocation, NativeRequest, RowsRequest, SourceRequest,
};
use opentide_connectors::connector::{TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode;
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::token::TokenCache;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Tenant,
};
use opentide_core::LanguageId;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const TENANT_ID: &str = "contoso-tenant-id";
const WORKSPACE: &str = "11111111-2222-4333-8444-555555555555";
const SECRET: &str = "s3cr3t-client-value";
const QUERY_PATH: &str = "/workspaces/11111111-2222-4333-8444-555555555555/query";

/// A fixture's `answer`, as the stand-in serves it, and its header read.
fn fixture(name: &str) -> serde_json::Value {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/sentinel")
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

/// A stand-in tenant: the identity platform and the workspace in one server.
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
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path(format!("/{TENANT_ID}/oauth2/v2.0/token")))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"access_token": "tok-1", "expires_in": 3600, "token_type": "Bearer"}),
            ))
            .mount(&server)
            .await;
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "ssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \"soc\"\n\
             workspace_id = \"{WORKSPACE}\"\nazure_tenant_id = \"{TENANT_ID}\"\n\
             azure_subscription_id = \"sub-0001\"\nazure_client_id = \"app-id\"\n\
             azure_client_secret = \"$AZURE_CLIENT_SECRET\"\n"
        ))
        .unwrap();
        let env = Environment::default().with("AZURE_CLIENT_SECRET", SECRET);
        let settings = HttpSettings {
            retry,
            ..HttpSettings::default()
        };
        let tenant =
            Tenant::from_setup("sentinel", "soc", &setup, &env, Mode::Required, &settings).unwrap();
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

    fn backtester(&self) -> SentinelBacktest {
        SentinelBacktest::new(Arc::new(TokenCache::new())).at(Endpoints {
            login: self.server.uri(),
            logs: self.server.uri(),
        })
    }

    /// Every query the workspace received, as its JSON body.
    async fn queries(&self) -> Vec<serde_json::Value> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.url.path() == QUERY_PATH)
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }

    async fn answer_with(&self, status: u16, body: &serde_json::Value) {
        Mock::given(method("POST"))
            .and(path(QUERY_PATH))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    async fn answer(&self, name: &str) {
        self.answer_with(200, &fixture(name)).await;
    }
}

fn rows_request(from: &str, to: &str) -> RowsRequest {
    RowsRequest {
        text: "SecurityEvent | where EventID == 4625".into(),
        language: LanguageId::Kql,
        span: span(from, to),
        columns: vec!["Account".into(), "Computer".into()],
        chunk_hint: None,
    }
}

fn bins_request(from: &str, to: &str) -> BinsRequest {
    BinsRequest {
        text: "SecurityEvent | where EventID == 4625".into(),
        language: LanguageId::Kql,
        span: span(from, to),
        columns: vec!["Account".into()],
        chunk_hint: None,
        bin: Duration::from_mins(5),
    }
}

// --- the request ---------------------------------------------------------

#[tokio::test]
async fn a_row_query_is_one_post_with_the_rules_text_and_the_span() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 3);
    let sent = stand.server.received_requests().await.unwrap();
    let query: Vec<&Request> = sent
        .iter()
        .filter(|request| request.url.path() == QUERY_PATH)
        .collect();
    assert_eq!(query.len(), 1);
    let query = query[0];
    assert_eq!(query.method.as_str(), "POST");
    assert_eq!(query.headers.get("authorization").unwrap(), "Bearer tok-1");
    assert_eq!(query.headers.get("prefer").unwrap(), "wait=600");
    assert_eq!(
        query.headers.get("content-type").unwrap(),
        "application/json"
    );
    let body: serde_json::Value = serde_json::from_slice(&query.body).unwrap();
    assert_eq!(
        body,
        serde_json::json!({
            "query": "SecurityEvent | where EventID == 4625\n\
                      | extend opentide_at = TimeGenerated\n\
                      | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T11:00:00.000Z)\n\
                      | project opentide_at, Account, Computer",
            "timespan": "2026-12-01T10:00:00.000Z/2026-12-01T11:00:00.000Z",
            "workspaces": null,
        })
    );
}

#[tokio::test]
async fn a_row_query_reads_the_time_and_the_group_columns_in_order() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        rows.observations,
        vec![
            Observation::new(at("2026-12-01T10:00:00Z")).with_group(["alice", "WS-01"]),
            // multi-byte text kept whole, a `null` cell empty
            Observation::new(at("2026-12-01T10:00:30.5Z")).with_group(["Zoë—müller", ""]),
            Observation::new(at("2026-12-01T10:05:00Z")).with_group(["bob", "WS-02"]),
        ]
    );
    assert!(!rows.truncated);
    assert!(!rows.partial);
}

#[tokio::test]
async fn a_row_query_that_matches_nothing_is_empty_not_truncated() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows, opentide_connectors::backtest::Rows::default());
}

#[tokio::test]
async fn a_count_query_is_a_summarize_by_bin_of_every() {
    let stand = Stand::new().await;
    stand.answer("bins").await;
    let request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z");
    let bins = stand.backtester().bins(stand.cx(), &request).await.unwrap();
    let queries = stand.queries().await;
    assert_eq!(queries.len(), 1);
    assert_eq!(
        queries[0]["query"],
        "SecurityEvent | where EventID == 4625\n\
         | extend opentide_at = TimeGenerated\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:15:00.000Z)\n\
         | summarize opentide_count = count() by opentide_bin = bin(opentide_at, 300s), Account"
    );
    assert_eq!(
        bins.bins,
        vec![
            Bin {
                start: at("2026-12-01T10:00:00Z"),
                count: 7,
                group: vec!["alice".into()]
            },
            Bin {
                start: at("2026-12-01T10:00:00Z"),
                count: 2,
                group: vec!["bob".into()]
            },
            Bin {
                start: at("2026-12-01T10:05:00Z"),
                count: 11,
                group: vec!["alice".into()]
            },
            Bin {
                start: at("2026-12-01T10:10:00Z"),
                count: 1,
                group: vec!["bob".into()]
            },
        ]
    );
}

#[tokio::test]
async fn an_nrt_rule_is_read_on_the_ingest_time() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
    stand
        .backtester()
        .rows_on(stand.cx(), Clock::Ingest, &request)
        .await
        .unwrap();
    let queries = stand.queries().await;
    assert_eq!(
        queries[0]["query"],
        "SecurityEvent | where EventID == 4625\n\
         | extend opentide_at = ingestion_time()\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:01:00.000Z)\n\
         | project opentide_at, Account, Computer"
    );
    // the table's own filter is on TimeGenerated: an hour earlier
    assert_eq!(
        queries[0]["timespan"],
        "2026-12-01T09:00:00.000Z/2026-12-01T10:01:00.000Z"
    );
}

#[tokio::test]
async fn an_nrt_count_is_binned_on_the_ingest_time() {
    let stand = Stand::new().await;
    stand.answer("bins").await;
    let request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:15:00Z");
    stand
        .backtester()
        .bins_on(stand.cx(), Clock::Ingest, &request)
        .await
        .unwrap();
    let query = stand.queries().await[0]["query"]
        .as_str()
        .unwrap()
        .to_owned();
    assert!(
        query.contains("| extend opentide_at = ingestion_time()\n"),
        "{query}"
    );
    assert!(
        query.ends_with("bin(opentide_at, 300s), Account"),
        "{query}"
    );
}

// --- chunking ------------------------------------------------------------

#[tokio::test]
async fn a_long_span_is_cut_at_multiples_of_the_chunk_and_the_answers_joined() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    let spans: Vec<String> = stand
        .queries()
        .await
        .iter()
        .map(|query| query["timespan"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(
        spans,
        [
            "2026-12-01T10:00:00.000Z/2026-12-02T00:00:00.000Z",
            "2026-12-02T00:00:00.000Z/2026-12-03T00:00:00.000Z",
            "2026-12-03T00:00:00.000Z/2026-12-03T10:00:00.000Z",
        ]
    );
    // three answers of three rows
    assert_eq!(rows.observations.len(), 9);
}

#[tokio::test]
async fn a_span_of_exactly_one_chunk_is_one_query() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    let mut request = rows_request("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(stand.queries().await.len(), 1);
}

#[tokio::test]
async fn a_chunk_of_bins_is_a_multiple_of_the_bin_so_no_bin_is_split() {
    let stand = Stand::new().await;
    stand.answer("bins").await;
    let mut request = bins_request("2026-12-01T10:00:00Z", "2026-12-01T10:20:00Z");
    // 7 minutes asked for; bins are 5: the chunk is 5
    request.chunk_hint = Some(Duration::from_mins(7));
    stand.backtester().bins(stand.cx(), &request).await.unwrap();
    let spans: Vec<String> = stand
        .queries()
        .await
        .iter()
        .map(|query| query["timespan"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(
        spans,
        [
            "2026-12-01T10:00:00.000Z/2026-12-01T10:05:00.000Z",
            "2026-12-01T10:05:00.000Z/2026-12-01T10:10:00.000Z",
            "2026-12-01T10:10:00.000Z/2026-12-01T10:15:00.000Z",
            "2026-12-01T10:15:00.000Z/2026-12-01T10:20:00.000Z",
        ]
    );
}

// --- the cap --------------------------------------------------------------

/// An answer of `count` rows of one time each.
fn records(count: usize) -> serde_json::Value {
    let mut body = String::with_capacity(count * 26 + 200);
    body.push_str(
        r#"{"tables":[{"name":"PrimaryResult","columns":[{"name":"opentide_at","type":"datetime"}],"rows":["#,
    );
    for index in 0..count {
        if index > 0 {
            body.push(',');
        }
        body.push_str(r#"["2026-12-01T10:00:00Z"]"#);
    }
    body.push_str("]}]}");
    serde_json::from_str(&body).unwrap()
}

fn no_columns() -> RowsRequest {
    RowsRequest {
        columns: Vec::new(),
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    }
}

#[tokio::test]
async fn an_answer_of_500000_records_is_truncated() {
    let stand = Stand::new().await;
    stand.answer_with(200, &records(500_000)).await;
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
async fn an_answer_of_499999_records_is_not_truncated() {
    let stand = Stand::new().await;
    stand.answer_with(200, &records(499_999)).await;
    let rows = stand
        .backtester()
        .rows(stand.cx(), &no_columns())
        .await
        .unwrap();
    assert_eq!(rows.observations.len(), 499_999);
    assert!(!rows.truncated);
}

// --- partial results ------------------------------------------------------

#[tokio::test]
async fn a_partial_result_keeps_its_rows_and_says_partial() {
    let stand = Stand::new().await;
    stand.answer("partial").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let request = RowsRequest {
        columns: vec!["Account".into()],
        ..request
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(
        rows.observations,
        vec![
            Observation::new(at("2026-12-01T10:00:00Z")).with_group(["alice"]),
            Observation::new(at("2026-12-01T10:01:00Z")).with_group(["bob"]),
        ]
    );
    assert!(rows.partial);
    assert!(!rows.truncated);
}

#[tokio::test]
async fn a_partial_result_that_ran_out_of_time_is_also_truncated() {
    let stand = Stand::new().await;
    stand.answer("timeout").await;
    let request = RowsRequest {
        columns: vec!["Account".into()],
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert_eq!(rows.observations.len(), 1);
    assert!(rows.partial);
    assert!(rows.truncated);
}

#[tokio::test]
async fn a_null_error_is_not_a_partial_result() {
    let stand = Stand::new().await;
    let mut answer = fixture("rows");
    answer["error"] = serde_json::Value::Null;
    stand.answer_with(200, &answer).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(!rows.partial);
}

#[tokio::test]
async fn a_partial_chunk_makes_the_whole_answer_partial() {
    let stand = Stand::new().await;
    stand.answer("partial").await;
    let mut request = RowsRequest {
        columns: vec!["Account".into()],
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-02T10:00:00Z")
    };
    request.chunk_hint = Some(Duration::from_hours(24));
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(rows.partial);
    assert_eq!(rows.observations.len(), 4);
}

#[tokio::test]
async fn a_row_with_no_readable_time_is_refused_not_dropped() {
    let stand = Stand::new().await;
    stand.answer("no_time").await;
    let request = RowsRequest {
        columns: vec!["Account".into()],
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Log Analytics answered the backtest's query on soc with a row that has no readable time"
    );
}

// --- failures ---------------------------------------------------------------

/// A vendor body that quotes a secret and a query, which must never be shown.
fn vendor_body() -> serde_json::Value {
    serde_json::json!({"error": {
        "code": "InsufficientAccessError",
        "message": format!("token tok-1 secret {SECRET} cannot read SecurityEvent | where Account == 'ceo'"),
        "innererror": {"message": "the query was: SecurityEvent | take 5"},
    }})
}

#[tokio::test]
async fn a_refused_credential_is_an_authentication_error_and_no_query_is_sent() {
    let stand = Stand::new().await;
    stand.server.reset().await;
    Mock::given(method("POST"))
        .and(path(format!("/{TENANT_ID}/oauth2/v2.0/token")))
        .respond_with(ResponseTemplate::new(401).set_body_json(
            serde_json::json!({"error": "invalid_client", "error_description": format!("bad secret {SECRET}")}),
        ))
        .mount(&stand.server)
        .await;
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
    assert!(!format!("{error:?} {error}").contains(SECRET));
    assert_eq!(stand.queries().await.len(), 0);
}

#[tokio::test]
async fn an_unset_credential_is_a_setup_error_before_any_request() {
    let stand = Stand::new().await;
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "ssl = true\nworkspace_id = \"{WORKSPACE}\"\nazure_tenant_id = \"{TENANT_ID}\"\n\
         azure_client_id = \"app-id\"\nazure_client_secret = \"$AZURE_CLIENT_SECRET\"\n"
    ))
    .unwrap();
    let env = Environment::default();
    let tenant = Tenant::from_setup(
        "sentinel",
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
        !matches!(error, ConnectorError::Inconclusive { .. }),
        "{error:?}"
    );
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

#[tokio::test]
async fn a_forbidden_answer_is_refused_with_fixed_text_and_no_vendor_text() {
    let stand = Stand::new().await;
    stand.answer_with(403, &vendor_body()).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Log Analytics refused the backtest's query with HTTP 403 on soc"
    );
    let shown = format!("{error:?}");
    for leak in [SECRET, "tok-1", "InsufficientAccessError", "ceo", "take 5"] {
        assert!(!shown.contains(leak), "{leak} in {shown}");
    }
    assert!(matches!(error, ConnectorError::Refused { .. }));
}

#[tokio::test]
async fn a_bad_request_is_refused_not_inconclusive() {
    let stand = Stand::new().await;
    stand.answer_with(400, &vendor_body()).await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let error = stand
        .backtester()
        .rows(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn a_5xx_is_inconclusive_with_its_status_and_fixed_text() {
    let stand = Stand::new().await;
    stand.answer_with(503, &vendor_body()).await;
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
            assert_eq!(*status, 503);
            assert_eq!(
                message,
                "Log Analytics answered HTTP 503 to the backtest's query on soc"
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
        .and(path(QUERY_PATH))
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
async fn a_429_with_retry_after_is_sent_again_after_the_wait() {
    let retry = RetryPolicy {
        max_retries: 2,
        base_delay: Duration::from_millis(1),
    };
    let stand = Stand::with_retry(retry).await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "1"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.answer("rows").await;
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let started = Instant::now();
    let rows = stand.backtester().rows(stand.cx(), &request).await.unwrap();
    assert!(
        started.elapsed() >= Duration::from_secs(1),
        "{:?}",
        started.elapsed()
    );
    assert_eq!(rows.observations.len(), 3);
    assert_eq!(stand.queries().await.len(), 2);
}

#[tokio::test]
async fn a_status_200_with_no_json_is_refused() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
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
        "Log Analytics answered the backtest's query on soc with no result"
    );
}

// --- the pace -------------------------------------------------------------

#[tokio::test]
async fn requests_beyond_the_window_wait_for_it() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    // two requests in 600 ms: the third waits for the first to leave the window
    let backtester = stand
        .backtester()
        .paced(Pace::new(2, Duration::from_millis(600), 5));
    let mut request = rows_request("2026-12-01T10:00:00Z", "2026-12-04T10:00:00Z");
    request.chunk_hint = Some(Duration::from_hours(24));
    let started = Instant::now();
    backtester.rows(stand.cx(), &request).await.unwrap();
    let elapsed = started.elapsed();
    assert_eq!(stand.queries().await.len(), 4);
    // four requests at two per 600 ms: the fourth goes at 600 ms
    assert!(elapsed >= Duration::from_millis(600), "{elapsed:?}");
}

#[tokio::test]
async fn requests_within_the_window_do_not_wait() {
    let stand = Stand::new().await;
    stand.answer("empty").await;
    let backtester = stand
        .backtester()
        .paced(Pace::new(4, Duration::from_secs(30), 5));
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
async fn queries_in_flight_are_bounded_by_the_slots() {
    let stand = Stand::new().await;
    Mock::given(method("POST"))
        .and(path(QUERY_PATH))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("empty"))
                .set_delay(Duration::from_millis(400)),
        )
        .mount(&stand.server)
        .await;
    let one_slot = stand
        .backtester()
        .paced(Pace::new(200, Duration::from_secs(30), 1));
    let request = rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
    let started = Instant::now();
    let (a, b) = tokio::join!(
        one_slot.rows(stand.cx(), &request),
        one_slot.rows(stand.cx(), &request)
    );
    a.unwrap();
    b.unwrap();
    assert!(
        started.elapsed() >= Duration::from_millis(800),
        "{:?}",
        started.elapsed()
    );

    let two_slots = stand
        .backtester()
        .paced(Pace::new(200, Duration::from_secs(30), 2));
    let started = Instant::now();
    let (a, b) = tokio::join!(
        two_slots.rows(stand.cx(), &request),
        two_slots.rows(stand.cx(), &request)
    );
    a.unwrap();
    b.unwrap();
    assert!(
        started.elapsed() < Duration::from_millis(790),
        "{:?}",
        started.elapsed()
    );
}

// --- sources and retention ------------------------------------------------

fn source_request(count_query: &str) -> SourceRequest {
    SourceRequest {
        language: LanguageId::Kql,
        filter: SourceFilter::new(["SecurityEvent"], count_query),
        span: span("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
    }
}

#[tokio::test]
async fn the_source_events_are_the_count_the_query_answers() {
    let stand = Stand::new().await;
    stand.answer("source_count").await;
    let events = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request("SecurityEvent | summarize Events = count();"),
        )
        .await
        .unwrap();
    assert_eq!(events.events, 1_840_233);
    assert!(!events.partial);
    let queries = stand.queries().await;
    assert_eq!(
        queries[0]["query"],
        "SecurityEvent | summarize Events = count()"
    );
    assert_eq!(
        queries[0]["timespan"],
        "2026-12-01T00:00:00.000Z/2026-12-02T00:00:00.000Z"
    );
}

#[tokio::test]
async fn the_source_events_of_several_sources_are_summed_and_names_are_not_counted() {
    let stand = Stand::new().await;
    stand.answer("sources_counted").await;
    let events = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request("union SecurityEvent, Événements | summarize count() by Source"),
        )
        .await
        .unwrap();
    assert_eq!(events.events, 1_840_233);
}

#[tokio::test]
async fn a_partial_source_count_says_partial() {
    let stand = Stand::new().await;
    let mut answer = fixture("source_count");
    answer["error"] = serde_json::json!({"code": "PartialError", "message": "x"});
    stand.answer_with(200, &answer).await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request("SecurityEvent | count"))
        .await
        .unwrap();
    assert_eq!(events.events, 1_840_233);
    assert!(events.partial);
}

#[tokio::test]
async fn a_source_count_without_a_query_or_in_another_language_is_refused() {
    let stand = Stand::new().await;
    stand.answer("source_count").await;
    let backtester = stand.backtester();
    let empty = backtester
        .source_events(stand.cx(), &source_request("   "))
        .await
        .unwrap_err();
    assert_eq!(
        empty.to_string(),
        "the backtest has no KQL count query for the sources on soc"
    );
    let mut spl = source_request("index=main | stats count");
    spl.language = LanguageId::Spl;
    let other = backtester
        .source_events(stand.cx(), &spl)
        .await
        .unwrap_err();
    assert_eq!(
        other.to_string(),
        "the backtest has no KQL count query for the sources on soc"
    );
    assert_eq!(stand.queries().await.len(), 0);
}

#[tokio::test]
async fn the_retention_is_the_age_of_the_oldest_record() {
    let stand = Stand::new().await;
    stand.answer("oldest").await;
    let oldest = at("2026-09-14T03:21:07.25Z");
    let before = Timestamp::now();
    let kept = stand
        .backtester()
        .retention(stand.cx())
        .await
        .unwrap()
        .unwrap();
    let after = Timestamp::now();
    assert!(kept >= sentinel::age(oldest, before), "{kept:?}");
    assert!(kept <= sentinel::age(oldest, after), "{kept:?}");
    let queries = stand.queries().await;
    assert_eq!(
        queries[0],
        serde_json::json!({
            "query": "union withsource=opentide_table *\n| summarize opentide_oldest = min(TimeGenerated)",
            "workspaces": null,
        })
    );
}

#[tokio::test]
async fn a_workspace_with_no_records_has_no_retention_to_report() {
    let stand = Stand::new().await;
    let mut answer = fixture("oldest");
    answer["tables"][0]["rows"] = serde_json::json!([[null]]);
    stand.answer_with(200, &answer).await;
    assert_eq!(
        stand.backtester().retention(stand.cx()).await.unwrap(),
        None
    );
    let stand = Stand::new().await;
    stand.answer("empty").await;
    assert_eq!(
        stand.backtester().retention(stand.cx()).await.unwrap(),
        None
    );
}

// --- the platform -----------------------------------------------------------

#[tokio::test]
async fn the_platform_hands_out_this_backtester_with_the_vendors_limits() {
    let platform = opentide_connectors::sentinel::Sentinel::new();
    let limits = platform.backtester().unwrap().limits();
    assert_eq!(limits.max_rows, 500_000);
    assert_eq!(limits.concurrency, 5);
    assert_eq!(limits.per_minute, Some(400));
    assert_eq!(limits.native_chunk, None);
    assert_eq!(limits.max_span, Duration::from_hours(720));
}

#[tokio::test]
async fn sentinel_has_no_native_backtest() {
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
        "Sentinel has no native backtest to run on soc"
    );
    assert_eq!(stand.server.received_requests().await.unwrap().len(), 0);
}

// --- read-only by construction ---------------------------------------------

#[tokio::test]
async fn every_request_is_a_query_or_the_sign_in_and_nothing_else() {
    let stand = Stand::new().await;
    stand.answer("rows").await;
    stand.answer("bins").await;
    let backtester = stand.backtester();
    backtester
        .rows(
            stand.cx(),
            &rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z"),
        )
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
            ("POST".to_owned(), format!("/{TENANT_ID}/oauth2/v2.0/token")),
            ("POST".to_owned(), QUERY_PATH.to_owned()),
        ]
    );
}

/// What the Sentinel backtester must never name, beyond the shared test's
/// `alertRules`: the rest of the Azure management plane (rule, incident and
/// bookmark writes). Checked against the file's code, the declaration and the
/// test tail left out.
const FORBIDDEN_BEYOND: [&str; 8] = [
    "Microsoft.SecurityInsights",
    "securityinsights",
    "incidents",
    "bookmarks",
    "management.azure.com",
    "ARM_ENDPOINT",
    "ARM_SCOPE",
    "ALERT_RULES_API_VERSION",
];

fn code_of(text: &str) -> String {
    let text = text.split("\n#[cfg(test)]").next().unwrap();
    let (before, rest) = text.split_once("pub(crate) const FORBIDDEN").unwrap();
    let (_, after) = rest.split_once("];").unwrap();
    format!("{before}{after}")
}

#[test]
fn the_backtester_names_no_endpoint_of_the_management_plane() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/backtest/sentinel.rs");
    let code = code_of(&std::fs::read_to_string(file).unwrap()).to_lowercase();
    for name in FORBIDDEN_BEYOND {
        assert!(
            !code.contains(&name.to_lowercase()),
            "the backtester names {name}"
        );
    }
}

#[test]
fn the_check_finds_a_name_it_is_given() {
    // the known-bad input beside the known-good one
    let bad = code_of(
        "fn f() { let _ = \"/providers/Microsoft.SecurityInsights/bookmarks\"; }\n\
         pub(crate) const FORBIDDEN: &[&str] = &[\"alertRules\"];\n",
    )
    .to_lowercase();
    assert!(
        FORBIDDEN_BEYOND
            .iter()
            .any(|name| bad.contains(&name.to_lowercase()))
    );
    let good = code_of("fn f() {}\npub(crate) const FORBIDDEN: &[&str] = &[\"alertRules\"];\n")
        .to_lowercase();
    assert!(
        !FORBIDDEN_BEYOND
            .iter()
            .any(|name| good.contains(&name.to_lowercase()))
    );
}

// --- the query text, by itself ----------------------------------------------

#[test]
fn the_texts_of_a_row_and_a_count_query_are_exact() {
    let rows = RowsRequest {
        text: "  T | where x == 1 ;; \n".into(),
        columns: vec!["a".into(), "Tàble".into(), "it's".into()],
        ..rows_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    let part = span("2026-12-01T10:00:00Z", "2026-12-01T10:30:00.1234Z");
    assert_eq!(
        rows_text(&rows, Clock::Event, part),
        "T | where x == 1\n| extend opentide_at = TimeGenerated\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:30:00.123400Z)\n\
         | project opentide_at, a, ['Tàble'], ['it\\'s']"
    );
    let bins = BinsRequest {
        text: "T".into(),
        columns: Vec::new(),
        bin: Duration::from_millis(1500),
        ..bins_request("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z")
    };
    assert_eq!(
        bins_text(&bins, Clock::Ingest, part),
        "T\n| extend opentide_at = ingestion_time()\n\
         | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:30:00.123400Z)\n\
         | summarize opentide_count = count() by opentide_bin = bin(opentide_at, 1500ms)"
    );
}
