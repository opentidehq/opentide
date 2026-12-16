//! Google SecOps's backtester (`opentide_connectors::backtest::google_secops`)
//! against a stand-in tenant (wiremock): the request it sends, a window cut into
//! 14-day calls, the 10,000-detection cap, partial and cut answers, warnings,
//! errors by code, a refused or unset credential, a rate limit, a 5xx, a
//! timeout, the pace, and the data-presence count. The answers are the
//! synthetic fixtures of `tests/fixtures/backtest/google_secops/` (see its
//! README); the caps and the chunk edges are generated.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::backtest::Alert;
use opentide_connectors::backtest::google_secops::{
    CALLS_PER_MINUTE, MAX_DETECTIONS, NATIVE_CHUNK, Pace, REQUEST_TIMEOUT, SERVER_WAIT,
};
use opentide_connectors::backtest::{
    Backtester, BinsRequest, Invocation, NativeRequest, RowsRequest, SourceRequest,
};
use opentide_connectors::connector::{TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode;
use opentide_connectors::google_secops::GoogleSecops;
use opentide_connectors::google_secops::auth::Clock;
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Tenant, TenantLabel,
};
use opentide_core::LanguageId;
use tempfile::TempDir;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_partial_json, method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

const INSTANCE: &str =
    "projects/acme-secops/locations/eu/instances/3f0ac524-5ae1-4bfd-b86d-53afc953e7e6";
const RUN: &str = "/v1alpha/projects/acme-secops/locations/eu/instances/3f0ac524-5ae1-4bfd-b86d-53afc953e7e6/legacy:legacyRunTestRule";
const SEARCH: &str = "/v1/projects/acme-secops/locations/eu/instances/3f0ac524-5ae1-4bfd-b86d-53afc953e7e6:udmSearch";
const RULE: &str =
    "rule r {\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\"\n  condition:\n    $e\n}\n";
const TENANT: &str = "secops-eu";

/// A fixture's `status` and `body`, and its header read.
fn fixture(name: &str) -> (u16, serde_json::Value) {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest/google_secops")
        .join(format!("{name}.json"));
    let whole: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    assert!(
        whole["synthetic"]
            .as_str()
            .is_some_and(|text| text.starts_with("synthetic:")),
        "{name} must say it is synthetic"
    );
    (
        u16::try_from(whole["status"].as_u64().unwrap()).unwrap(),
        whole["body"].clone(),
    )
}

fn at(text: &str) -> Timestamp {
    text.parse().unwrap()
}

fn window(from: &str, to: &str) -> TimeWindow {
    TimeWindow {
        start: at(from),
        end: at(to),
    }
}

fn alert(time: &str) -> Alert {
    Alert::new(at(time))
}

/// What a stand-in tenant is set up with.
struct Opts {
    pace: Pace,
    settings: HttpSettings,
    /// The read timeout of the client when it is not the settings' timeout.
    read_timeout: Option<Duration>,
    scope: Option<&'static str>,
    /// `None`: the Application Default Credentials file is missing.
    token: Option<(u16, serde_json::Value)>,
    project: &'static str,
    mode: Mode,
    /// The quota project of the credentials file (`quota_project_id`).
    quota: Option<&'static str>,
}

impl Default for Opts {
    fn default() -> Self {
        Self {
            // Far from the limits, never retrying: a test that wants either
            // says so.
            pace: Pace::new(1000, 1000, Duration::from_secs(60)).retrying(RetryPolicy::none()),
            settings: HttpSettings::default(),
            read_timeout: None,
            scope: None,
            token: Some((
                200,
                serde_json::json!({"access_token": "ya29.test", "expires_in": 3600}),
            )),
            project: "acme-secops",
            mode: Mode::Required,
            quota: None,
        }
    }
}

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    connector: GoogleSecops,
    _directory: TempDir,
}

impl Stand {
    async fn new() -> Self {
        Self::with(Opts::default()).await
    }

    async fn with(opts: Opts) -> Self {
        let server = MockServer::start().await;
        let directory = tempfile::tempdir().unwrap();
        let adc = directory.path().join("adc.json");
        let adc_path = match &opts.token {
            Some((status, body)) => {
                Mock::given(method("POST"))
                    .and(path("/token"))
                    .respond_with(ResponseTemplate::new(*status).set_body_json(body))
                    .mount(&server)
                    .await;
                let mut credentials = serde_json::json!({
                    "type": "authorized_user", "client_id": "cid", "client_secret": "cs",
                    "refresh_token": "rt", "token_uri": format!("{}/token", server.uri()),
                });
                if let Some(quota) = opts.quota {
                    credentials["quota_project_id"] = quota.into();
                }
                std::fs::write(&adc, credentials.to_string()).unwrap();
                adc.to_str().unwrap().to_owned()
            }
            None => directory
                .path()
                .join("missing.json")
                .to_str()
                .unwrap()
                .to_owned(),
        };
        let mut setup = opentide_core::json::Object::new();
        setup.insert("project".into(), opts.project.into());
        setup.insert("location".into(), "eu".into());
        setup.insert(
            "instance".into(),
            "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6".into(),
        );
        setup.insert("endpoint".into(), server.uri().into());
        if let Some(scope) = opts.scope {
            setup.insert("data_access_scope".into(), scope.into());
        }
        let env = Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", adc_path)]);
        let tenant = Tenant::from_setup(
            "google_secops",
            TENANT,
            &setup,
            &env,
            opts.mode,
            &opts.settings,
        )
        .unwrap();
        let label = TenantLabel::new("google_secops", TENANT);
        let http = match opts.read_timeout {
            Some(read) => HttpClient::with_read_timeout(&label, &opts.settings, read, &env, None),
            None => HttpClient::new(&label, &opts.settings, &env, None),
        }
        .unwrap();
        let clock: Clock = Arc::new(|| Timestamp::from_second(1_800_000_000).unwrap());
        Self {
            connector: GoogleSecops::with_clock(env, clock).paced(opts.pace),
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            _directory: directory,
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    fn backtester(&self) -> &dyn Backtester {
        self.connector.backtester().unwrap()
    }

    async fn native(
        &self,
        span: TimeWindow,
    ) -> Result<opentide_connectors::backtest::NativeAlerts, ConnectorError> {
        self.native_chunk(span, 0).await
    }

    async fn native_chunk(
        &self,
        span: TimeWindow,
        chunk: u32,
    ) -> Result<opentide_connectors::backtest::NativeAlerts, ConnectorError> {
        let request = NativeRequest {
            compiled: serde_json::from_value(serde_json::json!({"name": "r", "text": RULE}))
                .unwrap(),
            window: span,
            invocation: Invocation {
                chunk,
                of: chunk + 1,
            },
        };
        self.backtester().native(self.cx(), &request).await
    }

    async fn native_text(
        &self,
        text: &str,
        span: TimeWindow,
        chunk: u32,
    ) -> Result<opentide_connectors::backtest::NativeAlerts, ConnectorError> {
        let request = NativeRequest {
            compiled: serde_json::from_value(serde_json::json!({"name": "r", "text": text}))
                .unwrap(),
            window: span,
            invocation: Invocation {
                chunk,
                of: chunk + 1,
            },
        };
        self.backtester().native(self.cx(), &request).await
    }

    async fn serve(&self, name: &str) {
        let (status, body) = fixture(name);
        self.run_answers(status, body).await;
    }

    async fn run_answers(&self, status: u16, body: serde_json::Value) {
        Mock::given(method("POST"))
            .and(path(RUN))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    /// Every request the tenant took but the token's: `METHOD path`.
    async fn received(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .filter(|request| request.url.path() != "/token")
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    }

    /// The bodies of every test-rule call.
    async fn runs(&self) -> Vec<serde_json::Value> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.url.path() == RUN)
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    }

    /// Nothing but the test rule and a search was sent: read-only at run time.
    async fn assert_read_only(&self) {
        for request in self.server.received_requests().await.unwrap() {
            let line = format!("{} {}", request.method, request.url.path());
            assert!(
                line == format!("POST {RUN}")
                    || line == format!("GET {SEARCH}")
                    || line == "POST /token",
                "{line}"
            );
        }
    }
}

fn expect_inconclusive(error: &ConnectorError, status: u16) {
    match error {
        ConnectorError::Inconclusive { status: got, .. } => assert_eq!(*got, status, "{error:?}"),
        other => panic!("not inconclusive: {other:?}"),
    }
}

/// `n` detections one second apart from `first`, `id`ed.
fn detections(n: usize, first: &str) -> serde_json::Value {
    let first = at(first);
    serde_json::Value::Array(
        (0..n)
            .map(|index| {
                let time = first
                    .checked_add(jiff::SignedDuration::from_secs(
                        i64::try_from(index).unwrap(),
                    ))
                    .unwrap();
                serde_json::json!({"id": format!("de_{index}"), "detectionTime": time.to_string()})
            })
            .collect(),
    )
}

// ---- the request ----

#[tokio::test]
async fn the_test_rule_gets_the_text_the_window_and_the_cap() {
    let stand = Stand::new().await;
    stand.serve("test_rule_two").await;
    stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(
        stand.runs().await,
        vec![serde_json::json!({
            "text": RULE,
            "timeRange": {
                "startTime": "2026-12-01T00:00:00.000Z",
                "endTime": "2026-12-03T00:00:00.000Z",
            },
            "maxResults": 10_000,
        })]
    );
    assert_eq!(stand.received().await, vec![format!("POST {RUN}")]);
    stand.assert_read_only().await;
}

#[tokio::test]
async fn the_request_carries_the_bearer_and_the_tenants_scope() {
    let stand = Stand::with(Opts {
        scope: Some("soc-team"),
        ..Opts::default()
    })
    .await;
    stand.serve("test_rule_empty").await;
    stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    let requests = stand.server.received_requests().await.unwrap();
    let call = requests
        .iter()
        .find(|request| request.url.path() == RUN)
        .unwrap();
    assert_eq!(
        call.headers.get("authorization").unwrap().to_str().unwrap(),
        "Bearer ya29.test"
    );
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&call.body).unwrap()["scope"],
        format!("{INSTANCE}/dataAccessScopes/soc-team")
    );
}

#[tokio::test]
async fn a_compiled_rule_with_no_text_is_refused_and_nothing_is_sent() {
    let stand = Stand::new().await;
    let request = NativeRequest {
        compiled: serde_json::from_value(serde_json::json!({"name": "r", "text": "  "})).unwrap(),
        window: window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
        invocation: Invocation { chunk: 0, of: 1 },
    };
    let error = stand
        .backtester()
        .native(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn the_limits_are_the_vendors_and_the_data_window_is_14_days() {
    let stand = Stand::new().await;
    let limits = stand.backtester().limits();
    assert_eq!(limits.native_chunk, Some(Duration::from_hours(14 * 24)));
    assert_eq!(limits.max_span, Duration::from_hours(14 * 24));
    assert_eq!(limits.max_rows, 10_000);
    assert_eq!(limits.concurrency, 1);
    assert_eq!(limits.per_minute, Some(3));
    assert_eq!(NATIVE_CHUNK, Duration::from_hours(336));
    assert_eq!(MAX_DETECTIONS, 10_000);
    assert_eq!(CALLS_PER_MINUTE, 3);
}

#[tokio::test]
async fn the_servers_wait_is_ten_minutes() {
    assert_eq!(SERVER_WAIT, Duration::from_secs(600));
}

#[tokio::test]
async fn retention_is_not_known_and_rows_and_bins_are_not_this_platforms() {
    let stand = Stand::new().await;
    assert_eq!(
        stand.backtester().retention(stand.cx(), &[]).await.unwrap(),
        None
    );
    let rows = RowsRequest {
        scope: Vec::new(),
        text: RULE.into(),
        language: LanguageId::Yaral,
        span: window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
        columns: Vec::new(),
        chunk_hint: None,
        clock: opentide_compile::backtest::Clock::Event,
    };
    let error = stand
        .backtester()
        .rows(stand.cx(), &rows)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    let bins = BinsRequest {
        scope: Vec::new(),
        text: RULE.into(),
        language: LanguageId::Yaral,
        span: rows.span,
        columns: Vec::new(),
        chunk_hint: None,
        bin: Duration::from_secs(300),
        clock: opentide_compile::backtest::Clock::Event,
    };
    let error = stand
        .backtester()
        .bins(stand.cx(), &bins)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert_eq!(stand.received().await, Vec::<String>::new());
}

// ---- the answer ----

#[tokio::test]
async fn detections_are_alerts_at_their_time() {
    let stand = Stand::new().await;
    stand.serve("test_rule_two").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(
        out.alerts,
        vec![alert("2026-12-01T10:00:00Z"), alert("2026-12-02T23:59:59Z")]
    );
    assert!(!out.truncated);
    assert!(!out.aborted);
    assert_eq!(out.state_resets, Vec::<Timestamp>::new());
}

#[tokio::test]
async fn a_streamed_answer_is_every_message_and_a_blank_warning_is_nothing() {
    let stand = Stand::new().await;
    stand.serve("test_rule_streamed").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(
        out.alerts,
        vec![
            alert("2026-12-01T10:00:00Z"),
            alert("2026-12-01T11:00:00Z"),
            alert("2026-12-01T12:00:00Z"),
        ]
    );
    assert!(!out.truncated);
}

#[tokio::test]
async fn an_answer_that_is_one_message_not_an_array_is_read() {
    let stand = Stand::new().await;
    stand.serve("test_rule_object").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts, vec![alert("2026-12-01T10:00:00Z")]);
}

#[tokio::test]
async fn a_complete_answer_with_no_detections_is_a_complete_zero() {
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts, Vec::<Alert>::new());
    assert!(!out.truncated);
}

#[tokio::test]
async fn a_detection_with_only_a_time_window_counts_at_the_windows_end() {
    let stand = Stand::new().await;
    stand.serve("test_rule_time_window").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts, vec![alert("2026-12-01T10:05:00Z")]);
}

#[tokio::test]
async fn a_detection_with_no_time_is_unreadable_not_dropped() {
    let stand = Stand::new().await;
    stand.serve("test_rule_no_time").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn an_answer_that_is_not_a_message_or_an_array_is_unreadable() {
    let stand = Stand::new().await;
    stand.serve("test_rule_not_json_shape").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn a_detection_seen_twice_is_one_and_one_with_no_id_is_itself() {
    let stand = Stand::new().await;
    stand.serve("test_rule_same_id").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    // `de_0001` twice is one; the two with no id are two.
    assert_eq!(out.alerts.len(), 3);
}

/// The ids of detections `ids` (`""` for none) at one time each, as an answer.
fn answer_of(ids: &[&str]) -> serde_json::Value {
    let detections: Vec<serde_json::Value> = ids
        .iter()
        .map(|id| {
            let mut detection = serde_json::json!({"detectionTime": "2026-12-01T10:00:00Z"});
            if !id.is_empty() {
                detection["id"] = (*id).into();
            }
            detection
        })
        .collect();
    serde_json::json!([{"detections": detections, "progressPercent": 100}])
}

/// A detection id seen again is the same detection: with nothing else in the
/// answer, `d1` twice and `d2` once are two alerts, not three.
#[tokio::test]
async fn an_id_seen_again_is_counted_once_when_no_detection_lacks_one() {
    let stand = Stand::new().await;
    stand.run_answers(200, answer_of(&["d1", "d1", "d2"])).await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts.len(), 2);
}

/// A detection with no id is itself: three of them are three alerts.
#[tokio::test]
async fn detections_with_no_id_are_each_counted_when_every_one_lacks_an_id() {
    let stand = Stand::new().await;
    stand.run_answers(200, answer_of(&["", "", ""])).await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts.len(), 3);
}

/// The credentials' quota project is sent as `x-goog-user-project`, and a
/// tenant with none sends no such header.
#[tokio::test]
async fn the_quota_project_is_sent_as_x_goog_user_project_when_the_credentials_have_one() {
    for (quota, expected) in [
        (Some("billing-project"), Some("billing-project")),
        (None, None),
    ] {
        let stand = Stand::with(Opts {
            quota,
            ..Opts::default()
        })
        .await;
        stand.serve("test_rule_empty").await;
        stand
            .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
            .await
            .unwrap();
        let requests = stand.server.received_requests().await.unwrap();
        let call = requests
            .iter()
            .find(|request| request.url.path() == RUN)
            .unwrap();
        assert_eq!(
            call.headers
                .get("x-goog-user-project")
                .map(|value| value.to_str().unwrap()),
            expected
        );
    }
}

// ---- the cap ----

#[tokio::test]
async fn the_api_cap_of_detections_is_a_lower_bound_and_one_below_it_is_complete() {
    let first = "2026-12-01T00:00:00Z";
    // 9,999: complete. 10,000: the API coerces `maxResults` to its cap, so a
    // call that returns exactly that many may have been cut with no flag:
    // truncated. 10,001: truncated, and 10,000 kept.
    for (n, kept, truncated) in [
        (9_999, 9_999, false),
        (10_000, 10_000, true),
        (10_001, 10_000, true),
    ] {
        let stand = Stand::new().await;
        stand
            .run_answers(
                200,
                serde_json::json!([{"detections": detections(n, first), "progressPercent": 100}]),
            )
            .await;
        let out = stand
            .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
            .await
            .unwrap();
        assert_eq!(out.alerts.len(), kept, "{n}");
        assert_eq!(out.truncated, truncated, "{n}");
        if n == 10_001 {
            assert_eq!(out.alerts[9_999], alert("2026-12-01T02:46:39Z"));
        }
    }
}

#[tokio::test]
async fn too_many_detections_truncates_and_keeps_what_was_read() {
    let stand = Stand::new().await;
    stand.serve("test_rule_too_many").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap();
    assert!(out.truncated);
    assert_eq!(
        out.alerts,
        vec![alert("2026-12-01T10:00:00Z"), alert("2026-12-01T10:01:00Z")]
    );
}

// ---- chunking ----

fn starts(runs: &[serde_json::Value]) -> Vec<(String, String)> {
    runs.iter()
        .map(|run| {
            (
                run["timeRange"]["startTime"].as_str().unwrap().to_owned(),
                run["timeRange"]["endTime"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

#[tokio::test]
async fn a_window_of_14_days_is_one_call_and_a_second_more_is_two() {
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-15T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(
        starts(&stand.runs().await),
        vec![(
            "2026-12-01T00:00:00.000Z".to_owned(),
            "2026-12-15T00:00:00.000Z".to_owned()
        )]
    );
    assert_eq!(out.state_resets, Vec::<Timestamp>::new());

    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-15T00:00:01Z"))
        .await
        .unwrap();
    assert_eq!(
        starts(&stand.runs().await),
        vec![
            (
                "2026-12-01T00:00:00.000Z".to_owned(),
                "2026-12-15T00:00:00.000Z".to_owned()
            ),
            (
                "2026-12-15T00:00:00.000Z".to_owned(),
                "2026-12-15T00:00:01.000Z".to_owned()
            ),
        ]
    );
    assert_eq!(out.state_resets, vec![at("2026-12-15T00:00:00Z")]);
}

#[tokio::test]
async fn a_second_short_of_14_days_is_one_call() {
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-14T23:59:59Z"))
        .await
        .unwrap();
    assert_eq!(stand.runs().await.len(), 1);
}

#[tokio::test]
async fn every_boundary_inside_a_request_is_a_state_reset() {
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-29T00:00:01Z"))
        .await
        .unwrap();
    assert_eq!(stand.runs().await.len(), 3);
    assert_eq!(
        out.state_resets,
        vec![at("2026-12-15T00:00:00Z"), at("2026-12-29T00:00:00Z")]
    );
}

#[tokio::test]
async fn a_request_after_the_first_starts_without_the_state_of_the_one_before() {
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native_chunk(window("2026-12-15T00:00:00Z", "2026-12-30T00:00:00Z"), 1)
        .await
        .unwrap();
    assert_eq!(
        out.state_resets,
        vec![at("2026-12-15T00:00:00Z"), at("2026-12-29T00:00:00Z")]
    );
}

#[tokio::test]
async fn an_empty_window_sends_nothing_and_is_a_complete_zero() {
    let stand = Stand::new().await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-01T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts, Vec::<Alert>::new());
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn adjacent_calls_tile_a_detection_at_the_boundary_counts_once() {
    let stand = Stand::new().await;
    // The first call's answer holds the boundary instant and the one after it
    // (the second call's), the second call's holds the boundary, a detection
    // before its start (the first call's) and one at the window's end.
    Mock::given(method("POST"))
        .and(path(RUN))
        .and(body_partial_json(serde_json::json!({
            "timeRange": {"startTime": "2026-12-01T00:00:00.000Z"}
        })))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!([{
                "detections": [
                    {"id": "a1", "detectionTime": "2026-12-14T23:59:59.999Z"},
                    {"id": "a2", "detectionTime": "2026-12-15T00:00:00Z"},
                    {"id": "a3", "detectionTime": "2026-12-01T00:00:00Z"},
                ],
                "progressPercent": 100,
            }])),
        )
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(RUN))
        .and(body_partial_json(serde_json::json!({
            "timeRange": {"startTime": "2026-12-15T00:00:00.000Z"}
        })))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!([{
                "detections": [
                    {"id": "b1", "detectionTime": "2026-12-15T00:00:00Z"},
                    {"id": "b2", "detectionTime": "2026-12-14T23:59:59Z"},
                    {"id": "b3", "detectionTime": "2026-12-15T00:00:01Z"},
                ],
                "progressPercent": 100,
            }])),
        )
        .mount(&stand.server)
        .await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-15T00:00:01Z"))
        .await
        .unwrap();
    assert_eq!(
        out.alerts,
        vec![
            alert("2026-12-14T23:59:59.999Z"),
            alert("2026-12-01T00:00:00Z"),
            alert("2026-12-15T00:00:00Z"),
        ]
    );
}

// ---- partial answers, warnings, errors ----

#[tokio::test]
async fn a_stream_that_stops_before_100_percent_is_cut_not_complete() {
    for name in ["test_rule_cut", "test_rule_no_progress"] {
        let stand = Stand::new().await;
        stand.serve(name).await;
        let error = stand
            .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
            .await
            .unwrap_err();
        expect_inconclusive(&error, 200);
    }
}

#[tokio::test]
async fn a_warning_that_the_source_has_no_data_is_never_a_complete_zero() {
    let stand = Stand::new().await;
    stand.serve("test_rule_warning_no_data").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    expect_inconclusive(&error, 200);
    let text = format!("{error} {error:?}");
    assert!(!text.contains("log type has no data"), "{text}");
}

#[tokio::test]
async fn an_error_in_a_later_message_discards_the_count_it_follows() {
    let stand = Stand::new().await;
    stand.serve("test_rule_error_late").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    // `UNAVAILABLE` is 503.
    expect_inconclusive(&error, 503);
    let text = format!("{error} {error:?}");
    assert!(!text.contains("overloaded"), "{text}");
}

#[tokio::test]
async fn an_error_before_complete_detections_is_still_the_calls() {
    let stand = Stand::new().await;
    stand.serve("test_rule_error_first").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    // `RESOURCE_EXHAUSTED` is 429.
    expect_inconclusive(&error, 429);
}

#[tokio::test]
async fn a_code_written_as_a_string_of_digits_is_a_number_not_a_refusal() {
    for (code, class) in [
        ("16", "authentication"),
        ("14", "inconclusive"),
        ("3", "refused"),
    ] {
        let stand = Stand::new().await;
        stand
            .run_answers(
                200,
                serde_json::json!([{"error": {"code": code, "message": "m"}}]),
            )
            .await;
        let error = stand
            .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
            .await
            .unwrap_err();
        let got = match &error {
            ConnectorError::Authentication { .. } => "authentication",
            ConnectorError::Inconclusive { status: 503, .. } => "inconclusive",
            ConnectorError::Refused { .. } => "refused",
            other => panic!("{other:?}"),
        };
        assert_eq!(got, class, "{code}");
    }
}

#[tokio::test]
async fn an_error_is_classed_by_its_code_never_by_its_words() {
    // `INVALID_ARGUMENT` whose message says timeout and permission denied is
    // a refused rule: not a cut call, not a refused credential.
    let stand = Stand::new().await;
    stand.serve("test_rule_error_invalid").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    match &error {
        ConnectorError::Refused {
            message, detail, ..
        } => {
            assert_eq!(
                message,
                "Google SecOps reported an error running the rule on secops-eu"
            );
            assert_eq!(detail, &None);
        }
        other => panic!("{other:?}"),
    }
    let text = format!("{error} {error:?}");
    assert!(!text.contains("secret-rule-body"), "{text}");

    // `UNAUTHENTICATED`, by number and `PERMISSION_DENIED` by name: the
    // credential, in fixed words.
    for name in ["test_rule_error_unauthenticated", "test_rule_error_by_name"] {
        let stand = Stand::new().await;
        stand.serve(name).await;
        let error = stand
            .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
            .await
            .unwrap_err();
        match &error {
            ConnectorError::Authentication { message, .. } => assert_eq!(
                message,
                "Google SecOps refused the backtest's credentials for secops-eu"
            ),
            other => panic!("{other:?}"),
        }
        let text = format!("{error} {error:?}");
        assert!(!text.contains("vendor words"), "{text}");
        assert!(!text.contains("ya29"), "{text}");
    }

    // A code that is not a status is a rule the test rule refused.
    let stand = Stand::new().await;
    stand.serve("test_rule_error_not_text").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

// ---- HTTP failures, credentials ----

#[tokio::test]
async fn a_refused_credential_is_authentication_in_fixed_words() {
    for status in [401_u16, 403] {
        let stand = Stand::new().await;
        stand
            .run_answers(
                status,
                serde_json::json!({"error": {"code": status, "status": "DENIED",
                    "message": "vendor words about secret-rule-body and ya29.test"}}),
            )
            .await;
        let error = stand
            .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
            .await
            .unwrap_err();
        match &error {
            ConnectorError::Authentication { message, .. } => assert_eq!(
                message,
                &format!(
                    "Google SecOps refused the credential for the test rule on secops-eu (HTTP {status})"
                )
            ),
            other => panic!("{other:?}"),
        }
        let text = format!("{error} {error:?}");
        assert!(!text.contains("vendor words"), "{text}");
        assert!(!text.contains("ya29"), "{text}");
        assert_eq!(stand.runs().await.len(), 1, "a refusal is sent once");
    }
}

#[tokio::test]
async fn a_token_the_identity_platform_refuses_is_authentication_with_no_vendor_text() {
    let stand = Stand::with(Opts {
        token: Some((
            400,
            serde_json::json!({"error": "invalid_grant", "error_description": "vendor words"}),
        )),
        ..Opts::default()
    })
    .await;
    stand.serve("test_rule_two").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    match &error {
        ConnectorError::Authentication { message, .. } => assert_eq!(
            message,
            "Google SecOps refused the backtest's credentials for secops-eu"
        ),
        other => panic!("{other:?}"),
    }
    let text = format!("{error} {error:?}");
    assert!(!text.contains("vendor words"), "{text}");
    assert_eq!(stand.runs().await.len(), 0, "no call without a token");
}

#[tokio::test]
async fn credentials_that_are_not_set_are_authentication_and_nothing_is_sent() {
    let stand = Stand::with(Opts {
        token: None,
        ..Opts::default()
    })
    .await;
    stand.serve("test_rule_two").await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    match &error {
        ConnectorError::Authentication { message, .. } => assert_eq!(
            message,
            "Google SecOps refused the backtest's credentials for secops-eu"
        ),
        other => panic!("{other:?}"),
    }
    let request = SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Yaral,
        filter: SourceFilter::new(["x"], "metadata.event_type = \"A\""),
        span: window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
    };
    let error = stand
        .backtester()
        .source_events(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_setup_value_that_is_not_set_is_a_missing_credential() {
    let stand = Stand::with(Opts {
        project: "$SECOPS_PROJECT_NOT_SET",
        mode: Mode::Counting,
        ..Opts::default()
    })
    .await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::MissingCredential { .. }),
        "{error:?}"
    );
    assert_eq!(stand.received().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_5xx_is_inconclusive_and_resent_only_through_the_pacer() {
    // A 503 with no retry is one call and `Inconclusive(503)`.
    let stand = Stand::new().await;
    stand
        .run_answers(
            503,
            serde_json::json!({"error": {"message": "vendor words"}}),
        )
        .await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    expect_inconclusive(&error, 503);
    assert_eq!(stand.runs().await.len(), 1);
    let text = format!("{error} {error:?}");
    assert!(!text.contains("vendor words"), "{text}");

    // With one resend it is two, and still `Inconclusive(503)`.
    let stand = Stand::with(Opts {
        pace: Pace::new(1000, 1000, Duration::from_secs(60))
            .retrying(RetryPolicy::rate_limited(1, Duration::from_millis(5))),
        ..Opts::default()
    })
    .await;
    stand.run_answers(503, serde_json::json!({})).await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    expect_inconclusive(&error, 503);
    assert_eq!(stand.runs().await.len(), 2);
}

#[tokio::test]
async fn a_504_is_a_cut_call_and_is_never_sent_again() {
    let stand = Stand::with(Opts {
        pace: Pace::new(1000, 1000, Duration::from_secs(60))
            .retrying(RetryPolicy::rate_limited(3, Duration::from_millis(5))),
        ..Opts::default()
    })
    .await;
    stand.run_answers(504, serde_json::json!({})).await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    expect_inconclusive(&error, 504);
    assert_eq!(stand.runs().await.len(), 1);
    // The server's own deadline cut the call: said as a cut, never as an
    // answer of the API's.
    assert_eq!(
        error.to_string(),
        "Google SecOps cut the test rule (HTTP 504 or the client's timeout) on secops-eu, \
         so its count may be incomplete"
    );
}

#[tokio::test]
async fn any_other_status_is_a_refusal_in_fixed_words() {
    let stand = Stand::new().await;
    stand
        .run_answers(
            400,
            serde_json::json!({"error": {"message": "vendor words"}}),
        )
        .await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    match &error {
        ConnectorError::Refused {
            message, detail, ..
        } => {
            assert_eq!(
                message,
                "Google SecOps refused the test rule on secops-eu (HTTP 400)"
            );
            assert_eq!(detail, &None);
        }
        other => panic!("{other:?}"),
    }
}

#[tokio::test]
async fn a_429_is_waited_out_and_sent_again_through_the_pacer() {
    // One call a window: the resend must wait for its own place.
    let window_length = Duration::from_millis(700);
    let stand = Stand::with(Opts {
        pace: Pace::new(1, 1000, window_length)
            .retrying(RetryPolicy::rate_limited(1, Duration::from_millis(5))),
        ..Opts::default()
    })
    .await;
    Mock::given(method("POST"))
        .and(path(RUN))
        .respond_with(ResponseTemplate::new(429).set_body_json(serde_json::json!({})))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand.serve("test_rule_two").await;
    let started = Instant::now();
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts.len(), 2);
    assert_eq!(stand.runs().await.len(), 2);
    assert!(
        started.elapsed() >= Duration::from_millis(650),
        "the resend took its place in the window: {:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn a_429_that_is_not_retried_is_inconclusive_with_its_status() {
    let stand = Stand::new().await;
    stand.run_answers(429, serde_json::json!({})).await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"))
        .await
        .unwrap_err();
    expect_inconclusive(&error, 429);
    assert_eq!(stand.runs().await.len(), 1);
}

// ---- time ----

#[tokio::test]
async fn the_limits_carry_the_request_timeout_the_transport_is_built_from() {
    let stand = Stand::new().await;
    let limits = stand.backtester().limits();
    assert_eq!(limits.request_timeout, REQUEST_TIMEOUT);
    assert!(limits.request_timeout > SERVER_WAIT);
    // A connection built with the executor's read timeout waits that long for
    // an answer, whatever its base timeout was.
    let base = HttpSettings::default();
    assert_eq!(
        opentide_connectors::backtest::exec::read_timeout(&limits, &base),
        REQUEST_TIMEOUT
    );
}

async fn slow_answer(stand: &Stand, delay: Duration) {
    Mock::given(method("POST"))
        .and(path(RUN))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(fixture("test_rule_two").1)
                .set_delay(delay),
        )
        .mount(&stand.server)
        .await;
}

#[tokio::test]
async fn a_tenant_connected_with_the_limits_timeout_waits_for_a_slow_run() {
    // The tenant's own timeout is a second (and its connect timeout a second
    // more), so an answer after 2.8 s is cut; settings raised to the limits'
    // timeout (4 s here) wait for it.
    let mut limits = Stand::new().await.backtester().limits();
    limits.request_timeout = Duration::from_secs(4);
    let base = HttpSettings {
        timeout: Duration::from_secs(1),
        ..HttpSettings::default()
    };
    let raised = opentide_connectors::backtest::exec::read_timeout(&limits, &base);
    assert_eq!(raised, Duration::from_secs(4));
    let stand = Stand::with(Opts {
        settings: base,
        read_timeout: Some(raised),
        ..Opts::default()
    })
    .await;
    slow_answer(&stand, Duration::from_millis(2800)).await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(out.alerts.len(), 2);
}

#[tokio::test]
async fn a_run_that_outlives_the_tenants_timeout_is_cut_and_sent_once() {
    // Without the raised settings the same slow answer is a cut call:
    // `Inconclusive(408)`, never a count, and not sent again.
    let stand = Stand::with(Opts {
        settings: HttpSettings {
            timeout: Duration::from_secs(1),
            ..HttpSettings::default()
        },
        pace: Pace::new(1000, 1000, Duration::from_secs(60))
            .retrying(RetryPolicy::rate_limited(3, Duration::from_millis(5))),
        ..Opts::default()
    })
    .await;
    slow_answer(&stand, Duration::from_millis(2800)).await;
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z"))
        .await
        .unwrap_err();
    expect_inconclusive(&error, 408);
    assert_eq!(stand.runs().await.len(), 1);
}

// ---- pace ----

#[tokio::test]
async fn calls_in_the_same_second_queue_on_the_pacer() {
    // Three calls a window and a window of 900 ms: the fourth of four calls
    // waits for the first to leave the window.
    let stand = Stand::with(Opts {
        pace: Pace::new(3, 1000, Duration::from_millis(900)).retrying(RetryPolicy::none()),
        ..Opts::default()
    })
    .await;
    stand.serve("test_rule_empty").await;
    let started = Instant::now();
    stand
        .native(window("2026-12-01T00:00:00Z", "2027-01-26T00:00:00Z"))
        .await
        .unwrap();
    assert_eq!(stand.runs().await.len(), 4);
    assert!(
        started.elapsed() >= Duration::from_millis(850),
        "the fourth call waited for a place: {:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn a_cancelled_run_stops_waiting_for_a_place() {
    let stand = Stand::with(Opts {
        pace: Pace::new(1, 1000, Duration::from_secs(60)).retrying(RetryPolicy::none()),
        ..Opts::default()
    })
    .await;
    stand.serve("test_rule_empty").await;
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(300)).await;
        cancel.cancel();
    });
    let error = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-15T00:00:01Z"))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Cancelled), "{error:?}");
    assert_eq!(stand.runs().await.len(), 1);
}

#[test]
fn the_default_pace_is_three_calls_a_minute() {
    // The vendor's limit, the pacer's own accessors.
    let pace = Pace::default();
    assert_eq!(pace.runs().limit(), 3);
    assert_eq!(pace.runs().window(), Duration::from_secs(60));
}

// ---- the data-presence count ----

fn filter() -> SourceFilter {
    SourceFilter::new(
        ["metadata.event_type = \"USER_LOGIN\""],
        "metadata.event_type = \"USER_LOGIN\"",
    )
}

fn source_request(filter: SourceFilter) -> SourceRequest {
    SourceRequest {
        origin: opentide_connectors::backtest::SourceOrigin::Query,
        scope: Vec::new(),
        language: LanguageId::Yaral,
        filter,
        span: window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
    }
}

async fn serve_search(stand: &Stand, name: &str) {
    let (status, body) = fixture(name);
    Mock::given(method("GET"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(&stand.server)
        .await;
}

#[tokio::test]
async fn the_source_count_is_a_search_of_the_filter_over_the_span() {
    let stand = Stand::new().await;
    serve_search(&stand, "search_events").await;
    let events = stand
        .backtester()
        .source_events(stand.cx(), &source_request(filter()))
        .await
        .unwrap();
    assert_eq!(events.events, 3);
    assert!(!events.partial);
    let requests = stand.server.received_requests().await.unwrap();
    let call = requests
        .iter()
        .find(|request| request.url.path() == SEARCH)
        .unwrap();
    let query: Vec<(String, String)> = call
        .url
        .query_pairs()
        .map(|(key, value)| (key.into_owned(), value.into_owned()))
        .collect();
    assert_eq!(
        query,
        vec![
            (
                "query".to_owned(),
                "metadata.event_type = \"USER_LOGIN\"".to_owned()
            ),
            ("queryDialect".to_owned(), "YL2".to_owned()),
            (
                "timeRange.startTime".to_owned(),
                "2026-12-01T00:00:00.000Z".to_owned()
            ),
            (
                "timeRange.endTime".to_owned(),
                "2026-12-02T00:00:00.000Z".to_owned()
            ),
            ("limit".to_owned(), "10000".to_owned()),
        ]
    );
    stand.assert_read_only().await;
}

#[tokio::test]
async fn a_source_with_no_events_is_a_zero_and_more_data_is_partial_not_zero() {
    for (name, events, partial) in [
        ("search_empty", 0, false),
        ("search_empty_events", 0, false),
        ("search_more", 1, true),
    ] {
        let stand = Stand::new().await;
        serve_search(&stand, name).await;
        let got = stand
            .backtester()
            .source_events(stand.cx(), &source_request(filter()))
            .await
            .unwrap();
        assert_eq!((got.events, got.partial), (events, partial), "{name}");
    }
}

#[tokio::test]
async fn a_search_answer_that_is_not_an_object_is_unreadable() {
    let stand = Stand::new().await;
    serve_search(&stand, "search_not_object").await;
    let error = stand
        .backtester()
        .source_events(stand.cx(), &source_request(filter()))
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

#[tokio::test]
async fn a_source_that_cannot_be_determined_is_cannot_say_never_zero() {
    for empty in [
        SourceFilter::default(),
        SourceFilter::new(["x"], "  "),
        SourceFilter::new(Vec::<String>::new(), "metadata.event_type = \"A\""),
    ] {
        let stand = Stand::new().await;
        serve_search(&stand, "search_empty").await;
        let error = stand
            .backtester()
            .source_events(stand.cx(), &source_request(empty))
            .await
            .unwrap_err();
        expect_inconclusive(&error, 200);
        assert_eq!(stand.received().await, Vec::<String>::new());
    }
}

#[tokio::test]
async fn a_search_that_fails_says_the_class_and_the_status_only() {
    for (status, class) in [
        (401_u16, "authentication"),
        (403, "authentication"),
        (400, "refused"),
        (503, "inconclusive"),
    ] {
        let stand = Stand::new().await;
        Mock::given(method("GET"))
            .and(path(SEARCH))
            .respond_with(
                ResponseTemplate::new(status)
                    .set_body_json(serde_json::json!({"error": {"message": "vendor words"}})),
            )
            .mount(&stand.server)
            .await;
        let error = stand
            .backtester()
            .source_events(stand.cx(), &source_request(filter()))
            .await
            .unwrap_err();
        let got = match &error {
            ConnectorError::Authentication { .. } => "authentication",
            ConnectorError::Refused { .. } => "refused",
            ConnectorError::Inconclusive { .. } => "inconclusive",
            other => panic!("{other:?}"),
        };
        assert_eq!(got, class, "HTTP {status}");
        let text = format!("{error} {error:?}");
        assert!(!text.contains("vendor words"), "{text}");
    }
}

#[tokio::test]
async fn a_search_429_is_resent_through_its_own_pacer() {
    let window_length = Duration::from_millis(700);
    let stand = Stand::with(Opts {
        pace: Pace::new(1000, 1, window_length)
            .retrying(RetryPolicy::rate_limited(1, Duration::from_millis(5))),
        ..Opts::default()
    })
    .await;
    Mock::given(method("GET"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(429).set_body_json(serde_json::json!({})))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    serve_search(&stand, "search_events").await;
    let started = Instant::now();
    let got = stand
        .backtester()
        .source_events(stand.cx(), &source_request(filter()))
        .await
        .unwrap();
    assert_eq!(got.events, 3);
    assert!(
        started.elapsed() >= Duration::from_millis(650),
        "{:?}",
        started.elapsed()
    );
}

#[tokio::test]
async fn every_connector_shares_the_one_pace_unless_it_is_given_its_own() {
    assert!(Arc::ptr_eq(&Pace::shared(), &Pace::shared()));
    assert_eq!(Pace::shared().runs().limit(), 3);
}

// ---- a match across a boundary ----

const MATCH_5M: &str = "rule r {\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\"\n  match:\n    $e.principal.hostname over 5m\n  condition:\n    #e > 3\n}\n";
const MATCH_NO_WINDOW: &str = "rule r {\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\"\n  match:\n    $e.principal.hostname\n  condition:\n    #e > 3\n}\n";

#[tokio::test]
async fn a_call_that_continues_another_asks_for_the_match_window_before_its_own() {
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    stand
        .native_text(
            MATCH_5M,
            window("2026-12-01T00:00:00Z", "2026-12-15T00:00:01Z"),
            0,
        )
        .await
        .unwrap();
    assert_eq!(
        starts(&stand.runs().await),
        vec![
            (
                "2026-12-01T00:00:00.000Z".to_owned(),
                "2026-12-15T00:00:00.000Z".to_owned()
            ),
            // Five minutes before the part it keeps.
            (
                "2026-12-14T23:55:00.000Z".to_owned(),
                "2026-12-15T00:00:01.000Z".to_owned()
            ),
        ]
    );
}

#[tokio::test]
async fn a_match_whose_events_straddle_a_boundary_is_counted_once() {
    let stand = Stand::new().await;
    // The first call sees what is before the boundary (and one past it, which
    // is the second's); the second, asked from five minutes earlier, sees the
    // match whole: its detection at the boundary, and the one the first call
    // kept again (before its own start, dropped), and one at the window's end.
    Mock::given(method("POST"))
        .and(path(RUN))
        .and(body_partial_json(serde_json::json!({
            "timeRange": {"startTime": "2026-12-01T00:00:00.000Z"}
        })))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!([{
                "detections": [
                    {"id": "x1", "detectionTime": "2026-12-14T23:59:00Z"},
                    {"id": "x2", "detectionTime": "2026-12-15T00:00:00Z"},
                ],
                "progressPercent": 100,
            }])),
        )
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(RUN))
        .and(body_partial_json(serde_json::json!({
            "timeRange": {"startTime": "2026-12-14T23:55:00.000Z"}
        })))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!([{
                "detections": [
                    {"id": "x1", "detectionTime": "2026-12-14T23:59:00Z"},
                    {"id": "y1", "detectionTime": "2026-12-15T00:00:00Z"},
                    {"id": "y2", "detectionTime": "2026-12-15T00:00:01Z"},
                ],
                "progressPercent": 100,
            }])),
        )
        .mount(&stand.server)
        .await;
    let out = stand
        .native_text(
            MATCH_5M,
            window("2026-12-01T00:00:00Z", "2026-12-15T00:00:01Z"),
            0,
        )
        .await
        .unwrap();
    assert_eq!(
        out.alerts,
        vec![alert("2026-12-14T23:59:00Z"), alert("2026-12-15T00:00:00Z")]
    );
    assert!(!out.truncated);
}

#[tokio::test]
async fn a_request_that_continues_another_also_asks_from_before_its_start() {
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native_text(
            MATCH_5M,
            window("2026-12-15T00:00:00Z", "2026-12-16T00:00:00Z"),
            1,
        )
        .await
        .unwrap();
    assert_eq!(
        starts(&stand.runs().await),
        vec![(
            "2026-12-14T23:55:00.000Z".to_owned(),
            "2026-12-16T00:00:00.000Z".to_owned()
        )]
    );
    assert!(!out.truncated);
}

#[tokio::test]
async fn a_match_window_that_cannot_be_read_makes_a_count_with_a_boundary_a_lower_bound() {
    // Two calls and no way to say how far a match reaches: no overlap, and the
    // count is a lower bound.
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native_text(
            MATCH_NO_WINDOW,
            window("2026-12-01T00:00:00Z", "2026-12-15T00:00:01Z"),
            0,
        )
        .await
        .unwrap();
    assert!(out.truncated);
    assert_eq!(
        starts(&stand.runs().await)[1],
        (
            "2026-12-15T00:00:00.000Z".to_owned(),
            "2026-12-15T00:00:01.000Z".to_owned()
        )
    );
    // No boundary, nothing lost: one call is complete.
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native_text(
            MATCH_NO_WINDOW,
            window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            0,
        )
        .await
        .unwrap();
    assert!(!out.truncated);
    // A rule with no `match` section needs no overlap: not a lower bound.
    let stand = Stand::new().await;
    stand.serve("test_rule_empty").await;
    let out = stand
        .native(window("2026-12-01T00:00:00Z", "2026-12-15T00:00:01Z"))
        .await
        .unwrap();
    assert!(!out.truncated);
}

// ---- the count of sources ----

async fn serve_search_body(stand: &Stand, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(200).set_body_json(body))
        .mount(&stand.server)
        .await;
}

async fn events_of(stand: &Stand) -> Result<(u64, bool), ConnectorError> {
    stand
        .backtester()
        .source_events(stand.cx(), &source_request(filter()))
        .await
        .map(|found| (found.events, found.partial))
}

fn events(n: usize) -> serde_json::Value {
    serde_json::Value::Array((0..n).map(|_| serde_json::json!({"udm": {}})).collect())
}

#[tokio::test]
async fn an_events_member_is_a_list_or_an_object_holding_one_and_nothing_else() {
    for (body, expected) in [
        (serde_json::json!({"events": [{}, {}]}), Some((2, false))),
        (
            serde_json::json!({"events": {"events": [{}, {}, {}]}}),
            Some((3, false)),
        ),
        (serde_json::json!({"events": {}}), Some((0, false))),
        (serde_json::json!({"events": null}), Some((0, false))),
        (serde_json::json!({}), Some((0, false))),
        (serde_json::json!({"events": "many"}), None),
        (serde_json::json!({"events": 5}), None),
        (serde_json::json!({"events": true}), None),
        (serde_json::json!({"events": {"events": "many"}}), None),
    ] {
        let stand = Stand::new().await;
        serve_search_body(&stand, body.clone()).await;
        match (events_of(&stand).await, expected) {
            (Ok(got), Some(want)) => assert_eq!(got, want, "{body}"),
            (Err(ConnectorError::Refused { .. }), None) => {}
            (other, _) => panic!("{body}: {other:?}"),
        }
    }
}

#[tokio::test]
async fn a_search_at_the_limit_is_capped_and_one_below_it_is_complete() {
    for (n, partial) in [(9_999, false), (10_000, true)] {
        let stand = Stand::new().await;
        serve_search_body(&stand, serde_json::json!({"events": events(n)})).await;
        assert_eq!(events_of(&stand).await.unwrap(), (n as u64, partial), "{n}");
    }
}

#[tokio::test]
async fn more_results_by_either_flag_is_partial() {
    for body in [
        serde_json::json!({"events": [{}], "moreDataAvailable": true}),
        serde_json::json!({"events": [{}], "stats": {"tooManyResults": true}}),
    ] {
        let stand = Stand::new().await;
        serve_search_body(&stand, body.clone()).await;
        assert_eq!(events_of(&stand).await.unwrap(), (1, true), "{body}");
    }
    let stand = Stand::new().await;
    serve_search_body(
        &stand,
        serde_json::json!({"events": [{}], "moreDataAvailable": false, "stats": {"tooManyResults": false}}),
    )
    .await;
    assert_eq!(events_of(&stand).await.unwrap(), (1, false));
}

#[tokio::test]
async fn the_sources_are_counted_each_and_summed() {
    let stand = Stand::new().await;
    for (query, n) in [
        ("metadata.event_type = \"A\"", 2),
        ("metadata.log_type = \"B\"", 3),
    ] {
        Mock::given(method("GET"))
            .and(path(SEARCH))
            .and(query_param("query", query))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"events": events(n)})),
            )
            .mount(&stand.server)
            .await;
    }
    let got = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(SourceFilter::new(
                ["metadata.event_type = \"A\"", "metadata.log_type = \"B\""],
                "(metadata.event_type = \"A\") or (metadata.log_type = \"B\")",
            )),
        )
        .await
        .unwrap();
    assert_eq!((got.events, got.partial), (5, false));
    assert_eq!(stand.received().await.len(), 2);
}

#[tokio::test]
async fn one_capped_source_makes_the_sum_partial_and_a_blank_source_is_cannot_say() {
    let stand = Stand::new().await;
    Mock::given(method("GET"))
        .and(path(SEARCH))
        .and(query_param("query", "metadata.event_type = \"A\""))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(serde_json::json!({"events": [{}], "moreDataAvailable": true})),
        )
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path(SEARCH))
        .and(query_param("query", "metadata.log_type = \"B\""))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
        .mount(&stand.server)
        .await;
    let got = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(SourceFilter::new(
                ["metadata.event_type = \"A\"", "metadata.log_type = \"B\""],
                "x",
            )),
        )
        .await
        .unwrap();
    assert_eq!((got.events, got.partial), (1, true));
    let error = stand
        .backtester()
        .source_events(
            stand.cx(),
            &source_request(SourceFilter::new(["metadata.event_type = \"A\"", " "], "x")),
        )
        .await
        .unwrap_err();
    expect_inconclusive(&error, 200);
}
