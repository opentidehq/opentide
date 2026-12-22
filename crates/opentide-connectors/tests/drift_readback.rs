//! `opentide drift`'s real read-backs against a stand-in tenant (wiremock):
//! Datadog's disablement, an anomaly rule and a third-party rule, and
//! Elastic's replace, each read as the connector reads it and compared by its
//! deploy's own unchanged check. The bodies are the parity fixtures
//! (`tests/fixtures/drift/`), so the two tests hold one set of data.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::time::Duration;

use opentide_compile::Json;
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, Expect, TenantContext,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::{
    Environment, HttpClient, Platform, Tenant, carbon_black, datadog, elastic, graylog, harfanglab,
};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

fn fixture(platform: &str, name: &str) -> Json {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift")
        .join(platform)
        .join(format!("{name}.json"));
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

fn as_value(json: &Json) -> serde_json::Value {
    serde_json::to_value(json).unwrap()
}

/// A stand-in tenant and what a call needs.
struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Stand {
    async fn carbon_black() -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nurl = \"{}\"\norg_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\n\
             watchlist = \"opentide\"\n",
            server.uri()
        );
        let env = Environment::default().with("CBC_TOKEN", "cbc-token");
        Self::at(
            server,
            "carbon_black_cloud",
            "cbc-soc",
            &setup,
            &env,
            &carbon_black::http_settings(Duration::from_secs(30)),
        )
    }

    async fn harfanglab() -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nurl = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
             source_id = \"src-0001\"\n",
            server.uri()
        );
        let env = Environment::default().with("HARFANGLAB_API_TOKEN", "hl-token");
        Self::at(
            server,
            "harfanglab",
            "hl-soc",
            &setup,
            &env,
            &harfanglab::http_defaults(),
        )
    }

    async fn datadog() -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
             app_key = \"$DD_APP_KEY\"\napi_url = \"{}/\"\n",
            server.uri()
        );
        let env = Environment::default()
            .with("DD_API_KEY", "api-key")
            .with("DD_APP_KEY", "app-key");
        Self::at(
            server,
            "datadog",
            "datadog-eu",
            &setup,
            &env,
            &datadog::http_defaults(),
        )
    }

    async fn elastic() -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nurl = \"{0}\"\nelasticsearch_url = \"{0}\"\n\
             api_key = \"$ELASTIC_API_KEY\"\nindex = [\"logs-*\"]\n",
            server.uri()
        );
        let env = Environment::default().with("ELASTIC_API_KEY", "elastic-key");
        Self::at(
            server,
            "elastic",
            "elastic-soc",
            &setup,
            &env,
            &elastic::http_settings(Duration::from_secs(30)),
        )
    }

    async fn graylog() -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nurl = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n",
            server.uri()
        );
        let env = Environment::default().with("GRAYLOG_TOKEN", "graylog-token");
        Self::at(
            server,
            "graylog",
            "graylog-prod",
            &setup,
            &env,
            &graylog::http_defaults(),
        )
    }

    fn at(
        server: MockServer,
        platform: &str,
        name: &str,
        setup: &str,
        env: &Environment,
        settings: &opentide_connectors::HttpSettings,
    ) -> Self {
        let setup: opentide_core::json::Object = toml::from_str(setup).unwrap();
        let tenant =
            Tenant::from_setup(platform, name, &setup, env, Resolve::Required, settings).unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, env, None).unwrap();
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

    /// Reads the rule through `platform`'s auditor.
    async fn audit(
        &self,
        platform: &dyn Platform,
        request: &AuditRequest,
    ) -> Result<Audit, AuditError> {
        let auditor: &dyn Auditor = platform.auditor().unwrap();
        auditor.audit(self.cx(), request).await
    }

    /// Every request the tenant took, as `METHOD path`.
    async fn received(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    }
}

const DATADOG_RULE: &str = "/api/v2/security_monitoring/rules/abc-123";

fn request(body: Json, expect: Expect, disabled: bool) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: "abc-123".into(),
        expect,
        disabled,
        body,
        compiled: None,
    }
}

async fn datadog_holds(stand: &Stand, status: u16, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path(DATADOG_RULE))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(&stand.server)
        .await;
}

fn changed(path: &str, expected: Json, observed: Json) -> Json {
    serde_json::from_value(serde_json::json!({
        "path": path, "kind": "changed",
        "expected": as_value(&expected), "observed": as_value(&observed)}))
    .unwrap()
}

fn four(audit: &Audit) -> Vec<Json> {
    audit
        .differences
        .iter()
        .map(|difference| {
            let json = difference.to_json();
            serde_json::from_value(serde_json::json!({
                "path": as_value(json.get("path").unwrap()),
                "kind": as_value(json.get("kind").unwrap()),
                "expected": as_value(json.get("expected").unwrap()),
                "observed": as_value(json.get("observed").unwrap())}))
            .unwrap()
        })
        .collect()
}

// ------------------------------------------------------------------ Datadog

/// A DISABLEMENT sends `{isEnabled: false, version}`: the deploy sends nothing
/// to a rule that is off, whatever else it holds, so the rule is in sync. The
/// first prototype compared the body under the whole profile and reported
/// every disabled rule as drifted, every night.
#[tokio::test]
async fn a_disabled_datadog_rule_is_in_sync_whatever_else_it_holds() {
    let stand = Stand::datadog().await;
    datadog_holds(
        &stand,
        200,
        as_value(&fixture("datadog", "held/disablement_of_an_edited_rule")),
    )
    .await;
    let audit = stand
        .audit(
            &datadog::Datadog::new(),
            &request(
                fixture("datadog", "compiled/disable"),
                Expect::Present,
                true,
            ),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    assert_eq!(audit.differences, Vec::new());
    // The read-back is one GET of the rule.
    assert_eq!(stand.received().await, [format!("GET {DATADOG_RULE}")]);
}

#[tokio::test]
async fn a_disabled_datadog_rule_found_enabled_differs_by_isenabled_alone() {
    let stand = Stand::datadog().await;
    datadog_holds(
        &stand,
        200,
        as_value(&fixture("datadog", "held/as_datadog_answers")),
    )
    .await;
    let audit = stand
        .audit(
            &datadog::Datadog::new(),
            &request(
                fixture("datadog", "compiled/disable"),
                Expect::Present,
                true,
            ),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(
        four(&audit),
        [changed("isEnabled", Json::Bool(false), Json::Bool(true))]
    );
}

/// Datadog stores an `evaluationWindow` of 1800 on every anomaly rule it
/// creates, whatever was sent (#3409); the deploy does not compare it, so
/// neither does drift.
#[tokio::test]
async fn an_anomaly_rule_with_datadogs_window_is_in_sync_and_an_option_change_is_not() {
    let compiled = fixture("datadog", "compiled/anomaly");
    let stand = Stand::datadog().await;
    datadog_holds(
        &stand,
        200,
        as_value(&fixture("datadog", "held/anomaly_with_datadogs_window")),
    )
    .await;
    let audit = stand
        .audit(
            &datadog::Datadog::new(),
            &request(compiled.clone(), Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    assert_eq!(audit.differences, Vec::new());

    let other = Stand::datadog().await;
    datadog_holds(
        &other,
        200,
        as_value(&fixture("datadog", "held/anomaly_option_changed")),
    )
    .await;
    let audit = other
        .audit(
            &datadog::Datadog::new(),
            &request(compiled, Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(
        four(&audit),
        [changed(
            "options.anomalyDetectionOptions.detectionTolerance",
            Json::Int(5),
            Json::Int(3)
        )]
    );
}

/// A third-party rule's `queries` and `cases` are Datadog's, derived from its
/// `thirdPartyCases`: the deploy does not compare them, so neither does drift.
#[tokio::test]
async fn a_third_party_rule_is_compared_by_its_own_cases_only() {
    let compiled = fixture("datadog", "compiled/third-party");
    let stand = Stand::datadog().await;
    datadog_holds(
        &stand,
        200,
        as_value(&fixture(
            "datadog",
            "held/third_party_with_datadogs_queries",
        )),
    )
    .await;
    let audit = stand
        .audit(
            &datadog::Datadog::new(),
            &request(compiled.clone(), Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    assert_eq!(audit.differences, Vec::new());

    let other = Stand::datadog().await;
    datadog_holds(
        &other,
        200,
        as_value(&fixture("datadog", "held/third_party_cases_changed")),
    )
    .await;
    let audit = other
        .audit(
            &datadog::Datadog::new(),
            &request(compiled, Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(
        four(&audit),
        [changed(
            "thirdPartyCases[0].status",
            Json::Str("low".into()),
            Json::Str("high".into())
        )]
    );
}

/// A message carries notification handles: a report says only that it changed.
#[tokio::test]
async fn a_changed_datadog_message_is_never_printed() {
    let stand = Stand::datadog().await;
    let mut held = as_value(&fixture("datadog", "held/as_datadog_answers"));
    held["message"] = "page @pagerduty-secret-service and @someone@example.com".into();
    datadog_holds(&stand, 200, held).await;
    let audit = stand
        .audit(
            &datadog::Datadog::new(),
            &request(fixture("datadog", "compiled"), Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(
        four(&audit),
        [changed(
            "message",
            Json::Str("<redacted>".into()),
            Json::Str("<redacted>".into())
        )]
    );
}

/// What the org's rule list answers (one page, the whole list): the rules,
/// by id, and their number as the listing's total.
async fn datadog_lists(stand: &Stand, status: u16, ids: &[&str]) {
    let data: Vec<_> = ids
        .iter()
        .map(|id| serde_json::json!({"id": id, "name": "n", "tags": []}))
        .collect();
    let total = data.len();
    Mock::given(method("GET"))
        .and(path("/api/v2/security_monitoring/rules"))
        .respond_with(ResponseTemplate::new(status).set_body_json(
            serde_json::json!({"data": data, "meta": {"page": {"total_count": total}}}),
        ))
        .mount(&stand.server)
        .await;
}

async fn datadog_audit(
    stand: &Stand,
    platform: &datadog::Datadog,
    expect: Expect,
    disabled: bool,
) -> Result<Audit, AuditError> {
    let compiled = match (expect, disabled) {
        (Expect::Absent, _) => Json::Null,
        (_, true) => fixture("datadog", "compiled/disable"),
        _ => fixture("datadog", "compiled"),
    };
    stand
        .audit(platform, &request(compiled, expect, disabled))
        .await
}

#[tokio::test]
async fn a_datadog_rule_the_answer_says_is_deleted_is_gone() {
    let deleted = serde_json::json!({"id": "abc-123", "isDeleted": true});
    let stand = Stand::datadog().await;
    datadog_holds(&stand, 200, deleted.clone()).await;
    let platform = datadog::Datadog::new();
    for (expect, disabled, state) in [
        (Expect::Present, false, AuditState::Missing),
        // A DELETION that finds it gone is in sync.
        (Expect::Absent, false, AuditState::InSync),
        // Datadog's disable creates nothing for a rule it does not find.
        (Expect::Present, true, AuditState::InSync),
    ] {
        let audit = datadog_audit(&stand, &platform, expect, disabled)
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{expect:?} {disabled}");
    }
    // A live rule is lingering under a DELETION.
    let kept = Stand::datadog().await;
    datadog_holds(
        &kept,
        200,
        as_value(&fixture("datadog", "held/as_datadog_answers")),
    )
    .await;
    let audit = datadog_audit(&kept, &platform, Expect::Absent, false)
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Lingering);
}

/// Datadog's `404` body does not name the rule, so the org's rules are
/// listed: a rule the complete list lacks is gone (`missing`, `in_sync` when
/// expected disabled or deleted), whatever the `404` says.
#[tokio::test]
async fn a_datadog_404_is_a_missing_rule_when_the_complete_list_lacks_it() {
    for body in [
        serde_json::json!({"errors": ["Not Found"]}),
        serde_json::json!({"errors": ["rule other-id not found"]}),
    ] {
        let stand = Stand::datadog().await;
        datadog_holds(&stand, 404, body).await;
        datadog_lists(&stand, 200, &["other-1", "other-2"]).await;
        let platform = datadog::Datadog::new();
        for (expect, disabled, state) in [
            (Expect::Present, false, AuditState::Missing),
            (Expect::Absent, false, AuditState::InSync),
            (Expect::Present, true, AuditState::InSync),
        ] {
            let audit = datadog_audit(&stand, &platform, expect, disabled)
                .await
                .unwrap();
            assert_eq!(audit.state, state, "{expect:?} {disabled}");
        }
    }
}

/// A `404` the list does not explain, or cannot be checked against, is the
/// route's: `not_reached` for the tenant, and no rule expected gone or
/// disabled is in sync on it.
#[tokio::test]
async fn a_datadog_404_the_list_does_not_confirm_is_the_tenants_route() {
    // (list status, ids it holds): the list holds the rule, or fails.
    for (status, ids) in [
        (200, vec!["abc-123"]),
        (403, vec![]),
        (500, vec![]),
        (400, vec![]),
        (404, vec![]),
    ] {
        let stand = Stand::datadog().await;
        datadog_holds(&stand, 404, serde_json::json!({"errors": ["Not Found"]})).await;
        datadog_lists(&stand, status, &ids).await;
        let platform = datadog::Datadog::new();
        for (expect, disabled) in [
            (Expect::Present, false),
            (Expect::Present, true),
            (Expect::Absent, false),
        ] {
            let error = datadog_audit(&stand, &platform, expect, disabled)
                .await
                .unwrap_err();
            assert!(
                error.stops_the_tenant(),
                "{status} {ids:?}: {}",
                error.reason()
            );
        }
    }
    // The 404's route case: the list answered with the rule, so it names a
    // route the rule is in.
    let stand = Stand::datadog().await;
    datadog_holds(&stand, 404, serde_json::json!({})).await;
    datadog_lists(&stand, 200, &["abc-123"]).await;
    let error = datadog_audit(&stand, &datadog::Datadog::new(), Expect::Present, false)
        .await
        .unwrap_err();
    assert_eq!(error.class, AuditFailure::Route);
    assert_eq!(error.reason(), "tenant route not found (HTTP 404)");
}

/// One tenant is listed once per run, for every rule, and `begin_run` makes
/// the next run list again.
#[tokio::test]
async fn a_datadog_run_lists_the_org_once_and_begin_run_forgets_it() {
    let stand = Stand::datadog().await;
    datadog_holds(&stand, 404, serde_json::json!({"errors": ["Not Found"]})).await;
    datadog_lists(&stand, 200, &["other"]).await;
    let platform = datadog::Datadog::new();
    let listings = || async {
        stand
            .received()
            .await
            .iter()
            .filter(|call| *call == "GET /api/v2/security_monitoring/rules")
            .count()
    };
    for _ in 0..3 {
        let audit = datadog_audit(&stand, &platform, Expect::Present, false)
            .await
            .unwrap();
        assert_eq!(audit.state, AuditState::Missing);
    }
    assert_eq!(listings().await, 1);
    platform.auditor().unwrap().begin_run();
    datadog_audit(&stand, &platform, Expect::Present, false)
        .await
        .unwrap();
    assert_eq!(listings().await, 2);
}

/// The verdict of an absent rule: expected disabled, Datadog's disable
/// creates nothing for it, so it is in sync; expected enabled, it is missing.
#[test]
fn a_datadog_rule_expected_disabled_that_is_absent_is_in_sync() {
    let disabled = datadog::audit_held(
        &request(
            fixture("datadog", "compiled/disable"),
            Expect::Present,
            true,
        ),
        None,
    );
    assert_eq!(disabled.state, AuditState::InSync);
    assert!(disabled.differences.is_empty());
    let enabled = datadog::audit_held(
        &request(fixture("datadog", "compiled"), Expect::Present, false),
        None,
    );
    assert_eq!(enabled.state, AuditState::Missing);
}

/// A failed read is an error class and a status: the vendor's text never
/// reaches the report.
#[tokio::test]
async fn a_failed_datadog_read_is_its_class_and_status_never_the_vendors_text() {
    for (status, reason) in [
        (403, "credentials refused (HTTP 403)"),
        (500, "tenant unavailable (HTTP 500)"),
        (400, "refused (HTTP 400)"),
    ] {
        let stand = Stand::datadog().await;
        datadog_holds(
            &stand,
            status,
            serde_json::json!({"errors": ["subscription 00000000-aaaa leaked SECRET-CANARY"]}),
        )
        .await;
        let error = stand
            .audit(
                &datadog::Datadog::new(),
                &request(fixture("datadog", "compiled"), Expect::Present, false),
            )
            .await
            .unwrap_err();
        assert_eq!(error.reason(), reason, "{status}");
        assert!(!error.reason().contains("CANARY"));
    }
}

// ------------------------------------------------------------------ Elastic

/// What Kibana answers for a rule that does not exist.
fn not_found() -> serde_json::Value {
    serde_json::json!({"message": "rule_id: \"r1\" not found", "status_code": 404})
}

const ELASTIC_RULES: &str = "/api/detection_engine/rules";

async fn kibana_holds(stand: &Stand, status: u16, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path(ELASTIC_RULES))
        .and(query_param("rule_id", "r1"))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(&stand.server)
        .await;
}

fn elastic_request(expect: Expect, disabled: bool, variant: Option<&str>) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: "r1".into(),
        expect,
        disabled,
        body: match variant {
            Some(variant) => fixture("elastic", &format!("compiled/{variant}")),
            None => fixture("elastic", "compiled"),
        },
        compiled: None,
    }
}

/// A replace keeps what the tenant holds of `actions`, `exceptions_list` and
/// the other preserved fields before it compares ([`elastic::replaced`]): a
/// rule whose actions were added in Kibana is in sync, as the deploy finds it.
/// A `max_signals` Kibana left out is not: the deploy sends it.
#[tokio::test]
async fn a_kibana_rule_is_compared_as_a_replace_would_leave_it() {
    let stand = Stand::elastic().await;
    kibana_holds(
        &stand,
        200,
        as_value(&fixture("elastic", "held/actions_kept_by_a_replace")),
    )
    .await;
    let audit = stand
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Present, false, None),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    assert_eq!(audit.differences, Vec::new());
    assert_eq!(
        stand.received().await,
        [format!("GET {ELASTIC_RULES}")],
        "one lookup, nothing written"
    );

    let other = Stand::elastic().await;
    kibana_holds(
        &other,
        200,
        as_value(&fixture("elastic", "held/max_signals_missing")),
    )
    .await;
    let audit = other
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Present, false, None),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(
        four(&audit),
        [serde_json::from_value(serde_json::json!({
            "path": "max_signals", "kind": "missing", "expected": 100, "observed": null}))
        .unwrap()]
    );
}

/// A DISABLEMENT expects `enabled: false`, which the status gives and the
/// compiled payload does not hold.
#[tokio::test]
async fn a_disabled_kibana_rule_expects_enabled_false() {
    let stand = Stand::elastic().await;
    kibana_holds(
        &stand,
        200,
        as_value(&fixture("elastic", "held/disabled_rule_as_kibana_answers")),
    )
    .await;
    let audit = stand
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Present, true, None),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    let other = Stand::elastic().await;
    kibana_holds(
        &other,
        200,
        as_value(&fixture("elastic", "held/as_kibana_answers")),
    )
    .await;
    let audit = other
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Present, true, None),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(
        four(&audit),
        [changed("enabled", Json::Bool(false), Json::Bool(true))]
    );
}

/// What an action or a response action carries is the tenant's.
#[tokio::test]
async fn a_changed_response_action_is_never_printed() {
    let stand = Stand::elastic().await;
    kibana_holds(
        &stand,
        200,
        as_value(&fixture("elastic", "held/response_action_params_changed")),
    )
    .await;
    let audit = stand
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Present, false, Some("with-response-action")),
        )
        .await
        .unwrap();
    assert_eq!(
        four(&audit),
        [changed(
            "response_actions[0].params.command",
            Json::Str("<redacted>".into()),
            Json::Str("<redacted>".into())
        )]
    );
}

#[tokio::test]
async fn an_absent_or_refused_kibana_lookup_is_missing_lingering_or_a_fixed_reason() {
    let stand = Stand::elastic().await;
    kibana_holds(&stand, 404, not_found()).await;
    let audit = stand
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Present, false, None),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Missing);
    let audit = stand
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Absent, false, None),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);

    for (status, class, reason) in [
        (
            401,
            AuditFailure::Authentication,
            "credentials refused (HTTP 401)",
        ),
        (
            403,
            AuditFailure::Authentication,
            "credentials refused (HTTP 403)",
        ),
        (
            503,
            AuditFailure::Unavailable,
            "tenant unavailable (HTTP 503)",
        ),
        (
            500,
            AuditFailure::Unavailable,
            "tenant unavailable (HTTP 500)",
        ),
        (418, AuditFailure::Refused, "refused (HTTP 418)"),
    ] {
        let stand = Stand::elastic().await;
        kibana_holds(
            &stand,
            status,
            serde_json::json!({"message": "space soc of user elastic leaked SECRET-CANARY"}),
        )
        .await;
        let error = stand
            .audit(
                &elastic::Elastic,
                &elastic_request(Expect::Present, false, None),
            )
            .await
            .unwrap_err();
        assert_eq!(error.class, class, "{status}");
        assert_eq!(error.reason(), reason, "{status}");
        assert!(!error.reason().contains("CANARY"));
    }
}

/// The tenant answered 200 with something that is not JSON.
#[tokio::test]
async fn a_kibana_answer_that_is_not_json_is_unreadable() {
    let stand = Stand::elastic().await;
    Mock::given(method("GET"))
        .and(path(ELASTIC_RULES))
        .respond_with(ResponseTemplate::new(200).set_body_string("<html>sign in</html>"))
        .mount(&stand.server)
        .await;
    let error = stand
        .audit(
            &elastic::Elastic,
            &elastic_request(Expect::Present, false, None),
        )
        .await
        .unwrap_err();
    assert_eq!(error.reason(), "answer not readable");
}

// ----------------------------------------------------------- tenant-chosen ids

/// A remote id is one segment of the request's path: `/`, `?`, `#` and `\` in
/// it are percent-encoded, as the deploy writes them, and `..` is refused
/// before a request is made.
#[tokio::test]
async fn a_remote_id_is_one_encoded_segment_of_a_datadog_read() {
    for id in ["a/b?c#d", "a/../b", "x\\y%2F"] {
        let stand = Stand::datadog().await;
        // The org's list (the `404`'s proof) is mounted first, so it wins.
        datadog_lists(&stand, 200, &[]).await;
        Mock::given(method("GET"))
            .respond_with(ResponseTemplate::new(404))
            .mount(&stand.server)
            .await;
        let mut asked = request(fixture("datadog", "compiled"), Expect::Present, false);
        asked.rule_id = id.into();
        let audit = stand.audit(&datadog::Datadog::new(), &asked).await.unwrap();
        assert_eq!(audit.state, AuditState::Missing);
        let received = stand.server.received_requests().await.unwrap();
        assert_eq!(received.len(), 2, "{id}");
        let raw = received[0].url.path();
        let segment = raw
            .strip_prefix("/api/v2/security_monitoring/rules/")
            .unwrap();
        assert!(!segment.contains('/') && !segment.contains('?'), "{raw}");
        assert_eq!(
            percent_encoding::percent_decode_str(segment)
                .decode_utf8()
                .unwrap(),
            id
        );
        assert_eq!(received[0].url.query(), None, "{id}");
    }
    for id in ["..", ".", ""] {
        let stand = Stand::datadog().await;
        let mut asked = request(fixture("datadog", "compiled"), Expect::Present, false);
        asked.rule_id = id.into();
        let error = stand
            .audit(&datadog::Datadog::new(), &asked)
            .await
            .unwrap_err();
        assert_eq!(error.reason(), "refused", "{id:?}");
        assert_eq!(stand.received().await, Vec::<String>::new(), "{id:?}");
    }
}

/// Kibana is asked by the `rule_id` query parameter, form-encoded: the id
/// never reaches the path.
#[tokio::test]
async fn a_remote_id_is_one_encoded_value_of_an_elastic_read() {
    for id in ["a/b?c#d", "a/../b", ".."] {
        let stand = Stand::elastic().await;
        Mock::given(method("GET"))
            .respond_with(ResponseTemplate::new(404).set_body_json(not_found()))
            .mount(&stand.server)
            .await;
        let mut asked = elastic_request(Expect::Present, false, None);
        asked.rule_id = id.into();
        let audit = stand.audit(&elastic::Elastic, &asked).await.unwrap();
        assert_eq!(audit.state, AuditState::Missing, "{id}");
        let received = stand.server.received_requests().await.unwrap();
        assert_eq!(received.len(), 1, "{id}");
        assert_eq!(received[0].url.path(), ELASTIC_RULES, "{id}");
        let pairs: Vec<(String, String)> = received[0]
            .url
            .query_pairs()
            .map(|(k, v)| (k.into_owned(), v.into_owned()))
            .collect();
        assert_eq!(pairs, [("rule_id".to_owned(), id.to_owned())], "{id}");
    }
}

/// A `404` that is not Kibana's "rule not found" (a space that does not exist,
/// a wrong address) would make every rule of the tenant `missing`: it is the
/// route's, and stops the tenant.
#[tokio::test]
async fn a_kibana_404_that_is_not_a_missing_rule_is_the_tenants_route() {
    for body in [
        serde_json::json!({"statusCode": 404, "error": "Not Found", "message": "Saved object [space/soc] not found"}),
        serde_json::json!({"message": "Not Found"}),
        serde_json::json!({"status_code": 404, "message": "another thing"}),
    ] {
        let stand = Stand::elastic().await;
        kibana_holds(&stand, 404, body.clone()).await;
        let error = stand
            .audit(
                &elastic::Elastic,
                &elastic_request(Expect::Present, false, None),
            )
            .await
            .unwrap_err();
        assert_eq!(error.class, AuditFailure::Route, "{body}");
        assert_eq!(error.reason(), "tenant route not found (HTTP 404)");
        assert!(error.stops_the_tenant());
    }
}

// ------------------------------------------------------------------ Graylog

const GRAYLOG_ID: &str = "65f1c0de2a3b4c5d6e7f8091";
const GRAYLOG_RULE: &str = "/api/events/definitions/65f1c0de2a3b4c5d6e7f8091";

fn graylog_request(expect: Expect, disabled: bool) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: GRAYLOG_ID.into(),
        expect,
        disabled,
        body: fixture("graylog", "compiled"),
        compiled: None,
    }
}

async fn graylog_answers(stand: &Stand, status: u16, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path(GRAYLOG_RULE))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(&stand.server)
        .await;
}

/// What Graylog answers for a definition it does not have (`EventDefinitionsResource.get`
/// throws `NotFoundException("Event definition <id> doesn't exist")`).
fn graylog_gone() -> serde_json::Value {
    serde_json::json!({
        "type": "ApiError",
        "message": format!("Event definition <{GRAYLOG_ID}> doesn't exist")
    })
}

#[tokio::test]
async fn a_graylog_definition_held_as_deployed_is_in_sync_by_one_get() {
    let stand = Stand::graylog().await;
    graylog_answers(
        &stand,
        200,
        as_value(&fixture("graylog", "held/as_graylog_answers")),
    )
    .await;
    let audit = stand
        .audit(
            &graylog::Graylog::new(),
            &graylog_request(Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    assert_eq!(stand.received().await, [format!("GET {GRAYLOG_RULE}")]);
}

#[tokio::test]
async fn a_graylog_definition_edited_or_disabled_by_hand_is_drifted() {
    for (held, path_of, expected, observed) in [
        (
            "held/query_edited_by_hand",
            "config.query",
            "process_name:powershell.exe AND command_line:*-enc*",
            "process_name:powershell.exe",
        ),
        ("held/disabled_by_hand", "state", "ENABLED", "DISABLED"),
    ] {
        let stand = Stand::graylog().await;
        graylog_answers(&stand, 200, as_value(&fixture("graylog", held))).await;
        let audit = stand
            .audit(
                &graylog::Graylog::new(),
                &graylog_request(Expect::Present, false),
            )
            .await
            .unwrap();
        assert_eq!(audit.state, AuditState::Drifted, "{held}");
        assert_eq!(
            four(&audit),
            [changed(path_of, expected.into(), observed.into())],
            "{held}"
        );
    }
}

#[tokio::test]
async fn a_graylog_definition_that_is_gone_is_missing_unless_it_should_be_disabled_or_gone() {
    for (expect, disabled, state) in [
        (Expect::Present, false, AuditState::Missing),
        // A disable creates nothing for a definition Graylog does not find.
        (Expect::Present, true, AuditState::InSync),
        (Expect::Absent, false, AuditState::InSync),
    ] {
        let stand = Stand::graylog().await;
        graylog_answers(&stand, 404, graylog_gone()).await;
        let audit = stand
            .audit(&graylog::Graylog::new(), &graylog_request(expect, disabled))
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{expect:?} disabled={disabled}");
        assert_eq!(audit.differences, Vec::new());
    }
}

#[tokio::test]
async fn a_graylog_definition_that_should_be_gone_and_is_held_lingers() {
    let stand = Stand::graylog().await;
    graylog_answers(
        &stand,
        200,
        as_value(&fixture("graylog", "held/as_graylog_answers")),
    )
    .await;
    let audit = stand
        .audit(
            &graylog::Graylog::new(),
            &graylog_request(Expect::Absent, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Lingering);
}

/// A 401, a 403 and a 404 that names no definition (a route) fail every read
/// of the tenant; a 404 naming another definition is the route's too.
#[tokio::test]
async fn a_graylog_refusal_or_route_404_is_not_reached_for_the_tenant() {
    for (status, body, reason, stops) in [
        (
            401,
            serde_json::json!({"message": "SECRET-CANARY"}),
            "credentials refused (HTTP 401)",
            true,
        ),
        (
            403,
            serde_json::json!({"message": "SECRET-CANARY"}),
            "credentials refused (HTTP 403)",
            true,
        ),
        (
            404,
            serde_json::json!({"type": "ApiError", "message": "HTTP 404 Not Found"}),
            "tenant route not found (HTTP 404)",
            true,
        ),
        (
            404,
            serde_json::json!({"message": "Event definition <65f1c0de2a3b4c5d6e7f8092> doesn't exist"}),
            "tenant route not found (HTTP 404)",
            true,
        ),
        (
            500,
            serde_json::json!({"message": "SECRET-CANARY"}),
            "tenant unavailable (HTTP 500)",
            false,
        ),
        (
            400,
            serde_json::json!({"message": "SECRET-CANARY"}),
            "refused (HTTP 400)",
            false,
        ),
    ] {
        let stand = Stand::graylog().await;
        graylog_answers(&stand, status, body).await;
        let error = stand
            .audit(
                &graylog::Graylog::new(),
                &graylog_request(Expect::Present, false),
            )
            .await
            .unwrap_err();
        assert_eq!(error.reason(), reason, "{status}");
        assert_eq!(error.stops_the_tenant(), stops, "{status}");
        assert!(!error.reason().contains("CANARY"));
    }
}

/// An answer that is not a definition is unreadable, never in sync, whatever
/// the expectation.
#[tokio::test]
async fn a_graylog_read_that_is_not_a_definition_is_unreadable() {
    for (disabled, body) in [
        (false, serde_json::json!([])),
        (false, serde_json::json!({"title": "no state"})),
        (false, serde_json::json!({"state": "PAUSED"})),
        (true, serde_json::json!({"state": 1})),
        (true, serde_json::json!("text")),
    ] {
        let stand = Stand::graylog().await;
        graylog_answers(&stand, 200, body.clone()).await;
        let error = stand
            .audit(
                &graylog::Graylog::new(),
                &graylog_request(Expect::Present, disabled),
            )
            .await
            .unwrap_err();
        assert_eq!(error.reason(), "answer not readable (HTTP 200)", "{body}");
    }
    let stand = Stand::graylog().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(200).set_body_string("<html>proxy</html>"))
        .mount(&stand.server)
        .await;
    let error = stand
        .audit(
            &graylog::Graylog::new(),
            &graylog_request(Expect::Present, false),
        )
        .await
        .unwrap_err();
    assert_eq!(error.reason(), "answer not readable (HTTP 200)");
}

/// The id reaches the path only as 24 hex digits, and only a GET is sent.
#[tokio::test]
async fn a_graylog_id_that_is_not_a_definition_id_is_never_sent() {
    for id in ["a/b?c#d", "../system", "", "..", "65f1c0de2a3b4c5d6e7f809"] {
        let stand = Stand::graylog().await;
        let mut asked = graylog_request(Expect::Present, false);
        asked.rule_id = id.into();
        let error = stand
            .audit(&graylog::Graylog::new(), &asked)
            .await
            .unwrap_err();
        assert_eq!(error.reason(), "refused", "{id:?}");
        assert_eq!(stand.received().await, Vec::<String>::new(), "{id:?}");
    }
}

// -------------------------------------------------------------- HarfangLab
//
// The answers here are synthetic stand-ins (`tests/fixtures/drift/harfanglab/README.md`).

const SIGMA_UUID: &str = "00000000-0000-4000-8005-000000000701";
const YARA_UUID: &str = "00000000-0000-4000-8005-000000000702";

fn sigma_path(id: &str) -> String {
    format!("/api/data/threat_intelligence/SigmaRule/{id}/")
}

fn yara_path(id: &str) -> String {
    format!("/api/data/threat_intelligence/YaraFile/{id}/")
}

/// An expectation of `fixture` (`compiled` or `compiled/<name>`) for the rule `id`.
fn hl_request(id: &str, variant: &str, expect: Expect) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: id.into(),
        expect,
        disabled: false,
        body: fixture("harfanglab", variant),
        compiled: None,
    }
}

/// The dry run's body for a rule whose status deletes it: one `DELETE`, no body.
fn hl_deletion(url_path: &str) -> Json {
    serde_json::from_value(serde_json::json!([{
        "method": "DELETE",
        "url": format!("https://hl-tenant.invalid{url_path}"),
        "body": null
    }]))
    .unwrap()
}

async fn hl_holds(stand: &Stand, url_path: &str, status: u16, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path(url_path))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(&stand.server)
        .await;
}

/// Each kind is read at its own endpoint by its uuid, with one `GET` and nothing else; the Sigma
/// rule and the YARA file the fixtures hold are in sync and drifted as their cases say.
#[tokio::test]
async fn a_sigma_rule_and_a_yara_file_are_each_read_by_uuid_with_one_get() {
    let stand = Stand::harfanglab().await;
    hl_holds(
        &stand,
        &sigma_path(SIGMA_UUID),
        200,
        as_value(&fixture("harfanglab", "held/sigma_as_the_tenant_answers")),
    )
    .await;
    let audit = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_request(SIGMA_UUID, "compiled", Expect::Present),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    assert_eq!(audit.differences, Vec::new());
    assert_eq!(
        stand.received().await,
        vec![format!("GET {}", sigma_path(SIGMA_UUID))]
    );

    let stand = Stand::harfanglab().await;
    hl_holds(
        &stand,
        &yara_path(YARA_UUID),
        200,
        as_value(&fixture(
            "harfanglab",
            "held/yara_global_state_edited_by_hand",
        )),
    )
    .await;
    let audit = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_request(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(audit.differences.len(), 1);
    assert_eq!(audit.differences[0].path, "global_state");
    assert_eq!(
        stand.received().await,
        vec![format!("GET {}", yara_path(YARA_UUID))]
    );
}

/// A DISABLEMENT is the dry run's body: a Sigma rule disabled, a YARA file as the body has it.
#[tokio::test]
async fn a_disablement_is_expected_as_the_dry_runs_body_has_it() {
    for (variant, held, id, url_path, state) in [
        (
            "compiled/sigma-disablement",
            "held/sigma_disablement_held_as_sent",
            SIGMA_UUID,
            sigma_path(SIGMA_UUID),
            AuditState::InSync,
        ),
        (
            "compiled/sigma-disablement",
            "held/sigma_disablement_found_enabled",
            SIGMA_UUID,
            sigma_path(SIGMA_UUID),
            AuditState::Drifted,
        ),
        (
            "compiled/yara-disablement",
            "held/yara_disablement_held_as_the_dry_run_has_it",
            YARA_UUID,
            yara_path(YARA_UUID),
            AuditState::InSync,
        ),
    ] {
        let stand = Stand::harfanglab().await;
        hl_holds(
            &stand,
            &url_path,
            200,
            as_value(&fixture("harfanglab", held)),
        )
        .await;
        let mut asked = hl_request(id, variant, Expect::Present);
        asked.disabled = true;
        let audit = stand
            .audit(&harfanglab::HarfangLab::default(), &asked)
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{held}");
    }
}

/// A `404` that names a Sigma rule is a missing rule; a deletion expects it, and a rule still
/// there lingers. A YARA file's `404` is not proof it is gone: its lookup is below
/// (`a_yara_file_with_no_binding_is_read_by_its_marker`).
#[tokio::test]
async fn an_absent_rule_is_missing_or_in_sync_and_a_present_one_lingers() {
    let url_path = sigma_path(SIGMA_UUID);
    let stand = Stand::harfanglab().await;
    hl_holds(
        &stand,
        &url_path,
        404,
        serde_json::json!({"detail": "Not found."}),
    )
    .await;
    let audit = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_request(SIGMA_UUID, "compiled", Expect::Present),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Missing);
    let gone = AuditRequest {
        uuid: None,
        rule_id: SIGMA_UUID.into(),
        expect: Expect::Absent,
        disabled: false,
        body: hl_deletion(&url_path),
        compiled: None,
    };
    let audit = stand
        .audit(&harfanglab::HarfangLab::default(), &gone)
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);

    let stand = Stand::harfanglab().await;
    hl_holds(
        &stand,
        &url_path,
        200,
        as_value(&fixture("harfanglab", "held/sigma_as_the_tenant_answers")),
    )
    .await;
    let audit = stand
        .audit(&harfanglab::HarfangLab::default(), &gone)
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Lingering);
}

/// The list of the tenant's YARA files: one complete page of `files`, each `(id, marker, source)`
/// (`None` for a file whose content carries no marker).
async fn hl_lists(stand: &Stand, files: &[(&str, Option<&str>, &str)]) {
    let results: Vec<serde_json::Value> = files
        .iter()
        .map(|(id, marker, source)| {
            let meta = marker.map_or_else(String::new, |uuid| format!("meta: id = \"{uuid}\" "));
            serde_json::json!({
                "id": id,
                "content": format!("rule r {{ {meta}condition: true }}"),
                "source_id": source,
            })
        })
        .collect();
    Mock::given(method("GET"))
        .and(path("/api/data/threat_intelligence/YaraFile/"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "count": results.len(),
            "next": null,
            "results": results,
        })))
        .mount(&stand.server)
        .await;
}

/// A YARA file as drift asks for it: `rule_id` is the recorded id, or the rule's uuid when the
/// rule has none (`opentide drift`'s `remote_id`).
fn hl_yara(rule_id: &str, variant: &str, expect: Expect) -> AuditRequest {
    let mut request = hl_request(rule_id, variant, expect);
    request.uuid = Some(YARA_UUID.to_owned());
    request
}

const YARA_LIST: &str = "GET /api/data/threat_intelligence/YaraFile/";

/// #4389 (harfanglab-1.0, "Drift read-back"): a YARA file with no binding is found by its marker
/// in the tenant's YARA source, and the read follows the one candidate. None is `missing`, or
/// `in_sync` for a rule expected disabled or removed; a file of another source, or with no
/// marker, is no candidate.
#[tokio::test]
async fn a_yara_file_with_no_binding_is_read_by_its_marker() {
    let held = as_value(&fixture(
        "harfanglab",
        "held/yara_global_state_edited_by_hand",
    ));
    let stand = Stand::harfanglab().await;
    hl_lists(
        &stand,
        &[
            ("41", Some(YARA_UUID), "other-src"),
            ("42", Some(YARA_UUID), "src-0001"),
            ("43", None, "src-0001"),
        ],
    )
    .await;
    hl_holds(&stand, &yara_path("42"), 200, held).await;
    let audit = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(audit.differences[0].path, "global_state");
    // The report names the file by the id the tenant gave it (drift.md, "Remote id").
    assert_eq!(audit.found.as_deref(), Some("42"));
    assert_eq!(
        stand.received().await,
        vec![YARA_LIST.to_owned(), format!("GET {}", yara_path("42"))]
    );

    for (expect, disabled, body, state) in [
        (
            Expect::Present,
            false,
            fixture("harfanglab", "compiled/yara"),
            AuditState::Missing,
        ),
        (
            Expect::Present,
            true,
            fixture("harfanglab", "compiled/yara-disablement"),
            AuditState::InSync,
        ),
        // A deletion with no recorded id has no write at all.
        (
            Expect::Absent,
            false,
            serde_json::from_str("[]").unwrap(),
            AuditState::InSync,
        ),
    ] {
        let stand = Stand::harfanglab().await;
        hl_lists(&stand, &[("41", Some(YARA_UUID), "other-src")]).await;
        let mut request = hl_yara(YARA_UUID, "compiled/yara", expect);
        request.disabled = disabled;
        request.body = body;
        let audit = stand
            .audit(&harfanglab::HarfangLab::default(), &request)
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{expect:?} disabled {disabled}");
        assert_eq!(audit.found, None);
        assert_eq!(stand.received().await, vec![YARA_LIST.to_owned()]);
    }

    // A removed rule whose file the lookup still finds lingers.
    let stand = Stand::harfanglab().await;
    hl_lists(&stand, &[("42", Some(YARA_UUID), "src-0001")]).await;
    hl_holds(
        &stand,
        &yara_path("42"),
        200,
        as_value(&fixture(
            "harfanglab",
            "held/yara_global_state_edited_by_hand",
        )),
    )
    .await;
    let mut request = hl_yara(YARA_UUID, "compiled/yara", Expect::Absent);
    request.body = serde_json::from_str("[]").unwrap();
    let audit = stand
        .audit(&harfanglab::HarfangLab::default(), &request)
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Lingering);
}

/// #4389: several candidates are `unreadable` with `harfanglab_rule_duplicated` as reason; a
/// listing that is not complete, a tenant with no YARA source, and a candidate the tenant then
/// answers `404` for are `unreadable` with `harfanglab_rule_lookup_failed`. None is a verdict.
#[tokio::test]
async fn a_yara_lookup_that_does_not_find_one_file_is_unreadable_with_its_code() {
    let stand = Stand::harfanglab().await;
    hl_lists(
        &stand,
        &[
            ("41", Some(YARA_UUID), "src-0001"),
            ("42", Some(YARA_UUID), "src-0001"),
        ],
    )
    .await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(error, AuditError::coded(harfanglab::yara::RULE_DUPLICATED));
    assert_eq!(error.class, AuditFailure::Unreadable);
    assert_eq!(error.reason(), "harfanglab_rule_duplicated");
    assert_eq!(stand.received().await, vec![YARA_LIST.to_owned()]);

    // Fewer files than the tenant counts: not complete.
    let stand = Stand::harfanglab().await;
    Mock::given(method("GET"))
        .and(path("/api/data/threat_intelligence/YaraFile/"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "count": 2,
            "next": null,
            "results": [{"id": "41", "content": "rule r { condition: true }", "source_id": "src-0001"}],
        })))
        .mount(&stand.server)
        .await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(error.reason(), "harfanglab_rule_lookup_failed");

    // Listed, then answered 404: which file holds the rule is not known.
    let stand = Stand::harfanglab().await;
    hl_lists(&stand, &[("42", Some(YARA_UUID), "src-0001")]).await;
    hl_holds(
        &stand,
        &yara_path("42"),
        404,
        serde_json::json!({"detail": "Not found."}),
    )
    .await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(error.reason(), "harfanglab_rule_lookup_failed");

    // No YARA source: nothing names the tenant's files, and nothing is listed.
    let server = MockServer::start().await;
    let setup = format!(
        "ssl = true\nurl = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
         sigma_source_id = \"sigma-src\"\n",
        server.uri()
    );
    let env = Environment::default().with("HARFANGLAB_API_TOKEN", "hl-token");
    let stand = Stand::at(
        server,
        "harfanglab",
        "hl-soc",
        &setup,
        &env,
        &harfanglab::http_defaults(),
    );
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(error.reason(), "harfanglab_rule_lookup_failed");
    assert_eq!(stand.received().await, Vec::<String>::new());

    // The tenant refusing the listing is the tenant's failure, not the rule's.
    let stand = Stand::harfanglab().await;
    Mock::given(method("GET"))
        .and(path("/api/data/threat_intelligence/YaraFile/"))
        .respond_with(ResponseTemplate::new(401).set_body_json(serde_json::json!({"detail": "x"})))
        .mount(&stand.server)
        .await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(error.code, None, "{error:?}");
    assert!(error.stops_the_tenant(), "{error:?}");
}

/// #4389: a recorded id answered `404` is gone only when the complete listing holds it in no
/// source; then the lookup runs and the read follows its one candidate, or is `missing`. Held in
/// any source, or with a listing that is not complete, it is `unreadable`
/// (`harfanglab_rule_lookup_failed`).
#[tokio::test]
async fn a_recorded_yara_id_answered_404_is_settled_by_the_listing() {
    let not_found = || serde_json::json!({"detail": "Not found."});
    for (listed, state) in [
        (
            vec![("41", Some("someone-else"), "src-0001")],
            AuditState::Missing,
        ),
        (
            vec![("43", Some(YARA_UUID), "src-0001")],
            AuditState::Drifted,
        ),
    ] {
        let stand = Stand::harfanglab().await;
        hl_holds(&stand, &yara_path("9"), 404, not_found()).await;
        hl_lists(&stand, &listed).await;
        hl_holds(
            &stand,
            &yara_path("43"),
            200,
            as_value(&fixture(
                "harfanglab",
                "held/yara_global_state_edited_by_hand",
            )),
        )
        .await;
        let audit = stand
            .audit(
                &harfanglab::HarfangLab::default(),
                &hl_yara("9", "compiled/yara", Expect::Present),
            )
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{listed:?}");
        // The binding answered 404: the report names the file the lookup found, or none.
        let found = (state == AuditState::Drifted).then(|| "43".to_owned());
        assert_eq!(audit.found, found, "{listed:?}");
        let mut asked = vec![format!("GET {}", yara_path("9")), YARA_LIST.to_owned()];
        if state == AuditState::Drifted {
            asked.push(format!("GET {}", yara_path("43")));
        }
        assert_eq!(stand.received().await, asked);
    }

    // Still listed, here in another source (a source of the other kind answers 404 too).
    let stand = Stand::harfanglab().await;
    hl_holds(&stand, &yara_path("9"), 404, not_found()).await;
    hl_lists(&stand, &[("9", Some(YARA_UUID), "sigma-src")]).await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara("9", "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(error.reason(), "harfanglab_rule_lookup_failed");

    // A deletion of a recorded id: gone and found by no marker is in sync.
    let stand = Stand::harfanglab().await;
    hl_holds(&stand, &yara_path("9"), 404, not_found()).await;
    hl_lists(&stand, &[]).await;
    let mut gone = hl_yara("9", "compiled/yara", Expect::Absent);
    gone.body = hl_deletion(&yara_path("9"));
    let audit = stand
        .audit(&harfanglab::HarfangLab::default(), &gone)
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
}

/// #4389: one run lists a tenant's YARA files once, whatever number of rules it reads there, and
/// a new run lists them again (`begin_run`).
#[tokio::test]
async fn a_run_lists_a_tenants_yara_files_once() {
    let stand = Stand::harfanglab().await;
    hl_lists(&stand, &[]).await;
    let platform = harfanglab::HarfangLab::default();
    let auditor = platform.auditor().unwrap();
    for _ in 0..2 {
        let audit = stand
            .audit(
                &platform,
                &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
            )
            .await
            .unwrap();
        assert_eq!(audit.state, AuditState::Missing);
    }
    assert_eq!(stand.received().await, vec![YARA_LIST.to_owned()]);
    stand.server.reset().await;
    hl_lists(&stand, &[]).await;
    auditor.begin_run();
    stand
        .audit(
            &platform,
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap();
    assert_eq!(stand.received().await, vec![YARA_LIST.to_owned()]);
}

/// A `404` that does not name the rule is the route's (every rule of the tenant would read
/// alike), and so are a `401` and a `403`: the rest of the tenant is not read.
#[tokio::test]
async fn a_route_404_and_refused_credentials_stop_the_tenant() {
    for (status, body, reason) in [
        (
            404,
            "<html><h1>Not Found</h1></html>",
            "tenant route not found (HTTP 404)",
        ),
        (404, "", "tenant route not found (HTTP 404)"),
        (
            404,
            "{\"message\": \"x\"}",
            "tenant route not found (HTTP 404)",
        ),
        (
            401,
            "{\"detail\": \"SECRET-CANARY\"}",
            "credentials refused (HTTP 401)",
        ),
        (
            403,
            "{\"detail\": \"SECRET-CANARY\"}",
            "credentials refused (HTTP 403)",
        ),
    ] {
        let stand = Stand::harfanglab().await;
        Mock::given(method("GET"))
            .respond_with(ResponseTemplate::new(status).set_body_string(body))
            .mount(&stand.server)
            .await;
        let error = stand
            .audit(
                &harfanglab::HarfangLab::default(),
                &hl_request(SIGMA_UUID, "compiled", Expect::Present),
            )
            .await
            .unwrap_err();
        assert_eq!(error.reason(), reason, "{status} {body}");
        assert!(error.stops_the_tenant(), "{status} {body}");
        assert!(!error.reason().contains("CANARY"));
    }
    // A refusal of the one read, or a failing tenant, is that rule's.
    for (status, reason) in [
        (400, "refused (HTTP 400)"),
        (500, "tenant unavailable (HTTP 500)"),
    ] {
        let stand = Stand::harfanglab().await;
        hl_holds(
            &stand,
            &sigma_path(SIGMA_UUID),
            status,
            serde_json::json!({}),
        )
        .await;
        let error = stand
            .audit(
                &harfanglab::HarfangLab::default(),
                &hl_request(SIGMA_UUID, "compiled", Expect::Present),
            )
            .await
            .unwrap_err();
        assert_eq!(error.reason(), reason);
        assert!(!error.stops_the_tenant());
    }
}

/// An answer the auditor cannot read as a rule is `unreadable`, never in sync and never a
/// difference; so is a body that names no kind, which is not even read.
#[tokio::test]
async fn an_answer_that_is_no_rule_is_unreadable() {
    for answer in [
        "[]",
        "null",
        "\"a rule\"",
        "{\"results\": [], \"count\": 0}",
        "{\"name\": \"R\"}",
        "{\"name\": \"R\", \"content\": null}",
        "<html></html>",
        "",
    ] {
        let stand = Stand::harfanglab().await;
        Mock::given(method("GET"))
            .respond_with(ResponseTemplate::new(200).set_body_string(answer))
            .mount(&stand.server)
            .await;
        let error = stand
            .audit(
                &harfanglab::HarfangLab::default(),
                &hl_request(SIGMA_UUID, "compiled", Expect::Present),
            )
            .await
            .unwrap_err();
        assert_eq!(error.class, AuditFailure::Unreadable, "{answer}");
        assert!(!error.stops_the_tenant(), "{answer}");
    }
    let stand = Stand::harfanglab().await;
    for body in ["null", "[]", "{\"rule\": {}}"] {
        let asked = AuditRequest {
            uuid: None,
            rule_id: SIGMA_UUID.into(),
            expect: Expect::Present,
            disabled: false,
            body: Json::parse(body).unwrap(),
            compiled: None,
        };
        let error = stand
            .audit(&harfanglab::HarfangLab::default(), &asked)
            .await
            .unwrap_err();
        assert_eq!(error.class, AuditFailure::Unreadable, "{body}");
    }
    assert_eq!(stand.received().await, Vec::<String>::new());
}

/// An id in the read's URL is one encoded path segment, as a deploy writes it.
#[tokio::test]
async fn a_remote_id_is_one_encoded_segment_of_a_harfanglab_read() {
    for id in ["a/b?c#d", "a/../b", "x\\y%2F"] {
        let stand = Stand::harfanglab().await;
        Mock::given(method("GET"))
            .respond_with(
                ResponseTemplate::new(404).set_body_json(serde_json::json!({"detail": "x"})),
            )
            .mount(&stand.server)
            .await;
        let audit = stand
            .audit(
                &harfanglab::HarfangLab::default(),
                &hl_request(id, "compiled", Expect::Present),
            )
            .await
            .unwrap();
        assert_eq!(audit.state, AuditState::Missing);
        let received = stand.server.received_requests().await.unwrap();
        assert_eq!(received.len(), 1, "{id}");
        let raw = received[0].url.path();
        let segment = raw
            .strip_prefix("/api/data/threat_intelligence/SigmaRule/")
            .and_then(|rest| rest.strip_suffix('/'))
            .unwrap();
        assert!(!segment.contains('/') && !segment.contains('?'), "{raw}");
        assert_eq!(
            percent_encoding::percent_decode_str(segment)
                .decode_utf8()
                .unwrap(),
            id
        );
        assert_eq!(received[0].url.query(), None, "{id}");
    }
    for id in ["..", ".", ""] {
        let stand = Stand::harfanglab().await;
        let error = stand
            .audit(
                &harfanglab::HarfangLab::default(),
                &hl_request(id, "compiled", Expect::Present),
            )
            .await
            .unwrap_err();
        assert_eq!(error.reason(), "refused", "{id:?}");
        assert_eq!(stand.received().await, Vec::<String>::new(), "{id:?}");
    }
}

// ------------------------------------------------------ Carbon Black Cloud

const CBC: &str = "/threathunter/watchlistmgr/v3/orgs/ORGKEY01";

/// What the dry run shows of a Carbon Black Cloud rule: its two writes, which
/// name neither the watchlist nor the rule. The auditor does not read it.
fn cbc_writes() -> Json {
    serde_json::from_value(serde_json::json!([
        {"method": "POST", "url": "https://x.invalid/reports", "body": {"title": "Suspicious PowerShell",
         "iocs_v2": [], "severity": 8, "tags": [], "timestamp": "<send-time:timestamp>"}},
        {"method": "PUT", "url": "https://x.invalid/watchlists/<tenant-read:watchlist_id>",
         "body": "<tenant-read:watchlist>"},
    ]))
    .unwrap()
}

/// The request `opentide drift` makes of the rule of the parity fixtures:
/// the dry run's writes as its `body`, the compile's deploy body as
/// `compiled`.
fn cbc_request(expect: Expect, disabled: bool) -> AuditRequest {
    cbc_request_of(fixture("carbon_black_cloud", "compiled"), expect, disabled)
}

/// [`cbc_request`] of the deploy body *compiled*.
fn cbc_request_of(compiled: Json, expect: Expect, disabled: bool) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: "11111111-2222-4333-8444-555555555555".into(),
        expect,
        disabled,
        body: cbc_writes(),
        compiled: Some(compiled),
    }
}

/// A second rule beside the parity fixtures' (its name and uuid), and its
/// own report as a deploy left it (`report-2`).
fn cbc_second_rule() -> (Json, serde_json::Value) {
    let uuid = "22222222-3333-4444-8555-666666666666";
    let mut compiled = as_value(&fixture("carbon_black_cloud", "compiled"));
    compiled["name"] = serde_json::json!("Encoded PowerShell");
    compiled["uuid"] = serde_json::json!(uuid);
    let mut report = held("as_deployed");
    report["id"] = serde_json::json!("report-2");
    report["title"] = serde_json::json!("Encoded PowerShell");
    report["iocs_v2"][0]["id"] = serde_json::json!(uuid);
    (serde_json::from_value(compiled).unwrap(), report)
}

/// The tenant holds the watchlist `opentide`, with the reports `ids`.
async fn cbc_watchlist(stand: &Stand, ids: &[&str]) {
    Mock::given(method("GET"))
        .and(path(format!("{CBC}/watchlists")))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "results": [
                {"id": "wl-0", "name": "other", "report_ids": ["elsewhere"]},
                {"id": "wl-1", "name": "opentide", "report_ids": ids},
            ]
        })))
        .mount(&stand.server)
        .await;
}

/// `GET reports/<id>` answers `status` and `body`.
async fn cbc_report(stand: &Stand, id: &str, status: u16, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path(format!("{CBC}/reports/{id}")))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(&stand.server)
        .await;
}

fn held(case: &str) -> serde_json::Value {
    as_value(&fixture("carbon_black_cloud", &format!("held/{case}")))
}

/// The other rule's report, which the watchlist holds beside the rule's own.
fn other_report() -> serde_json::Value {
    serde_json::json!({
        "id": "report-other", "timestamp": 1_790_000_000, "title": "Another rule",
        "description": "Another rule's report.", "severity": 3, "link": null,
        "tags": ["PRODUCTION"], "visibility": null,
        "iocs_v2": [{"id": "ioc-other", "match_type": "query",
                     "values": ["process_name:other.exe"], "field": null, "link": null}],
    })
}

/// The watchlist, then each report once, whatever the number of rules: a run
/// reads N+1 times, and writes nothing.
#[tokio::test]
async fn a_run_reads_the_watchlist_once_and_each_report_once_and_writes_nothing() {
    let stand = Stand::carbon_black().await;
    cbc_watchlist(&stand, &["report-other", "report-1", "report-2"]).await;
    cbc_report(&stand, "report-other", 200, other_report()).await;
    cbc_report(&stand, "report-1", 200, held("as_deployed")).await;
    let (second, its_report) = cbc_second_rule();
    cbc_report(&stand, "report-2", 200, its_report).await;
    let platform = carbon_black::CarbonBlack::default();
    for compiled in [fixture("carbon_black_cloud", "compiled"), second] {
        for _ in 0..3 {
            let audit = stand
                .audit(
                    &platform,
                    &cbc_request_of(compiled.clone(), Expect::Present, false),
                )
                .await
                .unwrap();
            assert_eq!(audit.state, AuditState::InSync, "{compiled:?}");
        }
    }
    let received = stand.received().await;
    assert_eq!(
        received.len(),
        4,
        "one watchlist read and three report reads: {received:?}"
    );
    assert!(
        received.iter().all(|line| line.starts_with("GET ")),
        "{received:?}"
    );
}

/// A run forgets what an earlier run read: with `begin_run` between two runs
/// the tenant is read twice, without it once.
#[tokio::test]
async fn a_second_run_reads_the_tenant_afresh_after_begin_run() {
    use opentide_connectors::connector::Auditor as _;
    let stand = Stand::carbon_black().await;
    cbc_watchlist(&stand, &["report-1"]).await;
    cbc_report(&stand, "report-1", 200, held("as_deployed")).await;
    let platform = carbon_black::CarbonBlack::default();
    let watchlists = |received: Vec<String>| {
        received
            .iter()
            .filter(|line| line.ends_with("/watchlists"))
            .count()
    };
    platform.begin_run();
    for _ in 0..3 {
        stand
            .audit(&platform, &cbc_request(Expect::Present, false))
            .await
            .unwrap();
    }
    assert_eq!(watchlists(stand.received().await), 1, "one run, one read");
    platform.begin_run();
    stand
        .audit(&platform, &cbc_request(Expect::Present, false))
        .await
        .unwrap();
    assert_eq!(watchlists(stand.received().await), 2, "two runs, two reads");
}

/// A second tenant is read for itself, never from the first's cache.
#[tokio::test]
async fn a_tenant_is_never_served_from_another_tenants_reads() {
    let platform = carbon_black::CarbonBlack::default();
    let first = Stand::carbon_black().await;
    cbc_watchlist(&first, &["report-1"]).await;
    cbc_report(&first, "report-1", 200, held("as_deployed")).await;
    let audit = first
        .audit(&platform, &cbc_request(Expect::Present, false))
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    // Another tenant of the same name that holds nothing.
    let second = Stand::carbon_black().await;
    Mock::given(method("GET"))
        .and(path(format!("{CBC}/watchlists")))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"results": []})))
        .mount(&second.server)
        .await;
    let audit = second
        .audit(
            &carbon_black::CarbonBlack::default(),
            &cbc_request(Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Missing);
}

#[tokio::test]
async fn the_states_a_read_gives_a_rule() {
    let platform = carbon_black::CarbonBlack::default();
    // Drifted: the report was edited in the console.
    let stand = Stand::carbon_black().await;
    cbc_watchlist(&stand, &["report-other", "report-1"]).await;
    cbc_report(&stand, "report-other", 200, other_report()).await;
    cbc_report(&stand, "report-1", 200, held("description_edited_by_hand")).await;
    let audit = stand
        .audit(&platform, &cbc_request(Expect::Present, false))
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(audit.differences.len(), 1);
    // A rule expected gone, REMOVED or disabled, lingers while its report is held.
    for (expect, disabled) in [(Expect::Absent, false), (Expect::Present, true)] {
        let audit = stand
            .audit(&platform, &cbc_request(expect, disabled))
            .await
            .unwrap();
        assert_eq!(audit.state, AuditState::Lingering, "{expect:?} {disabled}");
    }
    // Gone: no report of the title, or no such watchlist.
    let stand = Stand::carbon_black().await;
    cbc_watchlist(&stand, &["report-other"]).await;
    cbc_report(&stand, "report-other", 200, other_report()).await;
    let platform = carbon_black::CarbonBlack::default();
    let missing = stand
        .audit(&platform, &cbc_request(Expect::Present, false))
        .await
        .unwrap();
    assert_eq!(missing.state, AuditState::Missing);
    for (expect, disabled) in [(Expect::Absent, false), (Expect::Present, true)] {
        let audit = stand
            .audit(&platform, &cbc_request(expect, disabled))
            .await
            .unwrap();
        assert_eq!(audit.state, AuditState::InSync, "{expect:?} {disabled}");
    }
    let mut elsewhere = cbc_request(Expect::Present, false);
    if let Json::Object(body) = &mut elsewhere.body {
        body.insert("watchlist".into(), "nonexistent".into());
    }
    let audit = stand.audit(&platform, &elsewhere).await.unwrap();
    assert_eq!(audit.state, AuditState::Missing);
}

/// A 401, a 403 and a route 404 are the tenant's (every read of it would fail
/// alike); a refused report, an unavailable tenant and an unreadable answer
/// are the rule's. No reason carries the vendor's text.
#[tokio::test]
async fn a_failed_read_is_its_class_and_status_never_the_vendors_text() {
    let secret = serde_json::json!({"message": "org ORGKEY01 of SECRET-CANARY"});
    for (status, class, reason, stops) in [
        (
            401,
            AuditFailure::Authentication,
            "credentials refused (HTTP 401)",
            true,
        ),
        (
            403,
            AuditFailure::Authentication,
            "credentials refused (HTTP 403)",
            true,
        ),
        (
            404,
            AuditFailure::Route,
            "tenant route not found (HTTP 404)",
            true,
        ),
        (
            429,
            AuditFailure::Unavailable,
            "tenant unavailable (HTTP 429)",
            false,
        ),
        (
            500,
            AuditFailure::Unavailable,
            "tenant unavailable (HTTP 500)",
            false,
        ),
        (400, AuditFailure::Refused, "refused (HTTP 400)", false),
    ] {
        let stand = Stand::carbon_black().await;
        Mock::given(method("GET"))
            .and(path(format!("{CBC}/watchlists")))
            .respond_with(ResponseTemplate::new(status).set_body_json(secret.clone()))
            .mount(&stand.server)
            .await;
        let error = stand
            .audit(
                &carbon_black::CarbonBlack::default(),
                &cbc_request(Expect::Present, false),
            )
            .await
            .unwrap_err();
        assert_eq!(error.class, class, "{status}");
        assert_eq!(error.reason(), reason, "{status}");
        assert_eq!(error.stops_the_tenant(), stops, "{status}");
        assert!(!error.reason().contains("CANARY"));
    }
    // A report the watchlist lists and the tenant does not know is that
    // read's refusal: the rule's, not the tenant's.
    let stand = Stand::carbon_black().await;
    cbc_watchlist(&stand, &["report-1"]).await;
    cbc_report(&stand, "report-1", 404, secret.clone()).await;
    let error = stand
        .audit(
            &carbon_black::CarbonBlack::default(),
            &cbc_request(Expect::Present, false),
        )
        .await
        .unwrap_err();
    assert_eq!(error.reason(), "refused (HTTP 404)");
    assert!(!error.stops_the_tenant());
}

/// What cannot be read is `unreadable`, never in sync.
#[tokio::test]
async fn an_answer_the_auditor_cannot_interpret_is_unreadable() {
    let mut unreadable = Vec::new();
    // The watchlists: not JSON; JSON without `results`; a `report_ids` that is no list.
    for (listing, report) in [
        (
            ResponseTemplate::new(200).set_body_string("<html>sign in</html>"),
            None,
        ),
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"items": []})),
            None,
        ),
        (ResponseTemplate::new(204), None),
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!(
                {"results": [{"name": "opentide", "report_ids": "report-1"}]}
            )),
            None,
        ),
        // A report: not JSON; not an object; its IOCs not a list.
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!(
                {"results": [{"name": "opentide", "report_ids": ["report-1"]}]}
            )),
            Some(ResponseTemplate::new(200).set_body_string("not json")),
        ),
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!(
                {"results": [{"name": "opentide", "report_ids": ["report-1"]}]}
            )),
            Some(ResponseTemplate::new(200).set_body_json(serde_json::json!(["report"]))),
        ),
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!(
                {"results": [{"name": "opentide", "report_ids": ["report-1"]}]}
            )),
            Some(ResponseTemplate::new(200).set_body_json(serde_json::json!(
                {"id": "report-1", "title": "Suspicious PowerShell", "iocs_v2": "none"}
            ))),
        ),
    ] {
        let stand = Stand::carbon_black().await;
        Mock::given(method("GET"))
            .and(path(format!("{CBC}/watchlists")))
            .respond_with(listing)
            .mount(&stand.server)
            .await;
        if let Some(report) = report {
            Mock::given(method("GET"))
                .and(path(format!("{CBC}/reports/report-1")))
                .respond_with(report)
                .mount(&stand.server)
                .await;
        }
        for (expect, disabled) in [(Expect::Present, false), (Expect::Absent, false)] {
            let error = stand
                .audit(
                    &carbon_black::CarbonBlack::default(),
                    &cbc_request(expect, disabled),
                )
                .await
                .unwrap_err();
            unreadable.push((error.class, error.stops_the_tenant()));
        }
    }
    assert_eq!(unreadable.len(), 14);
    assert!(
        unreadable
            .iter()
            .all(|(class, stops)| *class == AuditFailure::Unreadable && !stops),
        "{unreadable:?}"
    );
}

/// A request that does not say where the rule is makes no read at all: no
/// compiled body (the dry run's writes alone name no watchlist), a body that is
/// not the deploy's, a placeholder in the watchlist. It is `unreadable`, never
/// in sync, and the tenant is not asked.
#[tokio::test]
async fn a_request_without_the_deploy_body_is_unreadable_and_asks_nothing() {
    let stand = Stand::carbon_black().await;
    let mut placeholder = cbc_request(Expect::Present, false);
    if let Some(Json::Object(body)) = &mut placeholder.compiled {
        body.insert("watchlist".into(), "<tenant:watchlist>".into());
    }
    let mut requests = vec![placeholder];
    for compiled in [
        None,
        Some(cbc_writes()),
        Some(serde_json::from_value(serde_json::json!([])).unwrap()),
        Some(Json::Null),
    ] {
        for (expect, disabled) in [
            (Expect::Present, false),
            (Expect::Absent, false),
            (Expect::Present, true),
        ] {
            requests.push(AuditRequest {
                uuid: None,
                rule_id: "id".into(),
                expect,
                disabled,
                // The deploy body in `body` is not what the auditor reads.
                body: fixture("carbon_black_cloud", "compiled"),
                compiled: compiled.clone(),
            });
        }
    }
    for request in &requests {
        let error = stand
            .audit(&carbon_black::CarbonBlack::default(), request)
            .await
            .unwrap_err();
        assert_eq!(error.class, AuditFailure::Unreadable, "{request:?}");
    }
    assert!(stand.received().await.is_empty());
}

/// A report id is one encoded segment of the path, as the deploy writes it.
#[tokio::test]
async fn a_report_id_is_one_encoded_segment_of_a_read() {
    let stand = Stand::carbon_black().await;
    cbc_watchlist(&stand, &["a/b?c#d"]).await;
    Mock::given(method("GET"))
        .and(path(format!("{CBC}/reports/a%2Fb%3Fc%23d")))
        .respond_with(ResponseTemplate::new(200).set_body_json(held("as_deployed")))
        .mount(&stand.server)
        .await;
    let audit = stand
        .audit(
            &carbon_black::CarbonBlack::default(),
            &cbc_request(Expect::Present, false),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::InSync);
}

/// A tenant whose only YARA-related key is its Sigma source: it names no YARA source.
fn hl_without_yara_source(server: MockServer) -> Stand {
    let setup = format!(
        "ssl = true\nurl = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
         sigma_source_id = \"sigma-src\"\n",
        server.uri()
    );
    let env = Environment::default().with("HARFANGLAB_API_TOKEN", "hl-token");
    Stand::at(
        server,
        "harfanglab",
        "hl-soc",
        &setup,
        &env,
        &harfanglab::http_defaults(),
    )
}

/// #4389, review of #4392: a recorded id answered `404` is not proven gone by a listing that is
/// not complete, nor on a tenant that names no YARA source (nothing is listed there): both are
/// `unreadable` with `harfanglab_rule_lookup_failed`. A bound file the tenant holds is named by
/// its binding (`found` is `None`).
#[tokio::test]
async fn a_recorded_yara_id_answered_404_is_not_settled_without_a_complete_listing() {
    let not_found = || serde_json::json!({"detail": "Not found."});
    let stand = Stand::harfanglab().await;
    hl_holds(&stand, &yara_path("9"), 404, not_found()).await;
    Mock::given(method("GET"))
        .and(path("/api/data/threat_intelligence/YaraFile/"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "count": 2,
            "next": null,
            "results": [{"id": "41", "content": "rule r { condition: true }", "source_id": "src-0001"}],
        })))
        .mount(&stand.server)
        .await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara("9", "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error,
        AuditError::coded(harfanglab::yara::RULE_LOOKUP_FAILED)
    );
    assert_eq!(
        stand.received().await,
        vec![format!("GET {}", yara_path("9")), YARA_LIST.to_owned()]
    );

    let stand = hl_without_yara_source(MockServer::start().await);
    hl_holds(&stand, &yara_path("9"), 404, not_found()).await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara("9", "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(
        error,
        AuditError::coded(harfanglab::yara::RULE_LOOKUP_FAILED)
    );
    assert_eq!(
        stand.received().await,
        vec![format!("GET {}", yara_path("9"))]
    );

    let stand = Stand::harfanglab().await;
    hl_holds(
        &stand,
        &yara_path("9"),
        200,
        as_value(&fixture(
            "harfanglab",
            "held/yara_global_state_edited_by_hand",
        )),
    )
    .await;
    let audit = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara("9", "compiled/yara", Expect::Present),
        )
        .await
        .unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(audit.found, None);
    assert_eq!(
        stand.received().await,
        vec![format!("GET {}", yara_path("9"))]
    );
}

/// #4389, review of #4392: the one candidate answered `404` with no `detail` is the route's, not
/// a missing rule (as for any `404` that does not name the rule).
#[tokio::test]
async fn a_candidate_answered_a_route_404_is_the_routes_failure() {
    let stand = Stand::harfanglab().await;
    hl_lists(&stand, &[("42", Some(YARA_UUID), "src-0001")]).await;
    hl_holds(&stand, &yara_path("42"), 404, serde_json::json!({})).await;
    let error = stand
        .audit(
            &harfanglab::HarfangLab::default(),
            &hl_yara(YARA_UUID, "compiled/yara", Expect::Present),
        )
        .await
        .unwrap_err();
    assert_eq!(error, AuditError::with_status(AuditFailure::Route, 404));
    assert_eq!(error.code, None);
}

/// #4389, review of #4392: a rule to disable, with no binding, whose file the lookup finds is
/// read and compared with the dry run's disablement: in sync as sent, drifted with its
/// `global_state` changed. The report names the file the lookup found.
#[tokio::test]
async fn a_yara_rule_to_disable_whose_file_is_found_is_compared() {
    for (held, state) in [
        (
            "held/yara_disablement_held_as_the_dry_run_has_it",
            AuditState::InSync,
        ),
        (
            "held/yara_disablement_global_state_changed",
            AuditState::Drifted,
        ),
    ] {
        let stand = Stand::harfanglab().await;
        hl_lists(&stand, &[("42", Some(YARA_UUID), "src-0001")]).await;
        hl_holds(
            &stand,
            &yara_path("42"),
            200,
            as_value(&fixture("harfanglab", held)),
        )
        .await;
        let mut request = hl_yara(YARA_UUID, "compiled/yara-disablement", Expect::Present);
        request.disabled = true;
        let audit = stand
            .audit(&harfanglab::HarfangLab::default(), &request)
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{held}");
        assert_eq!(audit.found.as_deref(), Some("42"), "{held}");
        assert_eq!(
            stand.received().await,
            vec![YARA_LIST.to_owned(), format!("GET {}", yara_path("42"))],
            "{held}"
        );
    }
}
