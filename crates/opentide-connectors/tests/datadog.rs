//! Datadog against a stand-in tenant (wiremock), RFC
//! `docs/internal/rfc-datadog-cloud-siem.md` §8: the keys every call carries,
//! validation before each write, the create with the body of
//! `tests/fixtures/datadog/rule-datadog-threshold-1.0.create.api.json`, an
//! unchanged rule sent no `PUT`, an update with the `version` read, a
//! disable, a delete, a rule gone or a default rule, `429`s and their reset,
//! each failure code, and Logs Search for `opentide query` and `validate
//! query --live`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use opentide_compile::Json;
use opentide_connectors::connector::{
    DeployError, DeployRequest, DeployScope, Operation, QueryRequest, Retired, StagedDelete,
    TenantContext, TimeWindow,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::datadog::{
    self, Action, Datadog, IdChange, RuleDeploy, RuleOutcome, Session, check_rule, deploy_rule,
};
use opentide_connectors::pace::Clock;
use opentide_connectors::transport::Method;
use opentide_connectors::{ConnectorError, Environment, HttpClient, Platform, Tenant};
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_json, body_partial_json, header, method, path, query_param};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

use shared::Recorded;

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

const RULES: &str = "/api/v2/security_monitoring/rules";
const VALIDATION: &str = "/api/v2/security_monitoring/rules/validation";
const SEARCH: &str = "/api/v2/logs/events/search";
const ID: &str = "m0o-hto-lkb";

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/datadog")
}

/// The `body` of the RFC's §7.2 request.
fn golden() -> Json {
    let text =
        std::fs::read_to_string(fixtures().join("rule-datadog-threshold-1.0.create.api.json"))
            .unwrap();
    let request: Json = serde_json::from_str(&text).unwrap();
    request.get("body").unwrap().clone()
}

fn as_json(value: &Json) -> serde_json::Value {
    serde_json::to_value(value).unwrap()
}

/// The rule as Datadog holds it once the golden body was created: the body,
/// with what Datadog adds.
fn stored(version: i64) -> serde_json::Value {
    let mut rule = as_json(&golden());
    let fields = rule.as_object_mut().unwrap();
    fields.insert("id".into(), ID.into());
    fields.insert("version".into(), version.into());
    fields.insert("isDefault".into(), false.into());
    fields.insert("isDeleted".into(), false.into());
    fields.insert("createdAt".into(), 1_764_000_000_000_i64.into());
    fields.insert("defaultTags".into(), serde_json::json!(["source:okta"]));
    // Datadog answers tags in its own order, and defaults the body left out.
    fields["tags"].as_array_mut().unwrap().reverse();
    for query in fields["queries"].as_array_mut().unwrap() {
        query["hasOptionalGroupByFields"] = false.into();
        query["metrics"] = serde_json::json!([]);
    }
    rule
}

/// A stand-in tenant and what a call needs.
struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    clock: Arc<Recorded>,
}

impl Stand {
    async fn start() -> Self {
        let server = MockServer::start().await;
        let uri = server.uri();
        Self::at(server, &uri)
    }

    /// A tenant whose API address nothing listens on: every connection is
    /// refused. (The stand-in server is up but never asked.) Port 1, which no
    /// server of a test running at the same time can take (below every
    /// ephemeral range), as a port bound and released can be (#3749).
    async fn unreachable() -> Self {
        let server = MockServer::start().await;
        Self::at(server, "http://127.0.0.1:1")
    }

    fn at(server: MockServer, uri: &str) -> Self {
        let setup = format!(
            "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
             app_key = \"$DD_APP_KEY\"\napi_url = \"{uri}/\"\n",
        );
        let tenant = Self::tenant(&setup);
        let http = HttpClient::new(&tenant.label, &tenant.http, &Self::env(), None).unwrap();
        Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            clock: Arc::new(Recorded::default()),
        }
    }

    fn env() -> Environment {
        Environment::default()
            .with("DD_API_KEY", "api-key")
            .with("DD_APP_KEY", "app-key")
    }

    fn tenant(setup: &str) -> Tenant {
        let setup: opentide_core::json::Object = toml::from_str(setup).unwrap();
        Tenant::from_setup(
            "datadog",
            "datadog-eu",
            &setup,
            &Self::env(),
            Resolve::Required,
            &datadog::http_defaults(),
        )
        .unwrap()
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    fn session(&self) -> Session<'_> {
        Session::new(self.cx(), Arc::clone(&self.clock) as Arc<dyn Clock>).unwrap()
    }

    fn slept(&self) -> Vec<Duration> {
        self.clock.slept.lock().unwrap().clone()
    }

    /// Answers validation with `status`.
    async fn validation(&self, status: u16, times: u64) {
        Mock::given(method("POST"))
            .and(path(VALIDATION))
            .respond_with(ResponseTemplate::new(status))
            .expect(times)
            .mount(&self.server)
            .await;
    }

    /// Answers `GET /rules/{id}` with `rule`.
    async fn stored(&self, rule: serde_json::Value) {
        Mock::given(method("GET"))
            .and(path(format!("{RULES}/{ID}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(rule))
            .expect(1)
            .mount(&self.server)
            .await;
    }

    /// Expects no `PUT`, `POST` or `DELETE` of a rule.
    async fn no_writes(&self) {
        for verb in ["PUT", "DELETE"] {
            Mock::given(method(verb))
                .respond_with(ResponseTemplate::new(500))
                .expect(0)
                .named(format!("no {verb}"))
                .mount(&self.server)
                .await;
        }
        Mock::given(method("POST"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(500))
            .expect(0)
            .named("no create")
            .mount(&self.server)
            .await;
    }

    async fn requests(&self, verb: &str, at: &str) -> Vec<Request> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .into_iter()
            .filter(|request| request.method.as_str() == verb && request.url.path() == at)
            .collect()
    }
}

fn rule(action: Action) -> RuleDeploy {
    RuleDeploy {
        action,
        body: golden(),
        disable: false,
        recreate_refusal: None,
        marked: false,
    }
}

fn update() -> RuleDeploy {
    rule(Action::Update(ID.to_owned()))
}

fn failure_code(outcome: &RuleOutcome) -> Option<&str> {
    outcome.failure.as_ref().map(|failure| failure.code)
}

fn warnings(outcome: &RuleOutcome) -> Vec<&str> {
    outcome.warnings.iter().map(|w| w.code).collect()
}

#[tokio::test]
async fn a_create_is_validated_then_sent_with_the_rfc_body_and_records_the_id() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .and(header("DD-API-KEY", "api-key"))
        .and(header("DD-APPLICATION-KEY", "app-key"))
        .and(body_json(as_json(&golden())))
        .respond_with(ResponseTemplate::new(204))
        .expect(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .and(header("DD-API-KEY", "api-key"))
        .and(body_json(as_json(&golden())))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(1)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Record(ID.to_owned()));
    assert_eq!(outcome.done, Some(("datadog_rule_created", ID.to_owned())));
    assert_eq!(outcome.calls, ["POST validation", "POST"]);
    // The body is sent as compiled: the RFC's key order.
    let sent = &stand.requests("POST", RULES).await[0];
    let text = String::from_utf8(sent.body.clone()).unwrap();
    assert!(text.starts_with(r#"{"name":"Okta brute force"#), "{text}");
}

/// RFC §8.2: "A fake-API test holds that an unchanged rule sends no `PUT`."
#[tokio::test]
async fn an_unchanged_rule_sends_no_put() {
    let stand = Stand::start().await;
    stand.stored(stored(7)).await;
    stand.validation(204, 0).await;
    stand.no_writes().await;
    let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.done, Some(("rule_unchanged", ID.to_owned())));
    assert_eq!(outcome.calls, ["GET"]);
    assert!(
        stand
            .requests("PUT", &format!("{RULES}/{ID}"))
            .await
            .is_empty()
    );
}

/// An anomaly rule and a new value rule as Datadog answers them once
/// created compare unchanged (#3409): Datadog stores an anomaly rule's
/// window as 1800 whatever was sent, and fills in its methods' defaults
/// (`instantaneousBaseline`, `instantaneousBaselineTimeoutMinutes`,
/// `learningThreshold`, …). Through 1.2 the anomaly rule was updated on
/// every deploy.
#[tokio::test]
async fn a_rule_datadog_stored_in_its_own_form_sends_no_put() {
    let anomaly = (
        serde_json::json!({"detectionMethod": "anomaly_detection", "evaluationWindow": 300,
            "keepAlive": 3600, "maxSignalDuration": 86400,
            "anomalyDetectionOptions": {}}),
        serde_json::json!({"evaluationWindow": 1800, "detectionMethod": "anomaly_detection",
            "maxSignalDuration": 86400, "keepAlive": 3600,
            "anomalyDetectionOptions": {"bucketDuration": 300, "learningDuration": 24,
                "detectionTolerance": 5, "instantaneousBaseline": false,
                "instantaneousBaselineTimeoutMinutes": 30}}),
    );
    let new_value = (
        serde_json::json!({"detectionMethod": "new_value", "keepAlive": 3600,
            "maxSignalDuration": 86400,
            "newValueOptions": {"forgetAfter": 28, "learningMethod": "duration",
                "learningDuration": 7}}),
        serde_json::json!({"evaluationWindow": 0, "detectionMethod": "new_value",
            "maxSignalDuration": 86400, "keepAlive": 3600,
            "newValueOptions": {"forgetAfter": 28, "learningDuration": 7,
                "learningThreshold": 0, "learningMethod": "duration",
                "instantaneousBaseline": false, "instantaneousBaselineTimeoutMinutes": 30}}),
    );
    for (compiled_options, stored_options) in [anomaly, new_value] {
        let stand = Stand::start().await;
        let mut rule = stored(3);
        rule["options"] = stored_options;
        stand.stored(rule).await;
        stand.validation(204, 0).await;
        stand.no_writes().await;
        let mut body = as_json(&golden());
        body["options"] = compiled_options;
        let deploy = RuleDeploy {
            body: serde_json::from_value(body).unwrap(),
            ..update()
        };
        let outcome = deploy_rule(&stand.session(), &deploy).await.unwrap();
        assert_eq!(outcome.failure, None);
        assert_eq!(outcome.changed, Vec::<&str>::new());
        assert_eq!(outcome.done, Some(("rule_unchanged", ID.to_owned())));
        assert_eq!(outcome.calls, ["GET"]);
    }
}

#[tokio::test]
async fn a_changed_rule_is_validated_and_put_with_the_version_read() {
    let stand = Stand::start().await;
    let mut drifted = stored(7);
    drifted["cases"][0]["condition"] = "failed > 3 && success > 0".into();
    drifted["tags"] = serde_json::json!(["added-in-the-ui"]);
    stand.stored(drifted).await;
    stand.validation(204, 1).await;
    // The update takes no `type`, and writes in the defaults the body leaves
    // out (RFC §8.2), so they are cleared on the tenant too.
    let mut expected = as_json(&golden());
    expected.as_object_mut().unwrap().remove("type");
    for query in expected["queries"].as_array_mut().unwrap() {
        query["hasOptionalGroupByFields"] = false.into();
    }
    // A rule without a schedule clears one the tenant's rule has (RFC 0031).
    expected["schedulingOptions"] = serde_json::Value::Null;
    expected["calculatedFields"] = serde_json::json!([]);
    expected["version"] = 7.into();
    Mock::given(method("PUT"))
        .and(path(format!("{RULES}/{ID}")))
        .and(body_json(expected))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(8)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.done, Some(("datadog_rule_updated", ID.to_owned())));
    assert_eq!(outcome.changed, ["cases", "tags"]);
    assert_eq!(outcome.calls, ["GET", "POST validation", "PUT"]);
    assert_eq!(outcome.state, IdChange::Keep);
}

/// The rule as a third-party rule on the tenant: what it was before the block
/// chose another method.
fn stored_third_party(version: i64) -> serde_json::Value {
    let mut rule = stored(version);
    rule["options"]["detectionMethod"] = "third_party".into();
    rule["thirdPartyCases"] =
        serde_json::json!([{"name": "", "status": "high", "query": "@severity:high"}]);
    rule
}

/// #4835: nobody knows whether Datadog drops the third-party cases of a rule
/// that leaves `third_party`, so its answer decides what the user is told.
#[tokio::test]
async fn a_rule_that_leaves_third_party_warns_unless_datadog_dropped_its_cases() {
    let mut kept = stored(8);
    kept["thirdPartyCases"] = stored_third_party(7)["thirdPartyCases"].clone();
    let mut emptied = stored(8);
    emptied["thirdPartyCases"] = serde_json::json!([]);
    let refused = serde_json::json!({"errors": ["Cannot define both thirdPartyCases and cases"]});
    const KEPT: &str = "datadog_third_party_cases_kept";
    for (status, answer, warned, failed, says) in [
        (200, kept, true, None, "was updated, and still holds"),
        (200, emptied, false, None, ""),
        (200, stored(8), false, None, ""),
        (
            400,
            refused.clone(),
            true,
            Some("datadog_rule_invalid"),
            "refused the update",
        ),
        (
            409,
            refused,
            false,
            Some("datadog_concurrent_modification"),
            "",
        ),
    ] {
        let stand = Stand::start().await;
        stand.stored(stored_third_party(7)).await;
        stand.validation(204, 1).await;
        Mock::given(method("PUT"))
            .and(path(format!("{RULES}/{ID}")))
            .respond_with(ResponseTemplate::new(status).set_body_json(answer))
            .expect(1)
            .mount(&stand.server)
            .await;
        let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
        assert_eq!(failure_code(&outcome), failed, "{status}");
        let expected: &[&str] = if warned { &[KEPT] } else { &[] };
        assert_eq!(warnings(&outcome), expected, "{status}");
        if warned {
            assert!(outcome.warnings[0].message.contains(says), "{status}");
        }
        assert_eq!(outcome.state, IdChange::Keep);
        // Never sent beside `cases`: Datadog refuses both together.
        let sent = stand.requests("PUT", &format!("{RULES}/{ID}")).await;
        let body: serde_json::Value = serde_json::from_slice(&sent[0].body).unwrap();
        assert_eq!(body.get("thirdPartyCases"), None);
    }
}

/// Neither a rule that never was `third_party`, one that still is, nor one
/// that is only disabled is told about third-party cases.
#[tokio::test]
async fn a_rule_that_does_not_leave_third_party_earns_no_warning() {
    let mut third_party = golden();
    if let Json::Object(fields) = &mut third_party {
        fields.insert(
            "thirdPartyCases".into(),
            serde_json::from_value(stored_third_party(7)["thirdPartyCases"].clone()).unwrap(),
        );
    }
    let mut renamed = stored(7);
    renamed["name"] = "another name".into();
    for (held, body, disable) in [
        (renamed, golden(), false),
        (stored_third_party(7), third_party, false),
        (stored_third_party(7), golden(), true),
    ] {
        let stand = Stand::start().await;
        stand.stored(held).await;
        stand.validation(204, u64::from(!disable)).await;
        Mock::given(method("PUT"))
            .and(path(format!("{RULES}/{ID}")))
            .respond_with(ResponseTemplate::new(200).set_body_json(stored_third_party(8)))
            .expect(1)
            .mount(&stand.server)
            .await;
        let rule = RuleDeploy {
            body,
            disable,
            ..update()
        };
        let outcome = deploy_rule(&stand.session(), &rule).await.unwrap();
        assert_eq!(outcome.failure, None);
        assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
    }
}

#[tokio::test]
async fn a_disable_puts_is_enabled_false_and_keeps_the_binding() {
    let stand = Stand::start().await;
    // Content Datadog would now refuse does not keep the rule enabled: a
    // disable is neither compared nor validated (RFC §8.2).
    let mut drifted = stored(2);
    drifted["message"] = "edited in the UI".into();
    stand.stored(drifted).await;
    stand.validation(400, 0).await;
    Mock::given(method("PUT"))
        .and(path(format!("{RULES}/{ID}")))
        .and(body_json(
            serde_json::json!({"isEnabled": false, "version": 2}),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(3)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let mut body = golden();
    if let Json::Object(fields) = &mut body {
        fields.insert("isEnabled".into(), Json::Bool(false));
    }
    let disable = RuleDeploy {
        body,
        disable: true,
        ..update()
    };
    let outcome = deploy_rule(&stand.session(), &disable).await.unwrap();
    assert_eq!(outcome.done, Some(("datadog_rule_disabled", ID.to_owned())));
    assert_eq!(outcome.changed, ["isEnabled"]);
    assert_eq!(outcome.state, IdChange::Keep);
}

#[tokio::test]
async fn a_rule_already_disabled_is_sent_nothing() {
    let stand = Stand::start().await;
    let mut disabled = stored(2);
    disabled["isEnabled"] = false.into();
    stand.stored(disabled).await;
    stand.validation(204, 0).await;
    stand.no_writes().await;
    let outcome = deploy_rule(
        &stand.session(),
        &RuleDeploy {
            disable: true,
            ..update()
        },
    )
    .await
    .unwrap();
    assert_eq!(outcome.done, Some(("rule_unchanged", ID.to_owned())));
}

/// A signal grouping set in the UI, which the block does not set, is
/// cleared by the update, so the next deploy finds the rule unchanged
/// instead of sending the same `PUT` on every run.
#[tokio::test]
async fn a_grouping_the_block_does_not_set_is_cleared_once() {
    let stand = Stand::start().await;
    let mut body = golden();
    if let Json::Object(fields) = &mut body {
        fields.shift_remove("groupSignalsBy");
    }
    let mut on_tenant = stored(3);
    on_tenant.as_object_mut().unwrap().remove("groupSignalsBy");
    on_tenant["groupSignalsBy"] = serde_json::json!(["@usr.id"]);
    stand.stored(on_tenant).await;
    stand.validation(204, 1).await;
    Mock::given(method("PUT"))
        .and(body_partial_json(
            serde_json::json!({"groupSignalsBy": [], "version": 3}),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(4)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(
        &stand.session(),
        &RuleDeploy {
            body: body.clone(),
            ..update()
        },
    )
    .await
    .unwrap();
    assert_eq!(outcome.changed, ["groupSignalsBy"]);
    // Datadog now holds the empty grouping: nothing differs.
    let mut after = stored(4);
    after["groupSignalsBy"] = serde_json::json!([]);
    let Json::Object(after) = serde_json::from_value::<Json>(after).unwrap() else {
        panic!("an object")
    };
    assert!(datadog::differences(&body, &after).is_empty());
}

/// An optional group-by field turned on in the UI is a difference, though
/// the body leaves the key out (its default is `false`, RFC §8.2).
#[tokio::test]
async fn a_default_changed_on_the_tenant_is_a_difference() {
    let mut on_tenant = stored(3);
    on_tenant["queries"][1]["hasOptionalGroupByFields"] = true.into();
    let Json::Object(on_tenant) = serde_json::from_value::<Json>(on_tenant).unwrap() else {
        panic!("an object")
    };
    assert_eq!(datadog::differences(&golden(), &on_tenant), ["queries"]);
}

#[tokio::test]
async fn a_reset_too_large_for_a_duration_is_not_waited_for() {
    assert_eq!(datadog::rate_limit_reset("1e20"), Some(Duration::MAX));
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "1e20"))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_rate_limited"));
    assert!(stand.slept().is_empty());
}

/// Datadog answers a stale `version` with `409` and its
/// `ConcurrentModification` (#3410, seen on a live organisation).
#[tokio::test]
async fn a_stale_version_is_a_concurrent_modification_not_a_refused_key() {
    let stand = Stand::start().await;
    let mut drifted = stored(4);
    drifted["message"] = "edited".into();
    stand.stored(drifted).await;
    stand.validation(204, 1).await;
    Mock::given(method("PUT"))
        .respond_with(ResponseTemplate::new(409).set_body_json(serde_json::json!({
            "error": {"code": "ConcurrentModification",
                      "message": "The rule was modified by another request"}
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
    assert_eq!(
        failure_code(&outcome),
        Some("datadog_concurrent_modification")
    );
    let failure = outcome.failure.as_ref().unwrap();
    assert!(failure.message.contains("HTTP 409"), "{}", failure.message);
    assert_eq!(
        failure.fields,
        [(
            "detail",
            "The rule was modified by another request".to_owned()
        )]
    );
    assert_eq!(outcome.state, IdChange::Keep);
}

/// A `401` on the update is a refused key, as on any other request: it
/// stops the tenant (#3410; through 1.2 it read as a stale version).
#[tokio::test]
async fn a_401_on_the_update_is_a_refused_key() {
    let stand = Stand::start().await;
    let mut drifted = stored(4);
    drifted["message"] = "edited".into();
    stand.stored(drifted).await;
    stand.validation(204, 1).await;
    Mock::given(method("PUT"))
        .respond_with(
            ResponseTemplate::new(401)
                .set_body_json(serde_json::json!({"errors": ["Unauthorized"]})),
        )
        .expect(1)
        .mount(&stand.server)
        .await;
    let failed = deploy_rule(&stand.session(), &update()).await.unwrap_err();
    assert_eq!(failed.code, "datadog_tenant_unauthorized");
    assert!(
        failed.message.contains("HTTP 401 (Unauthorized)"),
        "{}",
        failed.message
    );
    // Only a 403 carries the scopes' hint.
    assert!(
        !failed.message.contains("security_monitoring_rules_write"),
        "{}",
        failed.message
    );
}

/// Each of the three shapes Datadog's APIs refuse in reaches the rule's
/// failure as text, a detail's `target` as the block's field (#3410).
#[tokio::test]
async fn each_shape_of_a_refusal_is_read() {
    for (body, errors) in [
        (
            serde_json::json!({"error": {"code": "InvalidArgument",
                "message": "Invalid rule configuration",
                "details": [
                    {"code": "InvalidArgument", "target": "evaluationWindow",
                     "message": "Invalid evaluation window. New value rules do not use evaluation window and it should be omitted."},
                    {"code": "InvalidArgument", "target": "cases[1].condition",
                     "message": "Case condition is invalid - Case condition is unparseable"},
                    {"code": "InvalidArgument", "target": "queries[0].query",
                     "message": "Invalid query"},
                    {"code": "InvalidArgument", "target": "somethingNew[2]",
                     "message": "New"},
                    {"code": "InvalidArgument", "message": "No target"}]}}),
            vec![
                "detection.window: Invalid evaluation window. New value rules do not use evaluation window and it should be omitted.",
                "cases.1.condition: Case condition is invalid - Case condition is unparseable",
                "queries.0.query: Invalid query",
                "somethingNew[2]: New",
                "No target",
            ],
        ),
        (
            serde_json::json!({"error": {"code": "InvalidArgument", "message": "Invalid rule configuration"}}),
            vec!["Invalid rule configuration"],
        ),
        (
            serde_json::json!({"title": "Bad Request", "detail": "The body is not a rule"}),
            vec!["The body is not a rule"],
        ),
        (
            serde_json::json!({"errors": ["Invalid query: unbalanced parenthesis"]}),
            vec!["Invalid query: unbalanced parenthesis"],
        ),
    ] {
        let stand = Stand::start().await;
        Mock::given(method("POST"))
            .and(path(VALIDATION))
            .respond_with(ResponseTemplate::new(400).set_body_json(body.clone()))
            .expect(1)
            .mount(&stand.server)
            .await;
        let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
            .await
            .unwrap();
        let failure = outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, "datadog_rule_invalid", "{body}");
        assert_eq!(
            failure.message,
            format!(
                "POST /api/v2/security_monitoring/rules/validation: HTTP 400: {}",
                errors.join("; ")
            ),
            "{body}"
        );
        let listed: Vec<String> = serde_json::from_str(
            &failure
                .fields
                .iter()
                .find(|(key, _)| *key == "errors")
                .unwrap()
                .1,
        )
        .unwrap();
        assert_eq!(listed, errors, "{body}");
        assert!(!failure.message.contains('{'), "{}", failure.message);
    }
}

#[tokio::test]
async fn an_invalid_body_fails_with_datadog_s_errors_before_any_write() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .respond_with(ResponseTemplate::new(400).set_body_json(serde_json::json!({
            "errors": ["Invalid query: unbalanced parenthesis", "keepAlive is too long"]
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, "datadog_rule_invalid");
    assert!(
        failure.message.contains("unbalanced parenthesis"),
        "{}",
        failure.message
    );
    assert_eq!(
        failure.fields,
        vec![(
            "errors",
            r#"["Invalid query: unbalanced parenthesis","keepAlive is too long"]"#.to_owned()
        )]
    );
    assert_eq!(outcome.state, IdChange::Keep);
}

#[tokio::test]
async fn a_default_rule_is_never_changed_nor_deleted() {
    for action in [Action::Update(ID.to_owned()), Action::Delete(permit(ID))] {
        let stand = Stand::start().await;
        let mut default = stored(1);
        default["isDefault"] = true.into();
        default["name"] = "Something else".into();
        stand.stored(default).await;
        stand.validation(204, 0).await;
        stand.no_writes().await;
        let outcome = deploy_rule(&stand.session(), &rule(action.clone()))
            .await
            .unwrap();
        assert_eq!(
            failure_code(&outcome),
            Some("datadog_rule_default"),
            "{action:?}"
        );
        assert_eq!(outcome.state, IdChange::Keep);
    }
}

/// A marked update whose recorded rule is gone (a `404`, or `isDeleted`)
/// writes nothing and reports it gone: the deployer looks it up by its tag,
/// then adopts a copy or creates it again (RFC 0041, row 3b), whatever the
/// rule's refusal of a new id says.
#[tokio::test]
async fn a_rule_gone_is_reported_gone_and_nothing_is_written() {
    for gone in [
        None,
        Some(serde_json::json!({"id": ID, "isDeleted": true, "version": 3})),
    ] {
        for refusal in [false, true] {
            let stand = Stand::start().await;
            let get = Mock::given(method("GET")).and(path(format!("{RULES}/{ID}")));
            match &gone {
                None => get.respond_with(ResponseTemplate::new(404)),
                Some(rule) => {
                    get.respond_with(ResponseTemplate::new(200).set_body_json(rule.clone()))
                }
            }
            .expect(1)
            .mount(&stand.server)
            .await;
            stand.validation(204, 0).await;
            stand.no_writes().await;
            let rule = RuleDeploy {
                recreate_refusal: refusal.then(|| {
                    (
                        "deployment_state_unpersisted",
                        "a CI preview run cannot keep a new id".to_owned(),
                    )
                }),
                marked: true,
                ..update()
            };
            let outcome = deploy_rule(&stand.session(), &rule).await.unwrap();
            assert!(outcome.gone, "{gone:?} {refusal}");
            assert_eq!(warnings(&outcome), Vec::<&str>::new());
            assert_eq!(failure_code(&outcome), None);
            assert_eq!(outcome.state, IdChange::Keep);
            assert_eq!(outcome.calls, ["GET"]);
        }
    }
}

/// An unmarked update (an SDK request naming no uuid) whose recorded rule is
/// gone keeps the by-id answer: it is created again, `datadog_rule_recreated`,
/// and the new id recorded; it is never reported gone.
#[tokio::test]
async fn an_unmarked_rule_gone_is_created_again_and_its_new_id_recorded() {
    for gone in [
        None,
        Some(serde_json::json!({"id": ID, "isDeleted": true, "version": 3})),
    ] {
        let stand = Stand::start().await;
        let get = Mock::given(method("GET")).and(path(format!("{RULES}/{ID}")));
        match &gone {
            None => get.respond_with(ResponseTemplate::new(404)),
            Some(rule) => get.respond_with(ResponseTemplate::new(200).set_body_json(rule.clone())),
        }
        .expect(1)
        .mount(&stand.server)
        .await;
        stand.validation(204, 1).await;
        stand.creates(&[200], "new-id0-abc").await;
        let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
        assert!(!outcome.gone, "{gone:?}");
        assert_eq!(warnings(&outcome), ["datadog_rule_recreated"], "{gone:?}");
        assert_eq!(outcome.state, IdChange::Record("new-id0-abc".to_owned()));
    }
}

/// An unmarked update whose recorded rule is gone, in a run that cannot keep
/// a new id, fails with the refusal and creates nothing.
#[tokio::test]
async fn an_unmarked_rule_gone_is_not_created_again_when_its_id_could_not_be_kept() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.validation(204, 0).await;
    stand.no_writes().await;
    let refused = RuleDeploy {
        recreate_refusal: Some((
            "deployment_state_unpersisted",
            "a CI preview run cannot keep a new id".to_owned(),
        )),
        ..update()
    };
    let outcome = deploy_rule(&stand.session(), &refused).await.unwrap();
    assert!(!outcome.gone);
    assert_eq!(warnings(&outcome), ["datadog_rule_recreated"]);
    assert_eq!(failure_code(&outcome), Some("deployment_state_unpersisted"));
}

/// The org's listing, one page: a custom rule of another id.
fn other_rule() -> Vec<serde_json::Value> {
    vec![listed("other-rule-1", &[])]
}

/// The `404` Datadog's read of rule [`ID`] answers (its body names no rule).
async fn read_404(stand: &Stand) {
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(
            ResponseTemplate::new(404).set_body_json(serde_json::json!({"errors": ["Not found"]})),
        )
        .expect(1)
        .mount(&stand.server)
        .await;
}

/// A rule to disable or delete whose read answers `404` (which a route
/// answers too) is forgotten only once the org's listing, taken after the
/// `404`, lacks its id (#3849): one listing, no write. A deletion deleted
/// nothing: it is gone already; a disable is not.
#[tokio::test]
async fn disabling_or_deleting_a_rule_gone_forgets_it() {
    for (action, disable) in [
        (Action::Update(ID.to_owned()), true),
        (Action::Delete(permit(ID)), false),
    ] {
        let stand = Stand::start().await;
        read_404(&stand).await;
        stand.page(0, other_rule()).await;
        stand.no_writes().await;
        let outcome = deploy_rule(
            &stand.session(),
            &RuleDeploy {
                disable,
                ..rule(action)
            },
        )
        .await
        .unwrap();
        assert_eq!(warnings(&outcome), ["datadog_rule_missing"]);
        assert_eq!(outcome.state, IdChange::Forget);
        assert_eq!(outcome.failure, None);
        assert_eq!(outcome.calls, ["GET", "GET rules"]);
        assert_eq!(
            outcome.done,
            (!disable).then(|| (opentide_connectors::connector::RULE_GONE, ID.to_owned()))
        );
    }
}

/// A marked rule to disable or delete whose `404` the listing confirms is
/// forgotten and reported gone, with no warning of its own: the deployer
/// looks it up by its tag (row 3b). A deletion still deleted nothing.
#[tokio::test]
async fn disabling_or_deleting_a_marked_rule_gone_reports_it_gone() {
    for (action, disable) in [
        (Action::Update(ID.to_owned()), true),
        (Action::Delete(permit(ID)), false),
    ] {
        let stand = Stand::start().await;
        read_404(&stand).await;
        stand.page(0, other_rule()).await;
        stand.no_writes().await;
        let outcome = deploy_rule(
            &stand.session(),
            &RuleDeploy {
                disable,
                marked: true,
                ..rule(action)
            },
        )
        .await
        .unwrap();
        assert!(outcome.gone, "{disable}");
        assert_eq!(warnings(&outcome), Vec::<&str>::new());
        assert_eq!(outcome.state, IdChange::Forget);
        assert_eq!(outcome.failure, None);
        assert_eq!(
            outcome.done,
            (!disable).then(|| (opentide_connectors::connector::RULE_GONE, ID.to_owned()))
        );
    }
}

/// A read that fails any other way than `404` (a `422` here) says nothing of
/// the rule's being gone: the rule fails with the answer, nothing is
/// listed, created, changed or deleted, and its id is kept.
#[tokio::test]
async fn a_read_refused_other_than_404_fails_the_rule_and_keeps_the_id() {
    for (action, disable) in [
        (Action::Update(ID.to_owned()), false),
        (Action::Update(ID.to_owned()), true),
        (Action::Delete(permit(ID)), false),
    ] {
        let stand = Stand::start().await;
        Mock::given(method("GET"))
            .and(path(format!("{RULES}/{ID}")))
            .respond_with(
                ResponseTemplate::new(422)
                    .set_body_json(serde_json::json!({"errors": ["Unprocessable"]})),
            )
            .expect(1)
            .mount(&stand.server)
            .await;
        stand.no_writes().await;
        let outcome = deploy_rule(
            &stand.session(),
            &RuleDeploy {
                disable,
                ..rule(action.clone())
            },
        )
        .await
        .unwrap();
        assert_eq!(
            failure_code(&outcome),
            Some("datadog_request_failed"),
            "{action:?} {disable}"
        );
        assert!(warnings(&outcome).is_empty(), "{action:?} {disable}");
        assert_eq!(outcome.state, IdChange::Keep, "{action:?} {disable}");
        assert_eq!(outcome.done, None, "{action:?} {disable}");
        assert_eq!(outcome.calls, ["GET"], "{action:?} {disable}");
    }
}

/// A rule the read says `isDeleted: true` (a 2xx that names the rule) is
/// gone as read: no listing (#3849).
#[tokio::test]
async fn a_deletion_of_a_rule_read_deleted_is_gone_without_a_listing() {
    let stand = Stand::start().await;
    stand
        .stored(serde_json::json!({"id": ID, "isDeleted": true, "version": 3}))
        .await;
    stand.no_writes().await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Delete(permit(ID))))
        .await
        .unwrap();
    assert_eq!(
        outcome.done,
        Some((opentide_connectors::connector::RULE_GONE, ID.to_owned()))
    );
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(outcome.calls, ["GET"]);
    assert!(stand.requests("GET", RULES).await.is_empty());
}

/// A `404` the org's listing does not confirm fails the rule and keeps its
/// id (#3849): the listing still holds the id, a page of it fails (the
/// second, after a full first page), or it is not a list. Nothing is
/// written. The same for a disable.
#[tokio::test]
async fn a_404_the_listing_does_not_confirm_fails_and_keeps_the_id() {
    let head = format!(
        "GET {RULES}/{ID}: HTTP 404, which a route answers too, so Datadog rule {ID} is not \
         known gone: "
    );
    let full: Vec<serde_json::Value> = (0..100).map(|at| listed(&format!("r-{at}"), &[])).collect();
    for disable in [false, true] {
        for case in 0..3 {
            let stand = Stand::start().await;
            read_404(&stand).await;
            stand.no_writes().await;
            let shown = match case {
                0 => {
                    stand
                        .page(0, vec![listed("other", &[]), listed(ID, &[])])
                        .await;
                    "the org's rule listing still holds the rule".to_owned()
                }
                1 => {
                    stand.page_of(0, full.clone(), 101).await;
                    Mock::given(method("GET"))
                        .and(path(RULES))
                        .and(query_param("page[number]", "1"))
                        .respond_with(ResponseTemplate::new(500))
                        .expect(1)
                        .mount(&stand.server)
                        .await;
                    format!(
                        "listing the org's rules to confirm it gone failed (GET \
                         {RULES}?page%5Bsize%5D=100&page%5Bnumber%5D=1: HTTP 500: \
                         HTTP 500 with an empty body)"
                    )
                }
                _ => {
                    Mock::given(method("GET"))
                        .and(path(RULES))
                        .respond_with(
                            ResponseTemplate::new(200).set_body_json(serde_json::json!([])),
                        )
                        .expect(1)
                        .mount(&stand.server)
                        .await;
                    format!(
                        "listing the org's rules to confirm it gone failed (GET \
                         {RULES}?page%5Bsize%5D=100&page%5Bnumber%5D=0: HTTP 200: the answer \
                         is not a list of rules)"
                    )
                }
            };
            let deploy = if disable {
                RuleDeploy {
                    disable: true,
                    ..update()
                }
            } else {
                rule(Action::Delete(permit(ID)))
            };
            let outcome = deploy_rule(&stand.session(), &deploy).await.unwrap();
            let failure = outcome.failure.as_ref().unwrap();
            assert_eq!(failure.code, "datadog_request_failed", "{case}");
            assert_eq!(
                failure.message,
                format!("{head}{shown}; its id is kept"),
                "{case}"
            );
            assert_eq!(outcome.state, IdChange::Keep, "{case}");
            assert_eq!(outcome.done, None, "{case}");
            assert!(warnings(&outcome).is_empty(), "{case}");
            assert_eq!(outcome.calls, ["GET", "GET rules"], "{case}");
        }
    }
}

/// A rule gone between the read and the `DELETE` (`404`, confirmed by the
/// org's listing): nothing was deleted, so the deletion is gone already, not
/// a delete (#3849). A listing that still holds the rule fails it and keeps
/// its id.
#[tokio::test]
async fn a_deletion_answered_404_deleted_nothing() {
    for held in [false, true] {
        let stand = Stand::start().await;
        stand.stored(stored(5)).await;
        Mock::given(method("DELETE"))
            .and(path(format!("{RULES}/{ID}")))
            .respond_with(ResponseTemplate::new(404))
            .expect(1)
            .mount(&stand.server)
            .await;
        let mut rules = other_rule();
        if held {
            rules.push(listed(ID, &[]));
        }
        stand.page(0, rules).await;
        let outcome = deploy_rule(&stand.session(), &rule(Action::Delete(permit(ID))))
            .await
            .unwrap();
        assert_eq!(outcome.calls, ["GET", "DELETE", "GET rules"]);
        if held {
            assert_eq!(
                outcome
                    .failure
                    .as_ref()
                    .map(|failure| failure.message.as_str()),
                Some(
                    format!(
                        "DELETE {RULES}/{ID}: HTTP 404, which a route answers too, so Datadog \
                         rule {ID} is not known gone: the org's rule listing still holds the \
                         rule; its id is kept"
                    )
                    .as_str()
                )
            );
            assert_eq!(outcome.state, IdChange::Keep);
            assert_eq!(outcome.done, None);
        } else {
            assert_eq!(
                outcome.done,
                Some((opentide_connectors::connector::RULE_GONE, ID.to_owned()))
            );
            assert_eq!(warnings(&outcome), ["datadog_rule_missing"]);
            assert_eq!(outcome.state, IdChange::Forget);
        }
    }
}

/// A `DELETE` a gateway answered (`504`) is sent again; a `404` to that
/// resend, once the org's listing lacks the id, is the earlier copy's work,
/// so the rule was deleted, not gone (#3911). A `429`, which Datadog did not
/// take, followed by a `404` is still gone, and so is a resend after a
/// gateway's answer to the read alone. A listing that still holds the id
/// fails the resent delete and keeps the id.
#[tokio::test]
async fn a_404_to_a_delete_resent_after_a_gateway_answer_is_a_delete() {
    for (first, held, done, said) in [
        (504, false, Some("datadog_rule_deleted"), &[][..]),
        (502, false, Some("datadog_rule_deleted"), &[][..]),
        (
            429,
            false,
            Some(opentide_connectors::connector::RULE_GONE),
            &["datadog_rule_missing"][..],
        ),
        (504, true, None, &[][..]),
    ] {
        let stand = Stand::start().await;
        stand.stored(stored(5)).await;
        Mock::given(method("DELETE"))
            .and(path(format!("{RULES}/{ID}")))
            .respond_with(ResponseTemplate::new(first).insert_header("X-RateLimit-Reset", "1"))
            .up_to_n_times(1)
            .with_priority(1)
            .expect(1)
            .mount(&stand.server)
            .await;
        Mock::given(method("DELETE"))
            .and(path(format!("{RULES}/{ID}")))
            .respond_with(ResponseTemplate::new(404))
            .with_priority(2)
            .expect(1)
            .mount(&stand.server)
            .await;
        let mut rules = other_rule();
        if held {
            rules.push(listed(ID, &[]));
        }
        stand.page(0, rules).await;
        let outcome = deploy_rule(&stand.session(), &rule(Action::Delete(permit(ID))))
            .await
            .unwrap();
        assert_eq!(
            outcome.done,
            done.map(|done| (done, ID.to_owned())),
            "{first}"
        );
        assert_eq!(warnings(&outcome), said, "{first}");
        let kept = if held {
            IdChange::Keep
        } else {
            IdChange::Forget
        };
        assert_eq!(outcome.state, kept, "{first}");
        assert_eq!(
            failure_code(&outcome),
            held.then_some("datadog_request_failed"),
            "{first}"
        );
        assert_eq!(stand.slept().len(), 1, "{first}");
    }
    // The read answered `502` once, then the rule; the one `DELETE` answered
    // `404`: nothing was resent, the rule is gone.
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(502))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.stored(stored(5)).await;
    Mock::given(method("DELETE"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(404))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.page(0, other_rule()).await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Delete(permit(ID))))
        .await
        .unwrap();
    assert_eq!(
        outcome.done,
        Some((opentide_connectors::connector::RULE_GONE, ID.to_owned()))
    );
}

/// Through the platform: a deletion of a rule Datadog no longer has (its
/// read `404`, the listing without it) sends no `DELETE` and is gone, one it
/// holds is a delete.
#[tokio::test]
async fn the_platform_reports_a_deletion_of_a_rule_gone_as_gone() {
    let platform = Datadog::new();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.page(0, other_rule()).await;
    stand.no_writes().await;
    let done = deployer
        .deploy(
            stand.cx(),
            &DeployRequest::new(ID, Operation::Delete, b"null".to_vec()),
        )
        .await
        .unwrap();
    assert!(done.gone());
    let stand = Stand::start().await;
    stand.stored(stored(5)).await;
    Mock::given(method("DELETE"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(204))
        .expect(1)
        .mount(&stand.server)
        .await;
    let done = deployer
        .deploy(
            stand.cx(),
            &DeployRequest::new(ID, Operation::Delete, b"null".to_vec()),
        )
        .await
        .unwrap();
    assert!(!done.gone());
    assert_eq!(done.events[0].name, "datadog_rule_deleted");
}

#[tokio::test]
async fn a_deletion_reads_the_rule_then_deletes_it() {
    let stand = Stand::start().await;
    stand.stored(stored(5)).await;
    Mock::given(method("DELETE"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(204))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Delete(permit(ID))))
        .await
        .unwrap();
    assert_eq!(outcome.done, Some(("datadog_rule_deleted", ID.to_owned())));
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(outcome.calls, ["GET", "DELETE"]);
}

const UUID_TAG: &str = "opentide_uuid:2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11";

/// A rule of the org's listing.
fn listed(id: &str, tags: &[&str]) -> serde_json::Value {
    serde_json::json!({"id": id, "name": id, "tags": tags, "isDefault": false})
}

impl Stand {
    /// Answers the creates with `statuses`, one after another, a `200`'s
    /// with the rule `id`.
    async fn creates(&self, statuses: &[u16], id: &str) {
        for (at, status) in statuses.iter().enumerate() {
            let mut answer = ResponseTemplate::new(*status);
            if *status == 200 {
                let mut rule = stored(1);
                rule["id"] = id.into();
                answer = answer.set_body_json(rule);
            }
            Mock::given(method("POST"))
                .and(path(RULES))
                .respond_with(answer)
                .up_to_n_times(1)
                .with_priority(u8::try_from(at + 1).unwrap())
                .expect(1)
                .mount(&self.server)
                .await;
        }
    }

    /// Answers the listing's page `number` with `rules`.
    /// Page *number* of the listing, the last: the org's total is the rules of
    /// the full pages before it and its own.
    async fn page(&self, number: usize, rules: Vec<serde_json::Value>) {
        let total = number * 100 + rules.len();
        self.page_of(number, rules, total).await;
    }

    /// The whole listing, in one page, for one request.
    async fn page_once(&self, rules: Vec<serde_json::Value>) {
        let total = rules.len();
        Mock::given(method("GET"))
            .and(path(RULES))
            .and(query_param("page[number]", "0"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "data": rules,
                "meta": {"page": {"total_count": total}},
            })))
            .up_to_n_times(1)
            .expect(1)
            .mount(&self.server)
            .await;
    }

    /// Page *number* of the listing, the answer counting *total* rules.
    async fn page_of(&self, number: usize, rules: Vec<serde_json::Value>, total: usize) {
        Mock::given(method("GET"))
            .and(path(RULES))
            .and(query_param("page[size]", "100"))
            .and(query_param("page[number]", number.to_string()))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "data": rules,
                "meta": {"page": {"total_count": total}},
            })))
            .expect(1)
            .mount(&self.server)
            .await;
    }
}

/// #3433: a create that got a 5xx is looked for in the org's listing; a
/// listing that fails keeps it unconfirmed, and it is never sent again.
#[tokio::test]
async fn a_create_unconfirmed_whose_listing_fails_stays_unconfirmed() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    stand.creates(&[503], ID).await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(500))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_create_unconfirmed"));
    let failure = outcome.failure.as_ref().unwrap();
    assert!(failure.message.contains("got HTTP 503"), "{failure:?}");
    let listing = failure
        .fields
        .iter()
        .find(|(key, _)| *key == "listing")
        .map(|(_, value)| value.as_str())
        .unwrap();
    assert!(listing.contains("HTTP 500"), "{listing}");
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.calls, ["POST validation", "POST", "GET rules"]);
    assert!(stand.slept().is_empty());
}

/// #3433: no rule of the org holds the uuid tag, so the create is sent once
/// more; a default rule that holds it, and rules tagged with another uuid,
/// are not the rule.
#[tokio::test]
async fn a_create_unconfirmed_and_not_listed_is_sent_once_more() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    stand.creates(&[503, 200], "second-id").await;
    let mut default = listed("default-id", &[UUID_TAG]);
    default["isDefault"] = true.into();
    stand
        .page(
            0,
            vec![
                listed(
                    "other-id",
                    &["opentide_uuid:00000000-0000-4000-8000-000000000000"],
                ),
                default,
            ],
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(outcome.failure, None);
    assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
    assert_eq!(
        outcome.done,
        Some(("datadog_rule_created", "second-id".to_owned()))
    );
    assert_eq!(outcome.state, IdChange::Record("second-id".to_owned()));
    assert_eq!(
        outcome.calls,
        ["POST validation", "POST", "GET rules", "POST"]
    );
}

/// #3433: the create sent once more goes unanswered too: unconfirmed, and
/// not sent a third time.
#[tokio::test]
async fn a_create_sent_once_more_and_unconfirmed_again_fails() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    stand.creates(&[503, 504], ID).await;
    stand.page(0, Vec::new()).await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_create_unconfirmed"));
    assert!(
        outcome
            .failure
            .as_ref()
            .unwrap()
            .message
            .contains("got HTTP 504"),
        "{:?}",
        outcome.failure
    );
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(stand.requests("POST", RULES).await.len(), 2);
}

/// #3433: one rule of the org holds the uuid tag (on the listing's second
/// page): its id is recorded as the create's, with a warning, and nothing
/// is sent again.
#[tokio::test]
async fn a_create_unconfirmed_and_listed_once_records_that_rule() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    stand.creates(&[502], ID).await;
    let full: Vec<serde_json::Value> = (0..100)
        .map(|at| listed(&format!("rule-{at}"), &["source:okta"]))
        .collect();
    stand.page_of(0, full, 101).await;
    // The match is the whole tag, trimmed, in the case deploy writes.
    stand
        .page(
            1,
            vec![listed(
                "found-id",
                &["source:okta", &format!(" {UUID_TAG} ")],
            )],
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(outcome.failure, None);
    assert_eq!(warnings(&outcome), ["datadog_create_confirmed"]);
    let warning = &outcome.warnings[0];
    assert!(
        warning.message.contains("Datadog rule found-id"),
        "{warning:?}"
    );
    assert!(
        warning
            .fields
            .iter()
            .any(|(key, value)| *key == "detail" && value.contains("HTTP 502")),
        "{warning:?}"
    );
    assert_eq!(
        outcome.done,
        Some(("datadog_rule_created", "found-id".to_owned()))
    );
    assert_eq!(outcome.state, IdChange::Record("found-id".to_owned()));
    assert_eq!(outcome.calls, ["POST validation", "POST", "GET rules"]);
}

/// A block may be tagged as another rule (`opentide_uuid:` in its own `tags`,
/// before the one compile adds): an unconfirmed create is not settled by that
/// other rule, whose id would be recorded as this one's and updated next.
#[tokio::test]
async fn a_create_unconfirmed_is_not_another_rule_the_block_is_tagged_as() {
    const OTHER: &str = "opentide_uuid:00000000-0000-4000-8000-000000000001";
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    stand.creates(&[502], ID).await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": [listed("other-id", &[OTHER])],
            "meta": {"page": {"total_count": 1}},
        })))
        .mount(&stand.server)
        .await;
    let mut rule = rule(Action::Create);
    let tags = rule.body.as_object_mut().unwrap().get_mut("tags").unwrap();
    let Json::Array(tags) = tags else {
        panic!("the body has tags");
    };
    tags.insert(0, OTHER.into());
    let outcome = deploy_rule(&stand.session(), &rule).await.unwrap();
    assert_eq!(outcome.state, IdChange::Keep, "{outcome:?}");
    assert_eq!(failure_code(&outcome), Some("datadog_create_unconfirmed"));
}

/// A body whose one tag names another rule than the request is not sent: what
/// it made would be found as that rule.
#[tokio::test]
async fn a_body_tagged_as_another_rule_is_not_sent() {
    let stand = Stand::start().await;
    stand.no_writes().await;
    let other = "00000000-0000-4000-8003-0000000000fe";
    let request = DeployRequest::new(other, Operation::Create, golden_bytes()).adopting();
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    assert!(
        error.failure.message.contains("tag of another rule"),
        "{error:?}"
    );
}

/// #3433: two rules of the org hold the uuid tag: the rule fails naming
/// both, and records neither.
#[tokio::test]
async fn a_create_unconfirmed_and_listed_twice_fails_naming_both() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    stand.creates(&[503], ID).await;
    stand
        .page(
            0,
            vec![
                listed("first-id", &[UUID_TAG]),
                listed("second-id", &[UUID_TAG]),
            ],
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_rule_duplicated"));
    let message = &outcome.failure.as_ref().unwrap().message;
    assert!(message.contains("hold 2 tagged"), "{message}");
    assert!(message.contains("first-id, second-id"), "{message}");
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.done, None);
}

/// #3433: a create that got no answer at all is looked for too.
#[tokio::test]
async fn a_create_with_no_answer_is_looked_for_in_the_listing() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_delay(Duration::from_secs(5)))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.page(0, vec![listed("found-id", &[UUID_TAG])]).await;
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
         app_key = \"$DD_APP_KEY\"\napi_url = \"{}/\"\n",
        stand.server.uri()
    ))
    .unwrap();
    let defaults = opentide_connectors::http::HttpSettings {
        timeout: Duration::from_millis(300),
        ..datadog::http_defaults()
    };
    let tenant = Tenant::from_setup(
        "datadog",
        "datadog-eu",
        &setup,
        &Stand::env(),
        Resolve::Required,
        &defaults,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &Stand::env(), None).unwrap();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &stand.cancel,
    };
    let session = Session::new(cx, Arc::clone(&stand.clock) as Arc<dyn Clock>).unwrap();
    let outcome = deploy_rule(&session, &rule(Action::Create)).await.unwrap();
    assert_eq!(warnings(&outcome), ["datadog_create_confirmed"]);
    assert_eq!(outcome.state, IdChange::Record("found-id".to_owned()));
}

/// A create cancelled (Ctrl-C) stops the tenant as cancelled: it is not
/// read as unconfirmed, even for a rule that carries no uuid tag to look for.
#[tokio::test]
async fn a_cancelled_create_stops_the_tenant_and_is_not_unconfirmed() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_delay(Duration::from_secs(30)))
        .mount(&stand.server)
        .await;
    let mut untagged = rule(Action::Create);
    if let Json::Object(body) = &mut untagged.body {
        body.insert("tags".into(), Json::Array(Vec::new()));
    }
    let cancel = stand.cancel.clone();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(300)).await;
        cancel.cancel();
    });
    let stopped = deploy_rule(&stand.session(), &untagged).await.unwrap_err();
    assert!(
        matches!(stopped.error.as_deref(), Some(ConnectorError::Cancelled)),
        "{stopped:?}"
    );
    assert!(stand.requests("GET", RULES).await.is_empty());
}

/// #3433: a listing that is not one keeps the create unconfirmed.
#[tokio::test]
async fn a_listing_that_is_not_a_list_keeps_the_create_unconfirmed() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    stand.creates(&[503], ID).await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"data": {}})))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_create_unconfirmed"));
    let failure = outcome.failure.as_ref().unwrap();
    assert!(
        failure
            .fields
            .iter()
            .any(|(key, value)| *key == "listing" && value.contains("not a list of rules")),
        "{failure:?}"
    );
}

#[tokio::test]
async fn a_429_waits_out_the_reset_and_sends_the_same_request_again() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "7"))
        .up_to_n_times(2)
        .mount(&stand.server)
        .await;
    stand.validation(204, 1).await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "3"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(1)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Record(ID.to_owned()));
    assert_eq!(
        stand.slept(),
        [
            Duration::from_secs(7),
            Duration::from_secs(7),
            Duration::from_secs(3)
        ]
    );
}

/// #3415: rules deployed at once each wait out their own `429` and send
/// the same request again; the others are not held back, and the run's
/// listings are shared.
#[tokio::test]
async fn rules_deployed_at_once_each_wait_out_their_own_rate_limit() {
    let stand = Stand::start().await;
    stand.validation(204, 2).await;
    let limited = rule(Action::Create);
    let mut other = rule(Action::Create);
    if let Json::Object(body) = &mut other.body {
        body.insert("name".into(), Json::Str("Other".to_owned()));
    }
    Mock::given(method("POST"))
        .and(path(RULES))
        .and(body_partial_json(serde_json::json!({"name": "Other"})))
        .respond_with(ResponseTemplate::new(200).set_body_json({
            let mut rule = stored(1);
            rule["id"] = "other-id".into();
            rule
        }))
        .expect(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "4"))
        .up_to_n_times(1)
        .with_priority(2)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(1)))
        .expect(1)
        .with_priority(3)
        .mount(&stand.server)
        .await;
    let listings = datadog::Listings::default();
    let first = stand.session();
    let second = stand.session();
    let (limited, other) = tokio::join!(
        datadog::deploy_rule_with(&first, &limited, &listings),
        datadog::deploy_rule_with(&second, &other, &listings),
    );
    let (limited, other) = (limited.unwrap(), other.unwrap());
    assert_eq!(limited.state, IdChange::Record(ID.to_owned()));
    assert_eq!(other.state, IdChange::Record("other-id".to_owned()));
    assert_eq!(stand.slept(), [Duration::from_secs(4)]);
    assert_eq!(stand.requests("POST", RULES).await.len(), 3);
}

#[tokio::test]
async fn a_long_or_endless_rate_limit_fails_the_rule() {
    // A reset more than 120 seconds away is not waited for.
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "500"))
        .expect(1)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &rule(Action::Create))
        .await
        .unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_rate_limited"));
    assert!(stand.slept().is_empty());
    // Three waits, then the rule fails.
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "1"))
        .expect(4)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_rate_limited"));
    assert_eq!(stand.slept(), vec![Duration::from_secs(1); 3]);
}

/// One request is sent at most four times, whatever mix of gateway
/// failures and rate limits answers it (#2629): the resends share one
/// budget of three, so a 502 then three 429s fail the rule, where seven
/// sends were made before.
#[tokio::test]
async fn gateway_failures_and_rate_limits_share_one_budget_of_resends() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(502))
        .up_to_n_times(1)
        .expect(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "1"))
        .up_to_n_times(3)
        .expect(3)
        .mount(&stand.server)
        .await;
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(7)))
        .expect(0)
        .mount(&stand.server)
        .await;
    let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
    assert_eq!(failure_code(&outcome), Some("datadog_rate_limited"));
    assert_eq!(
        stand.slept(),
        [
            Duration::from_millis(500),
            Duration::from_secs(1),
            Duration::from_secs(1)
        ]
    );
}

#[tokio::test]
async fn a_gateway_failure_of_a_read_is_retried_on_the_shared_policy() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(502))
        .up_to_n_times(2)
        .mount(&stand.server)
        .await;
    stand.stored(stored(7)).await;
    let outcome = deploy_rule(&stand.session(), &update()).await.unwrap();
    assert_eq!(outcome.done, Some(("rule_unchanged", ID.to_owned())));
    assert_eq!(
        stand.slept(),
        [Duration::from_millis(500), Duration::from_secs(1)]
    );
}

/// A `GET` answered `502` on every send is sent four times (the first and
/// three resends) and the last answer is the caller's to judge: the reply,
/// not a rate-limit failure, since no send was rate limited.
#[tokio::test]
async fn a_read_answered_502_every_time_gives_the_last_answer_after_four_sends() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(502))
        .expect(4)
        .mount(&stand.server)
        .await;
    let reply = stand
        .session()
        .request(&Method::GET, RULES, None, None)
        .await
        .unwrap();
    assert_eq!(reply.answer.status, 502);
    assert_eq!(
        stand.slept(),
        [
            Duration::from_millis(500),
            Duration::from_secs(1),
            Duration::from_secs(2)
        ]
    );
}

/// Only a gateway's answer (502 to 504) is resent: a `408` is the caller's
/// to judge at once, though the retry policy calls it transient.
#[tokio::test]
async fn a_read_answered_408_is_not_sent_again() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(408))
        .expect(1)
        .mount(&stand.server)
        .await;
    let reply = stand
        .session()
        .request(&Method::GET, RULES, None, None)
        .await
        .unwrap();
    assert_eq!(reply.answer.status, 408);
    assert!(stand.slept().is_empty());
}

/// A write that got a gateway's answer reached the tenant: it is not sent
/// again, and the answer comes back as it is.
#[tokio::test]
async fn a_write_answered_502_is_not_sent_again() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(502))
        .expect(1)
        .mount(&stand.server)
        .await;
    let reply = stand
        .session()
        .request(
            &Method::POST,
            RULES,
            Some(&Json::Object(opentide_core::json::Object::default())),
            None,
        )
        .await
        .unwrap();
    assert_eq!(reply.answer.status, 502);
    assert!(stand.slept().is_empty());
}

/// A read whose connection was never made is sent again, up to three
/// times, after the backoff; the failure is the last one.
#[tokio::test]
async fn a_read_that_cannot_connect_is_sent_again_after_the_backoff() {
    let stand = Stand::unreachable().await;
    let failure = stand
        .session()
        .request(&Method::GET, RULES, None, None)
        .await
        .unwrap_err();
    assert!(
        matches!(
            failure,
            datadog::Failure::NoAnswer(ConnectorError::Unreachable { .. })
        ),
        "{failure:?}"
    );
    assert_eq!(
        stand.slept(),
        [
            Duration::from_millis(500),
            Duration::from_secs(1),
            Duration::from_secs(2)
        ]
    );
}

/// A write whose connection was never made is not sent again here: the
/// failure comes back at once and nothing waits.
#[tokio::test]
async fn a_write_that_cannot_connect_is_not_sent_again() {
    let stand = Stand::unreachable().await;
    let failure = stand
        .session()
        .request(
            &Method::POST,
            RULES,
            Some(&Json::Object(opentide_core::json::Object::default())),
            None,
        )
        .await
        .unwrap_err();
    assert!(
        matches!(
            failure,
            datadog::Failure::NoAnswer(ConnectorError::Unreachable { .. })
        ),
        "{failure:?}"
    );
    assert!(stand.slept().is_empty());
}

/// The tenant's HTTP settings: 30 s a request (the library's default is
/// 120 s) and no transport retries, since the session waits out rate limits
/// itself.
#[test]
fn the_tenant_is_reached_with_a_30_second_timeout_and_no_transport_retries() {
    let settings = datadog::http_defaults();
    assert_eq!(settings.timeout, Duration::from_secs(30));
    assert_eq!(
        settings.retry,
        opentide_connectors::retry::RetryPolicy::none()
    );
}

/// A rate limit that outlasts the waits fails the rule's live check with
/// `datadog_rate_limited`; it is never a pass.
#[tokio::test]
async fn a_rate_limit_that_outlasts_the_waits_fails_the_live_check_of_a_rule() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .respond_with(ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "500"))
        .expect(1)
        .mount(&stand.server)
        .await;
    let check = datadog::check_rule(&stand.session(), &golden())
        .await
        .unwrap();
    assert_eq!(check.errors.len(), 1, "{:?}", check.errors);
    assert!(
        check.errors[0].starts_with("datadog_rate_limited: POST "),
        "{}",
        check.errors[0]
    );
}

/// A search reads one event more than the limit, at most the limit every
/// platform shares (#3416: `MAX_QUERY_LIMIT`, which `opentide query --limit`
/// refuses past), so a cut search says `truncated`; Logs Search's pages are
/// 5,000 events at most.
#[tokio::test]
async fn a_search_reads_one_event_past_the_shared_limit_and_says_it_is_cut() {
    use opentide_connectors::connector::MAX_QUERY_LIMIT;
    for (limit, shown) in [
        (MAX_QUERY_LIMIT, MAX_QUERY_LIMIT),
        // A caller past the cap (the SDK and the command line refuse one)
        // reads no more.
        (MAX_QUERY_LIMIT + 7, MAX_QUERY_LIMIT),
    ] {
        let stand = Stand::start().await;
        let events: Vec<serde_json::Value> = (0..=MAX_QUERY_LIMIT + 3)
            .map(|n| serde_json::json!({"id": format!("e{n}"), "attributes": {"service": "okta"}}))
            .collect();
        Mock::given(method("POST"))
            .and(path(SEARCH))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "data": events,
                "meta": {"page": {"after": "next"}, "status": "done"},
            })))
            .expect(1)
            .mount(&stand.server)
            .await;
        let request = QueryRequest {
            limit,
            ..QueryRequest::new("source:okta", "datadog", window())
        };
        let outcome = datadog::run_query(&stand.session(), &request)
            .await
            .unwrap();
        assert_eq!(outcome.rows.len(), shown, "{limit}");
        assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
        assert!(outcome.truncated, "{limit}");
        let names: Vec<&str> = outcome.columns.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["id", "service"]);
        let sent = stand.requests("POST", SEARCH).await;
        let body: serde_json::Value = serde_json::from_slice(&sent[0].body).unwrap();
        assert_eq!(body["page"]["limit"], 5000, "{limit}");
    }
}

/// A search that holds exactly the limit is not cut.
#[tokio::test]
async fn a_search_that_holds_exactly_the_limit_is_not_cut() {
    let stand = Stand::start().await;
    let events: Vec<serde_json::Value> = (0..3)
        .map(|n| serde_json::json!({"id": format!("e{n}"), "attributes": {"service": "okta"}}))
        .collect();
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": events,
        })))
        .expect(2)
        .mount(&stand.server)
        .await;
    let request = QueryRequest {
        limit: 3,
        ..QueryRequest::new("source:okta", "datadog", window())
    };
    let outcome = datadog::run_query(&stand.session(), &request)
        .await
        .unwrap();
    assert_eq!(outcome.rows.len(), 3);
    assert!(!outcome.truncated);
    let request = QueryRequest {
        limit: 2,
        ..QueryRequest::new("source:okta", "datadog", window())
    };
    let outcome = datadog::run_query(&stand.session(), &request)
        .await
        .unwrap();
    assert_eq!(outcome.rows.len(), 2);
    assert!(outcome.truncated);
}

/// The live check of a search keeps the one event it read: its columns,
/// the row and the language.
#[tokio::test]
async fn the_live_check_of_a_search_keeps_the_event_it_read() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": [event("e1")],
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    let request = QueryRequest::new("source:okta", "datadog", window());
    let check = datadog::check_query(&stand.session(), &request)
        .await
        .unwrap();
    let result = check.result.expect("the search's answer");
    assert_eq!(result.language.as_deref(), Some("datadog"));
    assert_eq!(result.rows.len(), 1);
    assert_eq!(result.rows[0]["service"], Json::Str("okta".into()));
    let names: Vec<&str> = result.columns.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(
        names,
        result.rows[0]
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>()
    );
    assert!(
        names.contains(&"service") && names.contains(&"@usr.email"),
        "{names:?}"
    );
}

#[tokio::test]
async fn a_refused_key_stops_the_tenant() {
    for status in [401_u16, 403] {
        let stand = Stand::start().await;
        Mock::given(method("GET"))
            .respond_with(ResponseTemplate::new(status))
            .mount(&stand.server)
            .await;
        let failed = deploy_rule(&stand.session(), &update()).await.unwrap_err();
        assert_eq!(failed.code, "datadog_tenant_unauthorized", "{status}");
        // A 403 names the scopes and Cloud SIEM's activation (#3415).
        assert_eq!(
            failed.message.contains(datadog::FORBIDDEN_HINT),
            status == 403,
            "{}",
            failed.message
        );
    }
}

#[tokio::test]
async fn the_site_names_the_api_host_and_an_unknown_one_is_refused() {
    let stand = Stand::start().await;
    let cx = |tenant| TenantContext {
        tenant,
        http: &stand.http,
        cancel: &stand.cancel,
    };
    let clock = || Arc::clone(&stand.clock) as Arc<dyn Clock>;
    let eu = Stand::tenant(
        "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n",
    );
    assert_eq!(
        Session::new(cx(&eu), clock()).unwrap().base(),
        "https://api.datadoghq.eu"
    );
    let gov = Stand::tenant(
        "site = \"us2.ddog-gov.com\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n",
    );
    assert_eq!(
        Session::new(cx(&gov), clock()).unwrap().base(),
        "https://api.us2.ddog-gov.com"
    );
    let unknown = Stand::tenant(
        "site = \"datadoghq.moon\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n",
    );
    match Session::new(cx(&unknown), clock()) {
        Err(datadog::Failure::Tenant(error)) => {
            assert_eq!(error.code, "datadog_site");
            assert!(
                error.message.contains("datadoghq.moon"),
                "{}",
                error.message
            );
        }
        other => panic!("{other:?}"),
    }
}

#[tokio::test]
async fn an_unset_key_fails_before_any_call() {
    let stand = Stand::start().await;
    let setup: opentide_core::json::Object = toml::from_str(
        "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n",
    )
    .unwrap();
    let tenant = Tenant::from_setup(
        "datadog",
        "datadog-eu",
        &setup,
        &Environment::default().with("DD_API_KEY", "k"),
        Resolve::Counting,
        &datadog::http_defaults(),
    )
    .unwrap();
    let cx = TenantContext {
        tenant: &tenant,
        http: &stand.http,
        cancel: &stand.cancel,
    };
    let opened = Datadog::new().deployer().unwrap().open(cx).await;
    let error = opened.unwrap_err();
    assert!(
        matches!(
            error.connector.as_deref(),
            Some(ConnectorError::MissingCredential { .. })
        ),
        "{error:?}"
    );
    assert!(stand.server.received_requests().await.unwrap().is_empty());
}

#[tokio::test]
async fn a_block_s_rule_is_validated_whole() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    let check = check_rule(&stand.session(), &golden()).await.unwrap();
    assert!(check.errors.is_empty());
    // Datadog answers 204: a 200 with a body is not its verdict.
    for body in ["{}", r#"{"message":"slow down"}"#] {
        let stand = Stand::start().await;
        Mock::given(method("POST"))
            .and(path(VALIDATION))
            .respond_with(ResponseTemplate::new(200).set_body_string(body))
            .mount(&stand.server)
            .await;
        let check = check_rule(&stand.session(), &golden()).await.unwrap();
        assert!(!check.errors.is_empty(), "{body}");
    }
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .respond_with(
            ResponseTemplate::new(400)
                .set_body_json(serde_json::json!({"errors": [{"detail": "unknown query b"}]})),
        )
        .mount(&stand.server)
        .await;
    let check = check_rule(&stand.session(), &golden()).await.unwrap();
    assert_eq!(check.errors, ["datadog_rule_invalid: unknown query b"]);
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .respond_with(ResponseTemplate::new(403))
        .mount(&stand.server)
        .await;
    let refused = check_rule(&stand.session(), &golden()).await.unwrap_err();
    assert!(
        matches!(refused, ConnectorError::Authentication { .. }),
        "{refused:?}"
    );
    // Any other answer fails this rule only, never a pass.
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .respond_with(ResponseTemplate::new(500))
        .mount(&stand.server)
        .await;
    let check = check_rule(&stand.session(), &golden()).await.unwrap();
    assert_eq!(check.errors.len(), 1);
    assert!(
        check.errors[0].starts_with("datadog_request_failed: "),
        "{check:?}"
    );
}

fn window() -> TimeWindow {
    TimeWindow {
        start: "2026-11-27T10:00:00Z".parse().unwrap(),
        end: "2026-11-27T11:00:00Z".parse().unwrap(),
    }
}

fn event(id: &str) -> serde_json::Value {
    serde_json::json!({
        "id": id,
        "type": "log",
        "attributes": {
            "timestamp": "2026-11-27T10:30:00Z",
            "service": "okta",
            "message": "login",
            "attributes": {"usr": {"email": "a@example.com"}, "evt": {"outcome": "FAILURE"}},
        },
    })
}

#[tokio::test]
async fn a_query_pages_through_logs_search() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .and(body_partial_json(serde_json::json!({
            "filter": {"query": "source:okta", "from": "2026-11-27T10:00:00Z",
                       "to": "2026-11-27T11:00:00Z"},
            "page": {"limit": 3},
        })))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": [event("e1"), event("e2")],
            "meta": {"page": {"after": "cursor-2"}},
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .and(body_partial_json(
            serde_json::json!({"page": {"limit": 1, "cursor": "cursor-2"}}),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": [event("e3")],
            "meta": {"page": {"after": "cursor-3"}},
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    let request = QueryRequest {
        limit: 2,
        ..QueryRequest::new("source:okta", "datadog", window())
    };
    let outcome = Datadog::new()
        .query_runner()
        .unwrap()
        .run(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(outcome.rows.len(), 2);
    assert!(outcome.truncated);
    assert_eq!(
        outcome.rows[0]["@usr.email"],
        Json::Str("a@example.com".into())
    );
    assert_eq!(outcome.rows[0]["service"], Json::Str("okta".into()));
    assert_eq!(outcome.language.as_deref(), Some("datadog"));
}

/// A cursor that brings an event again (a page that overlaps the one
/// before) has it held once, by its `id` (#2659).
#[tokio::test]
async fn an_event_a_cursor_brings_again_is_held_once() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .and(body_partial_json(serde_json::json!({"page": {"limit": 4}})))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": [event("e1"), event("e2")],
            "meta": {"page": {"after": "cursor-2"}},
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .and(body_partial_json(
            serde_json::json!({"page": {"limit": 2, "cursor": "cursor-2"}}),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": [event("e2"), event("e3")],
            "meta": {"page": {"after": "cursor-3"}},
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .and(body_partial_json(
            serde_json::json!({"page": {"limit": 1, "cursor": "cursor-3"}}),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": [event("e4")],
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    let request = QueryRequest {
        limit: 3,
        ..QueryRequest::new("source:okta", "datadog", window())
    };
    let outcome = Datadog::new()
        .query_runner()
        .unwrap()
        .run(stand.cx(), &request)
        .await
        .unwrap();
    let ids: Vec<&Json> = outcome.rows.iter().map(|row| &row["id"]).collect();
    assert_eq!(
        ids,
        [
            &Json::Str("e1".into()),
            &Json::Str("e2".into()),
            &Json::Str("e3".into())
        ]
    );
    assert!(outcome.truncated);
}

#[tokio::test]
async fn the_live_check_of_a_search_reads_200_and_400() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .and(body_partial_json(serde_json::json!({"page": {"limit": 1}})))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"data": []})))
        .expect(1)
        .mount(&stand.server)
        .await;
    let request = QueryRequest::new("*:mimikatz", "datadog", window());
    let validator = Datadog::new();
    let check = validator
        .live_validator()
        .unwrap()
        .validate(stand.cx(), &request)
        .await
        .unwrap();
    assert!(check.errors.is_empty());
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(SEARCH))
        .respond_with(ResponseTemplate::new(400).set_body_json(
            serde_json::json!({"errors": ["Invalid query: unexpected token at position 7"]}),
        ))
        .mount(&stand.server)
        .await;
    let refused = validator
        .live_validator()
        .unwrap()
        .validate(stand.cx(), &request)
        .await
        .unwrap_err();
    assert!(
        refused.text().contains("unexpected token at position 7"),
        "{}",
        refused.text()
    );
}

#[tokio::test]
async fn the_platform_deploys_through_the_generic_interface() {
    let stand = Stand::start().await;
    stand.validation(204, 1).await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(1)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let platform = Datadog::with_clock(Arc::clone(&stand.clock) as Arc<dyn Clock>);
    let deployer = platform.deployer().unwrap();
    deployer.open(stand.cx()).await.unwrap();
    let body = serde_json::to_vec(&golden()).unwrap();
    let request = DeployRequest::new("", Operation::Create, body);
    let done = deployer.deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ID));
    assert_eq!(done.events[0].name, "datadog_rule_created");
    // A rule Datadog refuses fails the rule, with its code.
    let stand = Stand::start().await;
    stand.stored(stored(1)).await;
    let mut drifted = golden();
    if let Json::Object(fields) = &mut drifted {
        fields.insert("message".into(), "new".into());
    }
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .respond_with(
            ResponseTemplate::new(400).set_body_json(serde_json::json!({"errors": ["bad"]})),
        )
        .mount(&stand.server)
        .await;
    let request = DeployRequest::new(ID, Operation::Update, serde_json::to_vec(&drifted).unwrap());
    let failed = deployer.deploy(stand.cx(), &request).await.unwrap_err();
    assert_eq!(failed.scope, DeployScope::Rule);
    assert_eq!(Some(failed.failure.code), Some("datadog_rule_invalid"));
    // A refused key fails the tenant.
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(403))
        .mount(&stand.server)
        .await;
    let request = DeployRequest::new(
        ID,
        Operation::Update,
        serde_json::to_vec(&golden()).unwrap(),
    );
    let failed = deployer.deploy(stand.cx(), &request).await.unwrap_err();
    assert_eq!(failed.scope, DeployScope::Tenant);
    assert_eq!(
        Some(failed.failure.code),
        Some("datadog_tenant_unauthorized")
    );
}

#[tokio::test]
async fn the_probe_reads_the_rules_and_writes_nothing() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"data": []})))
        .expect(1)
        .mount(&stand.server)
        .await;
    Datadog::new()
        .prober()
        .unwrap()
        .probe(stand.cx())
        .await
        .unwrap();
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(403))
        .mount(&stand.server)
        .await;
    let refused = Datadog::new()
        .prober()
        .unwrap()
        .probe(stand.cx())
        .await
        .unwrap_err();
    assert_eq!(refused.failure.code, "authentication_failed");
}

#[tokio::test]
async fn a_rule_id_is_one_segment_of_the_path_it_is_asked_for_by() {
    // #2662: the id was written into the path as it was, so `a/b?c#d` asked
    // for `/rules/a/b`, with a query, another endpoint of the same tenant.
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(404))
        .mount(&stand.server)
        .await;
    assert!(stand.session().get_rule("a/b?c#d").await.unwrap().is_none());
    let received = stand.server.received_requests().await.unwrap();
    assert_eq!(received.len(), 1);
    assert_eq!(
        received[0].url.path(),
        format!("{RULES}/a%2Fb%3Fc%23d"),
        "{:?}",
        received[0].url
    );
    assert_eq!(received[0].url.query(), None);
}

/// The `body` of a fixture request (`tests/fixtures/datadog/<name>`).
fn fixture_body(name: &str) -> Json {
    let text = std::fs::read_to_string(fixtures().join(name)).unwrap();
    let request: Json = serde_json::from_str(&text).unwrap();
    request.get("body").unwrap().clone()
}

/// `body` as Datadog holds it once created: with its id, version and what
/// it adds, and a third-party rule's derived queries and cases as it stores
/// them (RFC 0031, read back from the rules created).
fn stored_form(body: &Json, version: i64) -> serde_json::Value {
    let mut rule = as_json(body);
    let fields = rule.as_object_mut().unwrap();
    fields.remove("type");
    fields.insert("type".into(), "log_detection".into());
    fields.insert("id".into(), ID.into());
    fields.insert("version".into(), version.into());
    fields.insert("isDefault".into(), false.into());
    fields.insert("isDeleted".into(), false.into());
    fields
        .entry("groupSignalsBy")
        .or_insert_with(|| serde_json::json!([]));
    // A third-party rule is sent without `queries` and `cases`; Datadog
    // derives them from its `thirdPartyCases` (RFC 0031, read back).
    let third_party = fields
        .get("thirdPartyCases")
        .and_then(serde_json::Value::as_array)
        .cloned()
        .unwrap_or_default();
    if !third_party.is_empty() {
        let queries: Vec<serde_json::Value> = third_party
            .iter()
            .map(|case| {
                serde_json::json!({"name": "", "query": case["query"], "dataSource": "logs",
                    "aggregation": "none", "groupByFields": [], "distinctFields": []})
            })
            .collect();
        let cases: Vec<serde_json::Value> = third_party
            .iter()
            .map(|case| {
                serde_json::json!({"name": case["name"], "status": case["status"],
                    "notifications": case["notifications"]})
            })
            .collect();
        fields.insert("queries".into(), queries.into());
        fields.insert("cases".into(), cases.into());
    }
    fields
        .entry("thirdPartyCases")
        .or_insert_with(|| serde_json::json!([]));
    fields["tags"].as_array_mut().unwrap().reverse();
    for query in fields["queries"].as_array_mut().unwrap() {
        query["hasOptionalGroupByFields"] = false.into();
        query["metrics"] = serde_json::json!([]);
    }
    rule
}

/// Each 1.2 form (RFC 0031) records its id on create, and a redeploy reads
/// it by that id: unchanged, it sends nothing; changed, it is updated in
/// place with a `PUT`, never created again.
#[tokio::test]
async fn the_1_2_forms_record_their_id_and_are_updated_in_place() {
    for name in [
        "rule-datadog-third-party-1.2.create.api.json",
        "rule-datadog-sequence-1.2.create.api.json",
        "rule-datadog-scheduled-1.2.create.api.json",
        "rule-datadog-signal-correlation-1.2.create.api.json",
    ] {
        let body = fixture_body(name);
        let deploy = |action: Action| RuleDeploy {
            action,
            body: body.clone(),
            disable: false,
            recreate_refusal: None,
            marked: false,
        };
        // The create records the id.
        let stand = Stand::start().await;
        stand.validation(204, 1).await;
        Mock::given(method("POST"))
            .and(path(RULES))
            .and(body_json(as_json(&body)))
            .respond_with(ResponseTemplate::new(200).set_body_json(stored_form(&body, 1)))
            .expect(1)
            .mount(&stand.server)
            .await;
        let outcome = deploy_rule(&stand.session(), &deploy(Action::Create))
            .await
            .unwrap();
        assert_eq!(outcome.failure, None, "{name}");
        assert_eq!(outcome.state, IdChange::Record(ID.to_owned()), "{name}");
        // A redeploy of the rule as Datadog stores it sends nothing.
        let stand = Stand::start().await;
        stand.stored(stored_form(&body, 1)).await;
        stand.validation(204, 0).await;
        stand.no_writes().await;
        let outcome = deploy_rule(&stand.session(), &deploy(Action::Update(ID.to_owned())))
            .await
            .unwrap();
        assert_eq!(outcome.failure, None, "{name}");
        assert_eq!(outcome.changed, Vec::<&str>::new(), "{name}");
        assert_eq!(outcome.calls, ["GET"], "{name}");
        assert_eq!(outcome.state, IdChange::Keep, "{name}");
        // A rule changed on the tenant is put back in place by its id.
        let stand = Stand::start().await;
        let mut drifted = stored_form(&body, 3);
        drifted["message"] = "edited in the UI".into();
        stand.stored(drifted).await;
        stand.validation(204, 1).await;
        let mut expected = as_json(&body);
        expected.as_object_mut().unwrap().remove("type");
        let expected = as_json(&Json::Object(datadog::update_body(
            &serde_json::from_value(expected).unwrap(),
            Json::Int(3),
        )));
        Mock::given(method("PUT"))
            .and(path(format!("{RULES}/{ID}")))
            .and(body_json(expected))
            .respond_with(ResponseTemplate::new(200).set_body_json(stored_form(&body, 4)))
            .expect(1)
            .mount(&stand.server)
            .await;
        Mock::given(method("POST"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(500))
            .expect(0)
            .mount(&stand.server)
            .await;
        let outcome = deploy_rule(&stand.session(), &deploy(Action::Update(ID.to_owned())))
            .await
            .unwrap();
        assert_eq!(outcome.failure, None, "{name}");
        assert_eq!(outcome.changed, ["message"], "{name}");
        assert_eq!(outcome.calls, ["GET", "POST validation", "PUT"], "{name}");
        assert_eq!(outcome.state, IdChange::Keep, "{name}");
    }
}

/// Deploys `body` over `held` on a stand whose `PUT` stores as Datadog does,
/// keeping every property the request leaves out, and returns the outcome and
/// the rule the tenant then holds.
async fn put_over(
    body: &Json,
    held: &serde_json::Value,
) -> (datadog::RuleOutcome, serde_json::Value) {
    let stand = Stand::start().await;
    stand.stored(held.clone()).await;
    stand.validation(204, 1).await;
    Mock::given(method("PUT"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored_form(body, 4)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let deploy = RuleDeploy {
        body: body.clone(),
        ..update()
    };
    let outcome = deploy_rule(&stand.session(), &deploy).await.unwrap();
    let requests = stand.server.received_requests().await.unwrap();
    let put = requests
        .iter()
        .find(|request| request.method.as_str() == "PUT")
        .unwrap();
    let sent: serde_json::Value = serde_json::from_slice(&put.body).unwrap();
    let mut after = held.clone();
    for (key, value) in sent.as_object().unwrap() {
        after[key] = value.clone();
    }
    (outcome, after)
}

/// What a rule no longer has is removed from the tenant, so the next deploy
/// finds the rule unchanged (#4778): calculated fields under a schedule that
/// stays, and a schedule with them.
#[tokio::test]
async fn an_update_clears_what_the_rule_no_longer_has() {
    let scheduled = fixture_body("rule-datadog-scheduled-1.2.create.api.json");
    let without = |keys: &[&str]| {
        let mut body = as_json(&scheduled);
        for key in keys {
            body.as_object_mut().unwrap().remove(*key).unwrap();
        }
        serde_json::from_value::<Json>(body).unwrap()
    };
    for (body, held, changed) in [
        (
            without(&["calculatedFields"]),
            stored_form(&scheduled, 3),
            vec!["calculatedFields"],
        ),
        (
            without(&["calculatedFields", "schedulingOptions"]),
            stored_form(&scheduled, 3),
            vec!["schedulingOptions", "calculatedFields"],
        ),
    ] {
        let (outcome, after) = put_over(&body, &held).await;
        assert_eq!(outcome.failure, None, "{changed:?}");
        assert_eq!(outcome.changed, changed);
        let after: Json = serde_json::from_value(after).unwrap();
        assert_eq!(
            datadog::differences(&body, after.as_object().unwrap()),
            Vec::<&str>::new(),
            "the next deploy still finds a difference after {changed:?}"
        );
    }
}

/// The spec's third-party update golden is the update body: Datadog's
/// defaults, no schedule, no `type`, and the version read.
#[test]
fn the_third_party_update_is_the_spec_s() {
    let golden: Json = serde_json::from_str(
        &std::fs::read_to_string(fixtures().join("rule-datadog-third-party-1.2.update.api.json"))
            .unwrap(),
    )
    .unwrap();
    let body = datadog::update_body(
        &fixture_body("rule-datadog-third-party-1.2.create.api.json"),
        Json::Int(3),
    );
    let ours = Json::Object(body);
    assert_eq!(as_json(&ours), as_json(golden.get("body").unwrap()));
    assert_eq!(
        ours.to_compact(),
        golden.get("body").unwrap().to_compact(),
        "key order"
    );
}

/// What each drift of a 1.2 form is: a schedule added or removed on the
/// tenant, a calculated field, a third-party case.
#[test]
fn a_schedule_or_a_third_party_case_changed_on_the_tenant_is_a_difference() {
    let plain = golden();
    let mut stored_rule: serde_json::Value = stored(3);
    let unchanged = |stored_rule: &serde_json::Value| {
        datadog::differences(
            &plain,
            serde_json::from_value::<Json>(stored_rule.clone())
                .unwrap()
                .as_object()
                .unwrap(),
        )
    };
    assert_eq!(unchanged(&stored_rule), Vec::<&str>::new());
    stored_rule["schedulingOptions"] = serde_json::Value::Null;
    stored_rule["calculatedFields"] = serde_json::json!([]);
    stored_rule["thirdPartyCases"] = serde_json::json!([]);
    assert_eq!(unchanged(&stored_rule), Vec::<&str>::new());
    stored_rule["schedulingOptions"] =
        serde_json::json!({"rrule": "FREQ=HOURLY", "timezone": "UTC"});
    stored_rule["calculatedFields"] = serde_json::json!([{"name": "a", "expression": "b"}]);
    stored_rule["thirdPartyCases"] = serde_json::json!([{"name": "x", "query": "y"}]);
    assert_eq!(
        unchanged(&stored_rule),
        ["thirdPartyCases", "schedulingOptions", "calculatedFields"]
    );
    let scheduled = fixture_body("rule-datadog-scheduled-1.2.create.api.json");
    let mut stored_rule = stored_form(&scheduled, 2);
    stored_rule["schedulingOptions"]["timezone"] = "UTC".into();
    assert_eq!(
        datadog::differences(
            &scheduled,
            serde_json::from_value::<Json>(stored_rule)
                .unwrap()
                .as_object()
                .unwrap()
        ),
        ["schedulingOptions"]
    );
    // A third-party rule's derived queries and cases are Datadog's: whatever
    // it stores there is not a difference; its third-party cases are.
    let third_party = fixture_body("rule-datadog-third-party-1.2.create.api.json");
    assert!(third_party.get("queries").is_none() && third_party.get("cases").is_none());
    let differences = |stored_rule: serde_json::Value| {
        datadog::differences(
            &third_party,
            serde_json::from_value::<Json>(stored_rule)
                .unwrap()
                .as_object()
                .unwrap(),
        )
    };
    let mut stored_rule = stored_form(&third_party, 2);
    assert_eq!(differences(stored_rule.clone()), Vec::<&str>::new());
    stored_rule["queries"] = serde_json::json!([{"name": "z", "query": "other"}]);
    stored_rule["cases"] = serde_json::json!([]);
    assert_eq!(differences(stored_rule.clone()), Vec::<&str>::new());
    stored_rule["thirdPartyCases"][0]["status"] = "info".into();
    assert_eq!(differences(stored_rule), ["thirdPartyCases"]);
    // Another method's queries and cases are compared.
    let mut threshold = stored(3);
    threshold["cases"] = serde_json::json!([]);
    assert_eq!(
        datadog::differences(
            &plain,
            serde_json::from_value::<Json>(threshold)
                .unwrap()
                .as_object()
                .unwrap()
        ),
        ["cases"]
    );
}

/// A refusal's target in a 1.2 form names the block's field.
#[test]
fn the_1_2_targets_name_the_block_s_fields() {
    for (target, field) in [
        // A list's index that is not a number names no field.
        ("thirdPartyCases[x]", None),
        ("options.thirdPartyRuleOptions.rootQueries[x]", None),
        ("options.thirdPartyRuleOptions.rootQueries[x].query", None),
        ("options.sequenceDetectionOptions.steps[x]", None),
        ("options.sequenceDetectionOptions.steps[x].name", None),
        ("options.sequenceDetectionOptions.stepTransitions[x]", None),
        ("calculatedFields[x]", None),
        ("calculatedFields[x].name", None),
        ("thirdPartyCases[x].query", None),
        (
            "options.thirdPartyOptions.rootQueries[0].query",
            Some("queries.0.query"),
        ),
        (
            "options.thirdPartyRuleOptions.rootQueries[1].groupByFields",
            Some("queries.1.group_by"),
        ),
        (
            "options.thirdPartyRuleOptions.rootQueries[1]",
            Some("queries.1"),
        ),
        ("options.thirdPartyRuleOptions.rootQueries[1].x", None),
        ("options.thirdPartyRuleOptions.rootQueries", Some("queries")),
        (
            "options.thirdPartyRuleOptions.defaultStatus",
            Some("detection.default_severity"),
        ),
        (
            "options.thirdPartyRuleOptions.signalTitleTemplate",
            Some("detection.signal_title"),
        ),
        (
            "options.thirdPartyRuleOptions.defaultNotifications",
            Some("detection.default_notify"),
        ),
        ("thirdPartyCases[2].query", Some("cases.2.query")),
        ("thirdPartyCases[2].status", Some("cases.2.severity")),
        ("thirdPartyCases[2]", Some("cases.2")),
        ("thirdPartyCases", Some("cases")),
        ("cases[0].query", None),
        (
            "options.sequenceDetectionOptions.steps[1].condition",
            Some("detection.steps.1.condition"),
        ),
        (
            "options.sequenceDetectionOptions.steps[1].name",
            Some("detection.steps.1.name"),
        ),
        (
            "options.sequenceDetectionOptions.steps[0].evaluationWindow",
            Some("detection.steps.0.window"),
        ),
        ("options.sequenceDetectionOptions.steps[0].x", None),
        (
            "options.sequenceDetectionOptions.steps[0]",
            Some("detection.steps.0"),
        ),
        (
            "options.sequenceDetectionOptions.steps",
            Some("detection.steps"),
        ),
        (
            "stepTransitions[0].parent",
            Some("detection.steps.1.within"),
        ),
        (
            "options.sequenceDetectionOptions.stepTransitions[2].evaluationWindow",
            Some("detection.steps.3.within"),
        ),
        ("stepTransitions", Some("detection.steps")),
        ("schedulingOptions.timezone", Some("schedule.timezone")),
        ("schedulingOptions.rrule", Some("schedule.rrule")),
        ("schedulingOptions.start", Some("schedule.start")),
        ("schedulingOptions.x", None),
        ("schedulingOptions", Some("schedule")),
        (
            "calculatedFields[0].expression",
            Some("calculated_fields.0.expression"),
        ),
        ("calculatedFields[0].name", Some("calculated_fields.0.name")),
        ("calculatedFields[0].x", None),
        ("calculatedFields[0]", Some("calculated_fields.0")),
        ("calculatedFields", Some("calculated_fields")),
    ] {
        assert_eq!(datadog::block_path(target).as_deref(), field, "{target}");
    }
}

// ---------------------------------------------------------------------------
// Adoption by the `opentide_uuid` tag (RFC 0041, datadog-1.0 1.6, #4228).
// ---------------------------------------------------------------------------

/// The golden rule's uuid, which its tag carries.
const UUID: &str = "2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11";

fn golden_bytes() -> Vec<u8> {
    serde_json::to_vec(&as_json(&golden())).unwrap()
}

/// A request that adopts: no id is recorded, so it names the rule by its
/// uuid.
fn adopting(operation: Operation) -> DeployRequest {
    let body = if operation == Operation::Delete {
        Vec::new()
    } else {
        golden_bytes()
    };
    DeployRequest::new(UUID, operation, body).adopting()
}

fn event_names(done: &opentide_connectors::connector::DeployOutcome) -> Vec<&str> {
    done.events
        .iter()
        .map(|event| event.name.as_str())
        .collect()
}

fn field<'a>(fields: &'a [(String, String)], key: &str) -> Option<&'a str> {
    fields
        .iter()
        .find(|(held, _)| held == key)
        .map(|(_, value)| value.as_str())
}

impl Stand {
    /// Expects no listing of the org's rules.
    async fn no_listing(&self) {
        Mock::given(method("GET"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(500))
            .expect(0)
            .named("no listing")
            .mount(&self.server)
            .await;
    }
}

/// Contract item 7: a rule with no id and no rule holding its tag is
/// created, its tag sent, and the id Datadog gives it recorded.
#[tokio::test]
async fn an_adoption_that_finds_no_tag_creates_the_rule_with_its_tag() {
    let stand = Stand::start().await;
    stand
        .page(
            0,
            vec![listed(
                "other",
                &["opentide_uuid:00000000-0000-4000-8000-000000000000"],
            )],
        )
        .await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let deployer = Datadog::new();
    let done = deployer
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("new-id"));
    assert_eq!(event_names(&done), ["datadog_rule_created"]);
    let created = stand.requests("POST", RULES).await;
    assert_eq!(created.len(), 1);
    let sent: serde_json::Value = serde_json::from_slice(&created[0].body).unwrap();
    assert!(
        sent["tags"]
            .as_array()
            .unwrap()
            .contains(&serde_json::Value::from(UUID_TAG)),
        "{sent}"
    );
}

/// Contract item 7: the inflight record lost, a rerun finds the rule by its
/// tag and adopts it: it is read, updated by id when it differs, and its id
/// recorded; nothing is created.
#[tokio::test]
async fn an_adoption_that_finds_one_tag_updates_that_rule_and_records_its_id() {
    let stand = Stand::start().await;
    stand
        .page(
            0,
            vec![listed("other", &[]), listed(ID, &["x:1", UUID_TAG])],
        )
        .await;
    let mut held = stored(7);
    held["name"] = "an older name".into();
    stand.stored(held).await;
    stand.validation(204, 1).await;
    Mock::given(method("PUT"))
        .and(path(format!("{RULES}/{ID}")))
        .and(body_partial_json(serde_json::json!({"version": 7})))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(8)))
        .expect(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(500))
        .expect(0)
        .mount(&stand.server)
        .await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ID));
    assert_eq!(
        event_names(&done),
        ["datadog_rule_adopted", "datadog_rule_updated"]
    );
    assert_eq!(field(&done.events[0].fields, "rule_id"), Some(ID));
}

/// An adopted rule already as compiled is sent nothing, and its id is still
/// recorded.
#[tokio::test]
async fn an_adopted_rule_unchanged_is_sent_no_put_and_its_id_is_recorded() {
    let stand = Stand::start().await;
    stand.page(0, vec![listed(ID, &[UUID_TAG])]).await;
    stand.stored(stored(3)).await;
    stand.no_writes().await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ID));
    assert_eq!(
        event_names(&done),
        ["datadog_rule_adopted", "rule_unchanged"]
    );
}

/// Contract item 7: two rules hold the tag: the rule fails
/// `datadog_rule_duplicated` naming both, and nothing is written.
#[tokio::test]
async fn an_adoption_that_finds_two_tags_fails_naming_both_and_writes_nothing() {
    let stand = Stand::start().await;
    stand
        .page(
            0,
            vec![listed("first", &[UUID_TAG]), listed("second", &[UUID_TAG])],
        )
        .await;
    stand.no_writes().await;
    Mock::given(method("POST"))
        .and(path(VALIDATION))
        .respond_with(ResponseTemplate::new(204))
        .expect(0)
        .mount(&stand.server)
        .await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_duplicated");
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(field(&error.failure.fields, "ids"), Some("first,second"));
    assert!(error.failure.message.contains("first, second"), "{error:?}");
}

/// Contract item 7: a listing that fails creates nothing: the rule fails
/// `datadog_rule_lookup_failed`, the tenant goes on.
#[tokio::test]
async fn an_adoption_whose_listing_fails_creates_nothing() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(400).set_body_string(r#"{"errors":["bad page"]}"#))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    assert_eq!(error.scope, DeployScope::Rule);
    assert!(error.failure.message.contains(UUID_TAG), "{error:?}");
    assert!(error.failure.message.contains("bad page"), "{error:?}");
    assert_eq!(field(&error.failure.fields, "tenant"), Some("datadog-eu"));
}

/// The listing ends on the answer's `meta.page.total_count`, never on a short
/// page alone: a page short of the total, an empty one, or an answer that
/// carries no total is a failed lookup, and nothing is created.
#[tokio::test]
async fn an_adoption_whose_listing_falls_short_of_its_total_creates_nothing() {
    for (rules, total, shown) in [
        (
            vec![listed("other", &[])],
            Some(2),
            "the listing read 1 rules of the 2",
        ),
        (Vec::new(), Some(1), "the listing read 0 rules of the 1"),
        (vec![listed("other", &[])], None, "no meta.page.total_count"),
    ] {
        let stand = Stand::start().await;
        let mut answer = serde_json::json!({"data": rules});
        if let Some(total) = total {
            answer["meta"] = serde_json::json!({"page": {"total_count": total}});
        }
        Mock::given(method("GET"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(200).set_body_json(answer))
            .expect(1)
            .mount(&stand.server)
            .await;
        stand.no_writes().await;
        let error = Datadog::new()
            .deployer()
            .unwrap()
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await
            .unwrap_err();
        assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
        assert_eq!(error.scope, DeployScope::Rule);
        assert!(error.failure.message.contains(shown), "{error:?}");
    }
}

/// A rule deleted between two pages moves the ones after it up by one, so the
/// first of the second page is on no page read, while the rows read still add
/// up to the total that fell with it (deployment-state, "Page caps and the end
/// of a listing"). Here that rule is ours: the lookup fails, and nothing is
/// created beside it.
#[tokio::test]
async fn an_adoption_whose_rule_slipped_between_two_pages_creates_nothing() {
    let stand = Stand::start().await;
    let others = |ids: std::ops::Range<usize>| -> Vec<serde_json::Value> {
        ids.map(|at| listed(&format!("rule-{at}"), &["source:okta"]))
            .collect()
    };
    // The tenant holds rule-0 to rule-99, ours, then rule-101 to rule-199;
    // rule-0 is deleted after the first page.
    stand.page_of(0, others(0..100), 200).await;
    stand.page_of(1, others(101..200), 199).await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    assert!(
        error
            .failure
            .message
            .contains("the listing read 199 rules of the 200"),
        "{error:?}"
    );
}

/// A listed rule deploy cannot read could be the one it looks for: no id, or
/// tags that are no list, is not a rule without our marker.
#[tokio::test]
async fn a_listed_rule_that_does_not_read_fails_the_lookup() {
    for (rule, why) in [
        (serde_json::json!({"name": "a", "tags": []}), "has no id"),
        (
            serde_json::json!({"id": "a", "tags": "opentide_uuid:x"}),
            "tags are not a list",
        ),
        (serde_json::json!("a"), "is not an object"),
    ] {
        let stand = Stand::start().await;
        stand.page_of(0, vec![rule], 1).await;
        stand.no_writes().await;
        let error = Datadog::new()
            .deployer()
            .unwrap()
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await
            .unwrap_err();
        assert_eq!(error.failure.code, "datadog_rule_lookup_failed", "{why}");
        assert!(error.failure.message.contains(why), "{error:?}");
    }
}

/// A full page that reaches the total ends the listing: no second page is
/// asked for, and a rule on it is adopted.
#[tokio::test]
async fn a_listing_that_reaches_its_total_on_a_full_page_reads_no_more() {
    let stand = Stand::start().await;
    let mut full: Vec<serde_json::Value> = (0..99)
        .map(|at| listed(&format!("rule-{at}"), &["source:okta"]))
        .collect();
    full.push(listed(ID, &[UUID_TAG]));
    stand.page_of(0, full, 100).await;
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(3)))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ID));
}

/// The tag in another case is not the marker: no case folding.
#[tokio::test]
async fn a_tag_in_another_case_is_not_adopted() {
    let stand = Stand::start().await;
    stand
        .page(0, vec![listed("upper", &[&UUID_TAG.to_uppercase()])])
        .await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("new-id"));
}

/// A listing that is not a list of rules is a failed lookup, never "none".
#[tokio::test]
async fn an_adoption_whose_listing_is_not_a_list_creates_nothing() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"data": {}})))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
}

/// A key the listing finds refused stops the tenant, as any read's does.
#[tokio::test]
async fn an_adoption_whose_listing_is_refused_a_key_stops_the_tenant() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(403))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "datadog_tenant_unauthorized");
}

/// A tag that only holds ours, or holds it as a prefix, is not a match: the
/// rule is created.
#[tokio::test]
async fn a_tag_that_only_contains_the_marker_is_not_adopted() {
    let stand = Stand::start().await;
    let longer = format!("{UUID_TAG}0");
    let inside = format!("note:{UUID_TAG}");
    stand
        .page(0, vec![listed("a", &[&longer]), listed("b", &[&inside])])
        .await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("new-id"));
    assert_eq!(event_names(&done), ["datadog_rule_created"]);
}

/// The listing is taken once per tenant per run, whatever number of rules
/// look it up, and a rule found on a later page is adopted.
#[tokio::test]
async fn the_lookups_of_a_run_share_one_listing_of_the_tenant() {
    let stand = Stand::start().await;
    let full: Vec<serde_json::Value> = (0..100)
        .map(|at| listed(&format!("rule-{at}"), &["source:okta"]))
        .collect();
    stand.page_of(0, full, 101).await;
    stand.page(1, vec![listed(ID, &[UUID_TAG])]).await;
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(3)))
        .expect(2)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let platform = Datadog::new();
    let deployer = platform.deployer().unwrap();
    for _ in 0..2 {
        let done = deployer
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await
            .unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(ID));
    }
    assert_eq!(stand.requests("GET", RULES).await.len(), 2);
}

/// Contract item 7: a rerun with the id recorded updates by id, with no
/// listing.
#[tokio::test]
async fn a_rule_with_a_recorded_id_is_never_looked_up() {
    let stand = Stand::start().await;
    stand.no_listing().await;
    stand.stored(stored(3)).await;
    stand.no_writes().await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(
            stand.cx(),
            &DeployRequest::new(ID, Operation::Update, golden_bytes()),
        )
        .await
        .unwrap();
    assert_eq!(event_names(&done), ["rule_unchanged"]);
}

/// A DISABLEMENT with no id disables the rule its tag finds; with none it is
/// `external_id_missing`.
#[tokio::test]
async fn an_adopted_disable_disables_the_rule_found_and_none_found_is_missing() {
    let stand = Stand::start().await;
    stand.page(0, vec![listed(ID, &[UUID_TAG])]).await;
    stand.stored(stored(4)).await;
    Mock::given(method("PUT"))
        .and(path(format!("{RULES}/{ID}")))
        .and(body_json(
            serde_json::json!({"isEnabled": false, "version": 4}),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(stored(5)))
        .expect(1)
        .mount(&stand.server)
        .await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Disable))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ID));
    assert_eq!(
        event_names(&done),
        ["datadog_rule_adopted", "datadog_rule_disabled"]
    );

    let stand = Stand::start().await;
    stand.page(0, vec![listed("other", &[])]).await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Disable))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "external_id_missing");
}

/// A DELETION with no id deletes the rule its tag finds, and records
/// nothing.
#[tokio::test]
async fn an_adopted_delete_deletes_the_rule_found() {
    let stand = Stand::start().await;
    stand.page(0, vec![listed(ID, &[UUID_TAG])]).await;
    stand.stored(stored(4)).await;
    Mock::given(method("DELETE"))
        .and(path(format!("{RULES}/{ID}")))
        .respond_with(ResponseTemplate::new(204))
        .expect(1)
        .mount(&stand.server)
        .await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &adopting(Operation::Delete))
        .await
        .unwrap();
    assert_eq!(
        event_names(&done),
        ["datadog_rule_adopted", "datadog_rule_deleted"]
    );
    assert_eq!(done.operation, Operation::Delete);
}

/// An update of the recorded rule [`ID`], whose marker is [`UUID`], with
/// *bound* the ids that other rules' bindings hold.
fn gone_update(bound: &[&str]) -> DeployRequest {
    DeployRequest::new(ID, Operation::Update, golden_bytes())
        .marked(UUID, bound.iter().map(|id| (*id).to_owned()).collect())
}

fn warning_codes(done: &opentide_connectors::connector::DeployOutcome) -> Vec<&str> {
    done.warnings
        .iter()
        .map(|warning| warning.code.as_str())
        .collect()
}

/// A recorded rule gone from the tenant is looked up by its tag before it is
/// created again (row 3b): one other rule holding it is adopted, updated as a
/// recorded rule (here unchanged), and its id recorded. The adoption is an event, never a warning.
#[tokio::test]
async fn a_rule_gone_whose_tag_another_rule_holds_adopts_that_rule() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.page(0, vec![listed("copy-id", &[UUID_TAG])]).await;
    let mut copy = stored(2);
    copy["id"] = "copy-id".into();
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/copy-id")))
        .respond_with(ResponseTemplate::new(200).set_body_json(copy))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &gone_update(&[]))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("copy-id"));
    assert_eq!(warning_codes(&done), Vec::<&str>::new());
    assert_eq!(
        event_names(&done),
        ["datadog_rule_adopted", "rule_unchanged"]
    );
}

/// #4507: Datadog answers 404 for the recorded rule and still lists it, tagged
/// or not: it is not known to be gone, so nothing is written beside it and
/// its id is kept.
#[tokio::test]
async fn a_rule_answered_404_that_is_still_listed_fails_the_lookup() {
    for tags in [&[UUID_TAG][..], &[]] {
        let stand = Stand::start().await;
        read_404(&stand).await;
        let rules = vec![listed(ID, tags), listed("copy-id", &[UUID_TAG])];
        stand.page(0, rules).await;
        stand.no_writes().await;
        let error = Datadog::new()
            .deployer()
            .unwrap()
            .deploy(stand.cx(), &gone_update(&[]))
            .await
            .unwrap_err();
        assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
        assert_eq!(error.failure.field("rule_id"), Some(ID));
        assert!(error.partial.is_none());
    }
}

/// A listing refused while a 404 is judged is that rule's failure alone: the
/// one the run has serves the rules after it.
#[tokio::test]
async fn a_refused_second_listing_does_not_fail_the_lookups_after_it() {
    let stand = Stand::start().await;
    stand.page_once(vec![listed(ID, &[UUID_TAG])]).await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(400).set_body_string(r#"{"errors":["bad page"]}"#))
        .with_priority(9)
        .expect(1)
        .mount(&stand.server)
        .await;
    read_404(&stand).await;
    stand.no_writes().await;
    let platform = Datadog::new();
    let deployer = platform.deployer().unwrap();
    let other = "00000000-0000-4000-8003-0000000000fe";
    let absent = DeployRequest::new(other, Operation::Delete, golden_bytes()).adopting();
    let missing = |error: DeployError| assert_eq!(error.failure.code, "external_id_missing");
    missing(deployer.deploy(stand.cx(), &absent).await.unwrap_err());
    let error = deployer
        .deploy(stand.cx(), &gone_update(&[]))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    assert!(error.failure.message.contains("bad page"), "{error:?}");
    missing(deployer.deploy(stand.cx(), &absent).await.unwrap_err());
}

/// An adopting request whose rule another process deleted since the run listed
/// the org fails, and the org is listed again (#4724): the next one finds no
/// rule and creates it.
#[tokio::test]
async fn an_adopted_rule_found_gone_is_not_found_again() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.page_once(vec![listed(ID, &[UUID_TAG])]).await;
    stand.page(0, other_rule()).await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let platform = Datadog::new();
    let deployer = platform.deployer().unwrap();
    let request = adopting(Operation::Create);
    let error = deployer.deploy(stand.cx(), &request).await.unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    let done = deployer.deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("new-id"));
}

/// A recorded rule gone, and no other rule holding its tag: created again,
/// with `datadog_rule_recreated`, and the new id recorded.
#[tokio::test]
async fn a_rule_gone_whose_tag_no_other_rule_holds_is_created_again() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.page(0, other_rule()).await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &gone_update(&[]))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("new-id"));
    assert_eq!(warning_codes(&done), ["datadog_rule_recreated"]);
    assert_eq!(event_names(&done), ["datadog_rule_created"]);
}

/// A rule holding the tag whose id another rule's binding holds is no
/// candidate: the rule is created again rather than taking it.
#[tokio::test]
async fn a_rule_gone_does_not_adopt_an_id_bound_to_another_rule() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.page(0, vec![listed("theirs", &[UUID_TAG])]).await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &gone_update(&["theirs"]))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("new-id"));
    assert_eq!(warning_codes(&done), ["datadog_rule_recreated"]);
}

/// A recorded rule gone, and two other rules hold its tag: it fails naming
/// them, and nothing is written.
#[tokio::test]
async fn a_rule_gone_whose_tag_two_other_rules_hold_fails() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand
        .page(0, vec![listed("a", &[UUID_TAG]), listed("b", &[UUID_TAG])])
        .await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &gone_update(&[]))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_duplicated");
    assert_eq!(field(&error.failure.fields, "ids"), Some("a,b"));
}

/// A recorded rule gone, and the lookup fails: nothing is created.
#[tokio::test]
async fn a_rule_gone_whose_lookup_fails_is_not_created_again() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(400))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &gone_update(&[]))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    assert_eq!(error.scope, DeployScope::Rule);
}

/// The rule adopted after a rule gone is gone too: it fails, and is not
/// created again.
#[tokio::test]
async fn a_rule_adopted_after_a_rule_gone_that_is_gone_too_fails() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.page(0, vec![listed("copy-id", &[UUID_TAG])]).await;
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/copy-id")))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "id": "copy-id", "isDeleted": true
        })))
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &gone_update(&[]))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    assert_eq!(field(&error.failure.fields, "rule_id"), Some("copy-id"));
}

/// A recorded rule gone in a run that cannot keep a new id fails with the
/// refusal, unlooked-up and uncreated.
#[tokio::test]
async fn a_rule_gone_that_could_not_keep_a_new_id_fails_with_its_refusal() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.validation(204, 0).await;
    stand.no_writes().await;
    let request =
        gone_update(&[]).refusing_recreate(opentide_connectors::connector::DeployFailure::new(
            "deployment_state_unpersisted",
            "a CI preview run cannot keep a new id",
        ));
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "deployment_state_unpersisted");
}

/// An SDK request that names no uuid keeps the by-id answer on a rule gone:
/// an update creates it again (`datadog_rule_recreated`) with no lookup by
/// tag; a run that cannot keep a new id fails with its refusal; a disable
/// forgets the id with `datadog_rule_missing`.
#[tokio::test]
async fn an_unmarked_request_whose_rule_is_gone_keeps_the_by_id_answer() {
    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.no_listing().await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(
            stand.cx(),
            &DeployRequest::new(ID, Operation::Update, golden_bytes()),
        )
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("new-id"));
    assert_eq!(warning_codes(&done), ["datadog_rule_recreated"]);
    assert_eq!(event_names(&done), ["datadog_rule_created"]);

    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.no_listing().await;
    stand.validation(204, 0).await;
    stand.no_writes().await;
    let error = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(
            stand.cx(),
            &DeployRequest::new(ID, Operation::Update, golden_bytes()).refusing_recreate(
                opentide_connectors::connector::DeployFailure::new(
                    "deployment_state_unpersisted",
                    "a CI preview run cannot keep a new id",
                ),
            ),
        )
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "deployment_state_unpersisted");

    let stand = Stand::start().await;
    read_404(&stand).await;
    stand.page(0, other_rule()).await;
    stand.no_writes().await;
    let done = Datadog::new()
        .deployer()
        .unwrap()
        .deploy(
            stand.cx(),
            &DeployRequest::new(ID, Operation::Disable, golden_bytes()),
        )
        .await
        .unwrap();
    assert_eq!(warning_codes(&done), ["datadog_rule_missing"]);
    assert_eq!(done.remote_id, None);
}

/// A marked rule to disable or delete that is gone, whose tag a copy holds
/// (row 3b): the copy is disabled or deleted in its place, and a disable
/// records its id. The listing that confirmed the `404` serves the lookup.
#[tokio::test]
async fn a_marked_rule_gone_under_a_disable_or_delete_acts_on_the_tagged_copy() {
    for operation in [Operation::Disable, Operation::Delete] {
        let stand = Stand::start().await;
        read_404(&stand).await;
        stand
            .page(0, vec![listed("copy-id", &[UUID_TAG]), listed("x", &[])])
            .await;
        let mut copy = stored(4);
        copy["id"] = "copy-id".into();
        Mock::given(method("GET"))
            .and(path(format!("{RULES}/copy-id")))
            .respond_with(ResponseTemplate::new(200).set_body_json(copy))
            .mount(&stand.server)
            .await;
        let copy_path = path(format!("{RULES}/copy-id"));
        if operation == Operation::Delete {
            Mock::given(method("DELETE"))
                .and(copy_path)
                .respond_with(ResponseTemplate::new(204))
                .expect(1)
                .mount(&stand.server)
                .await;
        } else {
            let mut disabled = stored(5);
            disabled["id"] = "copy-id".into();
            Mock::given(method("PUT"))
                .and(copy_path)
                .respond_with(ResponseTemplate::new(200).set_body_json(disabled))
                .expect(1)
                .mount(&stand.server)
                .await;
        }
        let body = if operation == Operation::Delete {
            Vec::new()
        } else {
            golden_bytes()
        };
        let request = DeployRequest::new(ID, operation, body).marked(UUID, Vec::new());
        let done = Datadog::new()
            .deployer()
            .unwrap()
            .deploy(stand.cx(), &request)
            .await
            .unwrap();
        // The copy was acted on: a delete says no `rule_gone` (#4345).
        let (events, kept): (&[&str], _) = if operation == Operation::Delete {
            (&["datadog_rule_adopted", "datadog_rule_deleted"], None)
        } else {
            (
                &["datadog_rule_adopted", "datadog_rule_disabled"],
                Some("copy-id"),
            )
        };
        assert_eq!(event_names(&done), events, "{operation:?}");
        assert_eq!(done.remote_id.as_deref(), kept, "{operation:?}");
    }
}

/// A marked rule gone under a disable or a delete, and no copy holds its tag:
/// the disable is `external_id_missing`, the delete is done, deleting
/// nothing.
#[tokio::test]
async fn a_marked_rule_gone_with_no_copy_is_missing_to_disable_and_gone_to_delete() {
    for operation in [Operation::Disable, Operation::Delete] {
        let stand = Stand::start().await;
        read_404(&stand).await;
        stand.page(0, other_rule()).await;
        stand.no_writes().await;
        let request = DeployRequest::new(ID, operation, golden_bytes()).marked(UUID, Vec::new());
        let result = Datadog::new()
            .deployer()
            .unwrap()
            .deploy(stand.cx(), &request)
            .await;
        if operation == Operation::Delete {
            let done = result.unwrap();
            assert!(done.gone());
        } else {
            assert_eq!(result.unwrap_err().failure.code, "external_id_missing");
        }
    }
}

/// Two adopting deploys of one rule on one platform: the second finds the
/// rule the first created, from the listing the first took, and creates no
/// second copy.
#[tokio::test]
async fn a_rule_created_by_an_adoption_is_found_by_the_next() {
    let stand = Stand::start().await;
    stand.page(0, other_rule()).await;
    stand.validation(204, 1).await;
    stand.creates(&[200], "new-id").await;
    let mut created = stored(1);
    created["id"] = "new-id".into();
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/new-id")))
        .respond_with(ResponseTemplate::new(200).set_body_json(created))
        .expect(1)
        .mount(&stand.server)
        .await;
    let datadog = Datadog::new();
    let deployer = datadog.deployer().unwrap();
    let first = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some("new-id"));
    let second = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(second.remote_id.as_deref(), Some("new-id"));
    assert_eq!(event_names(&second)[0], "datadog_rule_adopted");
}

/// A listing that fails a lookup is kept for the run: the next rule fails at
/// once, unlisted. `begin`, a new run, forgets it and lists again.
#[tokio::test]
async fn a_failed_lookup_is_kept_for_the_run_and_begin_lists_again() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(400))
        .expect(2)
        .mount(&stand.server)
        .await;
    stand.no_writes().await;
    let datadog = Datadog::new();
    let deployer = datadog.deployer().unwrap();
    for _ in 0..2 {
        let error = deployer
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await
            .unwrap_err();
        assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
    }
    deployer.begin(stand.cx()).await.unwrap();
    let error = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "datadog_rule_lookup_failed");
}

/// The org's listing, answered once with *rules* (priority *priority*).
async fn listing_once(stand: &Stand, rules: Vec<serde_json::Value>, priority: u8) {
    let total = rules.len();
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": rules,
            "meta": {"page": {"total_count": total}},
        })))
        .up_to_n_times(1)
        .with_priority(priority)
        .expect(1)
        .mount(&stand.server)
        .await;
}

/// `begin`, a new run, forgets the listing an earlier run took: the tenant
/// is listed again and a copy made since is found.
#[tokio::test]
async fn begin_lists_the_tenant_again_and_finds_what_changed() {
    let stand = Stand::start().await;
    listing_once(&stand, other_rule(), 1).await;
    listing_once(&stand, vec![listed("copy-id", &[UUID_TAG])], 2).await;
    let mut copy = stored(4);
    copy["id"] = "copy-id".into();
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/copy-id")))
        .respond_with(ResponseTemplate::new(200).set_body_json(copy))
        .mount(&stand.server)
        .await;
    Mock::given(method("DELETE"))
        .and(path(format!("{RULES}/copy-id")))
        .respond_with(ResponseTemplate::new(204))
        .expect(1)
        .mount(&stand.server)
        .await;
    let datadog = Datadog::new();
    let deployer = datadog.deployer().unwrap();
    let first = deployer
        .deploy(stand.cx(), &adopting(Operation::Delete))
        .await
        .unwrap_err();
    // No copy in the first run's listing: nothing to delete.
    assert_eq!(first.failure.code, "external_id_missing");
    deployer.begin(stand.cx()).await.unwrap();
    let second = deployer
        .deploy(stand.cx(), &adopting(Operation::Delete))
        .await
        .unwrap();
    assert_eq!(
        event_names(&second),
        ["datadog_rule_adopted", "datadog_rule_deleted"]
    );
}

/// A rule this run created and then deleted by its id is taken out of the
/// run's listing: a later adopting create makes a new rule, rather than
/// adopt the deleted one.
#[tokio::test]
async fn a_rule_deleted_by_its_id_is_not_adopted_later_in_the_run() {
    let stand = Stand::start().await;
    stand.page(0, other_rule()).await;
    stand.validation(204, 2).await;
    stand.creates(&[200, 200], "new-id").await;
    let mut created = stored(1);
    created["id"] = "new-id".into();
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/new-id")))
        .respond_with(ResponseTemplate::new(200).set_body_json(created))
        .expect(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("DELETE"))
        .and(path(format!("{RULES}/new-id")))
        .respond_with(ResponseTemplate::new(204))
        .expect(1)
        .mount(&stand.server)
        .await;
    let datadog = Datadog::new();
    let deployer = datadog.deployer().unwrap();
    let first = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some("new-id"));
    let delete =
        DeployRequest::new("new-id", Operation::Delete, Vec::new()).marked(UUID, Vec::new());
    deployer.deploy(stand.cx(), &delete).await.unwrap();
    let third = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(event_names(&third), ["datadog_rule_created"]);
}

/// A rule this run created, then found gone by an update, is taken out of
/// the run's listing: the update creates the rule again, and a later lookup
/// of its tag finds that one alone, not the gone one beside it (which would
/// read as two copies).
#[tokio::test]
async fn a_rule_found_gone_is_not_adopted_by_a_later_lookup() {
    let stand = Stand::start().await;
    // Listed twice: the first create's, then, since that listing holds the
    // rule a 404 now says is gone, one begun after the 404.
    for _ in 0..2 {
        stand.page_once(other_rule()).await;
    }
    stand.validation(204, 2).await;
    for (at, id) in ["new-id", "next-id"].into_iter().enumerate() {
        let mut rule = stored(1);
        rule["id"] = id.into();
        Mock::given(method("POST"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(200).set_body_json(rule))
            .up_to_n_times(1)
            .with_priority(u8::try_from(at + 1).unwrap())
            .expect(1)
            .mount(&stand.server)
            .await;
    }
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/new-id")))
        .respond_with(
            ResponseTemplate::new(404).set_body_json(serde_json::json!({"errors": ["Not found"]})),
        )
        .expect(1)
        .mount(&stand.server)
        .await;
    let mut next = stored(1);
    next["id"] = "next-id".into();
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/next-id")))
        .respond_with(ResponseTemplate::new(200).set_body_json(next))
        .mount(&stand.server)
        .await;
    let datadog = Datadog::new();
    let deployer = datadog.deployer().unwrap();
    let first = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some("new-id"));
    let update =
        DeployRequest::new("new-id", Operation::Update, golden_bytes()).marked(UUID, Vec::new());
    let updated = deployer.deploy(stand.cx(), &update).await.unwrap();
    assert_eq!(updated.remote_id.as_deref(), Some("next-id"));
    let third = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(third.remote_id.as_deref(), Some("next-id"));
    assert_eq!(event_names(&third)[0], "datadog_rule_adopted");
}

/// A create Datadog did not confirm, sent once more after the listing showed
/// no copy, adds the rule it made to the run's listing as the first create
/// would: the next adopting deploy finds it and creates no second copy.
#[tokio::test]
async fn a_retried_create_is_found_by_the_next_lookup() {
    let stand = Stand::start().await;
    // Listed for the lookup before the create, then again, after it, for
    // the create not confirmed (#3433); the next deploy lists nothing.
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "data": other_rule(),
            "meta": {"page": {"total_count": 1}},
        })))
        .expect(2)
        .mount(&stand.server)
        .await;
    stand.validation(204, 1).await;
    stand.creates(&[503, 200], "new-id").await;
    let mut created = stored(1);
    created["id"] = "new-id".into();
    Mock::given(method("GET"))
        .and(path(format!("{RULES}/new-id")))
        .respond_with(ResponseTemplate::new(200).set_body_json(created))
        .mount(&stand.server)
        .await;
    let datadog = Datadog::new();
    let deployer = datadog.deployer().unwrap();
    let first = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some("new-id"));
    let second = deployer
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(second.remote_id.as_deref(), Some("new-id"));
    assert_eq!(event_names(&second)[0], "datadog_rule_adopted");
}

/// #5354: two creates at once, neither confirmed. The listing the quicker one asks
/// for begins before Datadog has made the slower one's rule, so it is no
/// evidence that the rule was not made: the slower one lists again, finds
/// its rule and creates no second copy.
#[tokio::test]
async fn an_unconfirmed_create_is_not_judged_by_a_listing_begun_while_it_was_sent() {
    const OTHER: &str = "7d1f0a52-3c5e-4b57-8a0e-0d9b8a1c2e3f";
    const MADE_AFTER: Duration = Duration::from_millis(600);
    let slow_sent: Arc<Mutex<Option<Instant>>> = Arc::default();
    let stand = Stand::start().await;
    stand.validation(204, 2).await;
    let sent = Arc::clone(&slow_sent);
    let quick_posts = AtomicUsize::new(0);
    Mock::given(method("POST"))
        .and(path(RULES))
        .respond_with(move |request: &Request| {
            if String::from_utf8_lossy(&request.body).contains(OTHER) {
                if quick_posts.fetch_add(1, Ordering::SeqCst) == 0 {
                    return ResponseTemplate::new(503);
                }
                let mut made = stored(1);
                made["id"] = "quick-id".into();
                return ResponseTemplate::new(200).set_body_json(made);
            }
            sent.lock().unwrap().get_or_insert_with(Instant::now);
            ResponseTemplate::new(503).set_delay(MADE_AFTER + Duration::from_millis(200))
        })
        .mount(&stand.server)
        .await;
    let sent = Arc::clone(&slow_sent);
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(move |_: &Request| {
            let mut rules = other_rule();
            if sent
                .lock()
                .unwrap()
                .is_some_and(|sent| sent.elapsed() >= MADE_AFTER)
            {
                rules.push(listed("slow-id", &[UUID_TAG]));
            }
            let total = rules.len();
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "data": rules,
                "meta": {"page": {"total_count": total}},
            }))
        })
        .mount(&stand.server)
        .await;
    let datadog = Datadog::new();
    let deployer = datadog.deployer().unwrap();
    let body = String::from_utf8(golden_bytes())
        .unwrap()
        .replace(UUID, OTHER);
    let quick = DeployRequest::new(OTHER, Operation::Create, body.into_bytes()).adopting();
    let slow = adopting(Operation::Create);
    let (slow, quick) = tokio::join!(deployer.deploy(stand.cx(), &slow), async {
        while slow_sent.lock().unwrap().is_none() {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        deployer.deploy(stand.cx(), &quick).await
    });
    assert_eq!(quick.unwrap().remote_id.as_deref(), Some("quick-id"));
    let of_slow = stand
        .requests("POST", RULES)
        .await
        .into_iter()
        .filter(|request| String::from_utf8_lossy(&request.body).contains(UUID))
        .count();
    assert_eq!(of_slow, 1, "the rule was created twice");
    let slow = slow.unwrap();
    assert_eq!(slow.remote_id.as_deref(), Some("slow-id"));
}

// Retiring a closed pull request (datadog-1.0): `retire_staged` reads the
// rule by its id, checks it is this rule's staging copy, then deletes it.

/// The path of rule [`ID`].
fn rule_path() -> String {
    format!("{RULES}/{ID}")
}

/// [`ID`] as the tenant holds it, with `members` set on it.
fn held(members: serde_json::Value) -> serde_json::Value {
    let mut rule = stored(3);
    for (key, value) in members.as_object().unwrap() {
        rule[key.as_str()] = value.clone();
    }
    rule
}

/// The staging copy [`ID`] of rule [`UUID`]: a binding.
fn binding() -> StagedDelete {
    StagedDelete::new(ID, UUID)
}

/// The staging copy [`ID`], listed under `displaced`.
fn displaced() -> StagedDelete {
    StagedDelete::displaced(ID, UUID)
}

impl Stand {
    /// Answers the *verb* of rule [`ID`] with `answer`.
    async fn answers(&self, verb: &str, answer: ResponseTemplate) {
        Mock::given(method(verb))
            .and(path(rule_path()))
            .respond_with(answer)
            .mount(&self.server)
            .await;
    }

    /// The method and path of every request received, in order.
    async fn sent(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    }

    async fn retire(&self, request: &StagedDelete) -> Result<Retired, DeployError> {
        Datadog::new()
            .deployer()
            .unwrap()
            .retire_staged(self.cx(), request)
            .await
    }
}

fn json_answer(status: u16, body: serde_json::Value) -> ResponseTemplate {
    ResponseTemplate::new(status).set_body_json(body)
}

fn read_only() -> Vec<String> {
    vec![format!("GET {}", rule_path())]
}

fn read_then_delete() -> Vec<String> {
    vec![
        format!("GET {}", rule_path()),
        format!("DELETE {}", rule_path()),
    ]
}

/// *sent*, then the org's listing that confirms a `404`.
fn then_listed(mut sent: Vec<String>) -> Vec<String> {
    sent.push(format!("GET {RULES}"));
    sent
}

#[tokio::test]
async fn a_marked_staging_copy_is_read_then_deleted() {
    let stand = Stand::start().await;
    stand.answers("GET", json_answer(200, stored(3))).await;
    stand.answers("DELETE", ResponseTemplate::new(204)).await;
    assert_eq!(stand.retire(&binding()).await.unwrap(), Retired::Deleted);
    assert_eq!(stand.sent().await, read_then_delete());
}

#[tokio::test]
async fn a_copy_without_its_own_marker_is_left() {
    let cases = [
        serde_json::json!([]),
        serde_json::json!(["opentide_uuid:00000000-0000-4000-8003-000000000110"]),
        serde_json::json!([format!("{UUID_TAG}0")]),
        serde_json::json!([format!("note:{UUID_TAG}")]),
        serde_json::json!([UUID_TAG.to_uppercase()]),
        serde_json::json!([UUID]),
        serde_json::json!(UUID_TAG),
    ];
    for tags in cases {
        let stand = Stand::start().await;
        let rule = held(serde_json::json!({"tags": tags}));
        stand.answers("GET", json_answer(200, rule)).await;
        assert_eq!(
            stand.retire(&binding()).await.unwrap(),
            Retired::Left(format!(
                "Datadog rule {ID} does not carry the marker of its rule, the tag {UUID_TAG}"
            )),
            "{tags}"
        );
        assert_eq!(stand.sent().await, read_only(), "{tags}");
    }
}

#[tokio::test]
async fn a_displaced_copy_needs_no_marker() {
    let stand = Stand::start().await;
    let rule = held(serde_json::json!({"tags": []}));
    stand.answers("GET", json_answer(200, rule)).await;
    stand.answers("DELETE", ResponseTemplate::new(204)).await;
    assert_eq!(stand.retire(&displaced()).await.unwrap(), Retired::Deleted);
    assert_eq!(stand.sent().await, read_then_delete());
}

/// A default rule is never deleted, marked or displaced.
#[tokio::test]
async fn a_default_rule_is_left() {
    for request in [binding(), displaced()] {
        let stand = Stand::start().await;
        let rule = held(serde_json::json!({"isDefault": true}));
        stand.answers("GET", json_answer(200, rule)).await;
        assert_eq!(
            stand.retire(&request).await.unwrap(),
            Retired::Left(format!(
                "Datadog rule {ID} is a default rule (isDefault: true), which opentide never \
                 deletes"
            ))
        );
        assert_eq!(stand.sent().await, read_only());
    }
}

/// A rule read `isDeleted: true` is Datadog's own word that it is gone: no
/// `DELETE`, no listing.
#[tokio::test]
async fn a_rule_read_deleted_is_gone_with_no_delete() {
    for request in [binding(), displaced()] {
        let stand = Stand::start().await;
        let rule = held(serde_json::json!({"isDeleted": true}));
        stand.answers("GET", json_answer(200, rule)).await;
        assert_eq!(stand.retire(&request).await.unwrap(), Retired::Gone);
        assert_eq!(stand.sent().await, read_only());
    }
}

/// A read's `404`, which a route answers too, is gone once the org's listing
/// lacks the id: no `DELETE` (#3849).
#[tokio::test]
async fn a_copy_the_read_does_not_find_is_gone_with_no_delete() {
    for request in [binding(), displaced()] {
        let stand = Stand::start().await;
        stand
            .answers(
                "GET",
                json_answer(404, serde_json::json!({"errors": ["Not found"]})),
            )
            .await;
        stand.page(0, other_rule()).await;
        assert_eq!(stand.retire(&request).await.unwrap(), Retired::Gone);
        assert_eq!(stand.sent().await, then_listed(read_only()));
    }
}

/// A `404` the org's listing does not confirm (it still holds the id, or it
/// fails) fails the rule: nothing is deleted, and the id is kept.
#[tokio::test]
async fn a_404_the_listing_does_not_confirm_fails_the_rule() {
    for (verb, sent) in [("GET", read_only()), ("DELETE", read_then_delete())] {
        for held_by_listing in [true, false] {
            let stand = Stand::start().await;
            stand.answers(verb, ResponseTemplate::new(404)).await;
            if verb == "DELETE" {
                stand.answers("GET", json_answer(200, stored(3))).await;
            }
            if held_by_listing {
                stand.page(0, vec![listed(ID, &[])]).await;
            } else {
                Mock::given(method("GET"))
                    .and(path(RULES))
                    .respond_with(ResponseTemplate::new(500))
                    .mount(&stand.server)
                    .await;
            }
            let error = stand.retire(&binding()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule, "{verb} {held_by_listing}");
            assert_eq!(error.failure.code, "datadog_request_failed");
            assert_eq!(error.failure.status, Some(404));
            let shown = if held_by_listing {
                "the org's rule listing still holds the rule"
            } else {
                "listing the org's rules to confirm it gone failed"
            };
            assert!(
                error.failure.message.contains(shown)
                    && error.failure.message.contains("which a route answers too"),
                "{}",
                error.failure.message
            );
            // A failed page may be read again before it fails: only the
            // listing is.
            let reads = stand.sent().await;
            let expected = then_listed(sent.clone());
            assert_eq!(
                reads[..expected.len()],
                expected[..],
                "{verb} {held_by_listing}"
            );
            assert!(
                reads[expected.len()..]
                    .iter()
                    .all(|read| *read == format!("GET {RULES}")),
                "{reads:?}"
            );
        }
    }
}

/// The failure of a rule's request on [`ID`]: its code, status and message.
fn assert_rule_failure(error: &DeployError, code: &str, status: u16, said: &str) {
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, code);
    assert_eq!(error.failure.status, Some(status));
    assert_eq!(
        error.failure.message,
        format!("{said}; rule {ID} of tenant \"datadog-eu\" is left for the next run")
    );
    assert_eq!(error.failure.field("platform"), Some("datadog"));
    assert_eq!(error.failure.field("tenant"), Some("datadog-eu"));
}

#[tokio::test]
async fn a_read_datadog_refuses_fails_the_rule_and_deletes_nothing() {
    for (status, code) in [
        (500, "datadog_request_failed"),
        (409, "datadog_request_failed"),
        (400, "datadog_rule_invalid"),
    ] {
        let stand = Stand::start().await;
        let body = serde_json::json!({"errors": ["boom"]});
        stand.answers("GET", json_answer(status, body)).await;
        let error = stand.retire(&displaced()).await.unwrap_err();
        let said = format!("GET {}: HTTP {status}: boom", rule_path());
        assert_rule_failure(&error, code, status, &said);
        assert_eq!(
            error.failure.field("errors"),
            (status == 400).then_some("[\"boom\"]")
        );
        assert_eq!(stand.sent().await, read_only());
    }
}

#[tokio::test]
async fn an_answer_that_is_not_the_rule_asked_for_fails_and_deletes_nothing() {
    let cases = [
        serde_json::json!({}),
        held(serde_json::json!({"id": "k2p-8vn-4cx"})),
        // Another rule read deleted is not this one gone.
        held(serde_json::json!({"id": "k2p-8vn-4cx", "isDeleted": true})),
        held(serde_json::json!({"id": format!("{ID} ")})),
        held(serde_json::json!({"id": ID.to_uppercase()})),
    ];
    for body in cases {
        let stand = Stand::start().await;
        stand.answers("GET", json_answer(200, body)).await;
        let error = stand.retire(&displaced()).await.unwrap_err();
        let said = format!(
            "GET {}: HTTP 200: the answer is not the rule asked for",
            rule_path()
        );
        assert_rule_failure(&error, "datadog_request_failed", 200, &said);
        assert_eq!(stand.sent().await, read_only());
    }
}

#[tokio::test]
async fn a_delete_answered_404_is_gone_once_the_listing_lacks_the_id() {
    let stand = Stand::start().await;
    stand.answers("GET", json_answer(200, stored(3))).await;
    stand.answers("DELETE", ResponseTemplate::new(404)).await;
    stand.page(0, other_rule()).await;
    assert_eq!(stand.retire(&binding()).await.unwrap(), Retired::Gone);
    assert_eq!(stand.sent().await, then_listed(read_then_delete()));
}

/// A `404` to a `DELETE` resent after a gateway's answer is the first copy's
/// work: the rule was deleted (#3911).
#[tokio::test]
async fn a_404_to_a_resent_delete_is_a_delete() {
    let stand = Stand::start().await;
    stand.answers("GET", json_answer(200, stored(3))).await;
    Mock::given(method("DELETE"))
        .and(path(rule_path()))
        .respond_with(ResponseTemplate::new(504))
        .up_to_n_times(1)
        .with_priority(1)
        .expect(1)
        .mount(&stand.server)
        .await;
    stand.answers("DELETE", ResponseTemplate::new(404)).await;
    stand.page(0, other_rule()).await;
    assert_eq!(stand.retire(&binding()).await.unwrap(), Retired::Deleted);
    let delete = format!("DELETE {}", rule_path());
    assert_eq!(
        stand.sent().await,
        then_listed(vec![format!("GET {}", rule_path()), delete.clone(), delete])
    );
}

#[tokio::test]
async fn a_delete_datadog_refuses_fails_the_rule() {
    let stand = Stand::start().await;
    stand.answers("GET", json_answer(200, stored(3))).await;
    let body = serde_json::json!({"errors": ["boom"]});
    stand.answers("DELETE", json_answer(500, body)).await;
    let error = stand.retire(&binding()).await.unwrap_err();
    let said = format!("DELETE {}: HTTP 500: boom", rule_path());
    assert_rule_failure(&error, "datadog_request_failed", 500, &said);
    assert_eq!(stand.sent().await, read_then_delete());
}

#[tokio::test]
async fn a_rate_limit_past_the_wait_fails_the_rule() {
    let stand = Stand::start().await;
    let limited = ResponseTemplate::new(429).insert_header("X-RateLimit-Reset", "121");
    stand.answers("GET", limited).await;
    let error = stand.retire(&binding()).await.unwrap_err();
    let said = format!(
        "GET {}: Datadog's rate limit resets in 121s, more than the 120s a deploy waits",
        rule_path()
    );
    assert_rule_failure(&error, "datadog_rate_limited", 429, &said);
    assert_eq!(stand.sent().await, read_only());
}

#[tokio::test]
async fn a_refused_key_stops_a_retirements_tenant() {
    for status in [401, 403] {
        for (verb, sent) in [("GET", read_only()), ("DELETE", read_then_delete())] {
            let stand = Stand::start().await;
            stand.answers(verb, ResponseTemplate::new(status)).await;
            if verb == "DELETE" {
                stand.answers("GET", json_answer(200, stored(3))).await;
            }
            let error = stand.retire(&binding()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Tenant);
            assert_eq!(error.failure.code, "datadog_tenant_unauthorized");
            assert_eq!(error.failure.field("platform"), Some("datadog"));
            assert_eq!(error.failure.field("tenant"), Some("datadog-eu"));
            assert_eq!(stand.sent().await, sent);
        }
    }
}

#[tokio::test]
async fn a_tenant_that_does_not_answer_is_the_tenants_failure() {
    let stand = Stand::unreachable().await;
    let error = stand.retire(&binding()).await.unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "datadog_tenant_unreachable");
    assert!(error.connector.is_some());
}

#[tokio::test]
async fn an_id_datadog_would_not_give_is_left_with_nothing_sent() {
    let long = "a".repeat(65);
    let ids = [
        " q7x-2mf-k9d",
        "q7x-2mf-k9d ",
        "Q7X-2MF-K9D",
        "q7x-2mf-k9d,k2p-8vn-4cx",
        "",
        "-q7x",
        "q7x-",
        "q7x_2mf",
        "q7x/../x",
        long.as_str(),
    ];
    let stand = Stand::start().await;
    for id in ids {
        for request in [
            StagedDelete::new(id, UUID),
            StagedDelete::displaced(id, UUID),
        ] {
            assert_eq!(
                stand.retire(&request).await.unwrap(),
                Retired::Left(format!(
                    "{id:?} is not a Datadog rule id opentide retires (at most 64 of a-z, 0-9 \
                     and -, with no - at either end)"
                ))
            );
        }
    }
    assert_eq!(stand.sent().await, Vec::<String>::new());
}

#[tokio::test]
async fn the_longest_id_and_a_single_character_are_read() {
    for id in ["a".repeat(64), "7".to_owned()] {
        let stand = Stand::start().await;
        let at = format!("{RULES}/{id}");
        Mock::given(method("GET"))
            .and(path(at.as_str()))
            .respond_with(ResponseTemplate::new(404))
            .mount(&stand.server)
            .await;
        stand.page(0, other_rule()).await;
        let request = StagedDelete::new(id, UUID);
        assert_eq!(stand.retire(&request).await.unwrap(), Retired::Gone);
        assert_eq!(
            stand.sent().await,
            [format!("GET {at}"), format!("GET {RULES}")]
        );
    }
}

/// A copy deleted, or found gone by the read or the delete, leaves the run's
/// listing: a later adoption of the rule creates it rather than adopt the id.
#[tokio::test]
async fn a_retired_rule_is_not_adopted_later_in_the_run() {
    for (read, delete) in [(200, 204), (200, 404), (404, 204)] {
        let stand = Stand::start().await;
        // The first adoption's listing holds the copy; one taken to confirm
        // a `404` no longer does.
        Mock::given(method("GET"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "data": [listed(ID, &[UUID_TAG])],
                "meta": {"page": {"total_count": 1}},
            })))
            .up_to_n_times(1)
            .with_priority(1)
            .expect(1)
            .mount(&stand.server)
            .await;
        Mock::given(method("GET"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "data": [], "meta": {"page": {"total_count": 0}},
            })))
            .with_priority(2)
            .mount(&stand.server)
            .await;
        // Read by the first adoption, then by the retirement.
        Mock::given(method("GET"))
            .and(path(rule_path()))
            .respond_with(json_answer(200, stored(3)))
            .up_to_n_times(1)
            .with_priority(1)
            .expect(1)
            .mount(&stand.server)
            .await;
        stand.answers("GET", json_answer(read, stored(3))).await;
        stand.answers("DELETE", ResponseTemplate::new(delete)).await;
        stand.validation(204, 1).await;
        stand.creates(&[200], "new-id").await;
        let datadog = Datadog::new();
        let deployer = datadog.deployer().unwrap();
        let first = deployer
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await
            .unwrap();
        assert_eq!(first.remote_id.as_deref(), Some(ID));
        deployer
            .retire_staged(stand.cx(), &binding())
            .await
            .unwrap();
        let after = deployer
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await
            .unwrap();
        assert_eq!(
            after.remote_id.as_deref(),
            Some("new-id"),
            "{read} {delete}"
        );
        assert_eq!(event_names(&after), ["datadog_rule_created"]);
    }
}

/// A live check the key is refused for (401, or 403 without the permission)
/// is the tenant's; a 400 is the query's (`the_live_check_of_a_search_reads_200_and_400`).
#[tokio::test]
async fn a_live_check_answered_401_or_403_is_the_keys_refusal() {
    for status in [401_u16, 403] {
        let stand = Stand::start().await;
        Mock::given(method("POST"))
            .and(path(SEARCH))
            .respond_with(
                ResponseTemplate::new(status)
                    .set_body_json(serde_json::json!({"errors": ["Forbidden"]})),
            )
            .mount(&stand.server)
            .await;
        let request = QueryRequest::new("*:mimikatz", "datadog", window());
        let error = Datadog::new()
            .live_validator()
            .unwrap()
            .validate(stand.cx(), &request)
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{status}: {error:?}"
        );
    }
}
