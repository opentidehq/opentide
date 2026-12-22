//! `opentide drift`'s Google SecOps read-back against a stand-in tenant
//! (wiremock): the two reads a deploy makes on a bound rule, the verdict of
//! the deploy's own check on them, and each way a read can fail. The bodies
//! are the parity fixtures (`tests/fixtures/drift/google_secops/`), which are
//! synthetic: no recorded tenant answer is among them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_compile::Json;
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, Expect, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::google_secops::GoogleSecops;
use opentide_connectors::google_secops::auth::Clock;
use opentide_connectors::{Environment, HttpClient, HttpSettings, Platform, Tenant, TenantLabel};
use std::sync::Arc;

use tempfile::TempDir;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

const RULE_ID: &str = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1";
const INSTANCE: &str =
    "projects/acme-secops/locations/eu/instances/3f0ac524-5ae1-4bfd-b86d-53afc953e7e6";

fn fixture(name: &str) -> Json {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift/google_secops")
        .join(format!("{name}.json"));
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

fn value(json: &Json) -> serde_json::Value {
    serde_json::to_value(json).unwrap()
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
    /// A tenant whose endpoint and token endpoint are the wiremock server.
    async fn new(deletion: &str) -> Self {
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path("/token"))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"access_token": "ya29.test", "expires_in": 3600}),
            ))
            .mount(&server)
            .await;
        let directory = tempfile::tempdir().unwrap();
        let adc = directory.path().join("adc.json");
        std::fs::write(
            &adc,
            serde_json::json!({
                "type": "authorized_user", "client_id": "cid", "client_secret": "cs",
                "refresh_token": "rt", "token_uri": format!("{}/token", server.uri()),
            })
            .to_string(),
        )
        .unwrap();
        let mut setup = opentide_core::json::Object::new();
        setup.insert("project".into(), "acme-secops".into());
        setup.insert("location".into(), "eu".into());
        setup.insert(
            "instance".into(),
            "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6".into(),
        );
        setup.insert("endpoint".into(), server.uri().into());
        setup.insert("deletion".into(), deletion.into());
        let env = Environment::from_pairs([(
            "GOOGLE_APPLICATION_CREDENTIALS",
            adc.to_str().unwrap().to_owned(),
        )]);
        let settings = HttpSettings::default();
        let tenant = Tenant::from_setup(
            "google_secops",
            "secops-eu",
            &setup,
            &env,
            Mode::Required,
            &settings,
        )
        .unwrap();
        let label = TenantLabel::new("google_secops", "secops-eu");
        let http = HttpClient::new(&label, &settings, &env, None).unwrap();
        let clock: Clock = Arc::new(|| jiff::Timestamp::from_second(1_800_000_000).unwrap());
        Self {
            connector: GoogleSecops::with_clock(env, clock),
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            _directory: directory,
        }
    }

    async fn audit(&self, request: &AuditRequest) -> Result<Audit, AuditError> {
        let auditor: &dyn Auditor = self.connector.auditor().unwrap();
        auditor
            .audit(
                TenantContext {
                    tenant: &self.tenant,
                    http: &self.http,
                    cancel: &self.cancel,
                },
                request,
            )
            .await
    }

    /// The tenant answers the rule's two reads with `held`'s members.
    async fn holds(&self, held: &Json) {
        let rule = value(held.get("rule").unwrap());
        let deployment = value(held.get("deployment").unwrap());
        self.answer("", 200, rule).await;
        self.answer("/deployment", 200, deployment).await;
    }

    async fn answer(&self, tail: &str, status: u16, body: serde_json::Value) {
        Mock::given(method("GET"))
            .and(path(format!("/v1/{INSTANCE}/rules/{RULE_ID}{tail}")))
            .respond_with(ResponseTemplate::new(status).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    /// Every request the tenant took, as `METHOD path`, the token's aside.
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
}

fn request(body: &str, expect: Expect, disabled: bool) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: RULE_ID.into(),
        expect,
        disabled,
        body: fixture(body),
        compiled: None,
    }
}

fn not_found(message: &str) -> serde_json::Value {
    serde_json::json!({"error": {"code": 404, "status": "NOT_FOUND", "message": message}})
}

/// The two reads a deploy makes on a bound rule, and only they: both `GET`,
/// by the id deployment state keeps, whatever the verdict.
#[tokio::test]
async fn a_rule_is_read_with_two_gets_and_compared_by_the_deploys_check() {
    for (held, state, differences) in [
        ("held/as_google_answers", AuditState::InSync, 0),
        ("held/text_edited_by_hand", AuditState::Drifted, 1),
        ("held/disabled_by_hand", AuditState::Drifted, 1),
    ] {
        let stand = Stand::new("archive").await;
        stand.holds(&fixture(held)).await;
        let audit = stand
            .audit(&request("compiled", Expect::Present, false))
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{held}");
        assert_eq!(audit.differences.len(), differences, "{held}");
        assert_eq!(
            stand.received().await,
            [
                format!("GET /v1/{INSTANCE}/rules/{RULE_ID}"),
                format!("GET /v1/{INSTANCE}/rules/{RULE_ID}/deployment"),
            ],
            "{held}"
        );
    }
}

/// The rule is read in the form the deploy reads it (`view=FULL`).
#[tokio::test]
async fn the_rule_is_read_in_full() {
    let stand = Stand::new("archive").await;
    stand.holds(&fixture("held/as_google_answers")).await;
    stand
        .audit(&request("compiled", Expect::Present, false))
        .await
        .unwrap();
    let rule = stand
        .server
        .received_requests()
        .await
        .unwrap()
        .into_iter()
        .find(|request| request.url.path().ends_with(RULE_ID))
        .unwrap();
    assert_eq!(rule.url.query(), Some("view=FULL"));
}

/// A `404` that names the rule is a missing rule, on either read; a rule
/// expected disabled is in sync absent, and one expected deleted is.
#[tokio::test]
async fn a_404_naming_the_rule_is_missing_and_a_disabled_or_deleted_rule_is_in_sync_without_it() {
    for on_deployment in [false, true] {
        let stand = Stand::new("archive").await;
        let message = format!("rule {RULE_ID} not found");
        if on_deployment {
            stand
                .answer(
                    "",
                    200,
                    value(fixture("held/as_google_answers").get("rule").unwrap()),
                )
                .await;
            stand.answer("/deployment", 404, not_found(&message)).await;
        } else {
            stand.answer("", 404, not_found(&message)).await;
        }
        let state = |request: AuditRequest| {
            let stand = &stand;
            async move { stand.audit(&request).await.unwrap().state }
        };
        assert_eq!(
            state(request("compiled", Expect::Present, false)).await,
            AuditState::Missing
        );
        assert_eq!(
            state(request("compiled/disable", Expect::Present, true)).await,
            AuditState::InSync
        );
        assert_eq!(
            state(request("compiled", Expect::Absent, false)).await,
            AuditState::InSync
        );
    }
}

/// A `404` that does not name the rule (an instance or a region that is not
/// there) would make every rule of the tenant `missing`: it is the route's.
#[tokio::test]
async fn a_404_that_does_not_name_the_rule_is_the_tenants_route() {
    for message in ["instance not found", ""] {
        let stand = Stand::new("archive").await;
        stand.answer("", 404, not_found(message)).await;
        let error = stand
            .audit(&request("compiled", Expect::Present, false))
            .await
            .unwrap_err();
        assert_eq!(error.class, AuditFailure::Route, "{message}");
        assert_eq!(error.reason(), "tenant route not found (HTTP 404)");
        assert!(error.stops_the_tenant());
    }
}

/// `401` and `403` refuse the credentials: the rest of the tenant is not read.
#[tokio::test]
async fn a_refused_credential_stops_the_tenant_and_names_no_vendor_text() {
    for status in [401, 403] {
        let stand = Stand::new("archive").await;
        stand
            .answer(
                "",
                status,
                serde_json::json!({"error": {"status": "PERMISSION_DENIED",
                    "message": "projects/acme-secops denied for someone@example.com"}}),
            )
            .await;
        let error = stand
            .audit(&request("compiled", Expect::Present, false))
            .await
            .unwrap_err();
        assert_eq!(error.class, AuditFailure::Authentication, "{status}");
        assert!(error.stops_the_tenant());
        let reason = error.reason();
        assert!(
            !reason.contains("acme") && !reason.contains("example.com"),
            "{reason}"
        );
    }
}

/// Another refusal, or a tenant failure, is the rule's own: it is read as
/// refused or unavailable, never as in sync.
#[tokio::test]
async fn another_failure_is_the_rules_and_never_in_sync() {
    for (status, class) in [
        (400, AuditFailure::Refused),
        (500, AuditFailure::Unavailable),
    ] {
        let stand = Stand::new("archive").await;
        stand
            .answer(
                "",
                status,
                serde_json::json!({"error": {"status": "X", "message": "rule"}}),
            )
            .await;
        let error = stand
            .audit(&request("compiled", Expect::Present, false))
            .await
            .unwrap_err();
        assert_eq!(error.class, class, "{status}");
        assert_eq!(error.status, Some(status));
        assert!(!error.stops_the_tenant());
    }
}

/// An answer that is not a rule and its deployment is `unreadable`, never in
/// sync, even for a rule expected disabled that holds nothing: a body that is
/// not a JSON object, a rule with no text, a deployment with no name.
#[tokio::test]
async fn an_answer_that_is_not_a_rule_is_unreadable() {
    let rule = value(fixture("held/as_google_answers").get("rule").unwrap());
    let deployment = value(fixture("held/as_google_answers").get("deployment").unwrap());
    let cases = [
        (serde_json::json!([]), deployment.clone()),
        (serde_json::json!({}), deployment.clone()),
        (rule.clone(), serde_json::json!([])),
        (rule.clone(), serde_json::json!({})),
    ];
    for (index, (rule, deployment)) in cases.into_iter().enumerate() {
        for (body, expect, disabled) in [
            ("compiled", Expect::Present, false),
            ("compiled/disable", Expect::Present, true),
            ("compiled", Expect::Absent, false),
        ] {
            let stand = Stand::new("archive").await;
            stand.answer("", 200, rule.clone()).await;
            stand.answer("/deployment", 200, deployment.clone()).await;
            let error = stand
                .audit(&request(body, expect, disabled))
                .await
                .unwrap_err();
            assert_eq!(error.class, AuditFailure::Unreadable, "{index} {body}");
            assert!(!error.stops_the_tenant());
        }
    }
}

/// A DELETION that archives (the default) leaves an archived rule, and one
/// that deletes leaves none.
#[tokio::test]
async fn a_deletion_expects_the_rule_archived_or_gone_as_the_tenant_retires_it() {
    let archived = serde_json::json!({
        "name": format!("{INSTANCE}/rules/{RULE_ID}/deployment"), "archived": true});
    let live = serde_json::json!({
        "name": format!("{INSTANCE}/rules/{RULE_ID}/deployment"), "enabled": true});
    let rule = value(fixture("held/as_google_answers").get("rule").unwrap());
    for (deletion, deployment, state) in [
        ("archive", &archived, AuditState::InSync),
        ("archive", &live, AuditState::Lingering),
        ("delete", &archived, AuditState::Lingering),
        ("delete", &live, AuditState::Lingering),
    ] {
        let stand = Stand::new(deletion).await;
        stand.answer("", 200, rule.clone()).await;
        stand.answer("/deployment", 200, deployment.clone()).await;
        let audit = stand
            .audit(&request("compiled", Expect::Absent, false))
            .await
            .unwrap();
        assert_eq!(audit.state, state, "{deletion} {deployment}");
    }
}

/// An id no path segment carries is refused and never sent.
#[tokio::test]
async fn an_id_that_is_not_a_path_segment_is_never_sent() {
    for id in ["", ".", ".."] {
        let stand = Stand::new("archive").await;
        let mut asked = request("compiled", Expect::Present, false);
        asked.rule_id = id.into();
        let error = stand.audit(&asked).await.unwrap_err();
        assert_eq!(error.class, AuditFailure::Refused, "{id:?}");
        assert_eq!(stand.received().await, Vec::<String>::new(), "{id:?}");
    }
}

/// An id with `/`, `?`, `#` or a space is one encoded path segment.
#[tokio::test]
async fn an_id_is_one_encoded_path_segment() {
    let stand = Stand::new("archive").await;
    let mut asked = request("compiled", Expect::Present, false);
    asked.rule_id = "ru_a/b?c#d e".into();
    let _ = stand.audit(&asked).await;
    let received = stand.received().await;
    assert_eq!(
        received[0],
        format!("GET /v1/{INSTANCE}/rules/ru_a%2Fb%3Fc%23d%20e")
    );
}
