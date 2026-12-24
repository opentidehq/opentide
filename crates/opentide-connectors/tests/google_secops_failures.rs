//! What a Google SecOps deploy, live check and search do when the instance
//! refuses, loses or half-answers a request: each failure is the rule's
//! (with its code and a message that says what was and was not written), or
//! the tenant's, as the 0.28.0 deployer reports it. The Chronicle API and the token
//! endpoint are a wiremock server; no real credential is used.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::time::Duration;

use opentide_compile::google_secops::RunState;
use opentide_connectors::connector::{
    CodedError, DeployRequest, DeployScope, Deployer, LiveValidator, Operation, QueryRequest,
    QueryRunner, TenantContext, TimeWindow,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::google_secops::deploy::{
    Action, IdChange, RuleDeploy, RuleOutcome, deletion_found_gone, deploy_rule,
};
use opentide_connectors::google_secops::{GoogleSecops, Instance};
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, Tenant};
use opentide_schema::objects::platform::google_secops::assemble::AssembledRule;
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param};
use wiremock::{Mock, MockBuilder, MockServer, ResponseTemplate, Times};

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

const ID: &str = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1";
const RESOURCE: &str = "projects/acme/locations/eu/instances/i-1";
const TEXT: &str =
    "rule r {\n  events:\n    $e.metadata.event_type = \"X\"\n  condition:\n    $e\n}\n";
const VERIFY: &str = ":verifyRuleText";
/// The access token the stand-in issues; it must never reach a message.
const TOKEN: &str = "ya29.never-in-a-message";
/// The ADC document's secrets; neither must reach a message either.
const CLIENT_SECRET: &str = "adc-client-secret-never-in-a-message";
const REFRESH_TOKEN: &str = "adc-refresh-token-never-in-a-message";

/// A request to `/v1/<instance><suffix>`.
fn on(verb: &str, suffix: &str) -> MockBuilder {
    Mock::given(method(verb)).and(path(format!("/v1/{RESOURCE}{suffix}")))
}

/// `PATCH <suffix>?updateMask=<mask>`.
fn patch(suffix: &str, mask: &str) -> MockBuilder {
    on("PATCH", suffix).and(query_param("updateMask", mask))
}

/// Answers `mock` with `reply`, `times` times.
async fn serve(
    api: &MockServer,
    mock: MockBuilder,
    reply: ResponseTemplate,
    times: impl Into<Times>,
) {
    mock.respond_with(reply).expect(times).mount(api).await;
}

fn answer(status: u16, body: Value) -> ResponseTemplate {
    ResponseTemplate::new(status).set_body_json(body)
}

fn ok() -> ResponseTemplate {
    answer(200, json!({}))
}

fn verified() -> ResponseTemplate {
    answer(200, json!({"success": true}))
}

fn google_error(status: u16, code: &str, message: &str) -> ResponseTemplate {
    answer(
        status,
        json!({"error": {"status": code, "message": message}}),
    )
}

fn rule_path() -> String {
    format!("/rules/{ID}")
}

fn deployment() -> String {
    format!("/rules/{ID}/deployment")
}

/// The server, its token endpoint mounted.
async fn server() -> MockServer {
    let api = MockServer::start().await;
    let token = answer(200, json!({"access_token": TOKEN, "expires_in": 3600}));
    let mock = Mock::given(method("POST")).and(path("/token"));
    serve(&api, mock, token, ..).await;
    api
}

/// Runs `body` with the tenant at `api` (its `setup` extended by `extra`,
/// reached with `settings`) and the connector.
async fn with_tenant<T>(
    api: &MockServer,
    extra: &str,
    settings: &HttpSettings,
    body: impl AsyncFnOnce(TenantContext<'_>, &GoogleSecops) -> T,
) -> T {
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    let document = json!({"type": "authorized_user", "client_id": "c", "client_secret": CLIENT_SECRET,
        "refresh_token": REFRESH_TOKEN, "token_uri": format!("{}/token", api.uri())});
    std::fs::write(&adc, document.to_string()).unwrap();
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\nendpoint = \"{}\"\n{extra}",
        api.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", adc.to_str().unwrap())]);
    let tenant = Tenant::from_setup(
        "google_secops",
        "secops-eu",
        &setup,
        &env,
        Mode::Required,
        settings,
    );
    let tenant = tenant.unwrap();
    let http = HttpClient::new(&tenant.label, settings, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let connector = GoogleSecops::new(env);
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    body(cx, &connector).await
}

fn rule(action: Action) -> RuleDeploy {
    let assembled = AssembledRule {
        name: "r".into(),
        text: TEXT.into(),
        sections: Vec::new(),
    };
    RuleDeploy {
        action,
        assembled,
        run_state: RunState::disabled(),
        run_frequency: None,
        disabling: false,
        retiring: false,
        scope: None,
        delete: false,
        recreate_refusal: None,
        adopting: false,
    }
}

async fn deploy_with(
    api: &MockServer,
    settings: &HttpSettings,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, CodedError> {
    with_tenant(api, "", settings, async |cx, connector| {
        let authorizer = connector.authorizer(cx.tenant).unwrap();
        deploy_rule(cx, &authorizer, &api.uri(), RESOURCE, rule)
            .await
            .map_err(CodedError::from)
    })
    .await
}

async fn deploy(api: &MockServer, rule: &RuleDeploy) -> RuleOutcome {
    deploy_with(api, &HttpSettings::default(), rule)
        .await
        .unwrap()
}

/// The failures' codes, then the warnings'.
fn codes(outcome: &RuleOutcome) -> (Vec<&str>, Vec<&str>) {
    (
        outcome.failures.iter().map(|f| f.code).collect(),
        outcome.warnings.iter().map(|w| w.code).collect(),
    )
}

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Runtime::new().unwrap()
}

#[test]
fn a_create_google_refuses_or_cannot_confirm_records_no_rule() {
    runtime().block_on(async {
        // verifyRuleText refused outright: the request's own words, nothing created.
        let api = server().await;
        serve(
            &api,
            on("POST", VERIFY),
            google_error(400, "INVALID_ARGUMENT", "too long"),
            1,
        )
        .await;
        serve(&api, on("POST", "/rules"), ok(), 0).await;
        let outcome = deploy(&api, &rule(Action::Create)).await;
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(codes(&outcome).0, ["google_secops_request_failed"]);
        assert_eq!(outcome.failures[0].message, "INVALID_ARGUMENT: too long");
        api.verify().await;

        // Compiled, but neither success nor a diagnostic: the rule fails.
        let api = server().await;
        serve(&api, on("POST", VERIFY), ok(), ..).await;
        serve(&api, on("POST", "/rules"), ok(), 0).await;
        let outcome = deploy(&api, &rule(Action::Create)).await;
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(codes(&outcome).0, ["google_secops_verify_failed"]);
        let expected =
            "Google SecOps does not compile rule r: verifyRuleText did not report success";
        assert_eq!(outcome.failures[0].message, expected);
        api.verify().await;

        // A frequency Google does not allow: nothing is written.
        let api = server().await;
        let daily = answer(
            200,
            json!({"success": true, "allowedRunFrequencies": ["DAILY"]}),
        );
        serve(&api, on("POST", VERIFY), daily, ..).await;
        serve(&api, on("POST", "/rules"), ok(), 0).await;
        let mut hourly = rule(Action::Create);
        hourly.run_frequency = Some("HOURLY".to_owned());
        let outcome = deploy(&api, &hourly).await;
        assert_eq!(
            codes(&outcome).0,
            ["google_secops_run_frequency_not_allowed"]
        );
        assert!(
            outcome.failures[0]
                .message
                .ends_with("(DAILY); nothing was written")
        );
        api.verify().await;

        // A 2xx whose body is not JSON names no id; a 4xx is the request's failure.
        for (reply, code, shown) in [
            (
                ResponseTemplate::new(200).set_body_string("<html>ok</html>"),
                "google_secops_create_no_id",
                "answered a body that is not JSON",
            ),
            (
                google_error(409, "ALREADY_EXISTS", "rule exists"),
                "google_secops_request_failed",
                "ALREADY_EXISTS: rule exists",
            ),
        ] {
            let api = server().await;
            serve(&api, on("POST", VERIFY), verified(), ..).await;
            serve(&api, on("POST", "/rules"), reply, 1).await;
            let outcome = deploy(&api, &rule(Action::Create)).await;
            assert_eq!(outcome.state, IdChange::Keep);
            assert_eq!(codes(&outcome).0, [code]);
            assert!(
                outcome.failures[0].message.contains(shown),
                "{:?}",
                outcome.failures
            );
            api.verify().await;
        }
    });
}

#[test]
fn a_create_that_times_out_is_never_resent() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), ..).await;
        // Only the create is slow: the token and verifyRuleText answer at once,
        // well inside the timeout even under an instrumented, parallel run.
        let slow = ok().set_delay(Duration::from_secs(30));
        serve(&api, on("POST", "/rules"), slow, 1).await;
        let timeout = Duration::from_secs(2);
        let settings = HttpSettings {
            timeout,
            ..HttpSettings::default()
        };
        let outcome = deploy_with(&api, &settings, &rule(Action::Create))
            .await
            .unwrap();
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(codes(&outcome).0, ["google_secops_create_unconfirmed"]);
        let message = &outcome.failures[0].message;
        assert!(message.contains("got no answer"), "{message}");
        assert!(
            message.contains("Deploy does not send it again"),
            "{message}"
        );
        api.verify().await;
    });
}

#[test]
fn a_created_rule_is_recorded_even_when_its_run_state_fails() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), ..).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{ID}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        let refused = google_error(400, "FAILED_PRECONDITION", "quota");
        serve(&api, on("PATCH", &deployment()), refused, 1).await;
        let outcome = deploy(&api, &rule(Action::Create)).await;
        assert_eq!(outcome.state, IdChange::Record(ID.to_owned()));
        assert_eq!(codes(&outcome).0, ["google_secops_deployment_failed"]);
        assert!(
            outcome.failures[0]
                .message
                .contains("the next deploy repairs it")
        );
        api.verify().await;
    });
}

/// #3484: a rule created, then its run state refused by credentials the
/// instance no longer takes, fails the tenant and keeps the created id, so
/// the next deploy updates the rule instead of creating another.
#[test]
fn a_tenant_failure_after_the_create_keeps_the_created_id() {
    let payload = serde_json::to_vec(&json!({"text": TEXT})).unwrap();
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), ..).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{ID}")}));
        serve(&api, on("POST", "/rules"), created, 2).await;
        let denied = google_error(403, "PERMISSION_DENIED", "caller lacks chronicle.rules");
        serve(&api, on("PATCH", &deployment()), denied, 2).await;
        let settings = HttpSettings::default();
        // What the deploy did before the tenant failed.
        let stopped = with_tenant(&api, "", &settings, async |cx, connector| {
            let authorizer = connector.authorizer(cx.tenant).unwrap();
            deploy_rule(cx, &authorizer, &api.uri(), RESOURCE, &rule(Action::Create))
                .await
                .unwrap_err()
        })
        .await;
        assert_eq!(
            stopped.error.code,
            Some("google_secops_tenant_unauthorized")
        );
        assert_eq!(stopped.outcome.state, IdChange::Record(ID.to_owned()));
        // Through the `Deployer`: the tenant's failure, the id in `partial`.
        let create = DeployRequest::new(String::new(), Operation::Create, payload);
        let error = with_tenant(&api, "", &settings, async |cx, connector| {
            connector.deploy(cx, &create).await.unwrap_err()
        })
        .await;
        assert_eq!(error.scope, DeployScope::Tenant);
        assert_eq!(error.failure.code, "google_secops_tenant_unauthorized");
        let partial = error.partial.as_deref().unwrap();
        assert_eq!(partial.remote_id.as_deref(), Some(ID));
        assert_eq!(partial.events[0].name, "google_secops_rule_created");
    });
}

#[test]
fn an_answer_that_echoes_the_bearer_token_is_quoted_without_it() {
    runtime().block_on(async {
        let api = server().await;
        let echo = |request: &wiremock::Request| {
            let seen = request
                .headers
                .get("authorization")
                .and_then(|value| value.to_str().ok())
                .unwrap_or_default();
            ResponseTemplate::new(502)
                .insert_header("content-type", "text/plain")
                .set_body_string(format!("bad gateway, you sent {seen}"))
        };
        on("POST", VERIFY)
            .respond_with(echo)
            .expect(1..)
            .mount(&api)
            .await;
        serve(&api, on("POST", "/rules"), ok(), 0).await;
        let outcome = deploy(&api, &rule(Action::Create)).await;
        let shown = format!("{:?}", outcome.failures);
        assert!(
            shown.contains("bad gateway") && shown.contains("***"),
            "{shown}"
        );
        assert!(!shown.contains(TOKEN), "{TOKEN} leaked: {shown}");
    });
}

#[test]
fn credentials_the_instance_refuses_stop_the_tenant_without_the_token() {
    runtime().block_on(async {
        let api = server().await;
        let denied = google_error(403, "PERMISSION_DENIED", "caller lacks chronicle.rules");
        serve(&api, on("POST", VERIFY), denied, 1).await;
        let settings = HttpSettings::default();
        let error = deploy_with(&api, &settings, &rule(Action::Create))
            .await
            .unwrap_err();
        assert_eq!(error.code, Some("google_secops_tenant_unauthorized"));
        let ConnectorError::Authentication { message, .. } = &*error.error else {
            panic!("{error:?}")
        };
        assert!(message.starts_with("google_secops_tenant_unauthorized: tenant secops-eu"));
        assert!(
            message.contains("(HTTP 403 PERMISSION_DENIED): caller lacks"),
            "{message}"
        );
        let shown = format!("{error} {error:?}");
        for secret in [TOKEN, CLIENT_SECRET, REFRESH_TOKEN] {
            assert!(!shown.contains(secret), "{secret} leaked: {shown}");
        }
    });
}

#[test]
fn a_bound_rule_that_is_gone_is_created_again_or_forgotten() {
    runtime().block_on(async {
        // Retiring: forgotten, nothing created.
        let api = server().await;
        serve(
            &api,
            on("GET", &rule_path()),
            google_error(404, "NOT_FOUND", "no"),
            ..,
        )
        .await;
        serve(&api, on("POST", VERIFY), verified(), 0).await;
        let mut disabling = rule(Action::Update(ID.to_owned()));
        disabling.retiring = true;
        let outcome = deploy(&api, &disabling).await;
        assert_eq!(outcome.state, IdChange::Forget);
        assert_eq!(codes(&outcome).1, ["google_secops_rule_missing"]);

        // Not retiring, but deployment state cannot take a new id: the refusal.
        let mut refused = rule(Action::Update(ID.to_owned()));
        refused.recreate_refusal = Some(("state_ignored", "state is ignored".into()));
        let outcome = deploy(&api, &refused).await;
        let recreated = (vec!["state_ignored"], vec!["google_secops_rule_recreated"]);
        assert_eq!(codes(&outcome), recreated);
        assert_eq!(outcome.state, IdChange::Keep);
        api.verify().await;

        // A read that fails otherwise is the rule's failure.
        let api = server().await;
        serve(
            &api,
            on("GET", &rule_path()),
            google_error(500, "INTERNAL", "backend"),
            ..,
        )
        .await;
        let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(outcome.failures[0].message, "INTERNAL: backend");
    });
}

/// A bound, archived rule with the text `text` and another scope; Google
/// reports it paused and its compilation failed.
async fn bound_rule(api: &MockServer, text: &str) {
    let scope = format!("{RESOURCE}/dataAccessScopes/old");
    let remote = json!({"text": text, "etag": "e1", "compilationState": "FAILED", "scope": scope});
    serve(api, on("GET", &rule_path()), answer(200, remote), ..).await;
    let state = json!({"archived": true, "enabled": true, "executionState": "PAUSED"});
    serve(api, on("GET", &deployment()), answer(200, state), ..).await;
}

#[test]
fn an_update_writes_only_what_changed_and_reports_what_failed() {
    runtime().block_on(async {
        // The text is unchanged: no verify, no text update; the unarchive and
        // the scope are written, the run state is refused.
        let api = server().await;
        bound_rule(&api, TEXT).await;
        serve(&api, on("POST", VERIFY), verified(), 0).await;
        serve(&api, patch(&deployment(), "archived"), ok(), 1).await;
        serve(&api, patch(&rule_path(), "scope"), ok(), 1).await;
        let later = google_error(500, "INTERNAL", "later");
        serve(&api, patch(&deployment(), "enabled"), later, 1).await;
        let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
        let (failures, warnings) = codes(&outcome);
        assert_eq!(failures, ["google_secops_deployment_failed"]);
        let health = [
            "google_secops_rule_execution_limited",
            "google_secops_rule_compilation_failed",
        ];
        assert_eq!(warnings, health);
        assert!(
            outcome.warnings[0]
                .detail
                .contains("PAUSED: it is not run at all")
        );
        api.verify().await;

        // A changed text whose etag went stale: a conflict, nothing more written.
        let api = server().await;
        bound_rule(&api, "rule old {}").await;
        serve(&api, on("POST", VERIFY), verified(), 1).await;
        serve(&api, patch(&deployment(), "archived"), ok(), 1).await;
        serve(
            &api,
            patch(&rule_path(), "text"),
            google_error(409, "ABORTED", "etag"),
            1,
        )
        .await;
        serve(&api, patch(&rule_path(), "scope"), ok(), 0).await;
        let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
        assert_eq!(codes(&outcome).0, ["google_secops_rule_conflict"]);
        assert!(
            outcome.failures[0]
                .message
                .contains("(etag mismatch); nothing was written")
        );
        api.verify().await;

        // The unarchive refused: neither the scope nor the run state is set.
        let api = server().await;
        bound_rule(&api, TEXT).await;
        let locked = google_error(400, "FAILED_PRECONDITION", "locked");
        serve(&api, on("PATCH", &deployment()), locked, 1).await;
        serve(&api, on("PATCH", &rule_path()), ok(), 0).await;
        let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
        assert_eq!(codes(&outcome).0, ["google_secops_deployment_failed"]);
        api.verify().await;
    });
}

/// The rule a create answers in the tests of a bound rule gone.
const NEW: &str = "ru_00000000-0000-4000-8000-0000000000c1";

/// `verifyRuleText`: the rule compiles, with a warning.
fn verified_with_warning() -> ResponseTemplate {
    let warning = json!({"message": "slow", "severity": "WARNING", "position": {"startLine": 1}});
    answer(
        200,
        json!({"success": true, "compilationDiagnostics": [warning]}),
    )
}

/// `NEW` created and its run state answered `run_state`, `times` times.
async fn creates(api: &MockServer, run_state: ResponseTemplate, times: u64) {
    let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{NEW}")}));
    serve(api, on("POST", "/rules"), created, times).await;
    let path = format!("/rules/{NEW}/deployment");
    serve(api, on("PATCH", &path), run_state, times).await;
}

/// The recreated rule's outcome: `NEW` recorded, and of the warnings only
/// that it was created again and what the create's own verify says (none of
/// the lost rule's, and the compile warning once).
fn assert_created_again(outcome: &RuleOutcome) {
    assert_eq!(outcome.state, IdChange::Record(NEW.to_owned()));
    let warnings = vec![
        "google_secops_rule_recreated",
        "google_secops_compile_warning",
    ];
    assert_eq!(codes(outcome), (vec![], warnings));
}

/// #4345: a `404` to the last `update deployment`, the text and the scope
/// updated before it, is the rule gone.
#[test]
fn a_run_state_update_that_answers_not_found_is_the_rule_gone() {
    runtime().block_on(async {
        let api = server().await;
        bound_rule(&api, "rule old {}").await;
        serve(&api, on("POST", VERIFY), verified_with_warning(), 2).await;
        serve(&api, patch(&deployment(), "archived"), ok(), 1).await;
        serve(&api, patch(&rule_path(), "text"), ok(), 1).await;
        serve(&api, patch(&rule_path(), "scope"), ok(), 1).await;
        serve(&api, patch(&deployment(), "enabled"), not_found(), 1).await;
        creates(&api, ok(), 1).await;
        let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
        assert_created_again(&outcome);
        api.verify().await;
    });
}

/// #4345: a `404` to the unarchive is the rule gone: nothing more is sent
/// to it.
#[test]
fn an_unarchive_that_answers_not_found_is_the_rule_gone() {
    runtime().block_on(async {
        let api = server().await;
        bound_rule(&api, "rule old {}").await;
        serve(&api, on("POST", VERIFY), verified_with_warning(), 2).await;
        serve(&api, patch(&deployment(), "archived"), not_found(), 1).await;
        serve(&api, patch(&deployment(), "enabled"), ok(), 0).await;
        serve(&api, on("PATCH", &rule_path()), ok(), 0).await;
        creates(&api, ok(), 1).await;
        let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
        assert_created_again(&outcome);
        api.verify().await;
    });
}

/// #4345: a `404` that is not Google's own (a proxy's page, another status in
/// the envelope) never reads as the rule gone, whichever request it answers:
/// the rule fails, stays bound, and no second one is created.
#[test]
fn a_404_that_is_not_googles_never_creates_a_second_rule() {
    let page = || ResponseTemplate::new(404).set_body_string("<html>Not Found</html>");
    let other = || google_error(404, "FAILED_PRECONDITION", "m");
    let requests = [
        (on("GET", &rule_path()), "google_secops_request_failed"),
        (on("GET", &deployment()), "google_secops_request_failed"),
        (
            patch(&deployment(), "archived"),
            "google_secops_deployment_failed",
        ),
        (patch(&rule_path(), "text"), "google_secops_request_failed"),
        (patch(&rule_path(), "scope"), "google_secops_request_failed"),
        (
            patch(&deployment(), "enabled"),
            "google_secops_deployment_failed",
        ),
    ];
    for (at, (request, code)) in requests.into_iter().enumerate() {
        runtime().block_on(async {
            let api = server().await;
            let answered = if at % 2 == 0 { page() } else { other() };
            // Mounted first, so it answers before the rules held below.
            serve(&api, request, answered, 1).await;
            bound_rule(&api, "rule old {}").await;
            serve(&api, on("POST", VERIFY), verified(), ..).await;
            serve(&api, on("PATCH", &rule_path()), ok(), ..).await;
            serve(&api, on("PATCH", &deployment()), ok(), ..).await;
            serve(&api, on("POST", "/rules"), ok(), 0).await;
            let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
            assert_eq!(codes(&outcome).0, [code], "request {at}");
            assert_eq!(outcome.state, IdChange::Keep, "request {at}");
            assert!(!codes(&outcome).1.contains(&"google_secops_rule_recreated"));
            api.verify().await;
        });
    }
}

/// The run state of a rule just created is not a bound rule's: a `404` there
/// fails the rule, its id recorded, and it is not created a second time.
#[test]
fn a_run_state_not_found_right_after_the_create_is_a_failure() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), 1).await;
        creates(&api, not_found(), 1).await;
        let outcome = deploy(&api, &rule(Action::Create)).await;
        assert_eq!(outcome.state, IdChange::Record(NEW.to_owned()));
        let failed = (vec!["google_secops_deployment_failed"], vec![]);
        assert_eq!(codes(&outcome), failed);
        api.verify().await;
    });
}

/// A DISABLEMENT whose last request answers `404` forgets the rule and
/// creates nothing; a text that does not compile, reported before, still
/// fails the rule, with its warnings.
#[test]
fn a_disablement_that_finds_the_rule_gone_last_forgets_it_and_keeps_its_failure() {
    runtime().block_on(async {
        let missing = "google_secops_rule_missing";
        let diagnostics = json!({"compilationDiagnostics": [
            {"message": "slow", "severity": "WARNING", "position": {"startLine": 1}},
            {"message": "bad field", "severity": "ERROR", "position": {"startLine": 1}}]});
        for (verify, text_writes, failures, warnings) in [
            (verified_with_warning(), 1, vec![], vec![missing]),
            (
                answer(200, diagnostics),
                0,
                vec!["google_secops_verify_failed"],
                vec!["google_secops_compile_warning", missing],
            ),
        ] {
            let api = server().await;
            let held = answer(200, json!({"text": "rule old {}"}));
            serve(&api, on("GET", &rule_path()), held, 1).await;
            let enabled = answer(200, json!({"enabled": true, "alerting": true}));
            serve(&api, on("GET", &deployment()), enabled, 1).await;
            serve(&api, on("POST", VERIFY), verify, 1).await;
            serve(&api, patch(&rule_path(), "text"), ok(), text_writes).await;
            let run_state = patch(&deployment(), "enabled,alerting");
            serve(&api, run_state, not_found(), 1).await;
            creates(&api, ok(), 0).await;
            let mut disabling = rule(Action::Update(ID.to_owned()));
            disabling.disabling = true;
            disabling.retiring = true;
            let outcome = deploy(&api, &disabling).await;
            assert_eq!(outcome.state, IdChange::Forget);
            assert_eq!(codes(&outcome), (failures, warnings));
            api.verify().await;
        }
    });
}

/// A bound rule the instance holds as the deploy would write it is read and
/// left alone: no verify, no write, and the outcome says so; a rule that
/// differs in one thing is written once, in that thing only.
#[test]
fn a_rule_held_as_sent_is_read_and_not_written() {
    runtime().block_on(async {
        let held = |enabled: bool| async move {
            let api = server().await;
            let remote = json!({"text": TEXT, "etag": "e1", "revisionId": "v1"});
            serve(&api, on("GET", &rule_path()), answer(200, remote), 1).await;
            let state = json!({"enabled": enabled, "alerting": enabled, "archived": false});
            serve(&api, on("GET", &deployment()), answer(200, state), 1).await;
            api
        };
        let mut releasing = rule(Action::Update(ID.to_owned()));
        releasing.run_state = opentide_compile::google_secops::run_state(
            &opentide_compile::google_secops::RunSettings::default(),
            opentide_compile::strategy::StatusStrategy::Release,
        );

        // Held as sent: only the two reads.
        let api = held(true).await;
        serve(&api, on("POST", VERIFY), verified(), 0).await;
        serve(&api, on("PATCH", &deployment()), ok(), 0).await;
        serve(&api, on("PATCH", &rule_path()), ok(), 0).await;
        let outcome = deploy(&api, &releasing).await;
        assert!(outcome.unchanged, "{outcome:?}");
        assert!(outcome.failures.is_empty(), "{:?}", outcome.failures);
        assert_eq!(outcome.state, IdChange::Keep);
        api.verify().await;
        assert_eq!(api.received_requests().await.unwrap().len(), 3);

        // The run state differs: one write, the run state alone.
        let api = held(false).await;
        serve(&api, on("POST", VERIFY), verified(), 0).await;
        serve(&api, patch(&deployment(), "enabled,alerting"), ok(), 1).await;
        serve(&api, on("PATCH", &rule_path()), ok(), 0).await;
        let outcome = deploy(&api, &releasing).await;
        assert!(!outcome.unchanged, "{outcome:?}");
        api.verify().await;

        // A disablement of a rule held disabled writes nothing either.
        let api = held(false).await;
        serve(&api, on("PATCH", &deployment()), ok(), 0).await;
        let mut disabling = rule(Action::Update(ID.to_owned()));
        disabling.disabling = true;
        disabling.retiring = true;
        let outcome = deploy(&api, &disabling).await;
        assert!(outcome.unchanged, "{outcome:?}");
        api.verify().await;

        // A rule the deploy would create or retire is never unchanged.
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), 1).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{ID}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        serve(&api, on("PATCH", &deployment()), ok(), 1).await;
        let outcome = deploy(&api, &rule(Action::Create)).await;
        assert!(!outcome.unchanged);
    });
}

/// A frequency Google no longer allows fails the rule even when the
/// instance holds the rule as sent: nothing is written and it is not
/// `unchanged`.
#[test]
fn a_held_rule_naming_a_frequency_google_no_longer_allows_still_fails() {
    runtime().block_on(async {
        let api = server().await;
        let remote = json!({"text": TEXT, "etag": "e1", "allowedRunFrequencies": ["DAILY"]});
        serve(&api, on("GET", &rule_path()), answer(200, remote), 1).await;
        let state = json!({"enabled": true, "alerting": true, "runFrequency": "LIVE"});
        serve(&api, on("GET", &deployment()), answer(200, state), 1).await;
        serve(&api, on("PATCH", &deployment()), ok(), 0).await;
        serve(&api, on("PATCH", &rule_path()), ok(), 0).await;
        let mut live = rule(Action::Update(ID.to_owned()));
        live.run_frequency = Some("LIVE".to_owned());
        live.run_state = opentide_compile::google_secops::run_state(
            &opentide_compile::google_secops::RunSettings {
                run_frequency: Some(
                    opentide_schema::objects::platform::google_secops::RunFrequency::Live,
                ),
                ..Default::default()
            },
            opentide_compile::strategy::StatusStrategy::Release,
        );
        let outcome = deploy(&api, &live).await;
        assert_eq!(
            codes(&outcome).0,
            ["google_secops_run_frequency_not_allowed"]
        );
        assert!(!outcome.unchanged);
        api.verify().await;
    });
}

/// Through the framework trait, an update of a rule held as sent raises the
/// `rule_unchanged` event, which the command line reports as `unchanged`.
#[test]
fn the_deployer_trait_reports_a_rule_held_as_sent_as_unchanged() {
    runtime().block_on(async {
        let api = server().await;
        let remote = json!({"text": TEXT, "etag": "e1"});
        serve(&api, on("GET", &rule_path()), answer(200, remote), 1).await;
        let state = json!({"enabled": true, "alerting": true});
        serve(&api, on("GET", &deployment()), answer(200, state), 1).await;
        serve(&api, on("PATCH", &deployment()), ok(), 0).await;
        serve(&api, on("PATCH", &rule_path()), ok(), 0).await;
        let request = DeployRequest::new(
            ID.to_owned(),
            Operation::Update,
            serde_json::to_vec(&json!({"text": TEXT})).unwrap(),
        );
        let done = with_tenant(&api, "", &HttpSettings::default(), async |cx, connector| {
            connector.deploy(cx, &request).await.unwrap()
        })
        .await;
        assert!(done.unchanged(), "{done:?}");
        api.verify().await;
    });
}

/// Through the framework trait, a rule created logs its id and is never
/// `unchanged`: only a rule held as sent is.
#[test]
fn the_deployer_trait_reports_a_created_rule_as_created_not_unchanged() {
    let payload = serde_json::to_vec(&json!({"text": TEXT})).unwrap();
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), 1).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{ID}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        serve(&api, on("PATCH", &deployment()), ok(), 1).await;
        let create = DeployRequest::new(String::new(), Operation::Create, payload);
        let done = with_tenant(&api, "", &HttpSettings::default(), async |cx, connector| {
            connector.deploy(cx, &create).await.unwrap()
        })
        .await;
        assert!(!done.unchanged(), "{done:?}");
        let events: Vec<&str> = done
            .events
            .iter()
            .map(|event| event.name.as_str())
            .collect();
        assert_eq!(events, ["google_secops_rule_created"]);
        assert_eq!(done.remote_id.as_deref(), Some(ID));
        api.verify().await;
    });
}

#[test]
fn a_disablement_disables_the_rule_even_when_its_new_text_does_not_compile() {
    runtime().block_on(async {
        let api = server().await;
        serve(
            &api,
            on("GET", &rule_path()),
            answer(200, json!({"text": "rule old {}"})),
            ..,
        )
        .await;
        let enabled = answer(200, json!({"enabled": true, "alerting": true}));
        serve(&api, on("GET", &deployment()), enabled, ..).await;
        let error =
            json!({"message": "bad field", "severity": "ERROR", "position": {"startLine": 1}});
        let diagnostics = answer(200, json!({"compilationDiagnostics": [error]}));
        serve(&api, on("POST", VERIFY), diagnostics, 1).await;
        serve(&api, on("PATCH", &rule_path()), ok(), 0).await;
        serve(&api, patch(&deployment(), "enabled,alerting"), ok(), 1).await;
        let mut disabling = rule(Action::Update(ID.to_owned()));
        disabling.disabling = true;
        disabling.retiring = true;
        let outcome = deploy(&api, &disabling).await;
        assert_eq!(codes(&outcome).0, ["google_secops_verify_failed"]);
        assert!(outcome.failures[0].message.contains("bad field"));
        api.verify().await;
    });
}

#[test]
fn a_deletion_archives_when_google_refuses_the_delete() {
    runtime().block_on(async {
        let mut deleting = rule(Action::Delete(permit(ID)));
        deleting.delete = true;
        // Refused (a 4xx but 401/403/404/429): disabled and archived instead,
        // the binding kept.
        let api = server().await;
        let refused = google_error(400, "FAILED_PRECONDITION", "rule has detections");
        serve(&api, on("DELETE", &rule_path()), refused, 1).await;
        serve(
            &api,
            on("GET", &deployment()),
            answer(200, json!({"enabled": true})),
            ..,
        )
        .await;
        serve(&api, patch(&deployment(), "enabled,alerting"), ok(), 1).await;
        serve(&api, patch(&deployment(), "archived"), ok(), 1).await;
        let outcome = deploy(&api, &deleting).await;
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(codes(&outcome).1, ["google_secops_delete_refused"]);
        assert!(
            outcome.warnings[0]
                .detail
                .contains("HTTP 400 FAILED_PRECONDITION: rule has")
        );
        api.verify().await;

        // Deleted: forgotten. A 5xx: the rule fails, its id kept.
        for (status, state, failures) in [
            (200, IdChange::Forget, vec![]),
            (500, IdChange::Keep, vec!["google_secops_request_failed"]),
        ] {
            let api = server().await;
            serve(
                &api,
                on("DELETE", &rule_path()),
                google_error(status, "X", "m"),
                1,
            )
            .await;
            let outcome = deploy(&api, &deleting).await;
            assert_eq!(
                (outcome.state.clone(), codes(&outcome).0),
                (state, failures)
            );
            assert!(!deletion_found_gone(&outcome), "{status}");
            assert!(outcome.warnings.is_empty(), "{status}");
            api.verify().await;
        }

        // Archiving a rule already archived leaves it as it is.
        let archiving = rule(Action::Delete(permit(ID)));
        let api = server().await;
        let archived = answer(200, json!({"archived": true}));
        serve(&api, on("GET", &deployment()), archived, 1).await;
        serve(&api, on("PATCH", &deployment()), ok(), 0).await;
        let outcome = deploy(&api, &archiving).await;
        assert_eq!(outcome.state, IdChange::Keep);
        assert!(outcome.failures.is_empty());
        assert!(!deletion_found_gone(&outcome));
        api.verify().await;
    });
}

/// Google's `NOT_FOUND`, in its error envelope.
fn not_found() -> ResponseTemplate {
    google_error(404, "NOT_FOUND", &format!("rule {ID} not found"))
}

/// The instance's rule list (`GET rules`), one page of rules named *names*
/// (each `<instance>/rules/<name>`), then *next* as its `nextPageToken`.
fn listed(names: &[&str], next: Option<&str>) -> ResponseTemplate {
    let rules: Vec<Value> = names
        .iter()
        .map(|name| json!({"name": format!("{RESOURCE}/rules/{name}"), "displayName": "x"}))
        .collect();
    let mut page = json!({"rules": rules});
    if let Some(next) = next {
        page["nextPageToken"] = next.into();
    }
    answer(200, page)
}

/// The instance's rule list, answered *reply* `times` times.
async fn list(api: &MockServer, reply: ResponseTemplate, times: impl Into<Times>) {
    serve(
        api,
        on("GET", "/rules").and(query_param("pageSize", "1000")),
        reply,
        times,
    )
    .await;
}

/// #3849: a DELETION of a rule Google no longer has, by `DELETE` (`deletion
/// = "delete"`) or by archive (its deployment's read), deleted nothing. A
/// project, location or instance that does not exist answers `NOT_FOUND`
/// too, so the instance's rule list is read: one that answers and does not
/// name the rule confirms it gone, said with `google_secops_rule_missing`,
/// and its id forgotten. A `404` without Google's error envelope (a proxy's
/// page, an endpoint that is not the Chronicle API) is the route's: the rule
/// fails and keeps its id, and no list is read.
#[test]
fn a_deletion_of_a_rule_google_no_longer_has_is_gone() {
    runtime().block_on(async {
        let route = || ResponseTemplate::new(404).set_body_string("<html>Not Found</html>");
        // A `404` whose envelope names another status is not Google's
        // "no such rule" either.
        let other = || google_error(404, "FAILED_PRECONDITION", "m");
        let other_rule = "ru_00000000-0000-4000-8000-000000000001";
        for (delete, verb, suffix) in [(true, "DELETE", rule_path()), (false, "GET", deployment())]
        {
            let mut deleting = rule(Action::Delete(permit(ID)));
            deleting.delete = delete;
            // An empty list, and a list of other rules (an id that ends in
            // the rule's is not the rule's), confirm it gone.
            let longer = format!("x{ID}");
            for page in [listed(&[], None), listed(&[other_rule, &longer], None)] {
                let api = server().await;
                serve(&api, on(verb, &suffix), not_found(), 1).await;
                list(&api, page, 1).await;
                serve(&api, on("PATCH", &deployment()), ok(), 0).await;
                let outcome = deploy(&api, &deleting).await;
                assert!(deletion_found_gone(&outcome), "{verb}");
                assert_eq!(outcome.state, IdChange::Forget, "{verb}");
                assert_eq!(
                    codes(&outcome),
                    (vec![], vec!["google_secops_rule_missing"]),
                    "{verb}"
                );
                api.verify().await;
            }

            for reply in [route(), other()] {
                let api = server().await;
                serve(&api, on(verb, &suffix), reply, 1).await;
                list(&api, listed(&[], None), 0).await;
                serve(&api, on("PATCH", &deployment()), ok(), 0).await;
                let outcome = deploy(&api, &deleting).await;
                assert!(!deletion_found_gone(&outcome), "{verb}");
                assert_eq!(outcome.state, IdChange::Keep, "{verb}");
                assert_eq!(
                    codes(&outcome),
                    (vec!["google_secops_request_failed"], vec![]),
                    "{verb}"
                );
                api.verify().await;
            }
        }

        // Gone between the archive's read and its writes: gone all the same,
        // once the list confirms it.
        let api = server().await;
        let live = answer(200, json!({"enabled": true}));
        serve(&api, on("GET", &deployment()), live, 1).await;
        serve(
            &api,
            patch(&deployment(), "enabled,alerting"),
            not_found(),
            1,
        )
        .await;
        list(&api, listed(&[], None), 1).await;
        let outcome = deploy(&api, &rule(Action::Delete(permit(ID)))).await;
        assert!(deletion_found_gone(&outcome));
        assert_eq!(outcome.state, IdChange::Forget);
        api.verify().await;
    });
}

/// The rule list is read page by page, each with the token the last gave,
/// until a page names the rule or gives none.
#[test]
fn a_deletion_reads_every_page_of_the_rule_list() {
    runtime().block_on(async {
        let mut deleting = rule(Action::Delete(permit(ID)));
        deleting.delete = true;
        let other_rule = "ru_00000000-0000-4000-8000-000000000001";
        // Two pages without the rule: gone. An empty `nextPageToken` ends
        // the list.
        for last in [None, Some("")] {
            let api = server().await;
            serve(&api, on("DELETE", &rule_path()), not_found(), 1).await;
            serve(
                &api,
                on("GET", "/rules").and(query_param("pageToken", "p2")),
                listed(&[other_rule], last),
                1,
            )
            .await;
            list(&api, listed(&[other_rule], Some("p2")), 1).await;
            let outcome = deploy(&api, &deleting).await;
            assert!(deletion_found_gone(&outcome), "{last:?}");
            api.verify().await;
        }
        // The rule on the second page: still held, the rule fails.
        let api = server().await;
        serve(&api, on("DELETE", &rule_path()), not_found(), 1).await;
        serve(
            &api,
            on("GET", "/rules").and(query_param("pageToken", "p2")),
            listed(&[ID], None),
            1,
        )
        .await;
        list(&api, listed(&[other_rule], Some("p2")), 1).await;
        let outcome = deploy(&api, &deleting).await;
        assert!(!deletion_found_gone(&outcome));
        assert_eq!(outcome.state, IdChange::Keep);
        api.verify().await;
    });
}

/// A list that does not confirm the rule gone fails it with Google's
/// `NOT_FOUND` and what the list showed, and keeps its id (#3849): the rule
/// still listed; a list Google answers `NOT_FOUND` (an instance that does
/// not exist) or `500`; a page that cannot be read; a token that repeats.
#[test]
fn a_deletion_the_rule_list_does_not_confirm_gone_fails() {
    runtime().block_on(async {
        let gone = format!("NOT_FOUND: rule {ID} not found");
        let failed = |why: &str| {
            format!("{gone}; listing the instance's rules to confirm it gone failed ({why})")
        };
        let unreadable =
            |why: &str| failed(&format!("HTTP 200: the rule list cannot be read: {why}"));
        for (page, message) in [
            (
                listed(&["ru_00000000-0000-4000-8000-000000000001", ID], None),
                format!("{gone}; the instance still lists the rule"),
            ),
            (
                google_error(404, "NOT_FOUND", "instance i-1 not found"),
                failed("NOT_FOUND: instance i-1 not found"),
            ),
            (
                google_error(500, "INTERNAL", "down"),
                failed("INTERNAL: down"),
            ),
            (
                answer(200, json!({"rules": {"name": "x"}})),
                unreadable("`rules` is not a list"),
            ),
            (
                answer(200, json!({"rules": [{"displayName": "x"}]})),
                unreadable("a rule has no `name`"),
            ),
            (
                ResponseTemplate::new(200).set_body_string("<html>gateway</html>"),
                failed("HTTP 200: HTTP 200 with an HTML page"),
            ),
            // Only a JSON object is a page: an empty body, a `204` and JSON
            // of another shape are not the Chronicle API's list.
            (
                ResponseTemplate::new(200).set_body_string(""),
                unreadable("a page is not a JSON object"),
            ),
            (
                ResponseTemplate::new(204),
                unreadable("a page is not a JSON object"),
            ),
            (
                answer(200, json!([])),
                unreadable("a page is not a JSON object"),
            ),
            (
                answer(200, json!(null)),
                unreadable("a page is not a JSON object"),
            ),
        ] {
            let mut deleting = rule(Action::Delete(permit(ID)));
            deleting.delete = true;
            let api = server().await;
            serve(&api, on("DELETE", &rule_path()), not_found(), 1).await;
            list(&api, page, 1..).await;
            let outcome = deploy(&api, &deleting).await;
            assert!(!deletion_found_gone(&outcome), "{message}");
            assert_eq!(outcome.state, IdChange::Keep, "{message}");
            assert!(outcome.warnings.is_empty(), "{message}");
            let failures: Vec<(&str, &str)> = outcome
                .failures
                .iter()
                .map(|failure| (failure.code, failure.message.as_str()))
                .collect();
            assert_eq!(
                failures,
                [("google_secops_request_failed", message.as_str())]
            );
            api.verify().await;
        }
        // A page token that repeats ends the list unconfirmed.
        let mut deleting = rule(Action::Delete(permit(ID)));
        deleting.delete = true;
        let api = server().await;
        serve(&api, on("DELETE", &rule_path()), not_found(), 1).await;
        list(&api, listed(&[], Some("again")), 2).await;
        let outcome = deploy(&api, &deleting).await;
        assert_eq!(
            outcome.failures[0].message,
            unreadable("the next page token repeats")
        );
        assert_eq!(outcome.state, IdChange::Keep);
        api.verify().await;
    });
}

/// A page token seen before on the listing, not only the one just before,
/// ends it unconfirmed (`A`, `B`, `A`): three pages read in all (each mock
/// once), not the thousand of the bound; the rule fails and keeps its id.
#[test]
fn a_rule_list_whose_page_tokens_cycle_does_not_confirm_gone() {
    runtime().block_on(async {
        let mut deleting = rule(Action::Delete(permit(ID)));
        deleting.delete = true;
        let api = server().await;
        serve(&api, on("DELETE", &rule_path()), not_found(), 1).await;
        serve(
            &api,
            on("GET", "/rules").and(query_param("pageToken", "A")),
            listed(&[], Some("B")),
            1,
        )
        .await;
        serve(
            &api,
            on("GET", "/rules").and(query_param("pageToken", "B")),
            listed(&[], Some("A")),
            1,
        )
        .await;
        list(&api, listed(&[], Some("A")), 1).await;
        let outcome = deploy(&api, &deleting).await;
        assert_eq!(
            outcome.failures[0].message,
            format!(
                "NOT_FOUND: rule {ID} not found; listing the instance's rules to confirm it \
                 gone failed (HTTP 200: the rule list cannot be read: the next page token \
                 repeats)"
            )
        );
        assert_eq!(outcome.state, IdChange::Keep);
        api.verify().await;
    });
}

/// Through the framework trait, a deletion Google answers `NOT_FOUND` raises
/// `rule_gone` (the command line's `skipped`, `already gone from the
/// tenant`); one it deletes does not.
#[test]
fn the_deployer_trait_reports_a_deletion_of_a_rule_gone_as_gone() {
    runtime().block_on(async {
        let request = DeployRequest::new(ID.to_owned(), Operation::Delete, b"null".to_vec());
        for (reply, gone) in [(not_found(), true), (ok(), false)] {
            let api = server().await;
            serve(&api, on("DELETE", &rule_path()), reply, 1).await;
            list(&api, listed(&[], None), u64::from(gone)).await;
            let extra = "deletion = \"delete\"\n";
            let done = with_tenant(
                &api,
                extra,
                &HttpSettings::default(),
                async |cx, connector| connector.deploy(cx, &request).await.unwrap(),
            )
            .await;
            assert_eq!(done.gone(), gone, "{done:?}");
            let events: Vec<(&str, &[(String, String)])> = done
                .events
                .iter()
                .map(|event| (event.name.as_str(), event.fields.as_slice()))
                .collect();
            let fields = [("rule_id".to_owned(), ID.to_owned())];
            let expected: Vec<(&str, &[(String, String)])> = if gone {
                vec![("rule_gone", &fields[..])]
            } else {
                Vec::new()
            };
            assert_eq!(events, expected);
            assert_eq!(done.remote_id, None);
            api.verify().await;
        }
        // A DISABLEMENT forgets a lost rule the same way, and deletes nothing
        // either: it is not a deletion, so it is not gone.
        let api = server().await;
        serve(&api, on("GET", &rule_path()), not_found(), 1).await;
        let disable = DeployRequest::new(ID.to_owned(), Operation::Disable, b"null".to_vec());
        let done = with_tenant(&api, "", &HttpSettings::default(), async |cx, connector| {
            connector.deploy(cx, &disable).await.unwrap()
        })
        .await;
        assert!(!done.gone(), "{done:?}");
        assert_eq!(done.warnings[0].code, "google_secops_rule_missing");
        api.verify().await;
    });
}

#[test]
fn the_framework_traits_turn_a_refusal_into_an_error_with_googles_words() {
    runtime().block_on(async {
        let api = server().await;
        let error = json!({"message": "unknown function", "severity": "ERROR"});
        let diagnostics = answer(200, json!({"compilationDiagnostics": [error]}));
        serve(&api, on("POST", VERIFY), diagnostics, ..).await;
        let refused = google_error(400, "INVALID_ARGUMENT", "bad query");
        serve(&api, on("GET", ":udmSearch"), refused, 1).await;
        let window = TimeWindow::check(jiff::Timestamp::from_second(1_800_000_000).unwrap());
        let request = QueryRequest::new(TEXT, "yaral", window);
        let create = DeployRequest::new(
            String::new(),
            Operation::Create,
            serde_json::to_vec(&json!({"text": TEXT})).unwrap(),
        );
        let settings = HttpSettings::default();
        let ([check, search], deploy) = with_tenant(&api, "", &settings, async |cx, connector| {
            (
                [
                    connector.validate(cx, &request).await.unwrap_err(),
                    connector.run(cx, &request).await.unwrap_err(),
                ],
                connector.deploy(cx, &create).await.unwrap_err(),
            )
        })
        .await;
        // Each is a refusal: the tenant's words in the detail, no secret anywhere.
        let refusal = |error: &ConnectorError| {
            let shown = format!("{error} {error:?}");
            for secret in [TOKEN, CLIENT_SECRET, REFRESH_TOKEN] {
                assert!(!shown.contains(secret), "{secret} leaked: {shown}");
            }
            match error {
                ConnectorError::Refused {
                    message, detail, ..
                } => (message.clone(), detail.clone()),
                other => panic!("{other:?}"),
            }
        };
        let (message, detail) = refusal(&check);
        assert_eq!(
            message,
            "Google SecOps tenant secops-eu does not compile the rule"
        );
        assert!(detail.unwrap().contains("unknown function"));
        let searched = refusal(&search);
        let expected = "Google SecOps refused the search on secops-eu (INVALID_ARGUMENT)";
        assert_eq!(
            searched,
            (expected.to_owned(), Some("bad query".to_owned()))
        );
        // A rule's failure keeps Google SecOps's own code.
        assert_eq!(deploy.scope, DeployScope::Rule);
        assert_eq!(deploy.failure.code, "google_secops_verify_failed");
        assert_eq!(deploy.failure.field("tenant"), Some("secops-eu"));
        api.verify().await;
    });
}

/// #1142: a PREVIEW rule deployed through the SDK sets the run state its
/// plan payload carries (alerting off, its run frequency), not RELEASE's; a
/// body with the text alone keeps RELEASE's.
#[test]
fn the_deployer_trait_sets_the_run_state_the_plan_payload_carries() {
    for (payload, expected) in [
        (
            json!({
                "text": TEXT,
                "name": "r",
                "sections": [{"key": "events", "label_line": 2, "lines": 1, "dropped": 0}],
                "run_state": {
                    "mask": "enabled,alerting,runFrequency",
                    "body": {"enabled": true, "alerting": false, "runFrequency": "HOURLY"}
                },
                "run_frequency": "HOURLY"
            }),
            json!({"enabled": true, "alerting": false, "runFrequency": "HOURLY"}),
        ),
        (
            json!({"text": TEXT}),
            json!({"enabled": true, "alerting": true}),
        ),
    ] {
        let sent = runtime().block_on(async {
            let api = server().await;
            serve(&api, on("POST", VERIFY), verified(), 1).await;
            let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{ID}")}));
            serve(&api, on("POST", "/rules"), created, 1).await;
            serve(&api, on("PATCH", &deployment()), ok(), 1).await;
            let request = DeployRequest::new(
                String::new(),
                Operation::Create,
                serde_json::to_vec(&payload).unwrap(),
            );
            let settings = HttpSettings::default();
            with_tenant(&api, "", &settings, async |cx, connector| {
                connector.deploy(cx, &request).await.unwrap();
            })
            .await;
            api.verify().await;
            let received = api.received_requests().await.unwrap();
            received
                .iter()
                .filter(|r| r.method.as_str() == "PATCH")
                .map(|r| serde_json::from_slice::<Value>(&r.body).unwrap())
                .collect::<Vec<_>>()
        });
        assert_eq!(sent, [expected]);
    }
}

/// A disable disables, whatever run state its payload was planned with; a
/// `run_state` that is not one is refused before anything is sent.
#[test]
fn the_deployer_trait_disables_a_disable_and_refuses_a_run_state_it_cannot_read() {
    let planned = json!({
        "text": TEXT,
        "run_state": {"mask": "enabled,alerting", "body": {"enabled": true, "alerting": true}}
    });
    let sent = runtime().block_on(async {
        let api = server().await;
        serve(
            &api,
            on("GET", &rule_path()),
            answer(
                200,
                json!({"name": format!("{RESOURCE}/rules/{ID}"), "text": TEXT}),
            ),
            1,
        )
        .await;
        serve(
            &api,
            on("GET", &deployment()),
            answer(200, json!({"enabled": true, "alerting": true})),
            1,
        )
        .await;
        serve(&api, on("PATCH", &deployment()), ok(), 1).await;
        let request = DeployRequest::new(
            ID.to_owned(),
            Operation::Disable,
            serde_json::to_vec(&planned).unwrap(),
        );
        let settings = HttpSettings::default();
        with_tenant(&api, "", &settings, async |cx, connector| {
            connector.deploy(cx, &request).await.unwrap();
            let unreadable = DeployRequest::new(
                String::new(),
                Operation::Create,
                serde_json::to_vec(&json!({"text": TEXT, "run_state": {"mask": 1}})).unwrap(),
            );
            let error = connector.deploy(cx, &unreadable).await.unwrap_err();
            assert!(error.failure.message.contains("run_state"), "{error}");
        })
        .await;
        api.verify().await;
        let received = api.received_requests().await.unwrap();
        received
            .iter()
            .filter(|r| r.method.as_str() == "PATCH")
            .map(|r| serde_json::from_slice::<Value>(&r.body).unwrap())
            .collect::<Vec<_>>()
    });
    assert_eq!(sent, [json!({"enabled": false, "alerting": false})]);
}

/// Through the `Deployer`: a rule created, then refused its run state, keeps
/// its new id and event in `partial`; a disable whose text and then its
/// deployment fail reports both, in order; refused credentials fail the
/// tenant with Google SecOps's code.
#[test]
fn the_deployer_trait_keeps_every_failure_and_what_was_done_before_them() {
    let payload = |text: &str| serde_json::to_vec(&json!({"text": text})).unwrap();
    runtime().block_on(async {
        let settings = HttpSettings::default();
        // A create, then its run state refused.
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), ..).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{ID}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        let refused = google_error(400, "FAILED_PRECONDITION", "quota");
        serve(&api, on("PATCH", &deployment()), refused, 1).await;
        let create = DeployRequest::new(String::new(), Operation::Create, payload(TEXT));
        let error = with_tenant(&api, "", &settings, async |cx, connector| {
            connector.deploy(cx, &create).await.unwrap_err()
        })
        .await;
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, "google_secops_deployment_failed");
        let partial = error.partial.as_deref().unwrap();
        assert_eq!(partial.remote_id.as_deref(), Some(ID));
        assert_eq!(partial.events[0].name, "google_secops_rule_created");

        // A disable whose new text does not compile, then whose run state fails.
        let api = server().await;
        serve(
            &api,
            on("GET", &rule_path()),
            answer(200, json!({"text": "rule old {}"})),
            ..,
        )
        .await;
        let enabled = answer(200, json!({"enabled": true, "alerting": true}));
        serve(&api, on("GET", &deployment()), enabled, ..).await;
        let bad =
            json!({"message": "bad field", "severity": "ERROR", "position": {"startLine": 1}});
        serve(
            &api,
            on("POST", VERIFY),
            answer(200, json!({"compilationDiagnostics": [bad]})),
            1,
        )
        .await;
        let down = google_error(500, "INTERNAL", "later");
        serve(&api, patch(&deployment(), "enabled,alerting"), down, 1).await;
        let disable = DeployRequest::new(ID.to_owned(), Operation::Disable, payload(TEXT));
        let error = with_tenant(&api, "", &settings, async |cx, connector| {
            connector.deploy(cx, &disable).await.unwrap_err()
        })
        .await;
        let codes: Vec<&str> = std::iter::once(&error.failure)
            .chain(&error.more)
            .map(|failure| failure.code)
            .collect();
        assert_eq!(
            codes,
            [
                "google_secops_verify_failed",
                "google_secops_deployment_failed"
            ]
        );

        // Refused credentials.
        let api = server().await;
        let denied = google_error(403, "PERMISSION_DENIED", "caller lacks chronicle.rules");
        serve(&api, on("POST", VERIFY), denied, 1).await;
        let error = with_tenant(&api, "", &settings, async |cx, connector| {
            connector.deploy(cx, &create).await.unwrap_err()
        })
        .await;
        assert_eq!(error.scope, DeployScope::Tenant);
        assert_eq!(error.failure.code, "google_secops_tenant_unauthorized");
    });
}

#[test]
fn the_deployer_trait_records_the_created_id_and_forgets_a_retired_one() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("POST", VERIFY), verified(), 1).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{ID}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        serve(
            &api,
            on("GET", &deployment()),
            google_error(404, "NOT_FOUND", "gone"),
            1,
        )
        .await;
        list(&api, listed(&[], None), 1).await;
        serve(&api, on("PATCH", &deployment()), ok(), 1).await;
        let request = |operation, rule_id: &str| {
            DeployRequest::new(
                rule_id.to_owned(),
                operation,
                serde_json::to_vec(&json!({"text": TEXT})).unwrap(),
            )
        };
        let settings = HttpSettings::default();
        let scoped = "data_access_scope = \"soc\"";
        with_tenant(&api, scoped, &settings, async |cx, connector| {
            let created = connector
                .deploy(cx, &request(Operation::Create, ""))
                .await
                .unwrap();
            assert_eq!(created.remote_id.as_deref(), Some(ID));
            let deleted = connector
                .deploy(cx, &request(Operation::Delete, ID))
                .await
                .unwrap();
            assert_eq!(
                (deleted.remote_id, deleted.operation),
                (None, Operation::Delete)
            );
            let scope = Instance::of(cx.tenant).unwrap().scope(cx.tenant);
            assert_eq!(scope, Some(format!("{RESOURCE}/dataAccessScopes/soc")));
        })
        .await;
        api.verify().await;
        // The create carried the tenant's scope, not only the instance.
        let received = api.received_requests().await.unwrap();
        let bodies: Vec<Value> = received
            .iter()
            .filter(|r| r.method.as_str() == "POST" && r.url.path().ends_with("/rules"))
            .map(|r| serde_json::from_slice(&r.body).unwrap())
            .collect();
        let expected = json!({"text": TEXT, "scope": format!("{RESOURCE}/dataAccessScopes/soc")});
        assert_eq!(bodies, [expected]);
    });
}

#[test]
fn an_instance_without_an_endpoint_is_reached_at_its_locations_default() {
    let env = Environment::default();
    for extra in ["", "endpoint = \"\""] {
        let setup = format!("project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\n{extra}");
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let settings = HttpSettings::default();
        let tenant = Tenant::from_setup(
            "google_secops",
            "t",
            &setup,
            &env,
            Mode::Required,
            &settings,
        );
        let tenant = tenant.unwrap();
        let instance = Instance::of(&tenant).unwrap();
        assert_eq!(instance.endpoint, "https://eu-chronicle.googleapis.com");
        assert_eq!(instance.resource, RESOURCE);
        assert_eq!(instance.scope(&tenant), None);
    }
}

/// A token endpoint that refuses the connection is the network's failure,
/// not the credentials': the tenant is unreachable, never
/// `google_secops_tenant_unauthorized` (#1658, D5).
#[test]
fn a_token_endpoint_that_cannot_be_reached_is_unreachable_not_unauthorized() {
    runtime().block_on(async {
        let directory = tempfile::tempdir().unwrap();
        let adc = directory.path().join("adc.json");
        // Port 1 on the loopback: nothing listens there.
        let document = json!({"type": "authorized_user", "client_id": "c",
            "client_secret": CLIENT_SECRET, "refresh_token": REFRESH_TOKEN,
            "token_uri": "http://127.0.0.1:1/token"});
        std::fs::write(&adc, document.to_string()).unwrap();
        let setup: opentide_core::json::Object = toml::from_str(
            "project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\nendpoint = \"http://127.0.0.1:1\"\n",
        )
        .unwrap();
        let env =
            Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", adc.to_str().unwrap())]);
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
        let http = HttpClient::new(&tenant.label, &settings, &env, None).unwrap();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let authorizer = GoogleSecops::new(env).authorizer(&tenant).unwrap();
        let error = authorizer.token(cx).await.unwrap_err();
        assert_eq!(error.code, None);
        assert!(
            matches!(*error.error, ConnectorError::Unreachable { .. }),
            "{error:?}"
        );
        let shown = format!("{error} {error:?}");
        assert!(!shown.contains("unauthorized"), "{shown}");
        for secret in [CLIENT_SECRET, REFRESH_TOKEN] {
            assert!(!shown.contains(secret), "a secret leaked: {shown}");
        }
    });
}

/// A scope the block stopped naming is cleared: the rule is patched with an
/// empty `scope`, which makes it global. A rule that never had one is not.
#[test]
fn a_scope_the_block_no_longer_names_is_cleared() {
    runtime().block_on(async {
        for (held, writes) in [
            (Some(format!("{RESOURCE}/dataAccessScopes/old")), 1_u64),
            (None, 0),
        ] {
            let api = server().await;
            let mut remote = json!({"text": TEXT, "etag": "e1"});
            if let Some(scope) = &held {
                remote["scope"] = json!(scope);
            }
            serve(&api, on("GET", &rule_path()), answer(200, remote), ..).await;
            serve(&api, on("GET", &deployment()), answer(200, json!({})), ..).await;
            let cleared = patch(&rule_path(), "scope").and(wiremock::matchers::body_json(
                json!({"scope": "", "etag": "e1"}),
            ));
            serve(&api, cleared, ok(), writes).await;
            let outcome = deploy(&api, &rule(Action::Update(ID.to_owned()))).await;
            assert_eq!(codes(&outcome), (Vec::new(), Vec::new()), "{held:?}");
            assert_eq!(outcome.unchanged, held.is_none(), "{held:?}");
            api.verify().await;
        }
    });
}

/// A live check `verifyRuleText` refuses the credentials for is the tenant's
/// (401, 403); a 400 is not.
#[test]
fn a_live_check_answered_401_or_403_is_the_tenants_refusal() {
    runtime().block_on(async {
        for (status, tenants) in [(401, true), (403, true), (400, false)] {
            let api = server().await;
            let denied = google_error(status, "DENIED", "no");
            serve(&api, on("POST", VERIFY), denied, 1..).await;
            let settings = HttpSettings::default();
            let window = opentide_connectors::connector::TimeWindow::check(
                jiff::Timestamp::from_second(1_800_000_000).unwrap(),
            );
            let request = opentide_connectors::connector::QueryRequest::new(TEXT, "yaral", window);
            let error = with_tenant(&api, "", &settings, async |cx, connector| {
                opentide_connectors::connector::Platform::live_validator(connector)
                    .unwrap()
                    .validate(cx, &request)
                    .await
                    .unwrap_err()
            })
            .await;
            assert_eq!(
                matches!(error, ConnectorError::Authentication { .. }),
                tenants,
                "{status}: {error:?}"
            );
        }
    });
}
