//! A Google SecOps rule with no recorded id is looked up by its opentide
//! marker (`opentide_uuid` in its text's `meta:`) before a create (#4233,
//! RFC 0041), through the `Deployer`: none found creates it, one is adopted,
//! several fail the rule, and a listing that fails writes nothing. A
//! recorded rule the instance lost is looked up the same way before it is
//! created again. The Chronicle API and the token endpoint are a wiremock
//! server; no real credential is used.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::connector::{
    DeployError, DeployOutcome, DeployRequest, DeployScope, Deployer, Operation, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::google_secops::GoogleSecops;
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param};
use wiremock::{Mock, MockBuilder, MockServer, ResponseTemplate, Times};

const RESOURCE: &str = "projects/acme/locations/eu/instances/i-1";
const TOKEN: &str = "ya29.never-in-a-message";
const UUID: &str = "00000000-0000-4000-8003-000000000061";
const OTHER_UUID: &str = "00000000-0000-4000-8003-000000000062";
/// The id deploy recorded, which the instance may have lost.
const ID: &str = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1";
/// The rule on the instance that carries the marker.
const HELD: &str = "ru_00000000-0000-4000-8000-0000000000b1";
/// A second rule that carries it.
const TWIN: &str = "ru_00000000-0000-4000-8000-0000000000b2";
/// The id a create answers.
const NEW: &str = "ru_00000000-0000-4000-8000-0000000000c1";

/// The rule's text, marked with `uuid`.
fn text(uuid: &str) -> String {
    format!(
        "rule r {{\n  meta:\n    opentide_uuid = \"{uuid}\"\n  events:\n    \
         $e.metadata.event_type = \"X\"\n  condition:\n    $e\n}}\n"
    )
}

fn on(verb: &str, suffix: &str) -> MockBuilder {
    Mock::given(method(verb)).and(path(format!("/v1/{RESOURCE}{suffix}")))
}

fn listing() -> MockBuilder {
    on("GET", "/rules")
        .and(query_param("view", "FULL"))
        .and(query_param("pageSize", "1000"))
}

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

fn not_found() -> ResponseTemplate {
    answer(
        404,
        json!({"error": {"status": "NOT_FOUND", "message": "rule not found"}}),
    )
}

/// A listing page of `rules` (`(id, text)`), the last.
fn page(rules: &[(&str, String)]) -> ResponseTemplate {
    let rules: Vec<Value> = rules
        .iter()
        .map(|(id, text)| json!({"name": format!("{RESOURCE}/rules/{id}"), "text": text}))
        .collect();
    answer(200, json!({"rules": rules}))
}

async fn server() -> MockServer {
    let api = MockServer::start().await;
    let token = answer(200, json!({"access_token": TOKEN, "expires_in": 3600}));
    serve(
        &api,
        Mock::given(method("POST")).and(path("/token")),
        token,
        ..,
    )
    .await;
    api
}

/// The requests the instance received, as `METHOD path`, the token's left out.
async fn calls(api: &MockServer) -> Vec<String> {
    let prefix = format!("/v1/{RESOURCE}");
    api.received_requests()
        .await
        .unwrap()
        .iter()
        .filter(|request| request.url.path() != "/token")
        .map(|request| {
            let path = request.url.path().strip_prefix(&prefix).unwrap_or("?");
            format!("{} {path}", request.method)
        })
        .collect()
}

/// Runs `body` with the tenant at `api` (its `setup` extended by `extra`)
/// and the connector.
async fn with_tenant<T>(
    api: &MockServer,
    extra: &str,
    body: impl AsyncFnOnce(TenantContext<'_>, &GoogleSecops) -> T,
) -> T {
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    let document = json!({"type": "authorized_user", "client_id": "c", "client_secret": "s",
        "refresh_token": "r", "token_uri": format!("{}/token", api.uri())});
    std::fs::write(&adc, document.to_string()).unwrap();
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\nendpoint = \"{}\"\n{extra}",
        api.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", adc.to_str().unwrap())]);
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
    let connector = GoogleSecops::new(env);
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    body(cx, &connector).await
}

fn body(uuid: &str) -> Vec<u8> {
    serde_json::to_vec(&json!({"text": text(uuid)})).unwrap()
}

/// `operation` on the rule of `UUID` with no recorded id: looked up first.
fn adoption(operation: Operation) -> DeployRequest {
    DeployRequest::new(UUID, operation, body(UUID)).adopting()
}

fn events(done: &DeployOutcome) -> Vec<(String, Vec<(String, String)>)> {
    done.events
        .iter()
        .map(|event| (event.name.clone(), event.fields.clone()))
        .collect()
}

fn named(name: &str, rule_id: &str) -> (String, Vec<(String, String)>) {
    (
        name.to_owned(),
        vec![("rule_id".to_owned(), rule_id.to_owned())],
    )
}

fn warnings(done: &DeployOutcome) -> Vec<(&str, &str)> {
    done.warnings
        .iter()
        .map(|warning| (warning.code.as_str(), warning.message.as_str()))
        .collect()
}

async fn deploy(api: &MockServer, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
    with_tenant(api, "", async |cx, connector| {
        connector.deploy(cx, request).await
    })
    .await
}

/// A create: verified, created as `NEW`, its run state set.
async fn creates(api: &MockServer, times: u64) {
    serve(
        api,
        on("POST", ":verifyRuleText"),
        answer(200, json!({"success": true})),
        times,
    )
    .await;
    let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{NEW}")}));
    serve(api, on("POST", "/rules"), created, times).await;
    serve(
        api,
        on("PATCH", &format!("/rules/{NEW}/deployment")),
        ok(),
        times,
    )
    .await;
}

/// No rule is created.
async fn creates_nothing(api: &MockServer) {
    serve(api, on("POST", "/rules"), ok(), 0).await;
}

/// `id` held with an older text, enabled: its update verifies and patches
/// the text.
async fn holds(api: &MockServer, id: &str) {
    let held = json!({"text": "rule old {}", "etag": "e1"});
    serve(
        api,
        on("GET", &format!("/rules/{id}")),
        answer(200, held),
        1,
    )
    .await;
    let state = json!({"enabled": true, "alerting": true});
    serve(
        api,
        on("GET", &format!("/rules/{id}/deployment")),
        answer(200, state),
        1,
    )
    .await;
    serve(
        api,
        on("POST", ":verifyRuleText"),
        answer(200, json!({"success": true})),
        1,
    )
    .await;
    serve(api, on("PATCH", &format!("/rules/{id}")), ok(), 1).await;
}

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Runtime::new().unwrap()
}

#[test]
fn an_adoption_that_finds_no_marked_rule_creates_it() {
    runtime().block_on(async {
        let api = server().await;
        // Another rule's marker, and none: not this rule.
        let held = page(&[(HELD, text(OTHER_UUID)), (TWIN, "rule r {}".to_owned())]);
        serve(&api, listing(), held, 1).await;
        creates(&api, 1).await;
        let done = deploy(&api, &adoption(Operation::Create)).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(NEW));
        assert_eq!(events(&done), [named("google_secops_rule_created", NEW)]);
        assert_eq!(
            calls(&api).await,
            [
                "GET /rules",
                "POST :verifyRuleText",
                "POST /rules",
                format!("PATCH /rules/{NEW}/deployment").as_str()
            ]
        );
        api.verify().await;
    });
}

#[test]
fn an_adoption_updates_the_one_marked_rule_and_records_its_id() {
    runtime().block_on(async {
        let api = server().await;
        let held = page(&[(TWIN, text(OTHER_UUID)), (HELD, text(UUID))]);
        serve(&api, listing(), held, 1).await;
        holds(&api, HELD).await;
        creates(&api, 0).await;
        let done = deploy(&api, &adoption(Operation::Create)).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(HELD));
        assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
        assert_eq!(
            calls(&api).await,
            [
                "GET /rules".to_owned(),
                format!("GET /rules/{HELD}"),
                format!("GET /rules/{HELD}/deployment"),
                "POST :verifyRuleText".to_owned(),
                format!("PATCH /rules/{HELD}"),
            ]
        );
        api.verify().await;
    });
}

#[test]
fn an_adoption_that_disables_disables_the_one_marked_rule() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
        let held = json!({"text": text(UUID), "etag": "e1"});
        serve(
            &api,
            on("GET", &format!("/rules/{HELD}")),
            answer(200, held),
            1,
        )
        .await;
        let state = json!({"enabled": true, "alerting": true});
        let deployment = format!("/rules/{HELD}/deployment");
        serve(&api, on("GET", &deployment), answer(200, state), 1).await;
        serve(&api, on("PATCH", &deployment), ok(), 1).await;
        let done = deploy(&api, &adoption(Operation::Disable)).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(HELD));
        assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
        api.verify().await;
    });
}

#[test]
fn an_adoption_that_deletes_deletes_the_one_marked_rule() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
        serve(&api, on("DELETE", &format!("/rules/{HELD}")), ok(), 1).await;
        let request = adoption(Operation::Delete);
        let done = with_tenant(&api, "deletion = \"delete\"\n", async |cx, connector| {
            connector.deploy(cx, &request).await
        })
        .await
        .unwrap();
        assert_eq!(done.remote_id, None);
        assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
        assert_eq!(
            calls(&api).await,
            ["GET /rules".to_owned(), format!("DELETE /rules/{HELD}")]
        );
        api.verify().await;
    });
}

#[test]
fn several_marked_rules_fail_the_rule_and_nothing_is_written() {
    for operation in [Operation::Create, Operation::Disable, Operation::Delete] {
        runtime().block_on(async {
            let api = server().await;
            let held = page(&[
                (HELD, text(UUID)),
                (ID, text(OTHER_UUID)),
                (TWIN, text(UUID)),
            ]);
            serve(&api, listing(), held, 1).await;
            let error = deploy(&api, &adoption(operation)).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, "google_secops_rule_duplicated");
            assert_eq!(
                error.failure.field("ids"),
                Some(format!("{HELD},{TWIN}").as_str())
            );
            assert_eq!(calls(&api).await, ["GET /rules"], "{operation:?}");
        });
    }
}

#[test]
fn a_disable_or_delete_that_finds_none_is_the_missing_id() {
    for operation in [Operation::Disable, Operation::Delete] {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, listing(), page(&[(HELD, text(OTHER_UUID))]), 1).await;
            let error = deploy(&api, &adoption(operation)).await.unwrap_err();
            assert_eq!(error.failure.code, "external_id_missing", "{operation:?}");
            assert_eq!(calls(&api).await, ["GET /rules"]);
        });
    }
}

#[test]
fn a_listing_that_fails_fails_the_rule_and_the_next_rule_lists_again() {
    runtime().block_on(async {
        let api = server().await;
        let refused = answer(
            500,
            json!({"error": {"status": "INTERNAL", "message": "backend error"}}),
        );
        serve(&api, listing(), refused, 2).await;
        creates(&api, 0).await;
        let other = DeployRequest::new(OTHER_UUID, Operation::Create, body(OTHER_UUID)).adopting();
        let (first, second) = with_tenant(&api, "", async |cx, connector| {
            let first = connector.deploy(cx, &adoption(Operation::Create)).await;
            let second = connector.deploy(cx, &other).await;
            (first.unwrap_err(), second.unwrap_err())
        })
        .await;
        for (error, uuid) in [(&first, UUID), (&second, OTHER_UUID)] {
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, "google_secops_rule_lookup_failed");
            assert_eq!(
                error.failure.message,
                format!(
                    "the lookup of rule {uuid} by its opentide marker failed, so nothing was \
                     written: the rules of the instance could not be listed (GET rules: HTTP 500 \
                     INTERNAL: backend error)"
                )
            );
            assert_eq!(error.failure.field("platform"), Some("google_secops"));
            assert_eq!(error.failure.field("tenant"), Some("secops-eu"));
        }
        // A failed listing is not kept: the next rule lists again (and here
        // meets the same failure).
        assert_eq!(calls(&api).await, ["GET /rules", "GET /rules"]);
        api.verify().await;
    });
}

#[test]
fn a_listing_the_credentials_are_refused_for_stops_the_tenant_and_is_not_kept() {
    runtime().block_on(async {
        let api = server().await;
        let refused = answer(
            401,
            json!({"error": {"status": "UNAUTHENTICATED", "message": "no"}}),
        );
        serve(&api, listing(), refused, 2).await;
        let (first, second) = with_tenant(&api, "", async |cx, connector| {
            let first = connector.deploy(cx, &adoption(Operation::Create)).await;
            let second = connector.deploy(cx, &adoption(Operation::Create)).await;
            (first.unwrap_err(), second.unwrap_err())
        })
        .await;
        for error in [&first, &second] {
            assert_eq!(error.scope, DeployScope::Tenant);
            assert_ne!(error.failure.code, "google_secops_rule_lookup_failed");
        }
        api.verify().await;
    });
}

#[test]
fn a_run_lists_each_tenant_once_for_its_adoptions() {
    runtime().block_on(async {
        let api = server().await;
        // Two runs of two adoptions each: two listings.
        serve(&api, listing(), page(&[]), 2).await;
        creates(&api, 4).await;
        let other = DeployRequest::new(OTHER_UUID, Operation::Create, body(OTHER_UUID)).adopting();
        for _ in 0..2 {
            with_tenant(&api, "", async |cx, connector| {
                connector
                    .deploy(cx, &adoption(Operation::Create))
                    .await
                    .unwrap();
                connector.deploy(cx, &other).await.unwrap();
            })
            .await;
        }
        let listed = calls(&api)
            .await
            .iter()
            .filter(|call| *call == "GET /rules")
            .count();
        assert_eq!(listed, 2);
        api.verify().await;
    });
}

/// A rule this run created is in the run's listing from then on: a second
/// adoption of it updates it rather than creating it twice, without listing
/// again. A new run (`Deployer::begin`) lists the instance afresh.
#[test]
fn a_rule_created_in_the_run_is_found_by_its_marker_until_the_next_run() {
    use opentide_connectors::connector::Deployer;
    runtime().block_on(async {
        let api = server().await;
        listing()
            .respond_with(page(&[]))
            .up_to_n_times(1)
            .expect(1)
            .mount(&api)
            .await;
        serve(&api, listing(), page(&[(NEW, text(UUID))]), 1).await;
        let verified = answer(200, json!({"success": true}));
        serve(&api, on("POST", ":verifyRuleText"), verified, ..).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{NEW}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        let held = answer(200, json!({"text": "rule old {}", "etag": "e1"}));
        serve(&api, on("GET", &format!("/rules/{NEW}")), held, ..).await;
        let state = answer(200, json!({"enabled": true, "alerting": true}));
        serve(
            &api,
            on("GET", &format!("/rules/{NEW}/deployment")),
            state,
            ..,
        )
        .await;
        serve(&api, on("PATCH", &format!("/rules/{NEW}")), ok(), ..).await;
        serve(
            &api,
            on("PATCH", &format!("/rules/{NEW}/deployment")),
            ok(),
            ..,
        )
        .await;
        with_tenant(&api, "", async |cx, connector| {
            let first = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(first.remote_id.as_deref(), Some(NEW));
            let again = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(again.remote_id.as_deref(), Some(NEW));
            assert_eq!(events(&again), [named("google_secops_rule_adopted", NEW)]);
            connector.begin(cx).await.unwrap();
            let third = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(third.remote_id.as_deref(), Some(NEW));
        })
        .await;
        let listed = calls(&api)
            .await
            .iter()
            .filter(|call| *call == "GET /rules")
            .count();
        assert_eq!(listed, 2);
        api.verify().await;
    });
}

/// A create that made the rule and then failed to set its run state leaves
/// the rule on the instance: it is noted in the run's listing all the same,
/// so a retry in the run adopts it (updates it) instead of creating a twin.
#[test]
fn a_create_that_failed_after_making_the_rule_is_adopted_by_a_retry() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[]), 1).await;
        let verified = answer(200, json!({"success": true}));
        serve(&api, on("POST", ":verifyRuleText"), verified, ..).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{NEW}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        let deployment = format!("/rules/{NEW}/deployment");
        on("PATCH", &deployment)
            .respond_with(answer(
                500,
                json!({"error": {"status": "INTERNAL", "message": "backend error"}}),
            ))
            .up_to_n_times(1)
            .mount(&api)
            .await;
        serve(&api, on("PATCH", &deployment), ok(), ..).await;
        let held = answer(200, json!({"text": "rule old {}", "etag": "e1"}));
        serve(&api, on("GET", &format!("/rules/{NEW}")), held, ..).await;
        let state = answer(200, json!({"enabled": false, "alerting": false}));
        serve(&api, on("GET", &deployment), state, ..).await;
        serve(&api, on("PATCH", &format!("/rules/{NEW}")), ok(), ..).await;
        with_tenant(&api, "", async |cx, connector| {
            let failed = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap_err();
            let partial = failed.partial.as_deref().unwrap();
            assert_eq!(partial.remote_id.as_deref(), Some(NEW));
            let retried = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(retried.remote_id.as_deref(), Some(NEW));
            assert_eq!(events(&retried), [named("google_secops_rule_adopted", NEW)]);
        })
        .await;
        let calls = calls(&api).await;
        let count = |what: &str| calls.iter().filter(|call| *call == what).count();
        assert_eq!(
            (count("GET /rules"), count("POST /rules")),
            (1, 1),
            "{calls:?}"
        );
        api.verify().await;
    });
}

/// The same for a recorded rule the instance lost, created again by a request
/// that names no UUID: the new rule takes the lost one's place in the listing.
#[test]
fn a_rule_created_again_that_failed_after_is_the_one_a_retry_adopts() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[(ID, text(UUID))]), 1).await;
        serve(&api, on("GET", &format!("/rules/{ID}")), not_found(), ..).await;
        let verified = answer(200, json!({"success": true}));
        serve(&api, on("POST", ":verifyRuleText"), verified, ..).await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{NEW}")}));
        serve(&api, on("POST", "/rules"), created, 1).await;
        let deployment = format!("/rules/{NEW}/deployment");
        on("PATCH", &deployment)
            .respond_with(answer(
                500,
                json!({"error": {"status": "INTERNAL", "message": "backend error"}}),
            ))
            .up_to_n_times(1)
            .mount(&api)
            .await;
        serve(&api, on("PATCH", &deployment), ok(), ..).await;
        let held = answer(200, json!({"text": "rule old {}", "etag": "e1"}));
        serve(&api, on("GET", &format!("/rules/{NEW}")), held, ..).await;
        let state = answer(200, json!({"enabled": false, "alerting": false}));
        serve(&api, on("GET", &deployment), state, ..).await;
        serve(&api, on("PATCH", &format!("/rules/{NEW}")), ok(), ..).await;
        with_tenant(&api, "", async |cx, connector| {
            // Another rule's lookup keeps the run's listing, which holds ID.
            let other = DeployRequest::new(OTHER_UUID, Operation::Delete, body(OTHER_UUID));
            connector.deploy(cx, &other.adopting()).await.unwrap_err();
            let update = DeployRequest::new(ID, Operation::Update, body(UUID));
            let failed = connector.deploy(cx, &update).await.unwrap_err();
            let partial = failed.partial.as_deref().unwrap();
            assert_eq!(partial.remote_id.as_deref(), Some(NEW));
            let retried = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(events(&retried), [named("google_secops_rule_adopted", NEW)]);
        })
        .await;
        api.verify().await;
    });
}

/// A rule the run deleted leaves the run's listing: create X, delete it by
/// its id (as the SDK does, no UUID named), then adopt X again on the same
/// connector. The adoption creates it again; it never addresses the deleted
/// id.
#[test]
fn a_rule_deleted_in_the_run_is_not_found_by_its_marker_after() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[]), 1).await;
        creates(&api, 2).await;
        serve(&api, on("DELETE", &format!("/rules/{NEW}")), ok(), 1).await;
        with_tenant(&api, "deletion = \"delete\"\n", async |cx, connector| {
            let created = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(created.remote_id.as_deref(), Some(NEW));
            let delete = DeployRequest::new(NEW, Operation::Delete, body(UUID));
            connector.deploy(cx, &delete).await.unwrap();
            let again = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(again.remote_id.as_deref(), Some(NEW));
            assert_eq!(events(&again), [named("google_secops_rule_created", NEW)]);
        })
        .await;
        let calls = calls(&api).await;
        let count = |what: &str| calls.iter().filter(|call| *call == what).count();
        assert_eq!(
            (count("GET /rules"), count("POST /rules")),
            (1, 2),
            "{calls:?}"
        );
        assert!(!calls.contains(&format!("GET /rules/{NEW}")), "{calls:?}");
        api.verify().await;
    });
}

/// A rule the run finds gone leaves the run's listing too: create X, then a
/// delete of it by its id (as the SDK does) finds it gone, then adopt X
/// again on the same connector. The adoption creates it again; it never
/// addresses the gone id.
#[test]
fn a_rule_found_gone_in_the_run_is_not_found_by_its_marker_after() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[]), 1).await;
        creates(&api, 2).await;
        serve(&api, on("DELETE", &format!("/rules/{NEW}")), not_found(), 1).await;
        // The listing that confirms it gone (no view).
        let confirm = on("GET", "/rules").and(wiremock::matchers::query_param_is_missing("view"));
        serve(&api, confirm, page(&[]), 1).await;
        with_tenant(&api, "deletion = \"delete\"\n", async |cx, connector| {
            connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            let delete = DeployRequest::new(NEW, Operation::Delete, body(UUID));
            let gone = connector.deploy(cx, &delete).await.unwrap();
            assert_eq!(events(&gone), [named("rule_gone", NEW)]);
            let again = connector
                .deploy(cx, &adoption(Operation::Create))
                .await
                .unwrap();
            assert_eq!(events(&again), [named("google_secops_rule_created", NEW)]);
        })
        .await;
        let calls = calls(&api).await;
        let count = |what: &str| calls.iter().filter(|call| *call == what).count();
        assert_eq!(
            (count("POST /rules"), count(&format!("GET /rules/{NEW}"))),
            (2, 0),
            "{calls:?}"
        );
        api.verify().await;
    });
}

/// An adoption whose rule id is not a UUID names no marker: it fails the
/// lookup and writes nothing, never a create.
#[test]
fn an_adoption_that_names_no_uuid_fails_the_lookup() {
    runtime().block_on(async {
        let api = server().await;
        let request = DeployRequest::new("not-a-uuid", Operation::Create, body(UUID)).adopting();
        let error = deploy(&api, &request).await.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, "google_secops_rule_lookup_failed");
        assert_eq!(
            error.failure.message,
            "the lookup of rule not-a-uuid by its opentide marker failed, so nothing was \
             written: \"not-a-uuid\" is not a UUID, so no marker can name it"
        );
        assert_eq!(calls(&api).await, Vec::<String>::new());
    });
}

#[test]
fn rules_deployed_at_once_on_one_tenant_share_one_listing() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[]), 1).await;
        creates(&api, 2).await;
        let first = adoption(Operation::Create);
        let other = DeployRequest::new(OTHER_UUID, Operation::Create, body(OTHER_UUID)).adopting();
        // Both lookups start before either listing ends: the second waits on
        // the first's listing rather than making its own.
        with_tenant(&api, "", async |cx, connector| {
            let (first, second) =
                tokio::join!(connector.deploy(cx, &first), connector.deploy(cx, &other));
            assert_eq!(first.unwrap().remote_id.as_deref(), Some(NEW));
            assert!(second.is_ok(), "{second:?}");
        })
        .await;
        let listed = calls(&api)
            .await
            .iter()
            .filter(|call| *call == "GET /rules")
            .count();
        assert_eq!(listed, 1);
        api.verify().await;
    });
}

#[test]
fn a_request_that_does_not_adopt_is_sent_without_a_lookup() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[]), 0).await;
        creates(&api, 1).await;
        let create = DeployRequest::new(String::new(), Operation::Create, body(UUID));
        let done = deploy(&api, &create).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(NEW));
        api.verify().await;
        let api = server().await;
        serve(&api, listing(), page(&[]), 0).await;
        holds(&api, ID).await;
        let update = DeployRequest::new(ID, Operation::Update, body(UUID));
        let done = deploy(&api, &update).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(ID));
        assert!(done.events.is_empty(), "{done:?}");
        api.verify().await;
    });
}

/// The recorded rule `ID` answers `NOT_FOUND` to its read.
async fn lost(api: &MockServer) {
    serve(api, on("GET", &format!("/rules/{ID}")), not_found(), 1).await;
    serve(
        api,
        on("GET", &format!("/rules/{ID}/deployment")),
        not_found(),
        ..,
    )
    .await;
}

/// An update of the recorded rule `ID`, naming the rule's UUID as
/// `opentide deploy` does, so the seam looks a lost rule up (row 3b).
fn marked_update(bound: &[&str]) -> DeployRequest {
    DeployRequest::new(ID, Operation::Update, body(UUID))
        .marked(UUID, bound.iter().map(|id| (*id).to_owned()).collect())
}

#[test]
fn a_recorded_rule_the_instance_lost_adopts_the_rule_that_carries_its_marker() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        let held = page(&[(HELD, text(UUID))]);
        serve(&api, listing(), held, 1).await;
        holds(&api, HELD).await;
        creates(&api, 0).await;
        let done = deploy(&api, &marked_update(&[])).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(HELD));
        assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
        assert_eq!(warnings(&done), []);
        api.verify().await;
    });
}

/// #4507: Google answers `NOT_FOUND` for the recorded rule and still lists it,
/// whatever marker it carries: it is not known to be gone, so nothing is
/// written beside it and its id is kept.
#[test]
fn a_recorded_rule_not_found_that_is_still_listed_fails_the_lookup() {
    for uuid in [UUID, "00000000-0000-4000-8003-0000000000ff"] {
        runtime().block_on(async {
            let api = server().await;
            lost(&api).await;
            let held = page(&[(ID, text(uuid)), (HELD, text(UUID))]);
            serve(&api, listing(), held, 1).await;
            creates(&api, 0).await;
            let error = deploy(&api, &marked_update(&[])).await.unwrap_err();
            assert_eq!(error.failure.code, "google_secops_rule_lookup_failed");
            assert_eq!(error.failure.field("rule_id"), Some(ID));
            assert!(error.partial.is_none());
            api.verify().await;
        });
    }
}

/// The same for a request whose marker is not a UUID: the listing is read for
/// the id whatever the marker (deployment-state, "Adoption").
#[test]
fn a_rule_whose_marker_is_not_a_uuid_is_gone_only_when_the_listing_lacks_it() {
    for (held, error) in [(ID, true), (HELD, false)] {
        runtime().block_on(async {
            let api = server().await;
            lost(&api).await;
            serve(&api, listing(), page(&[(held, text(UUID))]), 1).await;
            creates(&api, u64::from(!error)).await;
            let request = marked_update(&[]).marked("not-a-uuid", Vec::new());
            match deploy(&api, &request).await {
                Ok(done) => assert_eq!(done.remote_id.as_deref(), Some(NEW)),
                Err(failed) => {
                    assert!(error);
                    assert_eq!(failed.failure.code, "google_secops_rule_lookup_failed");
                    assert!(failed.partial.is_none());
                }
            }
            api.verify().await;
        });
    }
}

#[test]
fn a_recorded_rule_the_instance_lost_with_none_marked_is_created_again() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        serve(&api, listing(), page(&[]), 1).await;
        creates(&api, 1).await;
        let done = deploy(&api, &marked_update(&[])).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(NEW));
        assert_eq!(events(&done), [named("google_secops_rule_created", NEW)]);
        // The spec's Errors row: created again, with the recreated warning.
        assert_eq!(
            warnings(&done),
            [(
                "google_secops_rule_recreated",
                "the recorded rule no longer exists on the instance; creating it again"
            )]
        );
        api.verify().await;
    });
}

#[test]
fn a_recorded_rule_the_instance_lost_with_its_marked_rule_bound_elsewhere_is_created_again() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
        creates(&api, 1).await;
        let done = deploy(&api, &marked_update(&[HELD])).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(NEW));
        assert_eq!(events(&done), [named("google_secops_rule_created", NEW)]);
        api.verify().await;
    });
}

#[test]
fn a_recorded_rule_the_instance_lost_with_several_marked_fails_the_rule() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        let held = page(&[(HELD, text(UUID)), (TWIN, text(UUID))]);
        serve(&api, listing(), held, 1).await;
        creates(&api, 0).await;
        let error = deploy(&api, &marked_update(&[])).await.unwrap_err();
        assert_eq!(error.failure.code, "google_secops_rule_duplicated");
        assert_eq!(
            error.failure.message,
            format!(
                "2 Google SecOps rules on this tenant carry the opentide marker of rule \
                 {UUID}: {HELD}, {TWIN}. Nothing was written. Delete all but one of them, or \
                 all of them, and deploy again."
            )
        );
        api.verify().await;
    });
}

#[test]
fn a_recorded_rule_the_instance_lost_with_a_failed_listing_fails_the_rule() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        let refused = answer(
            500,
            json!({"error": {"status": "INTERNAL", "message": "backend error"}}),
        );
        serve(&api, listing(), refused, 1).await;
        creates(&api, 0).await;
        let error = deploy(&api, &marked_update(&[])).await.unwrap_err();
        assert_eq!(error.failure.code, "google_secops_rule_lookup_failed");
        api.verify().await;
    });
}

#[test]
fn a_rule_adopted_in_place_of_a_lost_one_and_lost_too_fails_the_rule() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
        serve(&api, on("GET", &format!("/rules/{HELD}")), not_found(), 1).await;
        serve(
            &api,
            on("GET", &format!("/rules/{HELD}/deployment")),
            not_found(),
            ..,
        )
        .await;
        creates(&api, 0).await;
        let error = deploy(&api, &marked_update(&[])).await.unwrap_err();
        // Neither lost id is the rule's, and nothing is created.
        assert_eq!(error.failure.code, "google_secops_rule_lookup_failed");
        api.verify().await;
    });
}

#[test]
fn a_disabled_rule_the_instance_lost_with_none_marked_is_missing() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        serve(&api, listing(), page(&[]), 1).await;
        creates(&api, 0).await;
        let disable =
            DeployRequest::new(ID, Operation::Disable, body(UUID)).marked(UUID, Vec::new());
        let error = deploy(&api, &disable).await.unwrap_err();
        assert_eq!(error.failure.code, "external_id_missing");
        let partial = error.partial.as_deref().unwrap();
        assert_eq!(partial.remote_id, None);
        // The spec's `google_secops_rule_missing`, then the seam's.
        let codes: Vec<&str> = partial.warnings.iter().map(|w| w.code.as_str()).collect();
        assert_eq!(codes, ["google_secops_rule_missing", "external_id_missing"]);
        api.verify().await;
    });
}

/// A recorded rule the instance lost, disabled, with exactly one rule
/// carrying its marker: that rule is disabled and adopted (row 3b).
#[test]
fn a_disabled_rule_the_instance_lost_with_one_marked_disables_that_one() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
        let held = json!({"text": text(UUID), "etag": "e1"});
        serve(
            &api,
            on("GET", &format!("/rules/{HELD}")),
            answer(200, held),
            1,
        )
        .await;
        let state = json!({"enabled": true, "alerting": true});
        let deployment = format!("/rules/{HELD}/deployment");
        serve(&api, on("GET", &deployment), answer(200, state), 1).await;
        serve(&api, on("PATCH", &deployment), ok(), 1).await;
        creates(&api, 0).await;
        let disable =
            DeployRequest::new(ID, Operation::Disable, body(UUID)).marked(UUID, Vec::new());
        let done = deploy(&api, &disable).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(HELD));
        assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
        // The spec's `google_secops_rule_missing` for the lost binding, then
        // the rule found in its place.
        assert_eq!(
            warnings(&done),
            [(
                "google_secops_rule_missing",
                "the recorded rule no longer exists on the instance; its id is removed"
            )]
        );
        assert_eq!(
            calls(&api).await,
            [
                format!("GET /rules/{ID}"),
                "GET /rules".to_owned(),
                format!("GET /rules/{HELD}"),
                format!("GET /rules/{HELD}/deployment"),
                format!("PATCH /rules/{HELD}/deployment"),
            ]
        );
        api.verify().await;
    });
}

/// A recorded rule the instance lost, deleted, with exactly one rule
/// carrying its marker: that rule is deleted (row 3b).
#[test]
fn a_deleted_rule_the_instance_lost_with_one_marked_deletes_that_one() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("DELETE", &format!("/rules/{ID}")), not_found(), 1).await;
        // The listing that confirms the recorded rule gone (no view), then
        // the seam's lookup by marker.
        let confirm = on("GET", "/rules").and(wiremock::matchers::query_param_is_missing("view"));
        serve(&api, confirm, page(&[(HELD, text(UUID))]), 1).await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
        serve(&api, on("DELETE", &format!("/rules/{HELD}")), ok(), 1).await;
        creates(&api, 0).await;
        let delete = DeployRequest::new(ID, Operation::Delete, body(UUID)).marked(UUID, Vec::new());
        let done = with_tenant(&api, "deletion = \"delete\"\n", async |cx, connector| {
            connector.deploy(cx, &delete).await
        })
        .await
        .unwrap();
        assert_eq!(done.remote_id, None);
        // The marked rule was deleted: no `rule_gone`, which says nothing was
        // (#4345).
        assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
        assert!(!done.gone());
        assert_eq!(
            calls(&api).await,
            [
                format!("DELETE /rules/{ID}"),
                "GET /rules".to_owned(),
                "GET /rules".to_owned(),
                format!("DELETE /rules/{HELD}"),
            ]
        );
        api.verify().await;
    });
}

/// The recorded rule `ID` held with `text`, enabled, and `archived`, whose
/// every `update deployment` answers `NOT_FOUND`: lost after its reads.
async fn lost_after_its_reads(api: &MockServer, text: String, archived: bool) {
    let held = answer(200, json!({"text": text, "etag": "e1"}));
    serve(api, on("GET", &format!("/rules/{ID}")), held, 1).await;
    let deployment = format!("/rules/{ID}/deployment");
    let state = json!({"enabled": true, "archived": archived});
    serve(api, on("GET", &deployment), answer(200, state), 1).await;
    serve(api, on("PATCH", &deployment), not_found(), 1).await;
}

/// #4345: a recorded rule whose run state update or unarchive answers `404`
/// is looked up by its marker (row 3b), and the rule found adopted.
#[test]
fn a_recorded_rule_lost_at_its_deployment_update_adopts_the_marked_rule() {
    for archived in [false, true] {
        runtime().block_on(async {
            let api = server().await;
            lost_after_its_reads(&api, text(UUID), archived).await;
            serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
            holds(&api, HELD).await;
            creates(&api, 0).await;
            let done = deploy(&api, &marked_update(&[])).await.unwrap();
            assert_eq!(done.remote_id.as_deref(), Some(HELD));
            assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
            assert_eq!(warnings(&done), []);
            assert_eq!(
                calls(&api).await,
                [
                    format!("GET /rules/{ID}"),
                    format!("GET /rules/{ID}/deployment"),
                    format!("PATCH /rules/{ID}/deployment"),
                    "GET /rules".to_owned(),
                    format!("GET /rules/{HELD}"),
                    format!("GET /rules/{HELD}/deployment"),
                    "POST :verifyRuleText".to_owned(),
                    format!("PATCH /rules/{HELD}"),
                ],
                "archived: {archived}"
            );
        });
    }
}

/// The same with no rule carrying the marker: created again.
#[test]
fn a_recorded_rule_lost_at_its_deployment_update_with_none_marked_is_created_again() {
    runtime().block_on(async {
        let api = server().await;
        lost_after_its_reads(&api, text(UUID), false).await;
        serve(&api, listing(), page(&[]), 1).await;
        creates(&api, 1).await;
        let done = deploy(&api, &marked_update(&[])).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(NEW));
        assert_eq!(events(&done), [named("google_secops_rule_created", NEW)]);
        assert_eq!(
            warnings(&done),
            [(
                "google_secops_rule_recreated",
                "the recorded rule no longer exists on the instance; creating it again"
            )]
        );
        api.verify().await;
    });
}

/// A disable of the recorded rule `ID`, naming its marker.
fn marked_disable() -> DeployRequest {
    DeployRequest::new(ID, Operation::Disable, body(UUID)).marked(UUID, Vec::new())
}

/// `text`, verified once for each of `times` rules, does not compile.
async fn does_not_compile(api: &MockServer, times: u64) {
    let error = json!({"message": "bad", "severity": "ERROR", "position": {"startLine": 1}});
    let refused = answer(200, json!({"compilationDiagnostics": [error]}));
    serve(api, on("POST", ":verifyRuleText"), refused, times).await;
}

/// The warning of a rule to disable that the instance lost.
const MISSING: (&str, &str) = (
    "google_secops_rule_missing",
    "the recorded rule no longer exists on the instance; its id is removed",
);

/// #4345: a disable whose rule is lost at its run state disables the rule
/// that carries its marker, whether or not the text compiles: one that does
/// not fails the rule, which is disabled and recorded all the same.
#[test]
fn a_disable_that_finds_its_rule_gone_last_disables_the_marked_rule() {
    for compiles in [true, false] {
        runtime().block_on(async {
            let api = server().await;
            let (old, times) = if compiles {
                (text(UUID), 0)
            } else {
                (format!("{}\n", text(UUID)), 2)
            };
            lost_after_its_reads(&api, old.clone(), false).await;
            does_not_compile(&api, times).await;
            serve(&api, listing(), page(&[(HELD, old.clone())]), 1).await;
            let held = answer(200, json!({"text": old, "etag": "e1"}));
            serve(&api, on("GET", &format!("/rules/{HELD}")), held, 1).await;
            let deployment = format!("/rules/{HELD}/deployment");
            let enabled = answer(200, json!({"enabled": true}));
            serve(&api, on("GET", &deployment), enabled, 1).await;
            let disabled = on("PATCH", &deployment).and(wiremock::matchers::body_partial_json(
                json!({"enabled": false}),
            ));
            serve(&api, disabled, ok(), 1).await;
            creates_nothing(&api).await;
            let sent = deploy(&api, &marked_disable()).await;
            let done = if compiles {
                sent.unwrap()
            } else {
                let error = sent.unwrap_err();
                assert_eq!(error.scope, DeployScope::Rule);
                assert_eq!(error.failure.code, "google_secops_verify_failed");
                assert_eq!(error.more, []);
                *error.partial.unwrap()
            };
            assert_eq!(done.remote_id.as_deref(), Some(HELD));
            assert_eq!(events(&done), [named("google_secops_rule_adopted", HELD)]);
            if compiles {
                assert_eq!(warnings(&done), [MISSING]);
            }
            api.verify().await;
        });
    }
}

/// With no marked rule there is nothing to disable, so the text that does
/// not compile is no failure: the id is missing, and forgotten.
#[test]
fn a_disable_that_does_not_compile_and_finds_no_rule_is_the_missing_id() {
    runtime().block_on(async {
        let api = server().await;
        lost_after_its_reads(&api, "rule old {}".to_owned(), false).await;
        does_not_compile(&api, 1).await;
        serve(&api, listing(), page(&[]), 1).await;
        creates_nothing(&api).await;
        let error = deploy(&api, &marked_disable()).await.unwrap_err();
        assert_eq!(error.failure.code, "external_id_missing");
        assert_eq!(error.more, []);
        let partial = error.partial.as_deref().unwrap();
        assert_eq!(partial.remote_id, None);
        assert_eq!(events(partial), []);
        assert_eq!(
            warnings(partial),
            [
                MISSING,
                ("external_id_missing", error.failure.message.as_str())
            ]
        );
        api.verify().await;
    });
}

/// A request that names no rule UUID (the SDK's) whose text does carry a
/// marker: a recorded rule the instance lost is created again here, as
/// before, without the seam's lookup.
#[test]
fn a_lost_rule_named_by_no_uuid_but_marked_in_its_text_is_created_again() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), ..).await;
        creates(&api, 1).await;
        let update = DeployRequest::new(ID, Operation::Update, body(UUID));
        let done = deploy(&api, &update).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(NEW));
        assert_eq!(events(&done), [named("google_secops_rule_created", NEW)]);
        assert_eq!(
            warnings(&done),
            [(
                "google_secops_rule_recreated",
                "the recorded rule no longer exists on the instance; creating it again"
            )]
        );
        // Never listed: the marked rule HELD is not adopted.
        assert_eq!(
            calls(&api).await,
            [
                format!("GET /rules/{ID}"),
                "POST :verifyRuleText".to_owned(),
                "POST /rules".to_owned(),
                format!("PATCH /rules/{NEW}/deployment"),
            ]
        );
    });
}

#[test]
fn a_lost_rule_whose_text_carries_no_marker_is_created_again_without_a_lookup() {
    runtime().block_on(async {
        let api = server().await;
        lost(&api).await;
        serve(&api, listing(), page(&[]), 0).await;
        creates(&api, 1).await;
        let plain =
            serde_json::to_vec(&json!({"text": "rule r {\n  condition:\n    $e\n}\n"})).unwrap();
        // No UUID named (the SDK's request): created again here, as before.
        let update = DeployRequest::new(ID, Operation::Update, plain);
        let done = deploy(&api, &update).await.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some(NEW));
        assert_eq!(
            warnings(&done),
            [(
                "google_secops_rule_recreated",
                "the recorded rule no longer exists on the instance; creating it again"
            )]
        );
        api.verify().await;
    });
}
