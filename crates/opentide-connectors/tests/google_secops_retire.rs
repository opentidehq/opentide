//! Google SecOps's staging retire (`Deployer::retire_staged`, #4228, #4233,
//! google-secops-1.0 "Retiring the staging copy"): the copy is read by its id
//! (`GET rules/<id>`) and deleted (`DELETE rules/<id>`, never with `force`)
//! only when its text's `meta:` holds the rule's `opentide_uuid`, exactly and
//! alone; a `NOT_FOUND` counts as gone only once the instance's rule list
//! confirms it; a delete Google refuses disables and archives the rule and
//! fails it; a `displaced` copy is deleted without the read; a malformed id is
//! left with nothing sent; refused credentials stop the tenant; and a retired
//! copy leaves the run's listing. The Chronicle API and the token endpoint
//! are a wiremock server; no real credential is used.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::connector::{
    DeployError, DeployRequest, DeployScope, Deployer, Operation, Retired, StagedDelete,
    TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::google_secops::GoogleSecops;
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param, query_param_is_missing};
use wiremock::{Mock, MockBuilder, MockServer, ResponseTemplate, Times};

const RESOURCE: &str = "projects/acme/locations/eu/instances/i-1";
const TOKEN: &str = "ya29.never-in-a-message";
/// The retired rule's UUID, with letters, so its upper case differs.
const UUID: &str = "00000000-0000-4000-8003-0000000000ab";
const OTHER_UUID: &str = "00000000-0000-4000-8003-0000000000cd";
/// The staging copy.
const HELD: &str = "ru_00000000-0000-4000-8000-0000000000b1";
/// The id a create answers.
const NEW: &str = "ru_00000000-0000-4000-8000-0000000000c1";
const LOOKUP_FAILED: &str = "google_secops_rule_lookup_failed";
const REQUEST_FAILED: &str = "google_secops_request_failed";

/// A rule's text whose `meta:` holds *meta*.
fn with_meta(meta: &str) -> String {
    format!(
        "rule r {{\n  meta:\n{meta}\n  events:\n    $e.metadata.event_type = \"X\"\n  \
         condition:\n    $e\n}}\n"
    )
}

/// The rule's text, marked with `uuid`.
fn text(uuid: &str) -> String {
    with_meta(&format!("    opentide_uuid = \"{uuid}\""))
}

fn on(verb: &str, suffix: &str) -> MockBuilder {
    Mock::given(method(verb)).and(path(format!("/v1/{RESOURCE}{suffix}")))
}

fn rule(id: &str) -> String {
    format!("/rules/{id}")
}

/// The run's listing by marker (`view=FULL`).
fn listing() -> MockBuilder {
    on("GET", "/rules")
        .and(query_param("view", "FULL"))
        .and(query_param("pageSize", "1000"))
}

/// The listing that confirms a `NOT_FOUND` (no view).
fn confirming() -> MockBuilder {
    on("GET", "/rules").and(query_param_is_missing("view"))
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

fn refused(status: u16) -> ResponseTemplate {
    answer(
        status,
        json!({"error": {"status": "REFUSED", "message": "refused"}}),
    )
}

/// The rule held under `HELD` with *text*.
fn held(text: &str) -> ResponseTemplate {
    answer(
        200,
        json!({"name": format!("{RESOURCE}/rules/{HELD}"), "text": text}),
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

fn strings(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

/// Runs `body` with the tenant at `api` and the connector.
async fn with_tenant<T>(
    api: &MockServer,
    body: impl AsyncFnOnce(TenantContext<'_>, &GoogleSecops) -> T,
) -> T {
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    let document = json!({"type": "authorized_user", "client_id": "c", "client_secret": "s",
        "refresh_token": "r", "token_uri": format!("{}/token", api.uri())});
    std::fs::write(&adc, document.to_string()).unwrap();
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\nendpoint = \"{}\"\n",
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

async fn retire(api: &MockServer, request: &StagedDelete) -> Result<Retired, DeployError> {
    with_tenant(api, async |cx, connector| {
        connector.retire_staged(cx, request).await
    })
    .await
}

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Runtime::new().unwrap()
}

fn marked() -> StagedDelete {
    StagedDelete::new(HELD, UUID)
}

fn displaced() -> StagedDelete {
    StagedDelete::displaced(HELD, UUID)
}

#[test]
fn a_copy_that_carries_the_marker_is_read_then_deleted() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("GET", &rule(HELD)), held(&text(UUID)), 1).await;
        serve(&api, on("DELETE", &rule(HELD)), ok(), 1).await;
        assert_eq!(retire(&api, &marked()).await.unwrap(), Retired::Deleted);
        let (get, delete) = (
            format!("GET {}", rule(HELD)),
            format!("DELETE {}", rule(HELD)),
        );
        assert_eq!(calls(&api).await, strings(&[&get, &delete]));
        // Never with `force`.
        let requests = api.received_requests().await.unwrap();
        assert!(requests.iter().all(|request| {
            request
                .url
                .query()
                .is_none_or(|query| !query.contains("force"))
        }));
        api.verify().await;
    });
}

#[test]
fn a_padded_id_is_left_with_nothing_sent() {
    // The caller compared the id as recorded: it is never normalised.
    runtime().block_on(async {
        let api = server().await;
        for id in [format!(" {HELD}"), format!("{HELD}\n"), format!("\t{HELD}")] {
            for request in [
                StagedDelete::new(id.as_str(), UUID),
                StagedDelete::displaced(id.as_str(), UUID),
            ] {
                assert!(
                    matches!(retire(&api, &request).await.unwrap(), Retired::Left(_)),
                    "{id:?}"
                );
            }
        }
        assert!(api.received_requests().await.unwrap().is_empty());
    });
}

#[test]
fn a_copy_the_list_confirms_not_found_is_gone_and_nothing_is_deleted() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("GET", &rule(HELD)), not_found(), 1).await;
        serve(&api, confirming(), page(&[]), 1).await;
        assert_eq!(retire(&api, &marked()).await.unwrap(), Retired::Gone);
        let calls = calls(&api).await;
        assert!(
            !calls.iter().any(|call| call.starts_with("DELETE")),
            "{calls:?}"
        );
        api.verify().await;
    });
}

#[test]
fn a_not_found_read_the_list_does_not_confirm_deletes_nothing() {
    let lists = [
        // The list still names the rule: the NOT_FOUND was the instance's.
        (
            page(&[(HELD, text(UUID))]),
            "the instance still lists the rule",
        ),
        // The list fails.
        (
            refused(400),
            "listing the instance's rules to confirm it gone failed",
        ),
    ];
    for (list, shown) in lists {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("GET", &rule(HELD)), not_found(), 1).await;
            serve(&api, confirming(), list, 1).await;
            let error = retire(&api, &marked()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, LOOKUP_FAILED);
            assert!(
                error.failure.message.contains(shown),
                "{}",
                error.failure.message
            );
            let calls = calls(&api).await;
            assert!(
                !calls.iter().any(|call| call.starts_with("DELETE")),
                "{calls:?}"
            );
            api.verify().await;
        });
    }
}

#[test]
fn a_read_that_fails_deletes_nothing() {
    let reads = [
        refused(400),
        // A 404 that is not Google's NOT_FOUND is the route's.
        answer(404, json!({"error": {"message": "no such page"}})),
    ];
    for read in reads {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("GET", &rule(HELD)), read, 1).await;
            let error = retire(&api, &marked()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, LOOKUP_FAILED);
            assert!(
                error.failure.message.starts_with(&format!(
                    "Google SecOps rule {HELD} of tenant \"secops-eu\" could not be read ("
                )),
                "{}",
                error.failure.message
            );
            assert_eq!(calls(&api).await, [format!("GET {}", rule(HELD))]);
            api.verify().await;
        });
    }
}

#[test]
fn a_read_with_refused_credentials_stops_the_tenant_and_deletes_nothing() {
    for status in [401, 403] {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("GET", &rule(HELD)), refused(status), 1..).await;
            let error = retire(&api, &marked()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Tenant, "{status}");
            assert!(!error.to_string().contains(TOKEN));
            let calls = calls(&api).await;
            assert!(
                !calls.iter().any(|call| call.starts_with("DELETE")),
                "{calls:?}"
            );
        });
    }
}

#[test]
fn a_copy_without_the_exact_marker_alone_is_left_and_nothing_is_deleted() {
    let upper = UUID.to_ascii_uppercase();
    let texts = [
        text(OTHER_UUID),
        // No case folding.
        text(&upper),
        // A second, other marker beside it.
        with_meta(&format!(
            "    opentide_uuid = \"{UUID}\"\n    opentide_uuid = \"{OTHER_UUID}\""
        )),
        // Another key.
        with_meta(&format!("    opentide_uuid_old = \"{UUID}\"")),
        // A comment.
        with_meta(&format!("    // opentide_uuid = \"{UUID}\"")),
        // Outside `meta:`.
        format!(
            "rule r {{\n  meta:\n    author = \"x\"\n  events:\n    opentide_uuid = \"{UUID}\"\n  condition:\n    $e\n}}\n"
        ),
        with_meta("    author = \"x\""),
    ];
    for text in texts {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("GET", &rule(HELD)), held(&text), 1).await;
            let Retired::Left(reason) = retire(&api, &marked()).await.unwrap() else {
                panic!("{text:?} was not left");
            };
            assert_eq!(
                reason,
                format!(
                    "Google SecOps rule {HELD} does not carry the marker opentide_uuid = \
                     \"{UUID}\" alone"
                )
            );
            assert_eq!(
                calls(&api).await,
                [format!("GET {}", rule(HELD))],
                "{text:?}"
            );
            api.verify().await;
        });
    }
}

#[test]
fn a_read_with_no_rule_text_fails_the_lookup_and_nothing_is_deleted() {
    // A 2xx that holds no `text` (no body, `{}`, a list, a text that is not
    // a string) is unreadable: the binding is kept, never dropped as left.
    for body in [
        json!({"name": format!("{RESOURCE}/rules/{HELD}")}),
        json!({}),
        json!([]),
        json!({"name": format!("{RESOURCE}/rules/{HELD}"), "text": 7}),
    ] {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("GET", &rule(HELD)), answer(200, body.clone()), 1).await;
            let error = retire(&api, &marked()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule, "{body}");
            assert_eq!(error.failure.code, LOOKUP_FAILED, "{body}");
            assert!(
                error
                    .failure
                    .message
                    .contains("the answer holds no rule text"),
                "{}",
                error.failure.message
            );
            assert_eq!(calls(&api).await, [format!("GET {}", rule(HELD))]);
            api.verify().await;
        });
    }
}

#[test]
fn a_displaced_copy_is_deleted_without_the_read() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("DELETE", &rule(HELD)), ok(), 1).await;
        assert_eq!(retire(&api, &displaced()).await.unwrap(), Retired::Deleted);
        assert_eq!(calls(&api).await, [format!("DELETE {}", rule(HELD))]);
        api.verify().await;
    });
}

#[test]
fn a_malformed_id_is_left_with_nothing_sent() {
    let ids = [
        "",
        "   ",
        "ru_",
        "ru_00000000-0000-4000-8000-0000000000B1",
        "ru_00000000-0000-4000-8000-0000000000b1x",
        "ru_00000000-0000-4000-8000-0000000000b",
        "00000000-0000-4000-8000-0000000000b1",
        "rules/ru_00000000-0000-4000-8000-0000000000b1",
        "ru_00000000-0000-4000-8000-0000000000b1/deployment",
        "ru_00000000 0000-4000-8000-0000000000b1",
    ];
    for id in ids {
        runtime().block_on(async {
            let api = server().await;
            for request in [
                StagedDelete::new(id, UUID),
                StagedDelete::displaced(id, UUID),
            ] {
                let Retired::Left(reason) = retire(&api, &request).await.unwrap() else {
                    panic!("{id:?} was not left");
                };
                assert_eq!(
                    reason,
                    format!("{id:?} is not a Google SecOps rule id (ru_ and a lower-case UUID)")
                );
            }
            // Not even the token.
            assert!(api.received_requests().await.unwrap().is_empty(), "{id:?}");
        });
    }
}

#[test]
fn a_delete_with_refused_credentials_stops_the_tenant() {
    for status in [401, 403] {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("DELETE", &rule(HELD)), refused(status), 1..).await;
            let error = retire(&api, &displaced()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Tenant, "{status}");
            // Neither archived nor read back.
            let calls = calls(&api).await;
            assert!(
                calls.iter().all(|call| call.starts_with("DELETE")),
                "{calls:?}"
            );
        });
    }
}

#[test]
fn a_delete_not_found_the_list_confirms_is_gone() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("DELETE", &rule(HELD)), not_found(), 1).await;
        serve(&api, confirming(), page(&[]), 1).await;
        assert_eq!(retire(&api, &displaced()).await.unwrap(), Retired::Gone);
        api.verify().await;
    });
}

#[test]
fn a_delete_not_found_the_list_does_not_confirm_fails_the_rule() {
    let lists = [
        (
            page(&[(HELD, text(UUID))]),
            "the instance still lists the rule",
        ),
        (
            refused(400),
            "listing the instance's rules to confirm it gone failed",
        ),
    ];
    for (list, shown) in lists {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("DELETE", &rule(HELD)), not_found(), 1).await;
            serve(&api, confirming(), list, 1).await;
            let error = retire(&api, &displaced()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, REQUEST_FAILED);
            assert!(
                error.failure.message.contains(shown),
                "{}",
                error.failure.message
            );
            api.verify().await;
        });
    }
}

#[test]
fn a_delete_404_that_is_not_googles_fails_the_rule_unconfirmed() {
    runtime().block_on(async {
        let api = server().await;
        let route = answer(404, json!({"error": {"message": "no such page"}}));
        serve(&api, on("DELETE", &rule(HELD)), route, 1).await;
        let error = retire(&api, &displaced()).await.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, REQUEST_FAILED);
        assert_eq!(calls(&api).await, [format!("DELETE {}", rule(HELD))]);
        api.verify().await;
    });
}

/// The marker check ran and passed (the marker path): a refused delete
/// disables and archives the rule, so it stops running, and fails it.
#[test]
fn a_refused_delete_of_a_checked_copy_disables_and_archives_it_and_fails_it() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("GET", &rule(HELD)), held(&text(UUID)), 1).await;
        serve(&api, on("DELETE", &rule(HELD)), refused(400), 1).await;
        let state = answer(200, json!({"enabled": true, "alerting": true}));
        serve(
            &api,
            on("GET", &format!("{}/deployment", rule(HELD))),
            state,
            1,
        )
        .await;
        // The disable, then the archive.
        serve(
            &api,
            on("PATCH", &format!("{}/deployment", rule(HELD))),
            ok(),
            2,
        )
        .await;
        let error = retire(&api, &marked()).await.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, REQUEST_FAILED);
        assert_eq!(
            error.failure.message,
            format!(
                "Google refused to delete rule {HELD} (HTTP 400 REFUSED: refused); it is \
                 disabled and archived instead, and its binding is kept"
            )
        );
        let requests = api.received_requests().await.unwrap();
        let masks: Vec<String> = requests
            .iter()
            .filter(|request| request.method.as_str() == "PATCH")
            .map(|request| request.url.query().unwrap_or_default().to_owned())
            .collect();
        assert_eq!(masks.len(), 2, "{masks:?}");
        assert!(masks[1].contains("archived"), "{masks:?}");
        api.verify().await;
    });
}

#[test]
fn a_refused_delete_of_a_checked_copy_whose_archive_fails_says_so() {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, on("GET", &rule(HELD)), held(&text(UUID)), 1).await;
        serve(&api, on("DELETE", &rule(HELD)), refused(409), 1).await;
        let deployment = on("GET", &format!("{}/deployment", rule(HELD)));
        serve(&api, deployment, refused(400), 1).await;
        let error = retire(&api, &marked()).await.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, REQUEST_FAILED);
        assert!(
            error.failure.message.ends_with(
                "disabling and archiving it failed too (REFUSED: refused), and its binding is kept"
            ),
            "{}",
            error.failure.message
        );
        api.verify().await;
    });
}

/// No marker check ran (a displaced copy, deleted without the read): a
/// refused delete fails the rule and nothing else is sent, neither a disable
/// nor an archive.
#[test]
fn a_refused_delete_of_a_displaced_copy_is_not_archived() {
    for status in [400, 409] {
        runtime().block_on(async {
            let api = server().await;
            serve(&api, on("DELETE", &rule(HELD)), refused(status), 1).await;
            let error = retire(&api, &displaced()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, REQUEST_FAILED);
            assert_eq!(
                error.failure.message,
                format!(
                    "Google refused to delete rule {HELD} (HTTP {status} REFUSED: refused); it is \
                     left as it is, and its binding is kept"
                )
            );
            assert_eq!(calls(&api).await, [format!("DELETE {}", rule(HELD))]);
            api.verify().await;
        });
    }
}

/// The run lists the instance (an adoption of another rule), then retires
/// the staging copy *request*; the copy, still in the run's listing unless the
/// retire took it out, must never be adopted by a later deploy in the run.
fn a_retired_copy_is_never_adopted_later(request: &StagedDelete, retired: &Retired, gone: bool) {
    runtime().block_on(async {
        let api = server().await;
        serve(&api, listing(), page(&[(HELD, text(UUID))]), 1).await;
        // Two creates: the other rule's, then this one's again.
        serve(
            &api,
            on("POST", ":verifyRuleText"),
            answer(200, json!({"success": true})),
            2,
        )
        .await;
        let created = answer(200, json!({"name": format!("{RESOURCE}/rules/{NEW}")}));
        serve(&api, on("POST", "/rules"), created, 2).await;
        serve(
            &api,
            on("PATCH", &format!("/rules/{NEW}/deployment")),
            ok(),
            2,
        )
        .await;
        if gone {
            serve(&api, on("GET", &rule(HELD)), not_found(), ..).await;
            serve(&api, on("DELETE", &rule(HELD)), not_found(), ..).await;
            serve(&api, confirming(), page(&[]), 1).await;
        } else {
            serve(&api, on("GET", &rule(HELD)), held(&text(UUID)), ..).await;
            serve(&api, on("DELETE", &rule(HELD)), ok(), 1).await;
        }
        let create = |uuid: &str| {
            let body = serde_json::to_vec(&json!({"text": text(uuid)})).unwrap();
            DeployRequest::new(uuid, Operation::Create, body).adopting()
        };
        with_tenant(&api, async |cx, connector| {
            connector.deploy(cx, &create(OTHER_UUID)).await.unwrap();
            assert_eq!(
                &connector.retire_staged(cx, request).await.unwrap(),
                retired
            );
            let again = connector.deploy(cx, &create(UUID)).await.unwrap();
            assert_eq!(again.remote_id.as_deref(), Some(NEW));
        })
        .await;
        let calls = calls(&api).await;
        assert!(
            !calls.contains(&format!("PATCH {}", rule(HELD))),
            "{calls:?}"
        );
        api.verify().await;
    });
}

#[test]
fn a_deleted_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&marked(), &Retired::Deleted, false);
}

#[test]
fn a_deleted_displaced_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&displaced(), &Retired::Deleted, false);
}

#[test]
fn a_gone_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&marked(), &Retired::Gone, true);
}

#[test]
fn a_gone_displaced_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&displaced(), &Retired::Gone, true);
}
