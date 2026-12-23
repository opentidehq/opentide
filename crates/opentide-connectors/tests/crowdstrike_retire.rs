//! CrowdStrike's staging retire (`Deployer::retire_staged`, #4228, #4233,
//! crowdstrike-1.0 "Inflight id record"): the copy is read by its id and
//! deleted only when its description's last non-empty line is the rule's
//! marker, exactly; a copy the read does not find is gone; a `displaced` copy
//! is deleted without the read; a malformed id is left with nothing sent; a
//! failed read deletes nothing; refused credentials stop the tenant; and a
//! retired copy leaves the run's listing. The tenant is a stateful stand-in
//! (wiremock); every answer is synthetic.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};

use opentide_connectors::connector::{
    DeployError, DeployOutcome, DeployRequest, DeployScope, Deployer, Operation, Retired,
    StagedDelete, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::crowdstrike::{self, Crowdstrike};
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, path_regex};
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const IDS: &str = "/correlation-rules/queries/rules/v1";
const RULES: &str = "/correlation-rules/entities/rules/v1";
const SECRET: &str = "cs-s3cr3t";

/// The retired rule's UUID, which its description's marker line carries.
const UUID: &str = "00000000-0000-4000-8003-0000000000ab";
/// Another rule's UUID.
const OTHER_UUID: &str = "00000000-0000-4000-8003-000000000052";
/// The rule id of the staging copy.
const HELD: &str = "held-0001";
/// The rule id the tenant gives a rule it creates.
const CREATED: &str = "new-0001";

/// What the stand-in tenant holds and how it answers.
#[derive(Default)]
struct State {
    /// The rules held: `(rule_id, description)`; `None` for a rule with no
    /// description.
    rules: Vec<(String, Option<String>)>,
    /// A status and body every single read is answered with instead.
    read: Option<(u16, Value)>,
    /// A status the delete is answered with instead; the rule stays held
    /// unless `delete_drops` is set.
    delete_status: Option<u16>,
    /// The refused delete drops the rule all the same (the tenant lost it).
    delete_drops: bool,
}

struct Fake(Arc<Mutex<State>>);

fn described(uuid: &str) -> String {
    format!("Staged on the console.\nopentide: {uuid}\n")
}

fn refused(status: u16) -> ResponseTemplate {
    ResponseTemplate::new(status)
        .set_body_json(json!({"errors": [{"code": status, "message": "refused"}]}))
}

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let mut state = self.0.lock().unwrap();
        let asked: Vec<String> = request
            .url
            .query_pairs()
            .filter(|(key, _)| key == "ids")
            .map(|(_, id)| id.into_owned())
            .collect();
        let body: Value = serde_json::from_slice(&request.body).unwrap_or(Value::Null);
        match (request.method.as_str(), request.url.path()) {
            ("GET", IDS) => {
                let ids: Vec<&str> = state.rules.iter().map(|(id, _)| id.as_str()).collect();
                ResponseTemplate::new(200).set_body_json(json!({
                    "resources": ids,
                    "meta": {"pagination": {"total": ids.len()}},
                }))
            }
            ("GET", RULES) => {
                if asked.len() == 1
                    && let Some((status, body)) = state.read.clone()
                {
                    return ResponseTemplate::new(status).set_body_json(body);
                }
                let resources: Vec<Value> = state
                    .rules
                    .iter()
                    .filter(|(id, _)| asked.contains(id))
                    .map(|(id, description)| {
                        let mut rule = json!({"id": format!("version-{id}"), "rule_id": id});
                        if let Some(description) = description {
                            rule["description"] = json!(description);
                        }
                        rule
                    })
                    .collect();
                ResponseTemplate::new(200).set_body_json(json!({"resources": resources}))
            }
            ("POST", RULES) => {
                let description = body["description"].as_str().map(str::to_owned);
                state.rules.push((CREATED.to_owned(), description));
                ResponseTemplate::new(200).set_body_json(json!({"resources": [{"id": CREATED}]}))
            }
            ("PATCH", RULES) => ResponseTemplate::new(200).set_body_json(json!({"resources": []})),
            ("DELETE", RULES) => {
                if let Some(status) = state.delete_status {
                    if state.delete_drops {
                        state.rules.retain(|(id, _)| !asked.contains(id));
                    }
                    return refused(status);
                }
                let held = |id: &String| state.rules.iter().any(|(held, _)| held == id);
                if !asked.iter().all(held) {
                    return ResponseTemplate::new(404).set_body_json(
                        json!({"errors": [{"code": 404, "message": "rule not found"}]}),
                    );
                }
                state.rules.retain(|(id, _)| !asked.contains(id));
                ResponseTemplate::new(200).set_body_json(json!({"resources": []}))
            }
            other => panic!("unexpected request {other:?}"),
        }
    }
}

/// A stand-in tenant, the client of its tenant, and the platform whose
/// listings last the test's run.
struct Run {
    server: MockServer,
    state: Arc<Mutex<State>>,
    tenant: Tenant,
    http: HttpClient,
    platform: Crowdstrike,
}

impl Run {
    async fn new() -> Self {
        Self::signing_in(201).await
    }

    /// A tenant whose token endpoint answers *status*.
    async fn signing_in(status: u16) -> Self {
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path("/oauth2/token"))
            .respond_with(ResponseTemplate::new(status).set_body_json(
                json!({"access_token": "tok-1", "expires_in": 1799, "token_type": "bearer"}),
            ))
            .mount(&server)
            .await;
        let state = Arc::new(Mutex::new(State::default()));
        Mock::given(path_regex("^/correlation-rules/"))
            .respond_with(Fake(Arc::clone(&state)))
            .mount(&server)
            .await;
        let setup: opentide_core::json::Object = toml::from_str(
            "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\n\
             client_secret = \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
        )
        .unwrap();
        let env = Environment::default().with("CROWDSTRIKE_CLIENT_SECRET", SECRET);
        let settings = HttpSettings::default();
        let tenant = Tenant::from_setup(
            "crowdstrike",
            "soc",
            &setup,
            &env,
            Mode::Required,
            &settings,
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let base: &'static str = Box::leak(server.uri().into_boxed_str());
        Self {
            server,
            state,
            tenant,
            http,
            platform: Crowdstrike::at(base),
        }
    }

    fn hold_text(&self, rule_id: &str, description: Option<&str>) {
        self.state
            .lock()
            .unwrap()
            .rules
            .push((rule_id.to_owned(), description.map(str::to_owned)));
    }

    fn hold(&self, rule_id: &str, uuid: &str) {
        self.hold_text(rule_id, Some(&described(uuid)));
    }

    fn holds(&self, rule_id: &str) -> bool {
        self.state
            .lock()
            .unwrap()
            .rules
            .iter()
            .any(|(id, _)| id == rule_id)
    }

    fn with<T>(&self, change: impl FnOnce(&mut State) -> T) -> T {
        change(&mut self.state.lock().unwrap())
    }

    async fn retire(&self, request: &StagedDelete) -> Result<Retired, DeployError> {
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &cancel,
        };
        self.platform.retire_staged(cx, request).await
    }

    async fn send(&self, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &cancel,
        };
        self.platform.deploy(cx, request).await
    }

    /// The calls the tenant has received, after the sign-in, as `LIST`,
    /// `READ <ids>`, `POST`, `PATCH`, `DELETE <ids>`.
    async fn calls(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .filter(|request| request.url.path() != "/oauth2/token")
            .map(|request| {
                let ids: Vec<String> = request
                    .url
                    .query_pairs()
                    .filter(|(key, _)| key == "ids")
                    .map(|(_, id)| id.into_owned())
                    .collect();
                match (request.method.as_str(), request.url.path()) {
                    ("GET", IDS) => "LIST".to_owned(),
                    ("GET", RULES) => format!("READ {}", ids.join(",")),
                    ("DELETE", RULES) => format!("DELETE {}", ids.join(",")),
                    (other, RULES) => other.to_owned(),
                    other => panic!("unexpected request {other:?}"),
                }
            })
            .collect()
    }

    /// Every request the tenant received, the sign-in's included.
    async fn requests(&self) -> usize {
        self.server.received_requests().await.unwrap().len()
    }
}

fn strings(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

fn read(id: &str) -> String {
    format!("READ {id}")
}

fn delete(id: &str) -> String {
    format!("DELETE {id}")
}

/// An adoption that creates the rule *uuid* when no rule carries its marker.
fn adopting(uuid: &str) -> DeployRequest {
    let body = json!({
        "name": "Encoded PowerShell",
        "description": format!("Finds it.\nopentide: {uuid}"),
        "status": "active",
    });
    DeployRequest::new(uuid, Operation::Create, serde_json::to_vec(&body).unwrap()).adopting()
}

#[tokio::test]
async fn a_copy_that_carries_the_marker_is_read_then_deleted() {
    let run = Run::new().await;
    run.hold(HELD, UUID);
    assert_eq!(
        run.retire(&StagedDelete::new(HELD, UUID)).await.unwrap(),
        Retired::Deleted
    );
    assert!(!run.holds(HELD));
    assert_eq!(run.calls().await, strings(&[&read(HELD), &delete(HELD)]));
}

#[tokio::test]
async fn a_padded_or_listed_id_is_left_with_nothing_sent() {
    // The caller compared the id as recorded: a padded id is not normalised,
    // and a comma would name a second rule in `?ids=`.
    let run = Run::new().await;
    run.hold(HELD, UUID);
    for id in [
        format!(" {HELD}"),
        format!("{HELD}\n"),
        format!("{HELD},other-0002"),
        format!("other-0002,{HELD}"),
    ] {
        for request in [
            StagedDelete::new(id.as_str(), UUID),
            StagedDelete::displaced(id.as_str(), UUID),
        ] {
            assert!(
                matches!(run.retire(&request).await.unwrap(), Retired::Left(_)),
                "{id:?}"
            );
        }
    }
    assert!(run.holds(HELD));
    assert_eq!(run.requests().await, 0);
}

#[tokio::test]
async fn a_copy_the_read_does_not_find_is_gone_and_nothing_is_deleted() {
    let run = Run::new().await;
    assert_eq!(
        run.retire(&StagedDelete::new(HELD, UUID)).await.unwrap(),
        Retired::Gone
    );
    assert_eq!(run.calls().await, strings(&[&read(HELD)]));
}

#[tokio::test]
async fn a_copy_whose_read_names_it_not_found_is_gone() {
    let run = Run::new().await;
    run.hold(HELD, UUID);
    run.with(|state| {
        state.read = Some((
            404,
            json!({"errors": [{"code": 404, "message": format!("rule {HELD} not found")}]}),
        ));
    });
    assert_eq!(
        run.retire(&StagedDelete::new(HELD, UUID)).await.unwrap(),
        Retired::Gone
    );
    assert!(run.holds(HELD));
    assert_eq!(run.calls().await, strings(&[&read(HELD)]));
}

/// A 404 names the rule only by its whole id: a longer id that holds it, or
/// one it holds, is the route's 404, and stops the tenant.
#[tokio::test]
async fn a_read_404_that_names_another_id_is_not_gone() {
    for named in [
        format!("x{HELD}"),
        format!("{HELD}9"),
        format!("{HELD}-b"),
        "held-000".to_owned(),
    ] {
        let run = Run::new().await;
        run.hold(HELD, UUID);
        let message = format!("rule {named} not found");
        run.with(|state| {
            state.read = Some((404, json!({"errors": [{"code": 404, "message": message}]})));
        });
        let error = run
            .retire(&StagedDelete::new(HELD, UUID))
            .await
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{named}");
        assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
        assert!(run.holds(HELD));
    }
}

#[tokio::test]
async fn a_copy_without_the_exact_marker_is_left_and_nothing_is_deleted() {
    let upper = UUID.to_ascii_uppercase();
    let texts = [
        Some(format!("Finds it.\nopentide: {OTHER_UUID}")),
        // The marker in another case: no case folding.
        Some(format!("Finds it.\nopentide: {upper}")),
        // The marker on an earlier line is not the marker.
        Some(format!("opentide: {UUID}\nFinds it.")),
        // The marker with other text on its line.
        Some(format!("Finds it.\nopentide: {UUID} (copy)")),
        Some("Finds it.".to_owned()),
        // No description.
        None,
    ];
    for text in texts {
        let run = Run::new().await;
        run.hold_text(HELD, text.as_deref());
        let Retired::Left(reason) = run.retire(&StagedDelete::new(HELD, UUID)).await.unwrap()
        else {
            panic!("{text:?} was not left");
        };
        assert_eq!(
            reason,
            format!("CrowdStrike rule {HELD} does not carry the marker \"opentide: {UUID}\"")
        );
        assert!(run.holds(HELD), "{text:?}");
        assert_eq!(run.calls().await, strings(&[&read(HELD)]), "{text:?}");
    }
}

#[tokio::test]
async fn a_displaced_copy_is_deleted_without_the_read() {
    let run = Run::new().await;
    run.hold(HELD, OTHER_UUID);
    assert_eq!(
        run.retire(&StagedDelete::displaced(HELD, UUID))
            .await
            .unwrap(),
        Retired::Deleted
    );
    assert!(!run.holds(HELD));
    assert_eq!(run.calls().await, strings(&[&delete(HELD)]));
}

#[tokio::test]
async fn a_malformed_id_is_left_with_nothing_sent() {
    for id in [
        "",
        "   ",
        "held 0001",
        "held\t0001",
        "held\u{7}0001",
        "held,0001",
        "held/0001",
        "held.0001",
        "held%2C0001",
        "held&ids=0001",
        "h\u{e9}ld-0001",
    ] {
        let run = Run::new().await;
        for request in [
            StagedDelete::new(id, UUID),
            StagedDelete::displaced(id, UUID),
        ] {
            let Retired::Left(reason) = run.retire(&request).await.unwrap() else {
                panic!("{id:?} was not left");
            };
            assert_eq!(reason, format!("{id:?} is not a CrowdStrike rule id"));
        }
        // Not even the sign-in.
        assert_eq!(run.requests().await, 0, "{id:?}");
    }
}

#[tokio::test]
async fn a_sign_in_that_is_refused_stops_the_tenant_with_nothing_read() {
    let run = Run::signing_in(401).await;
    run.hold(HELD, UUID);
    let error = run
        .retire(&StagedDelete::new(HELD, UUID))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert!(!error.to_string().contains(SECRET));
    assert!(run.holds(HELD));
    assert_eq!(run.calls().await, Vec::<String>::new());
}

/// The tenant is signed in before anything is read, as for a deploy: a token
/// endpoint that issues no token stops the tenant, whatever it answered (a
/// `422` is not the credentials' refusal, and fails the tenant all the same).
#[tokio::test]
async fn a_sign_in_that_issues_no_token_stops_the_tenant() {
    for request in [
        StagedDelete::new(HELD, UUID),
        StagedDelete::displaced(HELD, UUID),
    ] {
        let run = Run::signing_in(422).await;
        run.hold(HELD, UUID);
        let error = run.retire(&request).await.unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{request:?}");
        assert!(run.holds(HELD));
        assert_eq!(run.calls().await, Vec::<String>::new());
    }
}

#[tokio::test]
async fn a_read_with_refused_credentials_stops_the_tenant_and_deletes_nothing() {
    for status in [401, 403] {
        let run = Run::new().await;
        run.hold(HELD, UUID);
        // Every read: a 401 gets one new token and one resend.
        let refusal = json!({"errors": [{"code": status, "message": "no"}]});
        run.with(|state| state.read = Some((status, refusal)));
        let error = run
            .retire(&StagedDelete::new(HELD, UUID))
            .await
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{status}");
        assert!(run.holds(HELD));
        assert!(
            !run.calls().await.contains(&delete(HELD)),
            "{status}: {:?}",
            run.calls().await
        );
    }
}

#[tokio::test]
async fn a_read_that_fails_or_cannot_be_read_deletes_nothing() {
    let answers = [
        (
            400,
            json!({"errors": [{"code": 400, "message": "bad request"}]}),
        ),
        (200, json!({"resources": "no"})),
        // Two rules for one id.
        (
            200,
            json!({"resources": [{"rule_id": HELD}, {"rule_id": HELD}]}),
        ),
        // An error that is not "not found", with nothing listed.
        (
            200,
            json!({"resources": [], "errors": [{"code": 500, "message": "partial"}]}),
        ),
    ];
    for (status, body) in answers {
        let run = Run::new().await;
        run.hold(HELD, UUID);
        run.with(|state| state.read = Some((status, body.clone())));
        let error = run
            .retire(&StagedDelete::new(HELD, UUID))
            .await
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{body}");
        assert_eq!(
            error.failure.code,
            crowdstrike::RULE_LOOKUP_FAILED,
            "{body}"
        );
        assert!(
            error.failure.message.starts_with(&format!(
                "CrowdStrike rule {HELD} of tenant \"soc\" could not be read ("
            )),
            "{}",
            error.failure.message
        );
        assert!(run.holds(HELD));
        assert_eq!(run.calls().await, strings(&[&read(HELD)]), "{body}");
    }
}

#[tokio::test]
async fn a_read_whose_404_is_the_routes_stops_the_tenant() {
    let run = Run::new().await;
    run.hold(HELD, UUID);
    run.with(|state| {
        state.read = Some((
            404,
            json!({"errors": [{"code": 404, "message": "no such route"}]}),
        ));
    });
    let error = run
        .retire(&StagedDelete::new(HELD, UUID))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    assert!(run.holds(HELD));
}

#[tokio::test]
async fn a_delete_with_refused_credentials_stops_the_tenant() {
    for status in [401, 403] {
        let run = Run::new().await;
        run.hold(HELD, UUID);
        run.with(|state| state.delete_status = Some(status));
        let error = run
            .retire(&StagedDelete::new(HELD, UUID))
            .await
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{status}");
        assert!(run.holds(HELD));
    }
}

#[tokio::test]
async fn a_refused_delete_is_the_rules_failure() {
    let run = Run::new().await;
    run.hold(HELD, UUID);
    run.with(|state| state.delete_status = Some(400));
    let error = run
        .retire(&StagedDelete::new(HELD, UUID))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert!(run.holds(HELD));
    // A 400 is not read back.
    assert_eq!(run.calls().await, strings(&[&read(HELD), &delete(HELD)]));
}

#[tokio::test]
async fn a_delete_not_found_the_read_back_confirms_is_gone() {
    for status in [404, 409] {
        let run = Run::new().await;
        run.hold(HELD, UUID);
        run.with(|state| {
            state.delete_status = Some(status);
            state.delete_drops = true;
        });
        assert_eq!(
            run.retire(&StagedDelete::new(HELD, UUID)).await.unwrap(),
            Retired::Gone,
            "{status}"
        );
        assert_eq!(
            run.calls().await,
            strings(&[&read(HELD), &delete(HELD), &read(HELD)])
        );
    }
}

#[tokio::test]
async fn a_delete_not_found_the_read_back_still_lists_fails_the_rule() {
    let run = Run::new().await;
    run.hold(HELD, UUID);
    run.with(|state| state.delete_status = Some(404));
    let error = run
        .retire(&StagedDelete::new(HELD, UUID))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert!(run.holds(HELD));
}

/// The run lists the tenant (an adoption of another rule), then retires the
/// staging copy *request*; the copy, still in the run's listing unless the
/// retire took it out, must never be adopted by a later deploy in the run.
async fn a_retired_copy_is_never_adopted_later(
    request: &StagedDelete,
    retired: &Retired,
    drop: bool,
) {
    let run = Run::new().await;
    run.hold(HELD, UUID);
    run.send(&adopting(OTHER_UUID)).await.unwrap();
    if drop {
        // The tenant lost the copy after the run listed it.
        run.with(|state| state.rules.retain(|(id, _)| id != HELD));
    }
    assert_eq!(&run.retire(request).await.unwrap(), retired);
    let adopted = run.send(&adopting(UUID)).await.unwrap();
    assert_eq!(adopted.remote_id.as_deref(), Some(CREATED));
    let calls = run.calls().await;
    assert!(!calls.contains(&"PATCH".to_owned()), "{calls:?}");
}

#[tokio::test]
async fn a_deleted_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&StagedDelete::new(HELD, UUID), &Retired::Deleted, false)
        .await;
}

#[tokio::test]
async fn a_deleted_displaced_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(
        &StagedDelete::displaced(HELD, UUID),
        &Retired::Deleted,
        false,
    )
    .await;
}

#[tokio::test]
async fn a_gone_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&StagedDelete::new(HELD, UUID), &Retired::Gone, true)
        .await;
}

#[tokio::test]
async fn a_gone_displaced_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(
        &StagedDelete::displaced(HELD, UUID),
        &Retired::Gone,
        true,
    )
    .await;
}
