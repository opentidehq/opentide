//! CrowdStrike's adoption by opentide marker (#4228, #4233) through
//! `Deployer::deploy`, against a stand-in tenant (wiremock) that keeps the
//! rules written to it: the lookup over one listing per tenant per run, what
//! each operation does to the rule found, and the recorded rule the tenant
//! lost (row 3b of the contract), which the connector returns gone and the
//! adoption seam looks up, never creating it again itself.
//! Every answer is synthetic, written from the shapes `crowdstrike.rs` reads.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};

use opentide_connectors::connector::{
    DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, DeployScope,
    DeployWarning, Deployer, Operation, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::crowdstrike::{self, Crowdstrike};
use opentide_connectors::deploy::outcome::{
    Applied, Plan, RemoteId, RuleOutcome, StateChange, keeps, settle,
};
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use opentide_schema::platforms::PlatformId;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, path_regex};
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const IDS: &str = "/correlation-rules/queries/rules/v1";
const RULES: &str = "/correlation-rules/entities/rules/v1";

/// The fixture rule's UUID, which its description's marker line carries.
const UUID: &str = "00000000-0000-4000-8003-000000000051";
/// Another rule's UUID.
const OTHER_UUID: &str = "00000000-0000-4000-8003-000000000052";
/// The rule id of a rule on the tenant that carries the fixture's marker.
const HELD: &str = "held-0001";
/// The rule id of a second rule on the tenant that carries it.
const TWIN: &str = "twin-0002";
/// A recorded rule id the tenant lost.
const STALE: &str = "stale-0003";
/// The rule id the tenant gives a rule it creates.
const CREATED: &str = "new-0001";

/// What the stand-in tenant holds and how it answers.
#[derive(Default)]
struct State {
    /// The rules held: `(rule_id, description)`.
    rules: Vec<(String, String)>,
    /// The status the rule-ids listing is answered with, when not 200.
    list_status: Option<u16>,
    /// The listing is answered 200 with a body that holds no list of ids.
    list_garbage: bool,
    /// The id whose first single read is answered as if the rule were not
    /// there, while the listing still holds it.
    hide_first_read_of: Option<String>,
    /// The status a `PATCH` is answered with, when not 200.
    patch_status: Option<u16>,
    /// The bodies of the `PATCH`es and `POST`s, in order.
    written: Vec<(String, Value)>,
    /// The ids of the rules held with a `stop_on` bound set, which an update
    /// that sets none deletes and creates again.
    stopped: Vec<String>,
    /// What the rule [`HELD`] is read back with as its `description`, instead
    /// of the text held.
    odd_description: Option<Value>,
}

struct Fake(Arc<Mutex<State>>);

fn described(uuid: &str) -> String {
    format!("Staged on the console.\nopentide: {uuid}\n")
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
                if let Some(status) = state.list_status {
                    return ResponseTemplate::new(status).set_body_json(
                        json!({"errors": [{"code": status, "message": "listing"}]}),
                    );
                }
                if state.list_garbage {
                    return ResponseTemplate::new(200).set_body_json(json!({"resources": "no"}));
                }
                let ids: Vec<&str> = state.rules.iter().map(|(id, _)| id.as_str()).collect();
                ResponseTemplate::new(200).set_body_json(json!({
                    "resources": ids,
                    "meta": {"pagination": {"total": ids.len()}},
                }))
            }
            ("GET", RULES) => {
                if asked.len() == 1 && state.hide_first_read_of.as_deref() == Some(&asked[0]) {
                    state.hide_first_read_of = None;
                    return ResponseTemplate::new(200).set_body_json(json!({"resources": []}));
                }
                let resources: Vec<Value> = state
                    .rules
                    .iter()
                    .filter(|(id, _)| asked.contains(id))
                    .map(|(id, description)| {
                        let mut rule = json!({
                            "id": format!("version-{id}"),
                            "rule_id": id,
                            "name": "Renamed on the console",
                            "description": description,
                        });
                        if let Some(odd) = state.odd_description.as_ref().filter(|_| id == HELD) {
                            rule["description"] = odd.clone();
                        }
                        if state.stopped.contains(id) {
                            rule["operation"] = json!({"stop_on": "2027-01-01T00:00:00Z"});
                        }
                        rule
                    })
                    .collect();
                ResponseTemplate::new(200).set_body_json(json!({"resources": resources}))
            }
            ("POST", RULES) => {
                state.written.push(("POST".to_owned(), body.clone()));
                let description = body["description"].as_str().unwrap_or_default().to_owned();
                state.rules.push((CREATED.to_owned(), description));
                ResponseTemplate::new(200).set_body_json(json!({"resources": [{"id": CREATED}]}))
            }
            ("PATCH", RULES) => {
                state.written.push(("PATCH".to_owned(), body));
                match state.patch_status {
                    Some(status) => ResponseTemplate::new(status)
                        .set_body_json(json!({"errors": [{"code": status, "message": "refused"}]})),
                    None => ResponseTemplate::new(200).set_body_json(json!({"resources": []})),
                }
            }
            ("DELETE", RULES) => {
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

/// A stand-in tenant and the client of its tenant.
struct Run {
    server: MockServer,
    state: Arc<Mutex<State>>,
    base: &'static str,
    tenant: Tenant,
    http: HttpClient,
}

impl Run {
    async fn new() -> Self {
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path("/oauth2/token"))
            .respond_with(ResponseTemplate::new(201).set_body_json(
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
        let env = Environment::default().with("CROWDSTRIKE_CLIENT_SECRET", "cs-s3cr3t");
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
            base,
            tenant,
            http,
        }
    }

    /// A platform on the stand-in: its listings last as long as it does.
    fn platform(&self) -> Crowdstrike {
        Crowdstrike::at(self.base)
    }

    /// A rule on the tenant under *rule_id*, its description *description*.
    fn hold(&self, rule_id: &str, description: &str) {
        self.state
            .lock()
            .unwrap()
            .rules
            .push((rule_id.to_owned(), description.to_owned()));
    }

    async fn send(
        &self,
        platform: &Crowdstrike,
        request: &DeployRequest,
    ) -> Result<DeployOutcome, DeployError> {
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &cancel,
        };
        platform.deploy(cx, request).await
    }

    /// The calls the tenant has received, after the sign-in, as
    /// `LIST`, `READ <ids>`, `POST`, `PATCH`, `DELETE <ids>`.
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

    /// The body of the one `PATCH` the tenant received.
    fn patched(&self) -> Value {
        let state = self.state.lock().unwrap();
        let mut patches = state.written.iter().filter(|(verb, _)| verb == "PATCH");
        let body = patches.next().unwrap().1.clone();
        assert!(patches.next().is_none(), "one PATCH");
        body
    }

    /// The body of the one `POST` the tenant received.
    fn posted(&self) -> Value {
        let state = self.state.lock().unwrap();
        let mut posts = state.written.iter().filter(|(verb, _)| verb == "POST");
        let body = posts.next().unwrap().1.clone();
        assert!(posts.next().is_none(), "one POST");
        body
    }
}

/// The create body of the fixture rule (*uuid*'s marker line last in its
/// description), in *status*.
fn create_rule(uuid: &str, status: &str) -> Value {
    json!({
        "name": "Encoded PowerShell",
        "description": format!("Finds it.\nopentide: {uuid}"),
        "customer_id": "0123456789abcdef",
        "severity": 70,
        "search": {"outcome": "detection", "filter": "#event_simpleName=ProcessRollup2",
                   "lookback": "1h0m", "trigger_mode": "summary"},
        "operation": {"schedule": {"definition": "@every 1h0m"}, "start_on": "2025-04-15T19:00:00Z"},
        "status": status,
    })
}

/// An adoption of the fixture rule under *operation*.
fn adoption(operation: Operation) -> DeployRequest {
    adopting(UUID, operation)
}

fn adopting(uuid: &str, operation: Operation) -> DeployRequest {
    match operation {
        Operation::Delete => DeployRequest::delete(uuid).adopting(),
        Operation::Disable => DeployRequest::new(
            uuid,
            operation,
            serde_json::to_vec(&create_rule(uuid, "inactive")).unwrap(),
        )
        .adopting(),
        _ => DeployRequest::new(
            uuid,
            operation,
            serde_json::to_vec(&create_rule(uuid, "active")).unwrap(),
        )
        .adopting(),
    }
}

/// An update or a disable of the recorded rule *id*, as `opentide deploy`
/// sends it: the one-rule list with the id last, the tactic and technique
/// cleared, and the rule's UUID named.
fn recorded(id: &str, operation: Operation) -> DeployRequest {
    unmarked(id, operation).marked(UUID, Vec::new())
}

/// [`recorded`], as the SDK sends it: it names no UUID.
fn unmarked(id: &str, operation: Operation) -> DeployRequest {
    let status = if operation == Operation::Disable {
        "inactive"
    } else {
        "active"
    };
    let mut rule = create_rule(UUID, status);
    rule["tactic"] = json!("");
    rule["technique"] = json!("");
    rule["id"] = json!(id);
    DeployRequest::new(id, operation, serde_json::to_vec(&json!([rule])).unwrap())
}

fn adopted(rule_id: &str) -> DeployEvent {
    DeployEvent::new(crowdstrike::RULE_ADOPTED).with_field("rule_id", rule_id)
}

fn gone_event(rule_id: &str) -> DeployEvent {
    DeployEvent::new(opentide_connectors::connector::RULE_GONE).with_field("rule_id", rule_id)
}

/// The failure of a rule listed with the marker that the tenant then
/// answered not found.
fn adopted_gone(id: &str) -> String {
    format!(
        "the CrowdStrike rule {id} carries the opentide marker of rule {UUID}, but the tenant \
         answered not found when it was sent there. Nothing was written; deploy again."
    )
}

const OPERATIONS: [Operation; 3] = [Operation::Create, Operation::Disable, Operation::Delete];

// --- a rule with no recorded id --------------------------------------------------------------

#[tokio::test]
async fn an_adoption_that_finds_no_marked_rule_creates_it() {
    let run = Run::new().await;
    // Rules that are not the fixture's: another rule's marker, a look-alike
    // whose marker is not the last line, a marker with a stray prefix.
    run.hold(TWIN, &described(OTHER_UUID));
    run.hold(HELD, &format!("opentide: {UUID}\nand then some text"));
    run.hold("third-0004", &format!("see opentide: {UUID}"));
    let outcome = run
        .send(&run.platform(), &adoption(Operation::Create))
        .await
        .unwrap();
    assert_eq!(
        run.calls().await,
        ["LIST", "READ twin-0002,held-0001,third-0004", "POST"]
    );
    // The create body goes as it is.
    assert_eq!(run.posted(), create_rule(UUID, "active"));
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    assert_eq!(outcome.operation, Operation::Create);
    assert_eq!(outcome.events, []);
    assert_eq!(outcome.warnings, []);
}

#[tokio::test]
async fn an_adoption_updates_the_one_marked_rule_and_records_its_id() {
    for (operation, status) in [
        (Operation::Create, "active"),
        (Operation::Update, "active"),
        (Operation::Disable, "inactive"),
    ] {
        let run = Run::new().await;
        run.hold(TWIN, &described(OTHER_UUID));
        run.hold(HELD, &described(UUID));
        let outcome = run
            .send(&run.platform(), &adoption(operation))
            .await
            .unwrap();
        assert_eq!(
            run.calls().await,
            [
                "LIST",
                "READ twin-0002,held-0001",
                "READ held-0001",
                "PATCH"
            ],
            "{operation:?}"
        );
        let sent = run.patched();
        assert_eq!(sent.as_array().map(Vec::len), Some(1));
        assert_eq!(sent[0]["id"], HELD);
        assert_eq!(sent[0]["status"], status, "{operation:?}");
        assert_eq!(sent[0]["name"], "Encoded PowerShell");
        assert_eq!(sent[0]["tactic"], "");
        assert_eq!(sent[0]["technique"], "");
        // A rule that was found was not created (#4838).
        let applied = match operation {
            Operation::Create => Operation::Update,
            other => other,
        };
        assert_eq!(outcome.operation, applied);
        assert_eq!(outcome.remote_id.as_deref(), Some(HELD), "{operation:?}");
        assert_eq!(outcome.events, [adopted(HELD)]);
        assert_eq!(outcome.warnings, []);
    }
}

/// An adoption whose rule holds a `stop_on` the block no longer sets: the
/// rule found (X) is adopted, then deleted and created again (Y), both
/// events in that order, and Y recorded. The run's listing drops X and
/// holds Y: a second adoption of the rule in the run updates Y and never
/// addresses the deleted X.
#[tokio::test]
async fn an_adopted_rule_recreated_for_its_stop_is_found_by_its_new_id() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    run.state.lock().unwrap().stopped.push(HELD.to_owned());
    let platform = run.platform();
    let outcome = run
        .send(&platform, &adoption(Operation::Update))
        .await
        .unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    let codes: Vec<&str> = outcome
        .events
        .iter()
        .map(|event| event.name.as_str())
        .collect();
    assert_eq!(
        codes,
        [crowdstrike::RULE_ADOPTED, crowdstrike::RULE_RECREATED]
    );
    let again = run
        .send(&platform, &adoption(Operation::Update))
        .await
        .unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(CREATED));
    assert_eq!(again.events, [adopted(CREATED)]);
    let calls = run.calls().await;
    let count = |what: &str| calls.iter().filter(|call| *call == what).count();
    assert_eq!(
        (count("LIST"), count("POST"), count("PATCH")),
        (1, 1, 1),
        "{calls:?}"
    );
    assert_eq!(run.patched()[0]["id"], CREATED);
}

/// #4895: a run that cannot persist state never deletes a rule its marker found
/// to create it again, whatever id the shard binds: production may have made
/// the rule again since that shard was written. So when nothing was recorded,
/// and when the recorded copy is gone.
#[tokio::test]
async fn a_rule_found_by_its_marker_keeps_its_stop_in_a_pull_request() {
    use opentide_connectors::connector::DeployWarning;
    for request in [
        adoption(Operation::Update),
        recorded(STALE, Operation::Update),
    ] {
        let run = Run::new().await;
        run.hold(HELD, &described(UUID));
        run.state.lock().unwrap().stopped.push(HELD.to_owned());
        let request = request
            .keeping_bound(DeployWarning::new("deployment_state_shard_kept", "kept"))
            .with_shard_bound("an-older-id");
        let outcome = run.send(&run.platform(), &request).await.unwrap();
        assert_eq!(outcome.remote_id.as_deref(), Some(HELD));
        let [warning] = &outcome.warnings[..] else {
            panic!("{:?}", outcome.warnings);
        };
        assert_eq!(warning.code, "deployment_state_shard_kept");
        assert!(
            warning.message.contains("no deployment shard says"),
            "{}",
            warning.message
        );
        let calls = run.calls().await;
        assert!(
            calls
                .iter()
                .all(|call| !call.starts_with("DELETE") && call != "POST"),
            "{calls:?}"
        );
    }
}

#[tokio::test]
async fn an_adoption_that_deletes_finds_the_rule_then_deletes_it() {
    let run = Run::new().await;
    run.hold(TWIN, &described(OTHER_UUID));
    run.hold(HELD, &described(UUID));
    let outcome = run
        .send(&run.platform(), &adoption(Operation::Delete))
        .await
        .unwrap();
    assert_eq!(
        run.calls().await,
        ["LIST", "READ twin-0002,held-0001", "DELETE held-0001"]
    );
    assert_eq!(outcome.remote_id, None);
    assert_eq!(outcome.operation, Operation::Delete);
    assert_eq!(outcome.events, [adopted(HELD)]);
    assert_eq!(outcome.warnings, []);
    assert_eq!(
        run.state.lock().unwrap().rules,
        [(TWIN.to_owned(), described(OTHER_UUID))]
    );
}

#[tokio::test]
async fn several_marked_rules_fail_the_rule_and_nothing_is_written() {
    for operation in OPERATIONS {
        let run = Run::new().await;
        run.hold(HELD, &described(UUID));
        run.hold(TWIN, &format!("Another.\nopentide: {UUID}"));
        let error = run
            .send(&run.platform(), &adoption(operation))
            .await
            .unwrap_err();
        assert_eq!(
            run.calls().await,
            ["LIST", "READ held-0001,twin-0002"],
            "{operation:?}"
        );
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, crowdstrike::RULE_DUPLICATED);
        assert_eq!(error.failure.field("ids"), Some("held-0001,twin-0002"));
        assert_eq!(
            error.failure.message,
            "2 CrowdStrike rules on this tenant carry the opentide marker of rule \
             00000000-0000-4000-8003-000000000051: held-0001, twin-0002. Nothing was written. \
             Delete all but one of them, or all of them, and deploy again."
        );
        assert!(error.partial.is_none());
    }
}

#[tokio::test]
async fn a_disable_or_delete_that_finds_none_is_the_missing_id() {
    for operation in [Operation::Disable, Operation::Delete] {
        let run = Run::new().await;
        run.hold(TWIN, &described(OTHER_UUID));
        let error = run
            .send(&run.platform(), &adoption(operation))
            .await
            .unwrap_err();
        assert_eq!(
            run.calls().await,
            ["LIST", "READ twin-0002"],
            "{operation:?}"
        );
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, "external_id_missing");
        assert_eq!(
            error.failure.message,
            format!(
                "rule {UUID}: it has no CrowdStrike id recorded for this tenant, and no rule there \
                 carries its opentide marker, so there is nothing to {}. If a remote copy exists \
                 without the marker, it must be removed by hand.",
                if operation == Operation::Delete {
                    "delete"
                } else {
                    "disable"
                }
            )
        );
    }
}

/// An adoption whose rule id is not a UUID names no marker: it fails the
/// lookup and writes nothing, never a create.
#[tokio::test]
async fn an_adoption_that_is_not_a_uuid_fails_the_lookup() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let platform = run.platform();
    for operation in [Operation::Create, Operation::Delete] {
        let error = run
            .send(&platform, &adopting("not-a-uuid", operation))
            .await
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
        assert_eq!(
            error.failure.message,
            "the lookup of rule not-a-uuid by its opentide marker failed, so nothing was \
             written: \"not-a-uuid\" is not a UUID, so no marker can name it"
        );
    }
    assert_eq!(run.calls().await, Vec::<String>::new());
}

/// A rule this run created is in the run's listing from then on: a second
/// adoption of it updates it rather than creating it twice, without listing
/// again. A new run (`Deployer::begin`) lists the tenant afresh.
#[tokio::test]
async fn a_rule_created_in_the_run_is_found_by_its_marker_until_the_next_run() {
    use opentide_connectors::connector::Deployer;
    let run = Run::new().await;
    let platform = run.platform();
    let created = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap();
    assert_eq!(created.remote_id.as_deref(), Some(CREATED));
    let again = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(CREATED));
    assert_eq!(again.events, [adopted(CREATED)]);
    let count = |calls: &[String], what: &str| calls.iter().filter(|call| *call == what).count();
    let calls = run.calls().await;
    assert_eq!(
        (count(&calls, "LIST"), count(&calls, "POST")),
        (1, 1),
        "{calls:?}"
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &run.tenant,
        http: &run.http,
        cancel: &cancel,
    };
    platform.begin(cx).await.unwrap();
    run.send(&platform, &adoption(Operation::Create))
        .await
        .unwrap();
    let calls = run.calls().await;
    assert_eq!(
        (count(&calls, "LIST"), count(&calls, "POST")),
        (2, 1),
        "{calls:?}"
    );
}

#[tokio::test]
async fn a_listing_that_fails_fails_the_rule_and_the_next_rule_lists_again() {
    let run = Run::new().await;
    run.state.lock().unwrap().list_status = Some(500);
    let platform = run.platform();
    let failed = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(failed.scope, DeployScope::Rule);
    assert_eq!(failed.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    assert_eq!(failed.failure.field("tenant"), Some("soc"));
    assert_eq!(failed.failure.field("platform"), Some("crowdstrike"));
    let message = failed.failure.message.clone();
    assert!(
        message.starts_with(&format!(
            "the lookup of rule {UUID} by its opentide marker failed, so nothing was written: \
             the CrowdStrike correlation rules of tenant \"soc\" could not be listed ("
        )),
        "{message}"
    );
    assert!(
        message.contains(
            "Was not able to list rules (listing the correlation rule ids) against tenant soc - \
             Error Code 500"
        ),
        "{message}"
    );
    assert!(message.ends_with(')'), "{message}");
    // A failed listing is not kept: another rule, even a delete, lists again
    // and here meets the same failure, with its own rule in the message.
    let again = run
        .send(&platform, &adopting(OTHER_UUID, Operation::Delete))
        .await
        .unwrap_err();
    assert_eq!(again.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    assert_eq!(
        again.failure.message,
        message.replace(UUID, OTHER_UUID),
        "the same reason, the second rule's UUID"
    );
    assert_eq!(run.calls().await, ["LIST", "LIST"]);
}

#[tokio::test]
async fn a_listing_that_holds_no_list_fails_the_rule() {
    let run = Run::new().await;
    run.state.lock().unwrap().list_garbage = true;
    let error = run
        .send(&run.platform(), &adoption(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    assert!(
        error.failure.message.contains(
            "The answer of listing the correlation rule ids against tenant soc holds no \
             readable list"
        ),
        "{}",
        error.failure.message
    );
    assert_eq!(run.calls().await, ["LIST"]);
}

#[tokio::test]
async fn a_listing_the_tenant_refuses_stops_the_tenant_and_is_not_kept() {
    let run = Run::new().await;
    run.state.lock().unwrap().list_status = Some(401);
    let platform = run.platform();
    let error = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "authentication_failed");
    assert!(error.refused_credential());
    assert!(!error.to_string().contains("cs-s3cr3t"));
    // The refusal is not kept: the next rule lists again, and the tenant
    // having recovered, adopts. (A 401 is answered with a new token once:
    // two listings, then the third.)
    run.state.lock().unwrap().list_status = None;
    run.hold(HELD, &described(UUID));
    let outcome = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(HELD));
    assert_eq!(
        run.calls().await,
        [
            "LIST",
            "LIST",
            "LIST",
            "READ held-0001",
            "READ held-0001",
            "PATCH"
        ]
    );
}

#[tokio::test]
async fn a_run_lists_each_tenant_once_for_its_adoptions() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let platform = run.platform();
    let first = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(HELD));
    let second = run
        .send(&platform, &adopting(OTHER_UUID, Operation::Create))
        .await
        .unwrap();
    assert_eq!(second.remote_id.as_deref(), Some(CREATED));
    // The listing is the first's: the rule the second created is not looked
    // up again, and nothing is listed twice.
    assert_eq!(
        run.calls().await,
        ["LIST", "READ held-0001", "READ held-0001", "PATCH", "POST"]
    );
    // Another platform, as another run has, lists again.
    run.send(&run.platform(), &adoption(Operation::Create))
        .await
        .unwrap();
    assert_eq!(run.calls().await[5], "LIST");
}

#[tokio::test]
async fn rules_deployed_at_once_on_one_tenant_share_one_listing() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let platform = run.platform();
    let first = adoption(Operation::Create);
    let second = adopting(OTHER_UUID, Operation::Create);
    // Both lookups start before either listing ends: the second waits on the
    // first's listing rather than making its own.
    let (first, second) = tokio::join!(run.send(&platform, &first), run.send(&platform, &second));
    assert_eq!(first.unwrap().remote_id.as_deref(), Some(HELD));
    assert_eq!(second.unwrap().remote_id.as_deref(), Some(CREATED));
    let calls = run.calls().await;
    assert_eq!(
        calls.iter().filter(|call| *call == "LIST").count(),
        1,
        "{calls:?}"
    );
}

#[tokio::test]
async fn a_request_that_is_not_an_adoption_is_sent_as_it_is_without_a_lookup() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let create = DeployRequest::new(
        "",
        Operation::Create,
        serde_json::to_vec(&create_rule(UUID, "active")).unwrap(),
    );
    let created = run.send(&run.platform(), &create).await.unwrap();
    assert_eq!(created.remote_id.as_deref(), Some(CREATED));
    assert_eq!(created.events, []);
    let deleted = run
        .send(&run.platform(), &DeployRequest::delete(HELD))
        .await
        .unwrap();
    assert_eq!(deleted.remote_id, None);
    assert_eq!(deleted.events, []);
    // A recorded rule the tenant holds is updated by its id, whatever carries
    // the marker.
    run.hold(TWIN, &described(OTHER_UUID));
    let updated = run
        .send(&run.platform(), &recorded(TWIN, Operation::Update))
        .await
        .unwrap();
    assert_eq!(updated.remote_id.as_deref(), Some(TWIN));
    assert_eq!(updated.events, []);
    assert_eq!(updated.warnings, []);
    assert_eq!(
        run.calls().await,
        ["POST", "DELETE held-0001", "READ twin-0002", "PATCH"]
    );
    assert_eq!(run.patched()[0]["id"], TWIN);
}

// --- a recorded rule the tenant lost (row 3b) -----------------------------------------------

#[tokio::test]
async fn a_recorded_rule_the_tenant_lost_is_replaced_by_the_one_that_carries_its_marker() {
    for (operation, status, warnings) in [
        (Operation::Update, "active", Vec::<DeployWarning>::new()),
        (Operation::Disable, "inactive", Vec::new()),
    ] {
        let run = Run::new().await;
        run.hold(HELD, &described(UUID));
        run.hold(TWIN, &described(OTHER_UUID));
        let outcome = run
            .send(&run.platform(), &recorded(STALE, operation))
            .await
            .unwrap();
        // The recorded rule first, read and written nothing; then the lookup;
        // then the rule found.
        assert_eq!(
            run.calls().await,
            [
                "READ stale-0003",
                "LIST",
                "READ held-0001,twin-0002",
                "READ held-0001",
                "PATCH"
            ],
            "{operation:?}"
        );
        let sent = run.patched();
        assert_eq!(sent.as_array().map(Vec::len), Some(1));
        assert_eq!(sent[0]["id"], HELD);
        assert_eq!(sent[0]["status"], status);
        assert_eq!(outcome.remote_id.as_deref(), Some(HELD));
        assert_eq!(outcome.operation, operation);
        assert_eq!(outcome.events, [adopted(HELD)]);
        // The seam adds the adoption; a disable's warning of the gone rule
        // comes first.
        assert_eq!(outcome.warnings, warnings, "{operation:?}");
    }
}

#[tokio::test]
async fn a_lost_recorded_rule_with_no_other_marked_rule_is_created_again_on_an_update() {
    let run = Run::new().await;
    // Another rule's marker is nobody's.
    run.hold(TWIN, &described(OTHER_UUID));
    let outcome = run
        .send(&run.platform(), &recorded(STALE, Operation::Update))
        .await
        .unwrap();
    assert_eq!(
        run.calls().await,
        ["READ stale-0003", "LIST", "READ twin-0002", "POST"]
    );
    // The update's rule, taken back as a create: no id, and no tactic or
    // technique sent as "" to clear them.
    assert_eq!(run.posted(), create_rule(UUID, "active"));
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    assert_eq!(outcome.operation, Operation::Update);
    assert_eq!(outcome.events, []);
    assert_eq!(outcome.warnings, []);
    // The new id replaces the recorded one, as state sees it.
    let plan = Plan {
        stored: Some(STALE),
        keeps: keeps(PlatformId::Crowdstrike),
        refusal: None,
        absent_on_not_found: false,
    };
    let RuleOutcome::Done { state, applied, .. } = settle(Ok(outcome), &plan) else {
        panic!("an update that was settled")
    };
    assert_eq!(state, StateChange::Record(RemoteId::Text(CREATED.into())));
    assert_eq!(applied, Applied::Updated);
}

/// #4507: the single read lacks the recorded rule and the listing holds it,
/// marked or not: it is not known to be gone, so nothing is written beside
/// it, whatever other rule carries the marker, and its id is kept.
#[tokio::test]
async fn a_recorded_rule_read_as_not_found_that_is_still_listed_fails_the_lookup() {
    for description in [described(UUID), "written by hand".to_owned()] {
        for operation in [Operation::Update, Operation::Disable] {
            let run = Run::new().await;
            run.hold(STALE, &description);
            run.hold(HELD, &described(UUID));
            run.state.lock().unwrap().hide_first_read_of = Some(STALE.to_owned());
            let error = run
                .send(&run.platform(), &recorded(STALE, operation))
                .await
                .unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
            assert_eq!(error.failure.field("rule_id"), Some(STALE));
            assert!(error.partial.is_none(), "{operation:?}");
            assert_eq!(
                run.calls().await,
                ["READ stale-0003", "LIST", "READ stale-0003,held-0001"]
            );
        }
    }
}

#[tokio::test]
async fn a_lost_recorded_rule_with_no_other_marked_rule_fails_a_disable_as_missing() {
    let run = Run::new().await;
    run.hold(TWIN, &described(OTHER_UUID));
    let error = run
        .send(&run.platform(), &recorded(STALE, Operation::Disable))
        .await
        .unwrap_err();
    assert_eq!(
        run.calls().await,
        ["READ stale-0003", "LIST", "READ twin-0002"]
    );
    assert_eq!(error.failure.code, "external_id_missing");
    let message = format!(
        "rule {UUID}: its recorded CrowdStrike rule {STALE} is gone from this tenant, and no \
         rule there carries its opentide marker, so there is nothing to disable. If a remote \
         copy exists without the marker, it must be removed by hand."
    );
    assert_eq!(error.failure.message, message);
    // The seam's warning alone, on the partial that forgets the binding.
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(
        partial.warnings,
        [DeployWarning::new("external_id_missing", message)]
    );
}

#[tokio::test]
async fn a_lost_recorded_rule_that_state_cannot_replace_fails_with_the_refusal_unlooked() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let refusal = DeployFailure::new("deployment_state_unpersisted", "state is read-only");
    let error = run
        .send(
            &run.platform(),
            &recorded(STALE, Operation::Update).refusing_recreate(refusal.clone()),
        )
        .await
        .unwrap_err();
    assert_eq!(run.calls().await, ["READ stale-0003"]);
    assert_eq!(error.failure, refusal);
}

#[tokio::test]
async fn several_replacements_for_a_lost_recorded_rule_fail_the_rule() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    run.hold(TWIN, &described(UUID));
    let error = run
        .send(&run.platform(), &recorded(STALE, Operation::Update))
        .await
        .unwrap_err();
    assert_eq!(
        run.calls().await,
        ["READ stale-0003", "LIST", "READ held-0001,twin-0002"]
    );
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, crowdstrike::RULE_DUPLICATED);
    assert_eq!(error.failure.field("ids"), Some("held-0001,twin-0002"));
    assert_eq!(
        error.failure.message,
        "2 CrowdStrike rules on this tenant carry the opentide marker of rule \
         00000000-0000-4000-8003-000000000051: held-0001, twin-0002. Nothing was written. \
         Delete all but one of them, or all of them, and deploy again."
    );
}

#[tokio::test]
async fn a_lost_recorded_rule_whose_listing_fails_fails_the_rule() {
    let run = Run::new().await;
    run.state.lock().unwrap().list_status = Some(500);
    let error = run
        .send(&run.platform(), &recorded(STALE, Operation::Update))
        .await
        .unwrap_err();
    assert_eq!(run.calls().await, ["READ stale-0003", "LIST"]);
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    assert!(
        error.failure.message.starts_with(&format!(
            "the lookup of rule {UUID} by its opentide marker failed, so nothing was written: \
             the CrowdStrike correlation rules of tenant \"soc\" could not be listed ("
        )),
        "{}",
        error.failure.message
    );
    assert!(error.failure.message.ends_with(')'));

    // Credentials the tenant refuses stop the tenant, as any call of the
    // deploy does.
    let run = Run::new().await;
    run.state.lock().unwrap().list_status = Some(401);
    let error = run
        .send(&run.platform(), &recorded(STALE, Operation::Update))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "authentication_failed");
    assert_eq!(run.calls().await, ["READ stale-0003", "LIST", "LIST"]);
}

#[tokio::test]
async fn a_replacement_the_tenant_then_refuses_keeps_its_id_for_the_next_run() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    run.state.lock().unwrap().patch_status = Some(400);
    let error = run
        .send(&run.platform(), &recorded(STALE, Operation::Update))
        .await
        .unwrap_err();
    assert_eq!(
        run.calls().await,
        [
            "READ stale-0003",
            "LIST",
            "READ held-0001",
            "READ held-0001",
            "PATCH"
        ]
    );
    assert_eq!(error.scope, DeployScope::Rule);
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some(HELD));
    assert_eq!(partial.events, [adopted(HELD)]);
}

#[tokio::test]
async fn a_recorded_rule_the_tenant_holds_is_never_looked_up() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    run.hold(STALE, &described(UUID));
    run.hold(TWIN, &described(UUID));
    let outcome = run
        .send(&run.platform(), &recorded(STALE, Operation::Update))
        .await
        .unwrap();
    assert_eq!(run.calls().await, ["READ stale-0003", "PATCH"]);
    assert_eq!(outcome.remote_id.as_deref(), Some(STALE));
    assert_eq!(outcome.events, []);
    assert_eq!(outcome.warnings, []);
}

#[tokio::test]
async fn a_lost_rule_of_a_request_that_names_no_marker_is_written_as_before() {
    // No UUID (the SDK's request): the rule is not looked up, nothing is
    // created, and what the tenant answers to the write is the answer.
    for operation in [Operation::Update, Operation::Disable] {
        let run = Run::new().await;
        run.hold(HELD, &described(UUID));
        run.state.lock().unwrap().patch_status = Some(404);
        let error = run
            .send(&run.platform(), &unmarked(STALE, operation))
            .await
            .unwrap_err();
        assert_eq!(
            run.calls().await,
            ["READ stale-0003", "PATCH"],
            "{operation:?}"
        );
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(
            error.failure.message,
            "Was not able to update rule with id stale-0003 against tenant soc - Error Code 404",
            "{operation:?}"
        );
        assert_eq!(run.patched()[0]["id"], STALE);
    }
}

#[tokio::test]
async fn a_marker_that_is_not_a_uuid_finds_no_rule_after_a_lost_one() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let request = unmarked(STALE, Operation::Update).marked("not-a-uuid", Vec::new());
    let outcome = run.send(&run.platform(), &request).await.unwrap();
    // Not found by the read, and the listing lacks it: the rule is gone. A
    // marker that is no UUID is on no rule, so the seam creates it again.
    assert_eq!(
        run.calls().await,
        ["READ stale-0003", "LIST", "READ held-0001", "POST"]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
}

/// deployment-state, "A not-found answer is not proof that the rule is gone":
/// the listing is read for the id whatever the marker, so no second rule is
/// made beside one the tenant still lists, and no id is forgotten.
#[tokio::test]
async fn a_rule_whose_marker_is_not_a_uuid_is_gone_only_when_the_listing_lacks_it() {
    for operation in [Operation::Update, Operation::Disable, Operation::Delete] {
        let run = Run::new().await;
        run.hold(STALE, "written by hand");
        run.state.lock().unwrap().hide_first_read_of = Some(STALE.to_owned());
        let request = unmarked(STALE, operation).marked("not-a-uuid", Vec::new());
        let found = run.send(&run.platform(), &request).await;
        let calls = run.calls().await;
        assert!(
            !calls.contains(&"POST".to_owned()),
            "{operation:?}: {calls:?}"
        );
        if operation != Operation::Delete {
            let error = found.unwrap_err();
            assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
            assert!(error.partial.is_none(), "{operation:?}");
        }
    }
}

#[tokio::test]
async fn a_rule_adopted_and_then_found_gone_fails_the_lookup_and_writes_nothing_more() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    run.hold(TWIN, &described(OTHER_UUID));
    // Listed with the marker, then not there when it is read before the write.
    let platform = run.platform();
    run.state.lock().unwrap().hide_first_read_of = Some(HELD.to_owned());
    let error = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(
        run.calls().await,
        ["LIST", "READ held-0001,twin-0002", "READ held-0001"]
    );
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    assert_eq!(error.failure.field("rule_id"), Some(HELD));
    assert_eq!(error.failure.message, adopted_gone(HELD));
    assert!(error.partial.is_none());
}

#[tokio::test]
async fn a_marked_id_bound_to_another_rule_is_not_adopted() {
    // The rule found is another rule's: the adoption creates its own.
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let request = adoption(Operation::Create).marked(UUID, vec![HELD.to_owned()]);
    let outcome = run.send(&run.platform(), &request).await.unwrap();
    assert_eq!(run.calls().await, ["LIST", "READ held-0001", "POST"]);
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    assert_eq!(outcome.events, []);

    // With two, the one not bound is the rule's.
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    run.hold(TWIN, &described(UUID));
    let request = adoption(Operation::Update).marked(UUID, vec![HELD.to_owned()]);
    let outcome = run.send(&run.platform(), &request).await.unwrap();
    assert_eq!(
        run.calls().await,
        [
            "LIST",
            "READ held-0001,twin-0002",
            "READ twin-0002",
            "PATCH"
        ]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(TWIN));
    assert_eq!(outcome.events, [adopted(TWIN)]);

    // A disable that finds only a bound rule has nothing to disable.
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let request = adoption(Operation::Disable).marked(UUID, vec![HELD.to_owned()]);
    let error = run.send(&run.platform(), &request).await.unwrap_err();
    assert_eq!(run.calls().await, ["LIST", "READ held-0001"]);
    assert_eq!(error.failure.code, "external_id_missing");

    // After a lost recorded rule too: the replacement is not a bound rule.
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let request = recorded(STALE, Operation::Update).marked(UUID, vec![HELD.to_owned()]);
    let outcome = run.send(&run.platform(), &request).await.unwrap();
    assert_eq!(
        run.calls().await,
        ["READ stale-0003", "LIST", "READ held-0001", "POST"]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
}

// --- deletes ----------------------------------------------------------------------------------

#[tokio::test]
async fn the_delete_of_a_recorded_rule_the_tenant_lost_is_gone_without_a_lookup() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let outcome = run
        .send(&run.platform(), &DeployRequest::delete(STALE))
        .await
        .unwrap();
    assert_eq!(run.calls().await, ["DELETE stale-0003", "READ stale-0003"]);
    assert_eq!(outcome.remote_id, None);
    assert_eq!(outcome.events, [gone_event(STALE)]);
    assert!(outcome.gone());
}

#[tokio::test]
async fn the_delete_of_a_lost_recorded_rule_looks_it_up_when_it_names_its_marker() {
    // None carries it: the rule is gone.
    let run = Run::new().await;
    run.hold(TWIN, &described(OTHER_UUID));
    let request = DeployRequest::delete(STALE).marked(UUID, Vec::new());
    let outcome = run.send(&run.platform(), &request).await.unwrap();
    assert_eq!(
        run.calls().await,
        [
            "DELETE stale-0003",
            "READ stale-0003",
            "LIST",
            "READ twin-0002"
        ]
    );
    assert_eq!(outcome.events, [gone_event(STALE)]);
    assert_eq!(outcome.warnings, []);
    assert!(outcome.gone());

    // One carries it: it is deleted, so no `rule_gone` (#4345).
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    run.hold(TWIN, &described(OTHER_UUID));
    let outcome = run.send(&run.platform(), &request).await.unwrap();
    assert_eq!(
        run.calls().await,
        [
            "DELETE stale-0003",
            "READ stale-0003",
            "LIST",
            "READ held-0001,twin-0002",
            "DELETE held-0001",
        ]
    );
    assert_eq!(outcome.remote_id, None);
    assert_eq!(outcome.events, [adopted(HELD)]);
    assert_eq!(
        run.state.lock().unwrap().rules,
        [(TWIN.to_owned(), described(OTHER_UUID))]
    );
}

/// A rule an adoption deleted leaves the run's listing: a second adopted
/// delete of the same rule finds none to delete (as a fresh run would) and
/// fails `external_id_missing`, never sending the delete again.
#[tokio::test]
async fn a_second_adopted_delete_of_a_deleted_rule_finds_none() {
    let run = Run::new().await;
    run.hold(HELD, &described(UUID));
    let platform = run.platform();
    run.send(&platform, &adoption(Operation::Delete))
        .await
        .unwrap();
    let error = run
        .send(&platform, &adoption(Operation::Delete))
        .await
        .unwrap_err();
    assert_eq!(
        run.calls().await,
        ["LIST", "READ held-0001", "DELETE held-0001"]
    );
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "external_id_missing");
}

/// A rule the run deleted leaves the run's listing: create X, delete it by
/// its id (as the SDK does, no UUID named), then adopt X again. The adoption
/// creates it again; it never addresses the deleted id.
#[tokio::test]
async fn a_rule_deleted_in_the_run_is_not_found_by_its_marker_after() {
    let run = Run::new().await;
    let platform = run.platform();
    run.send(&platform, &adoption(Operation::Create))
        .await
        .unwrap();
    run.send(&platform, &DeployRequest::delete(CREATED))
        .await
        .unwrap();
    let again = run
        .send(&platform, &adoption(Operation::Create))
        .await
        .unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(CREATED));
    assert_eq!(again.events, []);
    let calls = run.calls().await;
    let count = |what: &str| calls.iter().filter(|call| *call == what).count();
    assert_eq!(
        (
            count("LIST"),
            count("POST"),
            count(&format!("READ {CREATED}"))
        ),
        (1, 2, 0),
        "{calls:?}"
    );
}

/// A rule the run finds gone leaves the run's listing too: create X, the
/// tenant loses it, a delete of it by its id finds it gone, then adopt X
/// again. The adoption creates it again; it never addresses the gone id.
#[tokio::test]
async fn a_rule_found_gone_in_the_run_is_not_found_by_its_marker_after() {
    // By its id alone, and by a delete that names its marker and is done
    // without a lookup (deployment 1.20).
    for delete in [
        DeployRequest::delete(CREATED),
        DeployRequest::delete(CREATED)
            .marked(UUID, Vec::new())
            .without_gone_lookup(),
    ] {
        let run = Run::new().await;
        let platform = run.platform();
        run.send(&platform, &adoption(Operation::Create))
            .await
            .unwrap();
        run.state
            .lock()
            .unwrap()
            .rules
            .retain(|(id, _)| id != CREATED);
        let gone = run.send(&platform, &delete).await.unwrap();
        assert!(gone.gone());
        run.send(&platform, &adoption(Operation::Create))
            .await
            .unwrap();
        let calls = run.calls().await;
        let count = |what: &str| calls.iter().filter(|call| *call == what).count();
        assert_eq!(
            (count("POST"), count(&format!("DELETE {CREATED}"))),
            (2, 1),
            "{calls:?}"
        );
        assert_eq!(calls.last().map(String::as_str), Some("POST"), "{calls:?}");
    }
}

/// #4507: a listing the run read earlier holds the recorded rule, which the
/// single read then lacks. The tenant is listed again, and a rule it still
/// lists is not created a second time.
#[tokio::test]
async fn a_recorded_rule_an_earlier_listing_holds_is_listed_again_before_it_counts_as_gone() {
    let run = Run::new().await;
    run.hold(STALE, &described(UUID));
    let platform = run.platform();
    run.send(&platform, &adopting(OTHER_UUID, Operation::Create))
        .await
        .unwrap();
    run.state.lock().unwrap().hide_first_read_of = Some(STALE.to_owned());
    let error = run
        .send(&platform, &recorded(STALE, Operation::Update))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    assert_eq!(error.failure.field("rule_id"), Some(STALE));
    let calls = run.calls().await;
    let count = |what: &str| calls.iter().filter(|call| *call == what).count();
    // The one `POST` is the other rule's.
    assert_eq!((count("LIST"), count("POST")), (2, 1), "{calls:?}");
}

/// A listed rule whose description is there but is no text can't be told from
/// the rule's own copy: the lookup fails and nothing is created beside it.
#[tokio::test]
async fn a_listed_description_that_is_not_text_fails_the_lookup_and_creates_nothing() {
    for odd in [json!([described(UUID)]), json!({"text": "x"}), json!(7)] {
        let run = Run::new().await;
        run.hold(TWIN, &described(OTHER_UUID));
        run.hold(HELD, &described(UUID));
        run.state.lock().unwrap().odd_description = Some(odd.clone());
        let sent = run
            .send(&run.platform(), &adoption(Operation::Create))
            .await;
        assert_eq!(
            run.calls().await,
            ["LIST", "READ twin-0002,held-0001"],
            "{odd}"
        );
        let failed = sent.unwrap_err();
        assert_eq!(failed.failure.code, crowdstrike::RULE_LOOKUP_FAILED);
    }
}

/// A marker that is no UUID names no rule: two rules that carry the same one
/// are created each under its own id, never bound to one.
#[tokio::test]
async fn two_lost_rules_with_one_marker_that_is_not_a_uuid_are_each_created() {
    let run = Run::new().await;
    let platform = run.platform();
    for stale in ["stale-a", "stale-b"] {
        let request = unmarked(stale, Operation::Update).marked("not-a-uuid", Vec::new());
        run.send(&platform, &request).await.unwrap();
    }
    let calls = run.calls().await;
    assert_eq!(calls.iter().filter(|call| *call == "POST").count(), 2);
    assert!(
        !calls.iter().any(|call| call.starts_with("PATCH")),
        "{calls:?}"
    );
}
