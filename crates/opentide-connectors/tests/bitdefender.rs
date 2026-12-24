//! Bitdefender GravityZone deploys against a fake Incidents API: the cases
//! of 0.28.0's Bitdefender deployer tests, whose
//! `FakeGravityZone` answers here as a wiremock responder, JSON-RPC errors
//! in HTTP 200 included. Everything above the HTTP boundary is real: the
//! client, the pacing, the deploy steps and `opentide-compile`'s params;
//! sleeps go to a recorded clock. The bodies sent are the
//! `tests/fixtures/bitdefender/*.api.json` goldens, without their `id`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_compile::bitdefender::{GravityZoneRule, compile_rule};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Owned, Rule};
use opentide_connectors::bitdefender::{
    self, Action, Failure, IdChange, PACE_WINDOW, PACED_CALLS, RuleDeploy, RuleOutcome,
    deploy_rule_with,
};
use opentide_connectors::connector::{
    CodedError, DeployError, DeployEvent, DeployOutcome, DeployScope, DeployWarning, Deployer as _,
    Retired, StagedDelete, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::deploy::outcome::{
    Plan, RemoteId, RuleOutcome as Settled, StateChange, keeps, settle,
};
use opentide_connectors::pace::Pacer;
use opentide_connectors::runtime::block_on;
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, Tenant};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

use shared::Recorded;

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

const FIRST_ID: &str = "6372b7a3897aaa77ee021642";
const NEXT_ID: &str = "6372b7a3897aaa77ee021643";
const GONE: &str = "000000000000000000000000";

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/bitdefender")
}

/// An answer the fake gives ahead of its normal behaviour, from the body.
type Scripted = Box<dyn Fn(&Value) -> ResponseTemplate + Send>;

/// Custom rules, answered as the Incidents API answers them
/// (`FakeGravityZone`).
#[derive(Default)]
struct State {
    calls: Vec<Value>,
    headers: Vec<BTreeMap<String, String>>,
    rules: BTreeMap<String, Value>,
    ids: VecDeque<&'static str>,
    script: VecDeque<Scripted>,
    /// The answer to every update, in place of the fake's own.
    updates: Option<Scripted>,
}

#[derive(Clone)]
struct Fake(Arc<Mutex<State>>);

fn error(id: &Value, code: i64, message: &str, details: Option<&str>) -> Value {
    let mut error = json!({"code": code, "message": message});
    if let Some(details) = details {
        error["data"] = json!({"details": details});
    }
    json!({"jsonrpc": "2.0", "id": id, "error": error})
}

fn answer(status: u16, body: &Value) -> ResponseTemplate {
    ResponseTemplate::new(status).set_body_json(body)
}

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let body: Value = serde_json::from_slice(&request.body).unwrap();
        let mut state = self.0.lock().unwrap();
        assert_eq!(request.url.path(), "/api/v1.0/jsonrpc/incidents");
        assert_eq!(body["jsonrpc"], "2.0");
        assert!(body["id"].as_str().is_some_and(|id| !id.is_empty()));
        state.calls.push(body.clone());
        state.headers.push(
            request
                .headers
                .iter()
                .map(|(name, value)| {
                    (
                        name.as_str().to_owned(),
                        value.to_str().unwrap_or_default().to_owned(),
                    )
                })
                .collect(),
        );
        if let Some(scripted) = state.script.pop_front() {
            drop(state);
            return scripted(&body);
        }
        if body["method"] == "updateCustomRule"
            && let Some(updates) = &state.updates
        {
            return updates(&body);
        }
        let (method, params, id) = (&body["method"], &body["params"], &body["id"]);
        assert_eq!(params["type"], 1, "never an exclusion rule");
        match method.as_str().unwrap() {
            "createCustomRule" => {
                assert_eq!(params["returnRuleId"], true);
                if state
                    .rules
                    .values()
                    .any(|rule| rule["name"] == params["name"])
                {
                    return answer(
                        200,
                        &error(
                            id,
                            -32602,
                            "Invalid params",
                            Some("A rule with this name already exists"),
                        ),
                    );
                }
                let rule_id = state.ids.pop_front().unwrap();
                state.rules.insert(rule_id.to_owned(), params.clone());
                answer(200, &json!({"jsonrpc": "2.0", "id": id, "result": rule_id}))
            }
            method @ ("updateCustomRule" | "deleteCustomRule") => {
                let rule_id = params["ruleId"].as_str().unwrap().to_owned();
                if !state.rules.contains_key(&rule_id) {
                    return answer(200, &error(id, -32002, "Resource not found", None));
                }
                if method == "deleteCustomRule" {
                    state.rules.remove(&rule_id);
                } else {
                    state.rules.insert(rule_id, params.clone());
                }
                answer(200, &json!({"jsonrpc": "2.0", "id": id, "result": true}))
            }
            // One page of every rule held, in id order, as the console
            // lists them (`id`, `name`, `tags`, `subtype` where held).
            "getCustomRulesList" => {
                assert_eq!(
                    (&params["page"], &params["perPage"]),
                    (&json!(1), &json!(100))
                );
                let items: Vec<Value> = state
                    .rules
                    .iter()
                    .map(|(rule_id, rule)| {
                        let mut item = json!({
                            "id": rule_id,
                            "name": rule["name"],
                            "tags": rule.get("tags").cloned().unwrap_or_else(|| json!([])),
                        });
                        if let Some(subtype) = rule.get("subtype") {
                            item["subtype"] = subtype.clone();
                        }
                        item
                    })
                    .collect();
                answer(
                    200,
                    &json!({"jsonrpc": "2.0", "id": id, "result": {
                        "items": items, "page": 1, "pagesCount": 1, "perPage": 100,
                        "total": items.len(),
                    }}),
                )
            }
            other => panic!("unexpected method {other}"),
        }
    }
}

/// One fake tenant, and what deploys to it.
struct Run {
    /// Serves the fake for the run's life.
    _runtime: tokio::runtime::Runtime,
    server: MockServer,
    fake: Fake,
    clock: Arc<Recorded>,
    pacer: Pacer,
}

impl Run {
    fn new() -> Self {
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let server = runtime.block_on(MockServer::start());
        let clock = Arc::new(Recorded::default());
        let fake = Fake(Arc::new(Mutex::new(State {
            ids: VecDeque::from([FIRST_ID, NEXT_ID, "6372b7a3897aaa77ee021644"]),
            ..State::default()
        })));
        runtime.block_on(
            Mock::given(wiremock::matchers::method("POST"))
                .respond_with(fake.clone())
                .mount(&server),
        );
        Self {
            _runtime: runtime,
            server,
            fake,
            clock: Arc::clone(&clock),
            pacer: Pacer::with_clock(PACED_CALLS, PACE_WINDOW, clock),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.fake.0.lock().unwrap()
    }

    fn script(&self, answer: impl Fn(&Value) -> ResponseTemplate + Send + 'static) {
        self.state().script.push_back(Box::new(answer));
    }

    fn methods(&self) -> Vec<String> {
        self.state()
            .calls
            .iter()
            .map(|call| call["method"].as_str().unwrap().to_owned())
            .collect()
    }

    /// The tenant, with `extra` setup lines, and its client (a timeout of
    /// `timeout`).
    fn tenant(&self, extra: &str, timeout: Duration) -> (Tenant, HttpClient) {
        self.tenant_with_key("key", extra, timeout)
    }

    /// [`Run::tenant`] with the API key `key`.
    fn tenant_with_key(&self, key: &str, extra: &str, timeout: Duration) -> (Tenant, HttpClient) {
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "ssl = false\nurl = \"{}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n{extra}",
            self.server.uri()
        ))
        .unwrap();
        let env = Environment::from_pairs([("NO_PROXY", "*"), ("GRAVITYZONE_API_KEY", key)]);
        let defaults = HttpSettings {
            timeout,
            ..bitdefender::http_defaults()
        };
        let tenant = Tenant::from_setup(
            "bitdefender",
            "gravityzone-eu",
            &setup,
            &env,
            Mode::Required,
            &defaults,
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        (tenant, http)
    }

    fn deploy_on(
        &self,
        rule: &RuleDeploy,
        extra: &str,
        timeout: Duration,
    ) -> Result<RuleOutcome, CodedError> {
        self.deploy_with_key(rule, "key", extra, timeout)
    }

    fn deploy_with_key(
        &self,
        rule: &RuleDeploy,
        key: &str,
        extra: &str,
        timeout: Duration,
    ) -> Result<RuleOutcome, CodedError> {
        let (tenant, http) = self.tenant_with_key(key, extra, timeout);
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        block_on(deploy_rule_with(cx, rule, &self.pacer)).unwrap()
    }

    fn deploy(&self, rule: &RuleDeploy) -> Result<RuleOutcome, CodedError> {
        self.deploy_on(rule, "", Duration::from_secs(5))
    }

    fn slept(&self) -> Vec<Duration> {
        self.clock.slept.lock().unwrap().clone()
    }
}

/// The fixture rule `name` compiled under `strategy` for the fixture tenant.
fn compiled(name: &str, strategy: StatusStrategy) -> GravityZoneRule {
    let text = std::fs::read_to_string(fixtures().join(name)).unwrap();
    let uuid = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap()
        .to_owned();
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", text);
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let rule = Rule::new(index.get("rule", &uuid).unwrap().root().unwrap(), None);
    let tenant: toml::Value =
        toml::from_str(&std::fs::read_to_string(fixtures().join("tenant.toml")).unwrap()).unwrap();
    let tenant = opentide_compile::config::Tenant::from_json(
        &serde_json::from_value(serde_json::to_value(&tenant["tenants"][0]).unwrap()).unwrap(),
    )
    .unwrap();
    compile_rule(&cx, &rule, strategy, Some(&tenant)).unwrap()
}

fn rule(action: Action, strategy: StatusStrategy) -> RuleDeploy {
    RuleDeploy {
        action,
        compiled: compiled("rule-bitdefender-detection-1.0.yaml", strategy),
        disable: strategy == StatusStrategy::Disablement,
        actions_unsupported: false,
        recreate_refusal: None,
    }
}

fn create() -> RuleDeploy {
    rule(Action::Create, StatusStrategy::Release)
}

fn update(id: &str) -> RuleDeploy {
    rule(Action::Update(id.to_owned()), StatusStrategy::Release)
}

fn golden(name: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(fixtures().join(name)).unwrap()).unwrap()
}

fn without_id(call: &Value) -> Value {
    let mut call = call.clone();
    call.as_object_mut().unwrap().remove("id");
    call
}

fn code(outcome: &RuleOutcome) -> Option<&'static str> {
    match &outcome.failure {
        Some(Failure::Request { code, .. }) => Some(code),
        _ => None,
    }
}

fn events(outcome: &RuleOutcome) -> Vec<(&'static str, bool)> {
    outcome
        .warnings
        .iter()
        .map(|warning| (warning.event, warning.raised))
        .collect()
}

// --- create, update, disable, delete -------------------------------------------------

#[test]
fn create_sends_the_golden_and_records_the_id() {
    let run = Run::new();
    let outcome = run.deploy(&create()).unwrap();
    assert_eq!(run.methods(), ["createCustomRule"]);
    assert_eq!(
        without_id(&run.state().calls[0]),
        golden("rule-bitdefender-detection-1.0.create.api.json")
    );
    assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
    assert_eq!(outcome.failure, None);
}

#[test]
fn update_sends_the_whole_payload_and_keeps_the_binding() {
    let run = Run::new();
    run.state()
        .rules
        .insert(FIRST_ID.to_owned(), json!({"name": "old"}));
    let outcome = run.deploy(&update(FIRST_ID)).unwrap();
    assert_eq!(run.methods(), ["updateCustomRule"]);
    assert_eq!(
        without_id(&run.state().calls[0]),
        golden("rule-bitdefender-detection-1.0.update.api.json")
    );
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.failure, None);
}

/// What a block stopped setting is sent empty, not left out, so
/// `updateCustomRule` cannot keep the tenant's: no `tags`, no `targets`, no
/// `filters`.
#[test]
fn an_update_sends_what_the_block_no_longer_sets_empty() {
    let run = Run::new();
    run.state()
        .rules
        .insert(FIRST_ID.to_owned(), json!({"name": "old", "tags": ["old"]}));
    let mut bare = update(FIRST_ID);
    bare.compiled.tags.clear();
    bare.compiled.targets = None;
    bare.compiled.settings.shift_remove("filters");
    run.deploy(&bare).unwrap();
    let params = &run.state().calls[0]["params"];
    assert_eq!(params["tags"], json!([]));
    assert_eq!(params["targets"], json!({}));
    assert_eq!(params["settings"]["filters"], json!([]));
}

#[test]
fn disablement_is_an_update_with_status_zero() {
    let run = Run::new();
    run.state()
        .rules
        .insert(FIRST_ID.to_owned(), json!({"name": "old"}));
    let disable = rule(
        Action::Update(FIRST_ID.to_owned()),
        StatusStrategy::Disablement,
    );
    let outcome = run.deploy(&disable).unwrap();
    assert_eq!(
        without_id(&run.state().calls[0]),
        golden("rule-bitdefender-detection-1.0.disable.api.json")
    );
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn deletion_deletes_and_forgets_even_a_rule_already_gone() {
    let run = Run::new();
    run.state()
        .rules
        .insert(FIRST_ID.to_owned(), json!({"name": "old"}));
    let delete = rule(Action::Delete(permit(FIRST_ID)), StatusStrategy::Deletion);
    let outcome = run.deploy(&delete).unwrap();
    assert_eq!(run.state().calls[0]["method"], "deleteCustomRule");
    assert_eq!(
        run.state().calls[0]["params"],
        json!({"ruleId": FIRST_ID, "type": 1})
    );
    assert_eq!(outcome.state, IdChange::Forget);
    assert!(!outcome.gone);
    // Deleted already: GravityZone's `-32002`, "the rule does not exist".
    let gone = run.deploy(&delete).unwrap();
    assert_eq!(gone.state, IdChange::Forget);
    assert_eq!(gone.failure, None);
    assert!(gone.gone);
}

#[test]
fn a_delete_refused_otherwise_fails_the_rule_and_keeps_its_id() {
    let run = Run::new();
    run.script(|body| answer(200, &error(&body["id"], -32000, "Server error", None)));
    let delete = rule(Action::Delete(permit(FIRST_ID)), StatusStrategy::Deletion);
    let outcome = run.deploy(&delete).unwrap();
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(code(&outcome), Some("bitdefender_request_failed"));
}

// --- the rule is gone ----------------------------------------------------------------

#[test]
fn an_api_error_that_echoes_the_key_is_quoted_without_it() {
    const KEY: &str = "gz-api-key-never-in-a-message";
    let run = Run::new();
    run.script(|body| {
        answer(
            200,
            &error(
                &body["id"],
                -32000,
                &format!("bad key {KEY}"),
                Some(&format!("details name {KEY}")),
            ),
        )
    });
    let delete = rule(Action::Delete(permit(FIRST_ID)), StatusStrategy::Deletion);
    let outcome = run
        .deploy_with_key(&delete, KEY, "", Duration::from_secs(5))
        .unwrap();
    let shown = format!("{:?}", outcome.failure);
    assert!(!shown.contains(KEY), "{shown}");
    assert!(
        shown.contains("bad key ***") && shown.contains("details name ***"),
        "{shown}"
    );
}

#[test]
fn an_update_of_a_rule_gone_creates_it_again() {
    let run = Run::new();
    let outcome = run.deploy(&update(GONE)).unwrap();
    assert_eq!(run.methods(), ["updateCustomRule", "createCustomRule"]);
    assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
    assert_eq!(events(&outcome), [("bitdefender_rule_recreated", true)]);
    assert_eq!(outcome.failure, None);
}

#[test]
fn disabling_a_rule_gone_forgets_it() {
    let run = Run::new();
    let disable = rule(Action::Update(GONE.to_owned()), StatusStrategy::Disablement);
    let outcome = run.deploy(&disable).unwrap();
    assert_eq!(run.methods(), ["updateCustomRule"]);
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(events(&outcome), [("bitdefender_rule_missing", true)]);
    assert_eq!(outcome.failure, None);
}

#[test]
fn a_rule_gone_is_not_created_again_when_state_cannot_take_it() {
    let run = Run::new();
    let mut lost = update(GONE);
    lost.recreate_refusal = Some("deployment state is ignored".to_owned());
    let outcome = run.deploy(&lost).unwrap();
    assert_eq!(run.methods(), ["updateCustomRule"]);
    assert_eq!(
        outcome.failure,
        Some(Failure::Refused("deployment state is ignored".to_owned()))
    );
    assert_eq!(outcome.state, IdChange::Keep);
}

// --- create answers ------------------------------------------------------------------

#[test]
fn a_create_answering_no_id_fails_the_rule() {
    let run = Run::new();
    run.script(|body| {
        answer(
            200,
            &json!({"jsonrpc": "2.0", "id": body["id"], "result": true}),
        )
    });
    let outcome = run.deploy(&create()).unwrap();
    assert_eq!(code(&outcome), Some("bitdefender_create_no_id"));
    let Some(Failure::Request { error, .. }) = &outcome.failure else {
        panic!("a failure");
    };
    assert!(
        error.contains("answered true, not a 24-hex rule id"),
        "{error}"
    );
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn a_name_conflict_is_not_adopted() {
    let run = Run::new();
    run.state().rules.insert(
        GONE.to_owned(),
        json!({"name": "Office application spawns encoded PowerShell"}),
    );
    let outcome = run.deploy(&create()).unwrap();
    assert_eq!(run.methods(), ["createCustomRule"]);
    assert_eq!(code(&outcome), Some("bitdefender_name_conflict"));
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn a_create_with_no_answer_is_retried_once() {
    let run = Run::new();
    run.script(|body| {
        answer(
            200,
            &json!({"jsonrpc": "2.0", "id": body["id"], "result": FIRST_ID}),
        )
        .set_delay(Duration::from_secs(2))
    });
    run.state().ids.pop_front();
    let outcome = run
        .deploy_on(&create(), "", Duration::from_millis(300))
        .unwrap();
    assert_eq!(run.methods(), ["createCustomRule", "createCustomRule"]);
    assert_eq!(outcome.state, IdChange::Record(NEXT_ID.to_owned()));
    assert_eq!(events(&outcome), [("bitdefender_create_retried", false)]);
    assert_eq!(outcome.failure, None);
}

#[test]
fn a_name_conflict_on_the_retry_is_unconfirmed() {
    let run = Run::new();
    let fake = run.fake.clone();
    run.script(move |body| {
        // The first create lands, and its answer is lost.
        fake.0
            .lock()
            .unwrap()
            .rules
            .insert(GONE.to_owned(), body["params"].clone());
        ResponseTemplate::new(200).set_delay(Duration::from_secs(2))
    });
    let outcome = run
        .deploy_on(&create(), "", Duration::from_millis(300))
        .unwrap();
    assert_eq!(run.methods(), ["createCustomRule", "createCustomRule"]);
    assert_eq!(code(&outcome), Some("bitdefender_create_unconfirmed"));
    let Some(Failure::Request { error, .. }) = &outcome.failure else {
        panic!("a failure");
    };
    assert!(error.ends_with("the retry found the name taken"), "{error}");
    assert_eq!(outcome.state, IdChange::Keep);
}

/// A create's answer is lost and its retry is refused: the first create may
/// still have landed, so the rule is unconfirmed (with the console-cleanup
/// advice) and keeps its `create_retried` warning, whatever refused the retry.
#[test]
fn a_refused_retry_is_unconfirmed_and_keeps_the_retried_warning() {
    let refusals: Vec<(Scripted, &str)> = vec![
        (
            Box::new(|body: &Value| {
                answer(200, &error(&body["id"], -32000, "Internal error", None))
            }),
            "the retry was refused",
        ),
        (
            Box::new(|_: &Value| ResponseTemplate::new(401)),
            "the retry was refused by the tenant",
        ),
        (
            Box::new(|_: &Value| answer(403, &json!({"message": "forbidden"}))),
            "the retry was refused by the tenant",
        ),
    ];
    for (refusal, said) in refusals {
        let run = Run::new();
        run.script(|_| ResponseTemplate::new(200).set_delay(Duration::from_secs(2)));
        run.state().script.push_back(refusal);
        let outcome = run
            .deploy_on(&create(), "", Duration::from_millis(300))
            .unwrap();
        assert_eq!(run.methods(), ["createCustomRule", "createCustomRule"]);
        assert_eq!(code(&outcome), Some("bitdefender_create_unconfirmed"));
        let Some(Failure::Request { error, detail, .. }) = &outcome.failure else {
            panic!("a failure");
        };
        assert!(error.contains("GravityZone console"), "{error}");
        assert!(error.ends_with(said), "{error}");
        assert!(detail.is_some(), "the refusal is kept as detail");
        assert_eq!(events(&outcome), [("bitdefender_create_retried", false)]);
        assert_eq!(outcome.state, IdChange::Keep);
    }
}

#[test]
fn two_creates_without_an_answer_fail_that_rule_only() {
    let run = Run::new();
    for _ in 0..2 {
        run.script(|_| ResponseTemplate::new(200).set_delay(Duration::from_secs(2)));
    }
    let outcome = run
        .deploy_on(&create(), "", Duration::from_millis(300))
        .unwrap();
    assert_eq!(run.methods(), ["createCustomRule", "createCustomRule"]);
    assert_eq!(code(&outcome), Some("bitdefender_create_unconfirmed"));
    // The tenant goes on to the next rule.
    let yara = RuleDeploy {
        compiled: compiled("rule-bitdefender-yara-1.0.yaml", StatusStrategy::Release),
        ..create()
    };
    let next = run.deploy(&yara).unwrap();
    assert_eq!(next.state, IdChange::Record(FIRST_ID.to_owned()));
}

// --- errors, rate limits, auth -------------------------------------------------------

#[test]
fn an_error_in_http_200_fails_the_rule() {
    let run = Run::new();
    run.script(|body| {
        answer(
            200,
            &error(&body["id"], -32000, "Server error", Some("boom")),
        )
    });
    let outcome = run.deploy(&create()).unwrap();
    assert_eq!(code(&outcome), Some("bitdefender_request_failed"));
    let Some(Failure::Request { error, .. }) = &outcome.failure else {
        panic!("a failure");
    };
    assert_eq!(error, "createCustomRule: error -32000: Server error (boom)");
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn an_answer_that_is_not_json_or_has_no_result_fails_the_rule() {
    let run = Run::new();
    run.script(|_| ResponseTemplate::new(502).set_body_string("<html>bad gateway</html>"));
    let outcome = run.deploy(&create()).unwrap();
    assert_eq!(code(&outcome), Some("bitdefender_request_failed"));
    run.script(|body| answer(200, &json!({"jsonrpc": "2.0", "id": body["id"]})));
    let outcome = run.deploy(&create()).unwrap();
    let Some(Failure::Request { error, .. }) = &outcome.failure else {
        panic!("a failure");
    };
    assert_eq!(error, "createCustomRule: the answer has no result");
    run.script(|_| answer(500, &json!({"jsonrpc": "2.0"})));
    let outcome = run.deploy(&create()).unwrap();
    let Some(Failure::Request { error, .. }) = &outcome.failure else {
        panic!("a failure");
    };
    assert_eq!(error, "createCustomRule: HTTP 500");
}

#[test]
fn a_kind_change_fails_the_update() {
    let run = Run::new();
    run.script(|body| {
        answer(
            200,
            &error(
                &body["id"],
                -32602,
                "Invalid params",
                Some("Rule type mismatch"),
            ),
        )
    });
    let outcome = run.deploy(&update(FIRST_ID)).unwrap();
    assert_eq!(code(&outcome), Some("bitdefender_kind_changed"));
    assert_eq!(outcome.state, IdChange::Keep);
}

#[test]
fn an_unauthorized_tenant_stops() {
    let answers: Vec<(Scripted, &str, &str)> = vec![
        (
            Box::new(|body: &Value| {
                answer(
                    200,
                    &error(&body["id"], -32001, "API Key is not allowed", None),
                )
            }),
            "bitdefender_tenant_unauthorized: tenant gravityzone-eu refused the API key: API Key \
             is not allowed",
            bitdefender::TENANT_UNAUTHORIZED,
        ),
        (
            Box::new(|_: &Value| ResponseTemplate::new(401)),
            "bitdefender_tenant_unauthorized: tenant gravityzone-eu refused the API key: HTTP 401",
            bitdefender::TENANT_UNAUTHORIZED,
        ),
        (
            Box::new(|_: &Value| answer(403, &json!({"message": "forbidden"}))),
            "bitdefender_tenant_unauthorized: tenant gravityzone-eu refused the API key: HTTP 403",
            bitdefender::TENANT_UNAUTHORIZED,
        ),
        (
            Box::new(|body: &Value| {
                answer(200, &error(&body["id"], -32601, "Method not found", None))
            }),
            "bitdefender_incidents_api_unavailable: tenant gravityzone-eu has no \
             createCustomRule (on-premises GravityZone has no Incidents API)",
            bitdefender::INCIDENTS_API_UNAVAILABLE,
        ),
    ];
    for (scripted, message, code) in answers {
        let run = Run::new();
        run.state().script.push_back(scripted);
        let error = run.deploy(&create()).unwrap_err();
        assert_eq!(error.to_string(), message);
        assert_eq!(error.code, Some(code));
        assert_eq!(
            run.methods().len(),
            1,
            "the tenant stops at the first refusal"
        );
    }
}

#[test]
fn an_unreachable_tenant_stops() {
    let run = Run::new();
    run.script(|_| ResponseTemplate::new(200).set_delay(Duration::from_secs(2)));
    let error = run
        .deploy_on(&update(FIRST_ID), "", Duration::from_millis(300))
        .unwrap_err();
    assert_eq!(error.code, Some(bitdefender::TENANT_UNREACHABLE));
    assert!(
        error
            .to_string()
            .starts_with("bitdefender_tenant_unreachable: "),
        "{error}"
    );
}

/// A tenant whose transport answers each request with the next failure of
/// a script, counting the requests it was given; every other tenant gets
/// the default transport, so the other tests of this file are unaffected.
#[derive(Debug, Default)]
struct ScriptedWire {
    failures: Mutex<VecDeque<opentide_connectors::transport::TransportFailure>>,
    sent: AtomicUsize,
}

impl opentide_connectors::transport::Transport for ScriptedWire {
    fn execute<'a>(
        &'a self,
        _request: opentide_connectors::transport::Request,
        _cancel: &'a CancellationToken,
    ) -> opentide_connectors::connector::BoxFuture<
        'a,
        Result<
            opentide_connectors::transport::Response,
            opentide_connectors::transport::TransportFailure,
        >,
    > {
        self.sent.fetch_add(1, Ordering::SeqCst);
        let next = self.failures.lock().unwrap().pop_front().unwrap();
        Box::pin(async move { Err(next) })
    }
}

/// The tenant whose transport is scripted.
const SCRIPTED: &str = "gravityzone-scripted";

struct ScriptedFactory(Arc<ScriptedWire>);

impl opentide_connectors::transport::TransportFactory for ScriptedFactory {
    fn make(
        &self,
        spec: &opentide_connectors::transport::TransportSpec<'_>,
    ) -> Result<
        Arc<dyn opentide_connectors::transport::Transport>,
        opentide_connectors::transport::SetupError,
    > {
        if spec.label.tenant == SCRIPTED {
            Ok(self.0.clone())
        } else {
            Ok(Arc::new(
                opentide_connectors::transport::ReqwestTransport::new(spec)?,
            ))
        }
    }
}

/// A create on the scripted tenant whose transport fails in turn as
/// `failures` says: its outcome, and how many requests reached the wire.
fn create_with(
    run: &Run,
    failures: Vec<opentide_connectors::transport::TransportFailure>,
) -> (Result<RuleOutcome, CodedError>, usize) {
    let scripted = Arc::new(ScriptedWire {
        failures: Mutex::new(failures.into()),
        sent: AtomicUsize::new(0),
    });
    let _installed =
        opentide_connectors::transport::install(Arc::new(ScriptedFactory(scripted.clone())));
    let setup: opentide_core::json::Object = toml::from_str(
        "ssl = false\nurl = \"https://gz.invalid/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n",
    )
    .unwrap();
    let env = Environment::from_pairs([("NO_PROXY", "*"), ("GRAVITYZONE_API_KEY", "key")]);
    let tenant = Tenant::from_setup(
        "bitdefender",
        SCRIPTED,
        &setup,
        &env,
        Mode::Required,
        &bitdefender::http_defaults(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let outcome = block_on(deploy_rule_with(cx, &create(), &run.pacer)).unwrap();
    (outcome, scripted.sent.load(Ordering::SeqCst))
}

/// A create that was never sent (its connection refused, or the tenant's
/// certificate refused) cannot have created anything: the tenant is
/// unreachable, not the create unconfirmed, and it is not sent again. A
/// create sent with no answer is retried once; when that retry cannot be
/// sent, the first may still have landed: unconfirmed, the tenant going on
/// (#1658, D6). One test: the scripted transport is the process's.
#[test]
fn an_unsent_create_fails_the_tenant_and_an_unsent_retry_is_unconfirmed() {
    use opentide_connectors::transport::TransportFailure;
    let run = Run::new();
    for first in [
        TransportFailure::Connect {
            reason: "tcp connect error: Connection refused".into(),
        },
        TransportFailure::CertificateRefused {
            reason: "invalid peer certificate: UnknownIssuer".into(),
        },
    ] {
        let (outcome, sent) = create_with(&run, vec![first.clone()]);
        let text = outcome.unwrap_err().to_string();
        assert!(
            text.starts_with(&format!(
                "bitdefender_tenant_unreachable: Cannot reach bitdefender tenant '{SCRIPTED}'"
            )),
            "{first:?}: {text}"
        );
        assert!(!text.contains("GravityZone console"), "{text}");
        assert_eq!(sent, 1, "{first:?}: not sent again");
    }
    let (outcome, sent) = create_with(
        &run,
        vec![
            TransportFailure::Timeout,
            TransportFailure::Connect {
                reason: "tcp connect error: Connection refused".into(),
            },
        ],
    );
    let outcome = outcome.unwrap();
    assert_eq!(sent, 2);
    assert_eq!(code(&outcome), Some("bitdefender_create_unconfirmed"));
    assert_eq!(
        events(&outcome),
        [("bitdefender_create_retried", false)],
        "the first create's retry is said"
    );
}

#[test]
fn a_rate_limit_waits_and_resends_the_same_request() {
    let limited: Vec<Scripted> = vec![
        Box::new(|_| ResponseTemplate::new(429).insert_header("Retry-After", "7")),
        Box::new(|body| {
            answer(429, &error(&body["id"], -32003, "Too many requests", None))
                .insert_header("Retry-After", "7")
        }),
        Box::new(|body| {
            answer(200, &error(&body["id"], -32003, "Too many requests", None))
                .insert_header("Retry-After", "7")
        }),
    ];
    for scripted in limited {
        let run = Run::new();
        run.state().script.push_back(scripted);
        let outcome = run.deploy(&create()).unwrap();
        assert_eq!(run.methods(), ["createCustomRule", "createCustomRule"]);
        let calls = run.state().calls.clone();
        assert_eq!(calls[0], calls[1], "the same request, id included");
        assert!(run.slept().contains(&Duration::from_secs(7)));
        assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
    }
}

#[test]
fn a_long_retry_after_is_waited_for_at_most_120_seconds() {
    // A deliberate difference from 0.28.0, which waited as long as asked
    // (CHANGELOG, [Unreleased]): every connector caps a Retry-After.
    let run = Run::new();
    run.script(|_| ResponseTemplate::new(429).insert_header("Retry-After", "3600"));
    run.script(|body| {
        answer(200, &error(&body["id"], -32003, "Too many requests", None))
            .insert_header("Retry-After", "86400")
    });
    let outcome = run.deploy(&create()).unwrap();
    assert_eq!(run.methods().len(), 3);
    assert_eq!(run.slept(), [Duration::from_secs(120); 2]);
    assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
}

#[test]
fn a_retry_after_date_is_honoured() {
    // RFC 9110 lets Retry-After name a date: the wait is until then.
    let when = jiff::Timestamp::now() + jiff::SignedDuration::from_secs(90);
    let date = jiff::fmt::rfc2822::DateTimePrinter::new()
        .timestamp_to_rfc9110_string(&when)
        .unwrap();
    let run = Run::new();
    run.script(move |body| {
        answer(200, &error(&body["id"], -32003, "Too many requests", None))
            .insert_header("Retry-After", date.as_str())
    });
    let outcome = run.deploy(&create()).unwrap();
    assert_eq!(run.methods(), ["createCustomRule", "createCustomRule"]);
    let slept = run.slept();
    assert_eq!(slept.len(), 1);
    assert!(
        (Duration::from_secs(80)..=Duration::from_secs(90)).contains(&slept[0]),
        "{slept:?}"
    );
    assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
}

#[test]
fn a_rate_limit_that_never_clears_fails() {
    let run = Run::new();
    for _ in 0..11 {
        run.script(|_| ResponseTemplate::new(429));
    }
    let outcome = run.deploy(&update(FIRST_ID)).unwrap();
    let Some(Failure::Request { error, .. }) = &outcome.failure else {
        panic!("a failure");
    };
    assert_eq!(
        error,
        "updateCustomRule: error -32003: still rate limited after 10 waits"
    );
    assert_eq!(run.methods().len(), 11);
    assert_eq!(run.slept(), vec![Duration::from_secs(60); 10]);
}

#[test]
fn creates_and_deletes_are_paced_five_per_minute_per_key() {
    let run = Run::new();
    for index in 0..6 {
        run.state()
            .rules
            .insert(format!("{index:024x}"), json!({"name": index}));
    }
    for index in 0..6 {
        let delete = rule(
            Action::Delete(permit(&format!("{index:024x}"))),
            StatusStrategy::Deletion,
        );
        assert_eq!(run.deploy(&delete).unwrap().state, IdChange::Forget);
    }
    assert_eq!(run.slept(), [Duration::from_secs(60)]);
    run.clock.slept.lock().unwrap().clear();
    run.state()
        .rules
        .insert(GONE.to_owned(), json!({"name": "kept"}));
    run.deploy(&update(GONE)).unwrap();
    assert!(run.slept().is_empty(), "an update is not paced");
    // Another tenant with another key has its own budget.
    for _ in 0..5 {
        let delete = rule(Action::Delete(permit(GONE)), StatusStrategy::Deletion);
        run.deploy_with_key(&delete, "other", "", Duration::from_secs(5))
            .unwrap();
    }
    assert!(run.slept().is_empty(), "another key has its own budget");
    let delete = rule(Action::Delete(permit(GONE)), StatusStrategy::Deletion);
    run.deploy_with_key(&delete, "other", "", Duration::from_secs(5))
        .unwrap();
    assert_eq!(run.slept(), [Duration::from_secs(60)]);
}

#[test]
fn personal_and_service_keys() {
    let run = Run::new();
    run.deploy(&create()).unwrap();
    let personal = run.state().headers[0].clone();
    // HTTP Basic with the key as the user name and no password: "key:".
    assert_eq!(personal["authorization"], "Basic a2V5Og==");
    assert!(!personal.contains_key("x-api-key"));
    assert_eq!(personal["content-type"], "application/json");
    run.deploy_on(
        &update(FIRST_ID),
        "key_type = \"service\"",
        Duration::from_secs(5),
    )
    .unwrap();
    let service = run.state().headers[1].clone();
    assert_eq!(service["x-api-key"], "key");
    assert!(!service.contains_key("authorization"));
}

#[test]
fn a_tenant_without_automatic_actions_warns() {
    let run = Run::new();
    let mut unsupported = create();
    unsupported.actions_unsupported = true;
    let outcome = run.deploy(&unsupported).unwrap();
    assert_eq!(
        events(&outcome),
        [("bitdefender_actions_unsupported", true)]
    );
}

#[test]
fn deploy_never_lists_rules() {
    let run = Run::new();
    run.deploy(&create()).unwrap();
    run.deploy(&update(FIRST_ID)).unwrap();
    run.deploy(&rule(
        Action::Delete(permit(FIRST_ID)),
        StatusStrategy::Deletion,
    ))
    .unwrap();
    assert!(
        !run.methods()
            .iter()
            .any(|method| method == "getCustomRulesList")
    );
}

#[test]
fn an_unset_api_key_variable_is_refused_before_any_call() {
    let run = Run::new();
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n",
        run.server.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("NO_PROXY", "*")]);
    let refused = Tenant::from_setup(
        "bitdefender",
        "gravityzone-eu",
        &setup,
        &env,
        Mode::Required,
        &bitdefender::http_defaults(),
    )
    .unwrap_err();
    assert!(refused.to_string().contains("GRAVITYZONE_API_KEY"));
    let tenant = Tenant::from_setup(
        "bitdefender",
        "gravityzone-eu",
        &setup,
        &env,
        Mode::Counting,
        &bitdefender::http_defaults(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let error = block_on(deploy_rule_with(cx, &create(), &run.pacer))
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code, None);
    assert!(
        matches!(*error.error, ConnectorError::MissingCredential { .. }),
        "{error}"
    );
    assert!(run.methods().is_empty());
}

#[test]
fn the_platform_deploys_from_create_params() {
    use opentide_connectors::Platform as _;
    use opentide_connectors::connector::{DeployRequest, Operation};
    let platform = bitdefender::Bitdefender::default();
    assert_eq!(platform.id(), "bitdefender");
    let deployer = platform.deployer().unwrap();
    assert!(platform.live_validator().is_none() && platform.query_runner().is_none());
    let run = Run::new();
    let body = golden("rule-bitdefender-detection-1.0.create.api.json");
    let (tenant, http) = run.tenant("", Duration::from_secs(5));
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new(
        String::new(),
        Operation::Create,
        serde_json::to_vec(&body).unwrap(),
    );
    let outcome = block_on(deployer.deploy(cx, &request)).unwrap().unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(without_id(&run.state().calls[0]), body);
    assert_eq!(
        outcome.events,
        [DeployEvent::new(bitdefender::RULE_CREATED).with_field("rule_id", FIRST_ID)]
    );
    // A rule failure keeps its own code: a rule of the name that carries no
    // marker of this rule is not adopted (the tenant is listed to know).
    run.state().rules.get_mut(FIRST_ID).unwrap()["tags"] = json!([]);
    let refused = block_on(deployer.deploy(cx, &request))
        .unwrap()
        .unwrap_err();
    assert_eq!(refused.scope, DeployScope::Rule);
    assert_eq!(refused.failure.code, bitdefender::NAME_CONFLICT);
    assert_eq!(
        run.methods(),
        ["createCustomRule", "createCustomRule", "getCustomRulesList"]
    );
    assert_eq!(refused.failure.field("tenant"), Some("gravityzone-eu"));
    // A delete takes no body.
    let deleted = block_on(deployer.deploy(cx, &DeployRequest::delete(FIRST_ID)))
        .unwrap()
        .unwrap();
    assert_eq!(deleted.remote_id, None);
    assert_eq!(
        deleted.events,
        [DeployEvent::new(bitdefender::RULE_DELETED)]
    );
    assert!(!deleted.gone());
    // Deleted already: GravityZone's "the rule does not exist" (`-32002`)
    // is gone, not a delete (#3849).
    let gone = block_on(deployer.deploy(cx, &DeployRequest::delete(FIRST_ID)))
        .unwrap()
        .unwrap();
    assert!(gone.gone());
    assert_eq!(
        gone.events,
        [DeployEvent::new(opentide_connectors::connector::RULE_GONE)
            .with_field("rule_id", FIRST_ID)]
    );
}

/// A rule the tenant lost, while deployment state cannot take a new id:
/// the refusal's code, and the warnings raised before it (the actions the
/// tenant cannot take, the rule to create again); a refused key fails the
/// tenant with its own code.
#[test]
fn the_platform_keeps_the_warnings_before_a_refusal_and_scopes_a_refused_key() {
    use opentide_connectors::connector::{DeployFailure, DeployRequest, Operation};
    let run = Run::new();
    let params = golden("rule-bitdefender-detection-1.0.create.api.json")["params"].clone();
    let body = serde_json::to_vec(&json!({"params": params, "actions_unsupported": true})).unwrap();
    let (tenant, http) = run.tenant("", Duration::from_secs(5));
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let refusal = DeployFailure::new("deployment_state_ignored", "deployment state is ignored");
    let request = DeployRequest::new(GONE, Operation::Update, body.clone())
        .marked(UUID, Vec::new())
        .refusing_recreate(refusal);
    let error = block_on(bitdefender::Bitdefender::default().deploy(cx, &request))
        .unwrap()
        .unwrap_err();
    // A run that cannot keep a new id neither looks the rule up nor creates it.
    assert_eq!(run.methods(), ["updateCustomRule"]);
    assert_eq!(error.failure.code, "deployment_state_ignored");
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(
        partial
            .warnings
            .iter()
            .map(|warning| warning.code.as_str())
            .collect::<Vec<_>>(),
        [bitdefender::ACTIONS_UNSUPPORTED]
    );
    let refusing = Run::new();
    refusing
        .state()
        .script
        .push_back(Box::new(|_: &Value| ResponseTemplate::new(401)));
    let (tenant, http) = refusing.tenant("", Duration::from_secs(5));
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new("", Operation::Create, body);
    let error = block_on(bitdefender::Bitdefender::default().deploy(cx, &request))
        .unwrap()
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, bitdefender::TENANT_UNAUTHORIZED);
}

/// An update that got no answer may have landed: the tenant's error names
/// the tenant unreachable, and the tenant's client counts the call as a
/// write the tenant may have taken, so `opentide deploy` keeps the rule
/// `failed` rather than `not attempted` (#1701).
#[test]
fn an_update_with_no_answer_counts_as_a_write_the_tenant_may_have_taken() {
    let run = Run::new();
    run.script(|_| ResponseTemplate::new(200).set_delay(Duration::from_secs(2)));
    let (tenant, http) = run.tenant("", Duration::from_millis(300));
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let outcome = block_on(deploy_rule_with(cx, &update(FIRST_ID), &run.pacer)).unwrap();
    assert_eq!(run.methods(), ["updateCustomRule"]);
    let Err(error) = outcome else {
        panic!("the tenant's error: {outcome:?}");
    };
    assert_eq!(error.code, Some(bitdefender::TENANT_UNREACHABLE));
    assert!(
        error
            .error
            .text()
            .starts_with("bitdefender_tenant_unreachable: "),
        "{error}"
    );
    assert_eq!((http.requests_sent(), http.writes_taken()), (1, 1));
}

// --- adoption by marker (#4228) --------------------------------------------------------

/// The fixture rule's UUID, which its `opentide:<uuid>` tag carries.
const UUID: &str = "00000000-0000-4000-8003-000000000051";
/// Another rule's UUID.
const OTHER_UUID: &str = "00000000-0000-4000-8003-000000000052";
/// The id of a rule on the tenant that carries a marker.
const HELD_ID: &str = "6372b7a3897aaa77ee021650";
/// The id of a second rule on the tenant that carries a marker.
const TWIN_ID: &str = "6372b7a3897aaa77ee021651";

/// The fixture rule's compiled create body, as `opentide deploy` sends it.
fn create_body() -> Vec<u8> {
    serde_json::to_vec(&golden("rule-bitdefender-detection-1.0.create.api.json")).unwrap()
}

impl Run {
    /// A rule on the tenant under *rule_id*, named *name*, tagged *tags*.
    fn hold(&self, rule_id: &str, name: &str, tags: &[String]) {
        self.state()
            .rules
            .insert(rule_id.to_owned(), json!({"name": name, "tags": tags}));
    }

    /// The fixture rule on the tenant under *rule_id*, by its name and its
    /// marker, listed with *subtype*.
    fn hold_kind(&self, rule_id: &str, subtype: &Value) {
        self.hold(rule_id, NAME, &[marker(UUID)]);
        self.state().rules.get_mut(rule_id).unwrap()["subtype"] = subtype.clone();
    }

    /// Every `updateCustomRule` the script does not answer is answered so.
    fn answer_updates(&self, answer: impl Fn(&Value) -> ResponseTemplate + Send + 'static) {
        self.state().updates = Some(Box::new(answer));
    }

    /// *request* deployed by *platform* (whose listings last its life), on
    /// the run's pacer.
    fn send(
        &self,
        platform: &bitdefender::Bitdefender,
        request: &opentide_connectors::connector::DeployRequest,
    ) -> Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    > {
        let (tenant, http) = self.tenant("", Duration::from_secs(5));
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        block_on(platform.deploy_with(cx, request, &self.pacer)).unwrap()
    }
}

fn marker(uuid: &str) -> String {
    format!("opentide:{uuid}")
}

/// An adoption of the fixture rule under *operation*.
fn adoption(
    operation: opentide_connectors::connector::Operation,
) -> opentide_connectors::connector::DeployRequest {
    use opentide_connectors::connector::{DeployRequest, Operation};
    if operation == Operation::Delete {
        DeployRequest::delete(UUID).adopting()
    } else {
        DeployRequest::new(UUID, operation, create_body()).adopting()
    }
}

fn adopted_event(rule_id: &str) -> DeployEvent {
    DeployEvent::new(bitdefender::RULE_ADOPTED).with_field("rule_id", rule_id)
}

#[test]
fn an_adoption_that_finds_no_marked_rule_creates_it() {
    use opentide_connectors::connector::Operation;
    let run = Run::new();
    // Rules that are not the fixture's: another rule's marker, a look-alike.
    run.hold(TWIN_ID, "Other", &[marker(OTHER_UUID)]);
    run.hold(
        HELD_ID,
        "Look-alike",
        &[format!("opentide: {UUID}"), UUID.to_owned()],
    );
    let outcome = run
        .send(
            &bitdefender::Bitdefender::default(),
            &adoption(Operation::Create),
        )
        .unwrap();
    assert_eq!(run.methods(), ["getCustomRulesList", "createCustomRule"]);
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(
        outcome.events,
        [DeployEvent::new(bitdefender::RULE_CREATED).with_field("rule_id", FIRST_ID)]
    );
}

#[test]
fn an_adoption_updates_the_one_marked_rule_and_records_its_id() {
    use opentide_connectors::connector::Operation;
    for (operation, status) in [(Operation::Create, 1), (Operation::Disable, 0)] {
        let run = Run::new();
        run.hold(
            HELD_ID,
            "Renamed on the console",
            &[format!("  {}  ", marker(UUID))],
        );
        let mut request = adoption(operation);
        if operation == Operation::Disable {
            let mut body = golden("rule-bitdefender-detection-1.0.create.api.json");
            body["params"]["settings"]["status"] = json!(0);
            request.body = serde_json::to_vec(&body).unwrap();
        }
        let outcome = run
            .send(&bitdefender::Bitdefender::default(), &request)
            .unwrap();
        assert_eq!(run.methods(), ["getCustomRulesList", "updateCustomRule"]);
        let sent = run.state().calls[1]["params"].clone();
        assert_eq!(sent["ruleId"], HELD_ID);
        assert_eq!(sent["settings"]["status"], status, "{operation:?}");
        assert_eq!(outcome.remote_id.as_deref(), Some(HELD_ID));
        assert_eq!(outcome.events, [adopted_event(HELD_ID)]);
        assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
    }
}

#[test]
fn an_adoption_deletes_the_one_marked_rule() {
    use opentide_connectors::connector::Operation;
    let run = Run::new();
    run.hold(HELD_ID, "Staged", &[marker(UUID)]);
    let outcome = run
        .send(
            &bitdefender::Bitdefender::default(),
            &adoption(Operation::Delete),
        )
        .unwrap();
    assert_eq!(run.methods(), ["getCustomRulesList", "deleteCustomRule"]);
    assert_eq!(run.state().calls[1]["params"]["ruleId"], HELD_ID);
    assert_eq!(outcome.remote_id, None);
    assert_eq!(
        outcome.events,
        [
            adopted_event(HELD_ID),
            DeployEvent::new(bitdefender::RULE_DELETED)
        ]
    );
    assert!(run.state().rules.is_empty());
}

#[test]
fn several_marked_rules_fail_the_rule_and_nothing_is_written() {
    use opentide_connectors::connector::Operation;
    for operation in [Operation::Create, Operation::Disable, Operation::Delete] {
        let run = Run::new();
        run.hold(HELD_ID, "One", &[marker(UUID)]);
        run.hold(TWIN_ID, "Two", &["x".to_owned(), marker(UUID)]);
        let error = run
            .send(&bitdefender::Bitdefender::default(), &adoption(operation))
            .unwrap_err();
        assert_eq!(run.methods(), ["getCustomRulesList"], "{operation:?}");
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, bitdefender::RULE_DUPLICATED);
        assert_eq!(
            error.failure.field("ids"),
            Some(format!("{HELD_ID},{TWIN_ID}").as_str())
        );
    }
}

#[test]
fn a_disable_or_delete_that_finds_none_is_the_missing_id() {
    use opentide_connectors::connector::Operation;
    for operation in [Operation::Disable, Operation::Delete] {
        let run = Run::new();
        run.hold(TWIN_ID, "Other", &[marker(OTHER_UUID)]);
        let error = run
            .send(&bitdefender::Bitdefender::default(), &adoption(operation))
            .unwrap_err();
        assert_eq!(run.methods(), ["getCustomRulesList"], "{operation:?}");
        assert_eq!(error.failure.code, "external_id_missing");
    }
}

#[test]
fn a_listing_that_fails_fails_the_rule_and_writes_nothing() {
    use opentide_connectors::connector::Operation;
    // A JSON-RPC refusal, then an answer that is not a listing: each is the
    // rule's lookup failure. A failed listing is not kept: the next rule
    // lists the tenant again, and creates when that listing holds no marker.
    let refused = Run::new();
    refused.script(|body| answer(200, &error(&body["id"], -32000, "Server error", None)));
    let platform = bitdefender::Bitdefender::default();
    let failed = refused
        .send(&platform, &adoption(Operation::Create))
        .unwrap_err();
    assert_eq!(failed.scope, DeployScope::Rule);
    assert_eq!(failed.failure.code, bitdefender::RULE_LOOKUP_FAILED);
    assert!(
        failed
            .failure
            .message
            .starts_with("the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the GravityZone rules of tenant \"gravityzone-eu\" could not be listed ("),
        "{}",
        failed.failure.message
    );
    assert!(
        failed
            .failure
            .message
            .ends_with("(getCustomRulesList: error -32000: Server error)"),
        "{}",
        failed.failure.message
    );
    assert_eq!(failed.failure.field("tenant"), Some("gravityzone-eu"));
    let again = refused
        .send(&platform, &adoption(Operation::Create))
        .unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(
        refused.methods(),
        [
            "getCustomRulesList",
            "getCustomRulesList",
            "createCustomRule"
        ]
    );

    let unreadable = Run::new();
    unreadable.script(|body| {
        answer(200, &json!({"jsonrpc": "2.0", "id": body["id"], "result": {"items": [{"id": HELD_ID, "name": "No tags"}], "pagesCount": 1}}))
    });
    let failed = unreadable
        .send(
            &bitdefender::Bitdefender::default(),
            &adoption(Operation::Create),
        )
        .unwrap_err();
    assert_eq!(failed.failure.code, bitdefender::RULE_LOOKUP_FAILED);
    assert_eq!(unreadable.methods(), ["getCustomRulesList"]);
}

#[test]
fn a_listing_the_key_is_refused_for_stops_the_tenant() {
    use opentide_connectors::connector::Operation;
    let run = Run::new();
    run.script(|_| ResponseTemplate::new(401));
    let error = run
        .send(
            &bitdefender::Bitdefender::default(),
            &adoption(Operation::Create),
        )
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, bitdefender::TENANT_UNAUTHORIZED);
    assert_eq!(run.methods(), ["getCustomRulesList"]);
}

#[test]
fn a_run_lists_each_tenant_once_for_its_adoptions() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    run.hold(HELD_ID, "Staged", &[marker(UUID)]);
    let platform = bitdefender::Bitdefender::default();
    let first = run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(HELD_ID));
    let mut other = golden("rule-bitdefender-detection-1.0.create.api.json");
    other["params"]["name"] = json!("Another rule");
    other["params"]["tags"] = json!([marker(OTHER_UUID)]);
    let other = DeployRequest::new(
        OTHER_UUID,
        Operation::Create,
        serde_json::to_vec(&other).unwrap(),
    )
    .adopting();
    let second = run.send(&platform, &other).unwrap();
    assert_eq!(second.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(
        run.methods(),
        ["getCustomRulesList", "updateCustomRule", "createCustomRule"]
    );
    // Another platform, as another run has, lists again.
    run.send(
        &bitdefender::Bitdefender::default(),
        &adoption(Operation::Create),
    )
    .unwrap();
    assert_eq!(run.methods()[3], "getCustomRulesList");
}

/// A rule this run created is in the run's listing from then on: a second
/// adoption of it, renamed meanwhile (so GravityZone's name check does not
/// catch it), updates it rather than creating it twice. A new run
/// (`Deployer::begin`) lists the tenant afresh.
#[test]
fn a_rule_created_in_the_run_is_found_by_its_marker_until_the_next_run() {
    use opentide_connectors::connector::{DeployRequest, Deployer, Operation};
    let run = Run::new();
    let platform = bitdefender::Bitdefender::default();
    let created = run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(created.remote_id.as_deref(), Some(FIRST_ID));
    let mut renamed = golden("rule-bitdefender-detection-1.0.create.api.json");
    renamed["params"]["name"] = json!("Renamed rule");
    let renamed = DeployRequest::new(
        UUID,
        Operation::Create,
        serde_json::to_vec(&renamed).unwrap(),
    )
    .adopting();
    let again = run.send(&platform, &renamed).unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(again.events, [adopted_event(FIRST_ID)]);
    assert_eq!(
        run.methods(),
        ["getCustomRulesList", "createCustomRule", "updateCustomRule"]
    );
    let (tenant, http) = run.tenant("", Duration::from_secs(5));
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    block_on(platform.begin(cx)).unwrap().unwrap();
    run.send(&platform, &renamed).unwrap();
    assert_eq!(
        run.methods()[3..],
        ["getCustomRulesList", "updateCustomRule"]
    );
}

/// A rule the run deleted leaves the run's listing (#4323): create X,
/// delete it by its id (as the SDK does, no UUID named), then adopt X again.
/// The adoption creates it again; it never addresses the deleted id.
#[test]
fn a_rule_deleted_in_the_run_is_not_found_by_its_marker_after() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    let platform = bitdefender::Bitdefender::default();
    run.send(&platform, &adoption(Operation::Create)).unwrap();
    run.send(&platform, &DeployRequest::delete(FIRST_ID))
        .unwrap();
    let again = run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_ne!(again.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(
        run.methods(),
        [
            "getCustomRulesList",
            "createCustomRule",
            "deleteCustomRule",
            "createCustomRule"
        ]
    );
}

/// A rule the run finds gone has the tenant listed again (#4323, #4724):
/// create X, the console loses it, a delete of it by its id finds it gone,
/// then adopt X again. The adoption creates it again; it never addresses the
/// gone id.
#[test]
fn a_rule_found_gone_in_the_run_is_not_found_by_its_marker_after() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    let platform = bitdefender::Bitdefender::default();
    run.send(&platform, &adoption(Operation::Create)).unwrap();
    run.state().rules.remove(FIRST_ID);
    let gone = run
        .send(&platform, &DeployRequest::delete(FIRST_ID))
        .unwrap();
    assert!(gone.gone());
    run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(
        run.methods(),
        [
            "getCustomRulesList",
            "createCustomRule",
            "deleteCustomRule",
            "getCustomRulesList",
            "createCustomRule"
        ]
    );
}

/// So does the rule a create refused for its name found by its marker, gone
/// when it was updated (#4305): a later adoption in the run lists the
/// console again and creates the rule; it never addresses the gone id.
#[test]
fn a_rule_gone_on_a_name_conflict_is_not_found_by_its_marker_after() {
    use opentide_connectors::connector::Operation;
    let run = Run::new();
    run.hold(HELD_ID, NAME, &[marker(UUID)]);
    run.answer_updates(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    let platform = bitdefender::Bitdefender::default();
    let failed = run.send(&platform, &named_create()).unwrap_err();
    assert_eq!(failed.failure.code, bitdefender::REQUEST_FAILED);
    run.state().rules.remove(HELD_ID);
    let created = run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(created.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(
        run.methods(),
        [
            "createCustomRule",
            "getCustomRulesList",
            "updateCustomRule",
            "getCustomRulesList",
            "createCustomRule"
        ]
    );
}

/// An adoption whose rule id is not a UUID names no marker: it fails the
/// lookup and writes nothing, never a create.
#[test]
fn an_adoption_that_names_no_uuid_fails_the_lookup() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    let request = DeployRequest::new("not-a-uuid", Operation::Create, create_body()).adopting();
    let error = run
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, bitdefender::RULE_LOOKUP_FAILED);
    assert_eq!(
        error.failure.message,
        "the lookup of rule not-a-uuid by its opentide marker failed, so nothing was written: \
         \"not-a-uuid\" is not a UUID, so no marker can name it"
    );
    assert_eq!(run.methods(), Vec::<String>::new());
}

#[test]
fn rules_deployed_at_once_on_one_tenant_share_one_listing() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    run.hold(HELD_ID, "Staged", &[marker(UUID)]);
    let platform = bitdefender::Bitdefender::default();
    let first = adoption(Operation::Create);
    let mut other = golden("rule-bitdefender-detection-1.0.create.api.json");
    other["params"]["name"] = json!("Another rule");
    other["params"]["tags"] = json!([marker(OTHER_UUID)]);
    let other = DeployRequest::new(
        OTHER_UUID,
        Operation::Create,
        serde_json::to_vec(&other).unwrap(),
    )
    .adopting();
    let (tenant, http) = run.tenant("", Duration::from_secs(5));
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    // Both lookups start before either listing ends: the second waits on the
    // first's listing rather than making its own.
    let (first, second) = block_on(async {
        tokio::join!(
            platform.deploy_with(cx, &first, &run.pacer),
            platform.deploy_with(cx, &other, &run.pacer)
        )
    })
    .unwrap();
    assert_eq!(first.unwrap().remote_id.as_deref(), Some(HELD_ID));
    assert_eq!(second.unwrap().remote_id.as_deref(), Some(FIRST_ID));
    let methods = run.methods();
    assert_eq!(
        methods
            .iter()
            .filter(|method| *method == "getCustomRulesList")
            .count(),
        1,
        "{methods:?}"
    );
}

#[test]
fn a_create_refused_for_its_name_adopts_the_rule_that_carries_the_marker() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let name = "Office application spawns encoded PowerShell";
    let platform = bitdefender::Bitdefender::default();
    let run = Run::new();
    // A listing the run already holds, from before the rule appeared, is
    // read again. Another rule's: one the run itself created with this marker
    // would still count, and make two.
    let primed = DeployRequest::new(OTHER_UUID, Operation::Create, create_body()).adopting();
    run.send(&platform, &primed).unwrap();
    run.state().rules.clear();
    run.hold(HELD_ID, name, &[marker(UUID)]);
    let request = DeployRequest::new("", Operation::Create, create_body());
    let outcome = run.send(&platform, &request).unwrap();
    assert_eq!(
        run.methods()[2..],
        ["createCustomRule", "getCustomRulesList", "updateCustomRule"]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(HELD_ID));
    assert_eq!(outcome.events, [adopted_event(HELD_ID)]);

    // A rule of that name without the marker is not adopted.
    let other = Run::new();
    other.hold(HELD_ID, name, &[marker(OTHER_UUID)]);
    let error = other
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(other.methods(), ["createCustomRule", "getCustomRulesList"]);
    assert_eq!(error.failure.code, bitdefender::NAME_CONFLICT);
    assert!(
        error
            .failure
            .message
            .contains("carries no opentide marker of this rule"),
        "{}",
        error.failure.message
    );

    // Nor one that carries it but is bound to another rule.
    let bound = Run::new();
    bound.hold(HELD_ID, name, &[marker(UUID)]);
    let request = DeployRequest::new("", Operation::Create, create_body())
        .marked(UUID, vec![HELD_ID.to_owned()]);
    let error = bound
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(bound.methods(), ["createCustomRule", "getCustomRulesList"]);
    assert_eq!(error.failure.code, bitdefender::NAME_CONFLICT);
}

#[test]
fn a_retry_refused_for_its_name_adopts_the_first_create() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    // The first create lands but its answer is lost.
    let fake = run.fake.clone();
    run.script(move |body| {
        fake.0
            .lock()
            .unwrap()
            .rules
            .insert(FIRST_ID.to_owned(), body["params"].clone());
        ResponseTemplate::new(200).set_delay(Duration::from_secs(2))
    });
    let (tenant, http) = run.tenant("", Duration::from_millis(300));
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new("", Operation::Create, create_body());
    let outcome =
        block_on(bitdefender::Bitdefender::default().deploy_with(cx, &request, &run.pacer))
            .unwrap()
            .unwrap();
    assert_eq!(
        run.methods(),
        [
            "createCustomRule",
            "createCustomRule",
            "getCustomRulesList",
            "updateCustomRule"
        ]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(outcome.events, [adopted_event(FIRST_ID)]);
    assert_eq!(
        outcome
            .warnings
            .iter()
            .map(|warning| warning.code.as_str())
            .collect::<Vec<_>>(),
        [bitdefender::CREATE_RETRIED]
    );
}

/// The fixture rule's GravityZone name.
const NAME: &str = "Office application spawns encoded PowerShell";

/// A create the console refuses for its name, of a request with no lookup
/// first (an SDK caller's), so that the marker is read on the conflict.
fn named_create() -> opentide_connectors::connector::DeployRequest {
    use opentide_connectors::connector::{DeployRequest, Operation};
    DeployRequest::new("", Operation::Create, create_body())
}

/// The create body with *subtype* as its kind.
fn body_of_kind(subtype: i64) -> Vec<u8> {
    let mut body = golden("rule-bitdefender-detection-1.0.create.api.json");
    body["params"]["subtype"] = json!(subtype);
    serde_json::to_vec(&body).unwrap()
}

/// What a failed adoption of *rule_id* did: its id, the adoption's event and
/// the *warnings* before it.
fn adopted_partial(
    rule_id: &str,
    operation: opentide_connectors::connector::Operation,
    warnings: Vec<DeployWarning>,
) -> DeployOutcome {
    let mut partial =
        DeployOutcome::new(Some(rule_id.to_owned()), operation).with_warnings(warnings);
    partial.events = vec![adopted_event(rule_id)];
    partial
}

/// The change deployment state takes from *error*, as `opentide deploy`
/// settles it, with *stored* the id it held.
fn state_after(error: DeployError, stored: Option<&str>) -> StateChange {
    let plan = Plan {
        stored,
        keeps: keeps(PlatformId::Bitdefender),
        refusal: None,
        absent_on_not_found: false,
    };
    match settle(Err(error), &plan) {
        Settled::RuleFailed { state, .. } | Settled::TenantFailed { state, .. } => state,
        other => panic!("{other:?}"),
    }
}

fn recorded(rule_id: &str) -> StateChange {
    StateChange::Record(RemoteId::Text(rule_id.to_owned()))
}

/// #4323: an adoption on a name conflict whose update then fails, for the
/// rule or for the tenant, keeps the id it found and its adoption event, as
/// the seam does, so the next run updates the rule by that id. A rule that is
/// gone when it is updated is not recorded.
#[test]
fn a_name_conflict_adoption_that_fails_keeps_the_adopted_id() {
    use opentide_connectors::connector::Operation;
    type Case = (fn(&Value) -> ResponseTemplate, DeployScope, &'static str);
    let refused: [Case; 3] = [
        (
            |body| answer(200, &error(&body["id"], -32000, "server error", None)),
            DeployScope::Rule,
            bitdefender::REQUEST_FAILED,
        ),
        (
            |body| {
                let details = Some("Rule type mismatch");
                answer(200, &error(&body["id"], -32602, "Invalid params", details))
            },
            DeployScope::Rule,
            bitdefender::KIND_CHANGED,
        ),
        (
            |body| answer(401, &error(&body["id"], -32001, "Unauthorized", None)),
            DeployScope::Tenant,
            bitdefender::TENANT_UNAUTHORIZED,
        ),
    ];
    for (update_answer, scope, code) in refused {
        let run = Run::new();
        run.hold(HELD_ID, NAME, &[marker(UUID)]);
        run.answer_updates(update_answer);
        let failed = run
            .send(&bitdefender::Bitdefender::default(), &named_create())
            .unwrap_err();
        assert_eq!(
            run.methods(),
            ["createCustomRule", "getCustomRulesList", "updateCustomRule"],
            "{code}"
        );
        assert_eq!((failed.scope, failed.failure.code), (scope, code));
        assert_eq!(
            failed.partial.as_deref(),
            Some(&adopted_partial(HELD_ID, Operation::Update, Vec::new())),
            "{code}"
        );
        assert_eq!(state_after(failed, None), recorded(HELD_ID), "{code}");
    }

    let gone = Run::new();
    gone.hold(HELD_ID, NAME, &[marker(UUID)]);
    gone.answer_updates(|body| {
        answer(200, &error(&body["id"], -32002, "Resource not found", None))
    });
    let failed = gone
        .send(&bitdefender::Bitdefender::default(), &named_create())
        .unwrap_err();
    assert_eq!(
        gone.methods(),
        ["createCustomRule", "getCustomRulesList", "updateCustomRule"]
    );
    assert_eq!(failed.failure.code, bitdefender::REQUEST_FAILED);
    assert_eq!(
        failed.failure.message,
        format!(
            "GravityZone rule {HELD_ID}, which carries the rule's opentide marker, was gone when \
             it was updated; deploy again"
        )
    );
    assert_eq!(failed.partial, None);
    assert_eq!(state_after(failed, None), StateChange::None);
}

/// #4323: the same after a create that got no answer, whose rule the retry's
/// name conflict finds: the retry's warning comes before the failure, for the
/// rule's failure and for the tenant's.
#[test]
fn an_unconfirmed_create_adopted_that_fails_keeps_the_adopted_id() {
    use opentide_connectors::connector::Operation;
    for status in [200, 401] {
        let run = Run::new();
        let fake = run.fake.clone();
        run.script(move |body| {
            fake.0
                .lock()
                .unwrap()
                .rules
                .insert(FIRST_ID.to_owned(), body["params"].clone());
            ResponseTemplate::new(200).set_delay(Duration::from_secs(2))
        });
        run.answer_updates(move |body| {
            answer(status, &error(&body["id"], -32000, "server error", None))
        });
        let (tenant, http) = run.tenant("", Duration::from_millis(300));
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let request = named_create();
        let failed =
            block_on(bitdefender::Bitdefender::default().deploy_with(cx, &request, &run.pacer))
                .unwrap()
                .unwrap_err();
        assert_eq!(
            run.methods(),
            [
                "createCustomRule",
                "createCustomRule",
                "getCustomRulesList",
                "updateCustomRule"
            ]
        );
        let partial = failed.partial.as_deref().unwrap();
        assert_eq!(partial.warnings.len(), 1, "{status}");
        assert_eq!(partial.warnings[0].code, bitdefender::CREATE_RETRIED);
        assert!(!partial.warnings[0].raised);
        assert_eq!(
            partial,
            &adopted_partial(FIRST_ID, Operation::Update, partial.warnings.clone())
        );
        assert_eq!(state_after(failed, None), recorded(FIRST_ID), "{status}");
    }
}

/// The key refused for the listing that would settle an unconfirmed create
/// stops the tenant, and the user is still told that a create was sent twice.
#[test]
fn a_listing_refused_after_an_unconfirmed_create_keeps_the_retried_warning() {
    let run = Run::new();
    run.script(|_| ResponseTemplate::new(200).set_delay(Duration::from_secs(2)));
    run.script(|body| {
        let details = Some("The rule name already exists");
        answer(200, &error(&body["id"], -32602, "Invalid params", details))
    });
    run.script(|_| ResponseTemplate::new(401));
    let (tenant, http) = run.tenant("", Duration::from_millis(300));
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = named_create();
    let failed =
        block_on(bitdefender::Bitdefender::default().deploy_with(cx, &request, &run.pacer))
            .unwrap()
            .unwrap_err();
    assert_eq!(
        run.methods(),
        ["createCustomRule", "createCustomRule", "getCustomRulesList"]
    );
    assert_eq!(
        (failed.scope, failed.failure.code),
        (DeployScope::Tenant, bitdefender::TENANT_UNAUTHORIZED)
    );
    let partial = failed.partial.as_deref().unwrap();
    assert_eq!(partial.warnings.len(), 1);
    assert_eq!(partial.warnings[0].code, bitdefender::CREATE_RETRIED);
    assert_eq!(
        (partial.remote_id.as_deref(), partial.events.len()),
        (None, 0)
    );
    assert_eq!(state_after(failed, None), StateChange::None);
}

/// #4323: a recorded rule gone, a lookup that finds none, then a name conflict
/// whose rule is adopted and refuses the update: nothing was created again,
/// so no `bitdefender_rule_recreated`, and the adopted id replaces the stale
/// one.
#[test]
fn a_lost_rule_adopted_on_a_name_conflict_that_fails_replaces_the_stale_id() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    run.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    run.script(|body| {
        answer(
            200,
            &json!({"jsonrpc": "2.0", "id": body["id"], "result": {
                "items": [], "pagesCount": 1,
            }}),
        )
    });
    run.hold(HELD_ID, NAME, &[marker(UUID)]);
    run.answer_updates(|body| answer(200, &error(&body["id"], -32000, "server error", None)));
    let request =
        DeployRequest::new(GONE, Operation::Update, create_body()).marked(UUID, Vec::new());
    let failed = run
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(
        run.methods(),
        [
            "updateCustomRule",
            "getCustomRulesList",
            "createCustomRule",
            "getCustomRulesList",
            "updateCustomRule"
        ]
    );
    assert_eq!(
        failed.partial.as_deref(),
        Some(&adopted_partial(HELD_ID, Operation::Update, Vec::new()))
    );
    assert_eq!(state_after(failed, Some(GONE)), recorded(HELD_ID));
}

/// #4323: a rule found by its marker that the listing says is of the other
/// kind is refused before any write, whichever way it was found: the lookup,
/// a recorded rule that is gone, or a name conflict. Its id is recorded, as
/// for any failure after the lookup.
#[test]
fn an_adopted_rule_of_the_other_kind_is_refused_without_a_write() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let adopting = |operation, body| DeployRequest::new(UUID, operation, body).adopting();
    let cases: [(i64, DeployRequest, Option<&str>, &[&str]); 5] = [
        (
            1,
            adopting(Operation::Create, body_of_kind(0)),
            None,
            &["getCustomRulesList"],
        ),
        (
            0,
            adopting(Operation::Create, body_of_kind(1)),
            None,
            &["getCustomRulesList"],
        ),
        (
            1,
            adopting(Operation::Disable, body_of_kind(0)),
            None,
            &["getCustomRulesList"],
        ),
        (
            1,
            DeployRequest::new(GONE, Operation::Update, body_of_kind(0)).marked(UUID, Vec::new()),
            Some(GONE),
            &["updateCustomRule", "getCustomRulesList"],
        ),
        (
            0,
            DeployRequest::new("", Operation::Create, body_of_kind(1)),
            None,
            &["createCustomRule", "getCustomRulesList"],
        ),
    ];
    for (held, request, stored, methods) in cases {
        let run = Run::new();
        run.hold_kind(HELD_ID, &json!(held));
        let before = run.state().rules.clone();
        // A rule that was found was not created (#4838).
        let applied = match request.operation {
            Operation::Create => Operation::Update,
            other => other,
        };
        let failed = run
            .send(&bitdefender::Bitdefender::default(), &request)
            .unwrap_err();
        assert_eq!(run.methods(), methods);
        assert_eq!(run.state().rules, before);
        assert_eq!(failed.scope, DeployScope::Rule);
        assert_eq!(failed.failure.code, bitdefender::KIND_CHANGED);
        assert_eq!(
            failed.failure.message,
            format!(
                "GravityZone rule {HELD_ID} is of another kind; changing the kind means DELETION, \
                 then a new deploy"
            )
        );
        let (theirs, ours) = if held == 1 {
            ("yara", "detection")
        } else {
            ("detection", "yara")
        };
        assert_eq!(
            failed.failure.field("detail"),
            Some(
                format!(
                    "getCustomRulesList lists it as a {theirs} rule and the block is a {ours} \
                     one; no update was sent"
                )
                .as_str()
            )
        );
        assert_eq!(
            failed.partial.as_deref(),
            Some(&adopted_partial(HELD_ID, applied, Vec::new()))
        );
        assert_eq!(state_after(failed, stored), recorded(HELD_ID));
    }
}

/// A deletion has no kind to compare: a rule of either kind is deleted.
#[test]
fn an_adopted_rule_of_either_kind_is_deleted() {
    use opentide_connectors::connector::Operation;
    for held in [0, 1] {
        let run = Run::new();
        run.hold_kind(HELD_ID, &json!(held));
        run.send(
            &bitdefender::Bitdefender::default(),
            &adoption(Operation::Delete),
        )
        .unwrap();
        assert_eq!(run.methods(), ["getCustomRulesList", "deleteCustomRule"]);
        assert!(run.state().rules.is_empty());
    }
}

/// A rule of the block's own kind, or whose listed `subtype` is absent or
/// names no kind, is updated; GravityZone's refusal of the write still says
/// the kind changed.
#[test]
fn an_adopted_rule_of_the_same_or_an_unknown_kind_is_updated() {
    use opentide_connectors::connector::Operation;
    for held in [json!(0), json!(2), json!("1"), Value::Null] {
        let run = Run::new();
        run.hold_kind(HELD_ID, &held);
        let outcome = run
            .send(
                &bitdefender::Bitdefender::default(),
                &adoption(Operation::Create),
            )
            .unwrap();
        assert_eq!(
            run.methods(),
            ["getCustomRulesList", "updateCustomRule"],
            "{held}"
        );
        assert_eq!(outcome.remote_id.as_deref(), Some(HELD_ID), "{held}");
        assert_eq!(outcome.events, [adopted_event(HELD_ID)], "{held}");
    }

    // No `subtype` at all.
    let run = Run::new();
    run.hold(HELD_ID, NAME, &[marker(UUID)]);
    run.answer_updates(|body| {
        let details = Some("Rule type mismatch");
        answer(200, &error(&body["id"], -32602, "Invalid params", details))
    });
    let failed = run
        .send(
            &bitdefender::Bitdefender::default(),
            &adoption(Operation::Create),
        )
        .unwrap_err();
    assert_eq!(run.methods(), ["getCustomRulesList", "updateCustomRule"]);
    assert_eq!(failed.failure.code, bitdefender::KIND_CHANGED);
    assert_eq!(
        failed.partial.as_deref(),
        Some(&adopted_partial(HELD_ID, Operation::Update, Vec::new()))
    );
}

/// The kind of a rule the run created is known without listing the tenant
/// again; a rule updated by its recorded id is not looked up, so its kind is
/// GravityZone's to refuse.
#[test]
fn a_rule_created_in_the_run_keeps_its_kind_and_a_recorded_one_is_sent() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    let platform = bitdefender::Bitdefender::default();
    run.send(&platform, &adoption(Operation::Create)).unwrap();
    let yara = DeployRequest::new(UUID, Operation::Create, body_of_kind(1)).adopting();
    let failed = run.send(&platform, &yara).unwrap_err();
    assert_eq!(failed.failure.code, bitdefender::KIND_CHANGED);
    assert_eq!(run.methods(), ["getCustomRulesList", "createCustomRule"]);
    let by_id =
        DeployRequest::new(FIRST_ID, Operation::Update, body_of_kind(1)).marked(UUID, Vec::new());
    run.send(&platform, &by_id).unwrap();
    assert_eq!(run.methods()[2..], ["updateCustomRule"]);
}

/// A listing that names one rule twice (its pages moved) holds one rule: it
/// is adopted on a name conflict, never said duplicated.
#[test]
fn a_rule_listed_twice_is_adopted_once_on_a_name_conflict() {
    let run = Run::new();
    run.hold(HELD_ID, NAME, &[marker(UUID)]);
    run.script(|body| {
        let details = Some("A rule with this name already exists");
        answer(200, &error(&body["id"], -32602, "Invalid params", details))
    });
    run.script(|body| {
        let item = json!({"id": HELD_ID, "tags": [marker(UUID)]});
        answer(
            200,
            &json!({"jsonrpc": "2.0", "id": body["id"], "result": {
                "items": [item, item], "pagesCount": 1,
            }}),
        )
    });
    let outcome = run
        .send(&bitdefender::Bitdefender::default(), &named_create())
        .unwrap();
    assert_eq!(
        run.methods(),
        ["createCustomRule", "getCustomRulesList", "updateCustomRule"]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(HELD_ID));
}

#[test]
fn a_recorded_rule_gone_adopts_the_rule_that_carries_the_marker() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    run.hold(HELD_ID, "Staged again", &[marker(UUID)]);
    let request =
        DeployRequest::new(GONE, Operation::Update, create_body()).marked(UUID, Vec::new());
    let outcome = run
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap();
    assert_eq!(
        run.methods(),
        ["updateCustomRule", "getCustomRulesList", "updateCustomRule"]
    );
    assert_eq!(run.state().calls[2]["params"]["ruleId"], HELD_ID);
    assert_eq!(outcome.remote_id.as_deref(), Some(HELD_ID));
    assert_eq!(outcome.events, [adopted_event(HELD_ID)]);
    assert_eq!(outcome.warnings, []);
    // A rule found that is bound to another rule is not this rule's: created.
    let bound = Run::new();
    bound.hold(HELD_ID, "Staged again", &[marker(UUID)]);
    let request = DeployRequest::new(GONE, Operation::Update, create_body())
        .marked(UUID, vec![HELD_ID.to_owned()]);
    let outcome = bound
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap();
    assert_eq!(
        bound.methods(),
        ["updateCustomRule", "getCustomRulesList", "createCustomRule"]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
}

/// #4507: GravityZone answers -32002 for the recorded rule and still lists it,
/// marked or not: it is not known to be gone, so nothing is written beside it
/// and its id is kept.
#[test]
fn a_recorded_rule_not_found_that_is_still_listed_fails_the_lookup() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    for tags in [vec![marker(UUID)], Vec::new()] {
        let run = Run::new();
        run.hold(GONE, "Out of reach", &tags);
        run.hold(HELD_ID, "Staged again", &[marker(UUID)]);
        run.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
        let request =
            DeployRequest::new(GONE, Operation::Update, create_body()).marked(UUID, Vec::new());
        let failed = run
            .send(&bitdefender::Bitdefender::default(), &request)
            .unwrap_err();
        assert_eq!(run.methods(), ["updateCustomRule", "getCustomRulesList"]);
        assert_eq!(failed.failure.code, bitdefender::RULE_LOOKUP_FAILED);
        assert_eq!(failed.failure.field("rule_id"), Some(GONE));
        assert!(failed.partial.is_none());
    }
}

/// The same for a request whose marker is not a UUID: the listing is read for
/// the id whatever the marker (deployment-state, "Adoption").
#[test]
fn a_rule_whose_marker_is_not_a_uuid_is_gone_only_when_the_listing_lacks_it() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    run.hold(GONE, "Out of reach", &[]);
    run.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    let request =
        DeployRequest::new(GONE, Operation::Update, create_body()).marked("not-a-uuid", Vec::new());
    let failed = run
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(run.methods(), ["updateCustomRule", "getCustomRulesList"]);
    assert_eq!(failed.failure.code, bitdefender::RULE_LOOKUP_FAILED);
    assert!(failed.partial.is_none());
}

/// The rule such a request creates again is the one the rest of the run finds
/// by its marker, in place of the gone one.
#[test]
fn a_rule_created_again_unlooked_is_the_one_found_after() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    let platform = bitdefender::Bitdefender::default();
    run.hold(GONE, "Staged", &[marker(UUID)]);
    let found = run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(found.remote_id.as_deref(), Some(GONE));
    run.state().rules.remove(GONE);
    let by_id = DeployRequest::new(GONE, Operation::Update, create_body());
    let again = run.send(&platform, &by_id).unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(FIRST_ID));
    let found = run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(found.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(found.events[0], adopted_event(FIRST_ID));
}

/// A request that names no rule UUID (the SDK's): a recorded rule that is
/// gone is created again here, unlooked, as before the seam.
#[test]
fn a_recorded_rule_gone_without_a_named_uuid_is_created_again_unlooked() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    run.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    let request = DeployRequest::new(GONE, Operation::Update, create_body());
    let outcome = run
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap();
    assert_eq!(run.methods(), ["updateCustomRule", "createCustomRule"]);
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(
        outcome
            .warnings
            .iter()
            .map(|warning| warning.code.as_str())
            .collect::<Vec<_>>(),
        ["bitdefender_rule_recreated"]
    );
}

/// A disable whose recorded rule is gone, with no rule carrying the marker:
/// the spec's `bitdefender_rule_missing`, then nothing to disable, the seam's
/// `external_id_missing`.
#[test]
fn a_disabled_rule_gone_with_none_marked_is_missing() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let run = Run::new();
    let request =
        DeployRequest::new(GONE, Operation::Disable, create_body()).marked(UUID, Vec::new());
    let error = run
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(run.methods(), ["updateCustomRule", "getCustomRulesList"]);
    assert_eq!(error.failure.code, "external_id_missing");
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(
        partial
            .warnings
            .iter()
            .map(|warning| warning.code.as_str())
            .collect::<Vec<_>>(),
        ["bitdefender_rule_missing", "external_id_missing"]
    );
}

/// A recorded rule gone, a stale listing with no marker, and a create then
/// refused for its name: the rule that carries the marker is adopted. It is
/// not created again, so the outcome carries `bitdefender_rule_adopted`
/// alone, never `bitdefender_rule_recreated` beside it.
#[test]
fn a_lost_rule_adopted_on_a_name_conflict_is_not_said_recreated() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let request =
        DeployRequest::new(GONE, Operation::Update, create_body()).marked(UUID, Vec::new());
    let run = Run::new();
    run.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    run.script(|body| {
        answer(
            200,
            &json!({"jsonrpc": "2.0", "id": body["id"], "result": {
                "items": [], "pagesCount": 1,
            }}),
        )
    });
    run.hold(
        HELD_ID,
        "Office application spawns encoded PowerShell",
        &[marker(UUID)],
    );
    let outcome = run
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap();
    assert_eq!(
        run.methods(),
        [
            "updateCustomRule",
            "getCustomRulesList",
            "createCustomRule",
            "getCustomRulesList",
            "updateCustomRule"
        ]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(HELD_ID));
    assert_eq!(outcome.events, [adopted_event(HELD_ID)]);
    assert_eq!(outcome.warnings, []);
}

#[test]
fn a_recorded_rule_gone_with_none_or_several_marked() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    // None: created again.
    let request =
        DeployRequest::new(GONE, Operation::Update, create_body()).marked(UUID, Vec::new());
    let none = Run::new();
    none.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    none.script(|body| {
        answer(
            200,
            &json!({"jsonrpc": "2.0", "id": body["id"], "result": {
                "items": [],
                "pagesCount": 1,
            }}),
        )
    });
    let outcome = none
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap();
    assert_eq!(
        none.methods(),
        ["updateCustomRule", "getCustomRulesList", "createCustomRule"]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(
        outcome.events,
        [DeployEvent::new(bitdefender::RULE_CREATED).with_field("rule_id", FIRST_ID)]
    );
    // bitdefender-1.0's Errors row: created again, with the recreated warning.
    assert_eq!(
        outcome.warnings,
        [opentide_connectors::connector::DeployWarning::new(
            bitdefender::RULE_RECREATED,
            "the recorded rule no longer exists on the tenant; creating it again"
        )]
    );

    let several = Run::new();
    several.hold(HELD_ID, "One", &[marker(UUID)]);
    several.hold(TWIN_ID, "Two", &[marker(UUID)]);
    let failed = several
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(
        several.methods(),
        ["updateCustomRule", "getCustomRulesList"]
    );
    assert_eq!(failed.failure.code, bitdefender::RULE_DUPLICATED);
    assert_eq!(
        failed.failure.message,
        "2 GravityZone rules on this tenant carry the opentide marker of rule \
         00000000-0000-4000-8003-000000000051: 6372b7a3897aaa77ee021650, \
         6372b7a3897aaa77ee021651. Nothing was written. Delete all but one of them, or all of \
         them, and deploy again."
    );
    assert_eq!(
        failed.failure.field("ids"),
        Some(format!("{HELD_ID},{TWIN_ID}").as_str())
    );

    let failing = Run::new();
    failing.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    failing.script(|body| answer(200, &error(&body["id"], -32000, "Server error", None)));
    let failed = failing
        .send(&bitdefender::Bitdefender::default(), &request)
        .unwrap_err();
    assert_eq!(
        failing.methods(),
        ["updateCustomRule", "getCustomRulesList"]
    );
    assert_eq!(failed.failure.code, bitdefender::RULE_LOOKUP_FAILED);
}

// --- retire-staging's ownership check (#4231) ------------------------------------------

impl Run {
    /// *request*, a staging copy, retired by *platform* on the run's pacer.
    fn retire(
        &self,
        platform: &dyn opentide_connectors::connector::Deployer,
        request: &StagedDelete,
    ) -> Result<Retired, opentide_connectors::connector::DeployError> {
        let (tenant, http) = self.tenant("", Duration::from_secs(5));
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        block_on(platform.retire_staged(cx, request)).unwrap()
    }

    /// As [`Run::retire`], by Bitdefender on the run's own pacer.
    fn retire_bitdefender(
        &self,
        platform: &bitdefender::Bitdefender,
        request: &StagedDelete,
    ) -> Result<Retired, opentide_connectors::connector::DeployError> {
        let (tenant, http) = self.tenant("", Duration::from_secs(5));
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        block_on(platform.retire_staged_with(cx, request, &self.pacer)).unwrap()
    }
}

/// A copy carrying the rule's marker is deleted after one listing; one
/// carrying another rule's marker, or a near miss (another case, a
/// substring), is left and nothing is deleted; one the listing does not
/// hold is gone, with no delete sent.
#[test]
fn retire_deletes_a_staging_copy_only_when_it_carries_the_marker() {
    let run = Run::new();
    run.hold(HELD_ID, "staged", &[marker(UUID)]);
    run.hold(TWIN_ID, "another rule's", &[marker(OTHER_UUID)]);
    let platform = bitdefender::Bitdefender::default();
    let retired = run.retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID));
    assert_eq!(retired.unwrap(), Retired::Deleted);
    assert_eq!(run.methods(), ["getCustomRulesList", "deleteCustomRule"]);
    assert_eq!(
        run.state().calls[1]["params"],
        json!({"ruleId": HELD_ID, "type": 1})
    );
    assert!(!run.state().rules.contains_key(HELD_ID));

    // Another rule's marker: left, and the run's listing is not read again.
    let left = run.retire_bitdefender(&platform, &StagedDelete::new(TWIN_ID, UUID));
    let Ok(Retired::Left(reason)) = left else {
        panic!("left: {left:?}");
    };
    assert!(
        reason.contains(TWIN_ID) && reason.contains(UUID),
        "{reason}"
    );
    assert_eq!(run.methods(), ["getCustomRulesList", "deleteCustomRule"]);
    assert!(run.state().rules.contains_key(TWIN_ID));

    // A marker in another case, or inside a longer tag, is not the marker.
    const LETTERED: &str = "abcdef01-0000-4000-8003-00000000005a";
    for tags in [
        vec![marker(&LETTERED.to_uppercase())],
        vec![format!("x{}", marker(LETTERED))],
    ] {
        let run = Run::new();
        run.hold(HELD_ID, "near miss", &tags);
        let platform = bitdefender::Bitdefender::default();
        let left = run.retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, LETTERED));
        assert!(matches!(left, Ok(Retired::Left(_))), "{tags:?}: {left:?}");
        assert_eq!(run.methods(), ["getCustomRulesList"], "{tags:?}");
    }

    // Not on the tenant: gone, with no delete sent.
    let run = Run::new();
    let platform = bitdefender::Bitdefender::default();
    let gone = run.retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID));
    assert_eq!(gone.unwrap(), Retired::Gone);
    assert_eq!(run.methods(), ["getCustomRulesList"]);
}

/// A `displaced` copy, which the shard proved the rule's, is deleted with
/// no listing and whatever its tags; one already gone (`-32002`) is gone.
#[test]
fn retire_deletes_a_displaced_copy_without_the_marker_check() {
    let run = Run::new();
    run.hold(HELD_ID, "displaced", &[]);
    let platform = bitdefender::Bitdefender::default();
    let request = StagedDelete::displaced(HELD_ID, UUID);
    assert_eq!(
        run.retire_bitdefender(&platform, &request).unwrap(),
        Retired::Deleted
    );
    assert_eq!(run.methods(), ["deleteCustomRule"]);
    assert_eq!(
        run.retire_bitdefender(&platform, &request).unwrap(),
        Retired::Gone
    );
    assert_eq!(run.methods(), ["deleteCustomRule", "deleteCustomRule"]);
}

/// A listing that fails is the copy's failure (`bitdefender_rule_lookup_failed`),
/// never "not on the tenant": nothing is deleted. A delete the console
/// refuses is the copy's failure too.
#[test]
fn retire_fails_a_copy_it_cannot_check_or_delete() {
    let run = Run::new();
    run.hold(HELD_ID, "staged", &[marker(UUID)]);
    run.script(|body| answer(200, &error(&body["id"], -32000, "Server error", None)));
    let platform = bitdefender::Bitdefender::default();
    let request = StagedDelete::new(HELD_ID, UUID);
    let failed = run.retire_bitdefender(&platform, &request).unwrap_err();
    assert_eq!(failed.failure.code, bitdefender::RULE_LOOKUP_FAILED);
    assert_eq!(failed.scope, DeployScope::Rule);
    assert_eq!(run.methods(), ["getCustomRulesList"]);
    assert!(run.state().rules.contains_key(HELD_ID));

    // The failed listing was not kept: the next retire lists again.
    let retired = run.retire_bitdefender(&platform, &request);
    assert_eq!(retired.unwrap(), Retired::Deleted);
    assert_eq!(
        run.methods(),
        [
            "getCustomRulesList",
            "getCustomRulesList",
            "deleteCustomRule"
        ]
    );

    // A delete the console refuses.
    let run = Run::new();
    run.hold(HELD_ID, "displaced", &[]);
    run.script(|body| answer(200, &error(&body["id"], -32000, "Server error", None)));
    let refused = run
        .retire_bitdefender(&platform, &StagedDelete::displaced(HELD_ID, UUID))
        .unwrap_err();
    assert_eq!(refused.failure.code, bitdefender::REQUEST_FAILED);
    assert_eq!(refused.scope, DeployScope::Rule);
    assert_eq!(run.methods(), ["deleteCustomRule"]);
}

/// A copy retired, deleted or gone, leaves the run's listing: a later
/// adoption of the rule on the same connection creates it, never adopting
/// the copy retirement removed. Both paths: a marked copy, and a
/// `displaced` one deleted after the tenant was listed.
#[test]
fn a_retired_copy_is_never_adopted_later_in_the_run() {
    use opentide_connectors::connector::Operation;
    // A marked copy.
    let run = Run::new();
    run.hold(HELD_ID, "staged", &[marker(UUID)]);
    let platform = bitdefender::Bitdefender::default();
    let retired = run.retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID));
    assert_eq!(retired.unwrap(), Retired::Deleted);
    let outcome = run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(
        run.methods(),
        ["getCustomRulesList", "deleteCustomRule", "createCustomRule"]
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));

    // A `displaced` copy that carries the marker, retired once the tenant
    // was listed for another copy.
    let run = Run::new();
    run.hold(HELD_ID, "displaced", &[marker(UUID)]);
    run.hold(TWIN_ID, "another staged", &[marker(OTHER_UUID)]);
    let platform = bitdefender::Bitdefender::default();
    let twin = run.retire_bitdefender(&platform, &StagedDelete::new(TWIN_ID, OTHER_UUID));
    assert_eq!(twin.unwrap(), Retired::Deleted);
    let held = run.retire_bitdefender(&platform, &StagedDelete::displaced(HELD_ID, UUID));
    assert_eq!(held.unwrap(), Retired::Deleted);
    run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(
        run.methods(),
        [
            "getCustomRulesList",
            "deleteCustomRule",
            "deleteCustomRule",
            "createCustomRule"
        ]
    );

    // Already gone (`-32002`): the console is listed again (#4724).
    let run = Run::new();
    run.hold(HELD_ID, "staged", &[marker(UUID)]);
    run.hold(TWIN_ID, "another staged", &[marker(OTHER_UUID)]);
    let platform = bitdefender::Bitdefender::default();
    let twin = run.retire_bitdefender(&platform, &StagedDelete::new(TWIN_ID, OTHER_UUID));
    assert_eq!(twin.unwrap(), Retired::Deleted);
    run.script(|body| answer(200, &error(&body["id"], -32002, "Resource not found", None)));
    let gone = run.retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID));
    assert_eq!(gone.unwrap(), Retired::Gone);
    run.state().rules.remove(HELD_ID);
    run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(
        run.methods(),
        [
            "getCustomRulesList",
            "deleteCustomRule",
            "deleteCustomRule",
            "getCustomRulesList",
            "createCustomRule"
        ]
    );
}

/// A delete the tenant refuses for its key (`-32001`, HTTP 401) is the
/// tenant's failure, never a copy gone.
#[test]
fn retire_fails_the_tenant_that_refuses_the_delete() {
    let refusals: Vec<Scripted> = vec![
        Box::new(|body: &Value| {
            answer(
                200,
                &error(&body["id"], -32001, "API Key is not allowed", None),
            )
        }),
        Box::new(|_: &Value| ResponseTemplate::new(401)),
    ];
    for refusal in refusals {
        let run = Run::new();
        run.hold(HELD_ID, "displaced", &[]);
        run.state().script.push_back(refusal);
        let platform = bitdefender::Bitdefender::default();
        let failed = run
            .retire_bitdefender(&platform, &StagedDelete::displaced(HELD_ID, UUID))
            .unwrap_err();
        assert_eq!(failed.failure.code, bitdefender::TENANT_UNAUTHORIZED);
        assert_eq!(failed.scope, DeployScope::Tenant);
        assert!(run.state().rules.contains_key(HELD_ID));
    }
}

/// A listing that cannot show the copy is a lookup failure, with nothing
/// deleted: one answered `-32002`, and one shorter than the total the
/// console reports.
#[test]
fn retire_never_reads_an_incomplete_listing_as_no_copy() {
    let listings: Vec<Scripted> = vec![
        Box::new(|body: &Value| {
            answer(200, &error(&body["id"], -32002, "Resource not found", None))
        }),
        Box::new(|body: &Value| {
            answer(
                200,
                &json!({"jsonrpc": "2.0", "id": body["id"], "result": {
                    "items": [], "page": 1, "pagesCount": 1, "perPage": 100, "total": 1,
                }}),
            )
        }),
    ];
    for listing in listings {
        let run = Run::new();
        run.hold(HELD_ID, "staged", &[marker(UUID)]);
        run.state().script.push_back(listing);
        let platform = bitdefender::Bitdefender::default();
        let failed = run
            .retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID))
            .unwrap_err();
        assert_eq!(failed.failure.code, bitdefender::RULE_LOOKUP_FAILED);
        assert_eq!(run.methods(), ["getCustomRulesList"]);
        assert!(run.state().rules.contains_key(HELD_ID));
    }
}

/// A copy with no tags carries no marker: left. An id that is not a
/// GravityZone rule id is left with nothing sent; one padded with spaces
/// is read trimmed.
#[test]
fn retire_leaves_an_untagged_copy_and_an_id_it_cannot_name() {
    let run = Run::new();
    run.hold(HELD_ID, "untagged", &[]);
    let platform = bitdefender::Bitdefender::default();
    let left = run.retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID));
    assert!(matches!(left, Ok(Retired::Left(_))), "{left:?}");
    assert_eq!(run.methods(), ["getCustomRulesList"]);

    for id in [
        "",
        "not-a-rule",
        "6372b7a3897aaa77ee02165",
        "6372b7a3897aaa77ee0216500",
        "6372B7A3897AAA77EE021650",
        "6372b7a3897aaa77ee02165g",
    ] {
        let run = Run::new();
        let platform = bitdefender::Bitdefender::default();
        for request in [
            StagedDelete::new(id, UUID),
            StagedDelete::displaced(id, UUID),
        ] {
            let left = run.retire_bitdefender(&platform, &request);
            assert!(matches!(left, Ok(Retired::Left(_))), "{id:?}: {left:?}");
        }
        assert!(run.methods().is_empty(), "{id:?}");
    }

    // Exactly the id passed: a padded or upper-case form of a held id is
    // not trimmed or lower-cased into it (the caller checked the string it
    // passed, not that one), with or without the marker check.
    for id in [
        format!(" {HELD_ID}\n"),
        format!("{HELD_ID} "),
        HELD_ID.to_uppercase(),
    ] {
        let run = Run::new();
        run.hold(HELD_ID, "staged", &[marker(UUID)]);
        let platform = bitdefender::Bitdefender::default();
        for request in [
            StagedDelete::new(id.clone(), UUID),
            StagedDelete::displaced(id.clone(), UUID),
        ] {
            let left = run.retire_bitdefender(&platform, &request);
            assert!(matches!(left, Ok(Retired::Left(_))), "{id:?}: {left:?}");
        }
        assert!(run.methods().is_empty(), "{id:?}");
    }
}

/// A listing page with no `total` is read whole on `pagesCount` alone
/// (bitdefender-1.0 leaves the envelope unverified); an id the console lists
/// in upper case matches, and is forgotten, as the lower-case id it stores.
#[test]
fn retire_reads_a_listing_without_a_total_and_ids_in_any_case() {
    use opentide_connectors::connector::Operation;
    let run = Run::new();
    run.hold(HELD_ID, "staged", &[marker(UUID)]);
    run.script(|body| {
        answer(
            200,
            &json!({"jsonrpc": "2.0", "id": body["id"], "result": {
                "items": [{"id": HELD_ID.to_uppercase(), "name": "staged", "tags": [marker(UUID)]}],
                "pagesCount": 1,
            }}),
        )
    });
    let platform = bitdefender::Bitdefender::default();
    let retired = run.retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID));
    assert_eq!(retired.unwrap(), Retired::Deleted);
    run.send(&platform, &adoption(Operation::Create)).unwrap();
    assert_eq!(
        run.methods(),
        ["getCustomRulesList", "deleteCustomRule", "createCustomRule"]
    );
}

/// A listing the tenant refuses for its key (`-32001`) fails the tenant,
/// never reads as the copy gone: nothing is deleted.
#[test]
fn retire_fails_the_tenant_that_refuses_the_listing() {
    let run = Run::new();
    run.hold(HELD_ID, "staged", &[marker(UUID)]);
    run.script(|body| {
        answer(
            200,
            &error(&body["id"], -32001, "API Key is not allowed", None),
        )
    });
    let platform = bitdefender::Bitdefender::default();
    let failed = run
        .retire_bitdefender(&platform, &StagedDelete::new(HELD_ID, UUID))
        .unwrap_err();
    assert_eq!(failed.failure.code, bitdefender::TENANT_UNAUTHORIZED);
    assert_eq!(failed.scope, DeployScope::Tenant);
    assert_eq!(run.methods(), ["getCustomRulesList"]);
    assert!(run.state().rules.contains_key(HELD_ID));
}

/// A platform whose connector cannot yet make the ownership check sends
/// nothing and answers [`Retired::Unavailable`]: the caller keeps the entry
/// (deployment-state 1.27).
#[test]
fn a_platform_without_the_check_leaves_the_copy_and_sends_nothing() {
    struct NoCheck;
    impl opentide_connectors::connector::Deployer for NoCheck {
        fn deploy<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a opentide_connectors::connector::DeployRequest,
        ) -> opentide_connectors::connector::BoxFuture<
            'a,
            Result<
                opentide_connectors::connector::DeployOutcome,
                opentide_connectors::connector::DeployError,
            >,
        > {
            unreachable!("retire never deploys")
        }
    }
    let run = Run::new();
    run.hold(HELD_ID, "staged", &[marker(UUID)]);
    for request in [
        StagedDelete::new(HELD_ID, UUID),
        StagedDelete::displaced(HELD_ID, UUID),
    ] {
        assert_eq!(
            run.retire(&NoCheck, &request).unwrap(),
            Retired::Unavailable
        );
    }
    assert!(run.methods().is_empty());
}
