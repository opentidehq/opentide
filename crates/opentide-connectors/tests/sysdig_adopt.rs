//! Sysdig finds a rule with no binding by its marker tag before it creates it
//! (sysdig-1.1, Pull-request staging; #4228), on a stateful stand-in of the
//! tenant: `GET /api/secure/rules/groups?name=` lists the rules of the name
//! asked, and a candidate is named exactly, carries `opentide_uuid:<uuid>` as
//! a whole trimmed tag in exact case, is not Sysdig's own and no tuning.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::deploy::outcome::{Applied, Plan, StateChange, keeps};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use opentide_connectors::Platform as _;
use opentide_connectors::connector::{
    DeployError, DeployFailure, DeployOutcome, DeployRequest, DeployWarning, Operation,
    TenantContext,
};
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{self, PolicyIndex};
use opentide_schema::platforms::PlatformId;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");
const UUID: &str = "00000000-0000-4000-8003-0000000000aa";
const MARK: &str = "opentide_uuid:00000000-0000-4000-8003-0000000000aa";
const NAME: &str = "Rule R";

#[derive(Default)]
struct Held {
    rules: BTreeMap<i64, Value>,
    next_id: i64,
    policy_names: Vec<String>,
    /// An answer to every lookup by name, instead of the rules held.
    lookup: Option<(u16, String)>,
    /// The status a create is answered with, instead of `201`.
    create: Option<u16>,
    /// A rule held whose read answers `404` all the same.
    unread: Option<i64>,
    /// The policy updates taken before one is answered `400`.
    policy_fails_after: Option<u32>,
}

#[derive(Clone)]
struct Stand(Arc<Mutex<Held>>);

impl Stand {
    fn new() -> Self {
        Self(Arc::new(Mutex::new(Held {
            next_id: 500,
            ..Held::default()
        })))
    }

    /// Holds a custom rule *id* named *name* with *tags*.
    fn hold(&self, id: i64, name: &str, tags: &[&str], extra: Value) {
        let mut rule = json!({
            "id": id, "version": 1, "name": name, "origin": "Secure UI", "tags": tags,
            "description": "d",
            "details": {
                "ruleType": "FALCO", "append": false, "source": "syscall", "output": "old",
                "priority": "warning",
                "condition": {"condition": "proc.name = x", "components": []},
            },
        });
        merge(&mut rule, &extra);
        self.0.lock().unwrap().rules.insert(id, rule);
    }

    fn hold_tuning(&self, id: i64, name: &str, tags: &[&str]) {
        self.hold(id, name, tags, json!({"details": {"append": true}}));
    }

    fn arm(&self, arm: impl FnOnce(&mut Held)) {
        arm(&mut self.0.lock().unwrap());
    }

    fn policy_names(&self) -> Vec<String> {
        self.0.lock().unwrap().policy_names.clone()
    }

    fn rule(&self, id: i64) -> Option<Value> {
        self.0.lock().unwrap().rules.get(&id).cloned()
    }

    fn serve(&self) -> (tokio::runtime::Runtime, wiremock::MockServer) {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(
            wiremock::Mock::given(wiremock::matchers::any())
                .respond_with(self.clone())
                .mount(&server),
        );
        (rt, server)
    }
}

fn merge(into: &mut Value, from: &Value) {
    match (into, from) {
        (Value::Object(into), Value::Object(from)) => {
            for (key, value) in from {
                merge(into.entry(key.clone()).or_insert(Value::Null), value);
            }
        }
        (into, from) => *into = from.clone(),
    }
}

impl wiremock::Respond for Stand {
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        use wiremock::ResponseTemplate;
        let mut held = self.0.lock().unwrap();
        let path = request.url.path().to_owned();
        let body = || request.body_json::<Value>().unwrap();
        let id = path
            .strip_prefix("/api/secure/rules/")
            .and_then(|id| id.parse::<i64>().ok());
        let policy = |held: &Held| {
            json!({"id": 7, "name": "managed", "type": "falco", "version": 2,
                   "ruleNames": held.policy_names, "rules": []})
        };
        match (request.method.as_str(), path.as_str(), id) {
            ("GET", "/api/secure/rules/groups", _) => {
                if let Some((status, text)) = &held.lookup {
                    return ResponseTemplate::new(*status).set_body_string(text.clone());
                }
                let name = request
                    .url
                    .query_pairs()
                    .find(|(key, _)| key == "name")
                    .map(|(_, value)| value.into_owned())
                    .unwrap();
                let listed: Vec<&Value> = held
                    .rules
                    .values()
                    .filter(|rule| rule["name"] == name.as_str())
                    .collect();
                ResponseTemplate::new(200).set_body_json(listed)
            }
            ("POST", "/api/secure/rules", _) => {
                if let Some(status) = held.create {
                    return ResponseTemplate::new(status).set_body_string("boom");
                }
                let id = held.next_id;
                held.next_id += 1;
                let mut rule = body();
                rule["id"] = id.into();
                rule["version"] = 1.into();
                rule["origin"] = "Secure UI".into();
                held.rules.insert(id, rule);
                ResponseTemplate::new(201).set_body_json(json!({"id": id, "version": 1}))
            }
            ("GET", _, Some(id)) => held
                .rules
                .get(&id)
                .filter(|_| held.unread != Some(id))
                .map_or_else(
                    || ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#),
                    |rule| ResponseTemplate::new(200).set_body_json(rule),
                ),
            ("PUT", _, Some(id)) => {
                let mut rule = body();
                let version = held.rules[&id]["version"].as_i64().unwrap() + 1;
                rule["version"] = version.into();
                rule["origin"] = "Secure UI".into();
                held.rules.insert(id, rule.clone());
                ResponseTemplate::new(200).set_body_json(rule)
            }
            ("DELETE", _, Some(id)) => {
                let name = held.rules[&id]["name"].as_str().unwrap().to_owned();
                if held.policy_names.contains(&name) {
                    return ResponseTemplate::new(400)
                        .set_body_string(r#"{"message":"still being used by policies"}"#);
                }
                held.rules.remove(&id);
                ResponseTemplate::new(200)
            }
            ("GET", "/api/v2/policies", _) => {
                ResponseTemplate::new(200).set_body_json(vec![policy(&held)])
            }
            ("GET", "/api/v2/policies/7", _) => {
                ResponseTemplate::new(200).set_body_json(policy(&held))
            }
            ("PUT", "/api/v2/policies/7", _) => {
                match held.policy_fails_after {
                    Some(0) => {
                        held.policy_fails_after = None;
                        return ResponseTemplate::new(400).set_body_string("boom");
                    }
                    Some(left) => held.policy_fails_after = Some(left - 1),
                    None => {}
                }
                let sent = body();
                held.policy_names = sent["ruleNames"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|name| name.as_str().unwrap().to_owned())
                    .collect();
                let mut answer = policy(&held);
                answer["version"] = 3.into();
                ResponseTemplate::new(200).set_body_json(answer)
            }
            other => panic!("unexpected request {other:?}"),
        }
    }
}

/// The compiled body of rule *name*: a tuning when *append*.
fn body(name: &str, append: bool) -> Vec<u8> {
    let mut rule = json!({
        "name": name, "description": "d", "tags": [],
        "details": {"ruleType": "FALCO", "append": append,
                    "condition": {"condition": "proc.name = x", "components": []}},
    });
    if !append {
        rule["tags"] = json!(["maturity_stable", MARK]);
        rule["details"]["source"] = "syscall".into();
        rule["details"]["output"] = "out".into();
        rule["details"]["priority"] = "warning".into();
    }
    serde_json::to_vec(&rule).unwrap()
}

fn request(operation: Operation, id: &str, name: &str, append: bool) -> DeployRequest {
    DeployRequest::new(id, operation, body(name, append)).with_policies(Some(vec!["7".into()]))
}

/// A rule with no id: its uuid names it.
fn adopting(operation: Operation) -> DeployRequest {
    request(operation, UUID, NAME, false)
        .adopting()
        .marked(UUID, Vec::new())
}

/// A rule bound to *id*, its marker known.
fn bound(operation: Operation, id: &str) -> DeployRequest {
    request(operation, id, NAME, false).marked(UUID, Vec::new())
}

struct Ran {
    result: Result<DeployOutcome, DeployError>,
    /// `METHOD path?query` of what the tenant received.
    calls: Vec<String>,
}

impl Ran {
    fn done(&self) -> &DeployOutcome {
        self.result
            .as_ref()
            .unwrap_or_else(|e| panic!("{:?}", e.failure))
    }

    /// The rules the run reports it retired, and those it found gone.
    fn ended(&self) -> (Vec<&str>, Vec<&str>) {
        let ended = self.done().sysdig_ended().unwrap();
        (
            ended.retired.iter().map(String::as_str).collect(),
            ended.gone.iter().map(String::as_str).collect(),
        )
    }

    fn failure(&self) -> &DeployFailure {
        &self.result.as_ref().unwrap_err().failure
    }

    fn partial(&self) -> &DeployOutcome {
        self.result
            .as_ref()
            .unwrap_err()
            .partial
            .as_deref()
            .unwrap()
    }

    /// How many calls start with *prefix*.
    fn count(&self, prefix: &str) -> usize {
        self.calls
            .iter()
            .filter(|call| call.starts_with(prefix))
            .count()
    }

    fn lookups(&self) -> usize {
        self.count("GET /api/secure/rules/groups")
    }

    fn writes(&self) -> Vec<&String> {
        self.calls
            .iter()
            .filter(|call| !call.starts_with("GET"))
            .collect()
    }

    fn events(&self) -> Vec<String> {
        self.done()
            .events
            .iter()
            .map(|event| event.name.clone())
            .collect()
    }

    fn warnings(&self) -> Vec<String> {
        self.done()
            .warnings
            .iter()
            .map(|w| w.code.clone())
            .collect()
    }
}

/// Deploys *requests* in turn on *stand*, in one tenant run when *shared*.
fn run_all(stand: &Stand, requests: &[DeployRequest], shared: bool) -> Vec<Ran> {
    let (rt, server) = stand.serve();
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
        server.uri()
    ))
    .unwrap();
    let tenant = opentide_connectors::Tenant::from_setup(
        "sysdig",
        "staging",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &sysdig::http_defaults(),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = sysdig::Sysdig::default();
    let state = opentide_connectors::connector::TenantState::of(PolicyIndex::default());
    let mut ran = Vec::new();
    let mut seen = 0;
    for request in requests {
        let request = if shared {
            request.clone().with_state(state.clone())
        } else {
            request.clone()
        };
        let result = block_on(async { platform.deployer().unwrap().deploy(cx, &request).await });
        let received = rt.block_on(server.received_requests()).unwrap();
        let calls = received[seen..]
            .iter()
            .map(|r| {
                format!(
                    "{} {}{}",
                    r.method,
                    r.url.path(),
                    r.url.query().map(|q| format!("?{q}")).unwrap_or_default()
                )
            })
            .collect();
        seen = received.len();
        ran.push(Ran {
            result: result.unwrap(),
            calls,
        });
    }
    ran
}

fn run(stand: &Stand, request: DeployRequest) -> Ran {
    run_all(stand, &[request], false).pop().unwrap()
}

fn adopt_event(ran: &Ran, id: &str) {
    let first = &ran.done().events[0];
    assert_eq!(first.name, sysdig::RULE_ADOPTED);
    assert_eq!(first.fields, [("rule_id".to_owned(), id.to_owned())]);
}

#[test]
fn none_found_creates_the_rule_with_the_marker_tag_last() {
    let stand = Stand::new();
    let ran = run(&stand, adopting(Operation::Create));
    let done = ran.done();
    assert_eq!(done.remote_id.as_deref(), Some("500"));
    assert_eq!(done.remote_id.as_deref(), Some("500"));
    assert_eq!(ran.events(), ["sysdig_rule_created"]);
    assert!(ran.warnings().is_empty(), "{:?}", ran.warnings());
    assert_eq!(ran.lookups(), 1);
    assert_eq!(
        ran.calls
            .iter()
            .find(|c| c.starts_with("GET /api/secure/rules/groups"))
            .unwrap(),
        "GET /api/secure/rules/groups?name=Rule+R"
    );
    assert_eq!(ran.count("POST /api/secure/rules"), 1);
    assert_eq!(
        stand.rule(500).unwrap()["tags"],
        json!(["maturity_stable", MARK])
    );
    let binding = done.sysdig().unwrap();
    assert_eq!(
        (binding.id.as_str(), binding.recorded.name.as_str()),
        ("500", NAME)
    );
    assert_eq!(stand.policy_names(), [NAME]);
}

#[test]
fn one_candidate_is_adopted_updated_and_reconciled_with_no_create() {
    let stand = Stand::new();
    stand.hold(7, NAME, &["x", MARK], json!({}));
    let ran = run(&stand, adopting(Operation::Create));
    let done = ran.done();
    adopt_event(&ran, "7");
    assert_eq!(done.remote_id.as_deref(), Some("7"));
    assert_eq!(done.remote_id.as_deref(), Some("7"));
    // `sysdig_rule_adopted` is the seam's event, never a warning that raises.
    assert!(ran.warnings().is_empty(), "{:?}", ran.warnings());
    assert_eq!(ran.count("POST"), 0);
    assert_eq!(ran.count("PUT /api/secure/rules/7"), 1, "{:?}", ran.calls);
    assert_eq!(stand.rule(7).unwrap()["details"]["output"], "out");
    // Reconcile with nothing recorded: the desired policy gets a join.
    assert_eq!(stand.policy_names(), [NAME]);
    assert_eq!(ran.lookups(), 1);
    let binding = done.sysdig().unwrap();
    assert_eq!(binding.id, "7");
    assert_eq!(binding.recorded.name, NAME);
    assert_eq!(binding.recorded.policies, [7]);
    assert!(!binding.recorded.tuning);
    assert_eq!(ran.ended(), (vec![], vec![]));
}

#[test]
fn each_disqualifier_alone_is_no_candidate() {
    // (the rule held, whether the create then fails name_taken)
    let cases: Vec<(&str, Value, &[&str], Option<&str>)> = vec![
        (
            "tag missing",
            json!({}),
            &["other"],
            Some(sysdig::RULE_NAME_TAKEN),
        ),
        (
            "tag in another case",
            json!({}),
            &["OPENTIDE_UUID:00000000-0000-4000-8003-0000000000aa"],
            Some(sysdig::RULE_NAME_TAKEN),
        ),
        (
            "tag with a longer value",
            json!({}),
            &["opentide_uuid:00000000-0000-4000-8003-0000000000aa0"],
            Some(sysdig::RULE_NAME_TAKEN),
        ),
        (
            "another rule's tag",
            json!({}),
            &["opentide_uuid:00000000-0000-4000-8003-0000000000ab"],
            Some(sysdig::RULE_NAME_TAKEN),
        ),
        (
            "origin Sysdig",
            json!({"origin": "Sysdig"}),
            &[MARK],
            Some(sysdig::RULE_NAME_TAKEN),
        ),
        // A tuning is no rule of the name: nothing holds the name, a create goes ahead.
        (
            "a tuning",
            json!({"details": {"append": true}}),
            &[MARK],
            None,
        ),
    ];
    for (why, extra, tags, taken) in cases {
        let stand = Stand::new();
        stand.hold(7, NAME, tags, extra);
        let ran = run(&stand, adopting(Operation::Create));
        assert_eq!(ran.count("PUT /api/secure/rules"), 0, "{why}");
        match taken {
            Some(code) => {
                assert_eq!(ran.failure().code, code, "{why}");
                assert!(ran.failure().message.contains("rule 7"), "{why}");
                assert_eq!(ran.writes().len(), 0, "{why}: {:?}", ran.calls);
            }
            None => {
                assert_eq!(ran.count("POST"), 1, "{why}");
                assert_eq!(ran.done().remote_id.as_deref(), Some("500"));
            }
        }
        assert!(
            !ran.events_or_empty()
                .contains(&"sysdig_rule_adopted".to_owned()),
            "{why}"
        );
    }
}

impl Ran {
    fn events_or_empty(&self) -> Vec<String> {
        match &self.result {
            Ok(done) => done.events.iter().map(|e| e.name.clone()).collect(),
            Err(error) => error
                .partial
                .iter()
                .flat_map(|p| p.events.iter().map(|e| e.name.clone()))
                .collect(),
        }
    }
}

#[test]
fn a_name_that_differs_by_case_or_space_is_no_candidate() {
    for other in ["rule r", "Rule R ", " Rule R", "Rule  R"] {
        let stand = Stand::new();
        stand.arm(|held| {
            held.lookup = Some((
                200,
                json!([{"id": 7, "name": other, "origin": "Secure UI", "tags": [MARK]}])
                    .to_string(),
            ));
        });
        let ran = run(&stand, adopting(Operation::Create));
        assert_eq!(ran.count("POST"), 1, "{other:?}");
        assert_eq!(ran.count("PUT /api/secure/rules"), 0, "{other:?}");
        assert_eq!(ran.done().remote_id.as_deref(), Some("500"));
    }
}

#[test]
fn a_tag_is_a_whole_element_trimmed() {
    let stand = Stand::new();
    stand.hold(
        7,
        NAME,
        &["  opentide_uuid:00000000-0000-4000-8003-0000000000aa\t"],
        json!({}),
    );
    let ran = run(&stand, adopting(Operation::Create));
    adopt_event(&ran, "7");
}

#[test]
fn two_candidates_fail_duplicated_with_their_ids_and_write_nothing() {
    let stand = Stand::new();
    stand.hold(9, NAME, &[MARK], json!({}));
    stand.hold(3, NAME, &[MARK], json!({}));
    for operation in [Operation::Create, Operation::Disable, Operation::Delete] {
        let ran = run(&stand, adopting(operation));
        let failure = ran.failure();
        assert_eq!(failure.code, sysdig::RULE_DUPLICATED, "{operation:?}");
        assert!(
            failure
                .fields
                .contains(&("ids".to_owned(), "3,9".to_owned())),
            "{:?}",
            failure.fields
        );
        assert!(failure.message.contains("3, 9"), "{}", failure.message);
        assert_eq!(ran.writes().len(), 0, "{operation:?}: {:?}", ran.calls);
        assert!(
            !ran.calls.iter().any(|c| c.contains("/api/v2/policies/")),
            "{:?}",
            ran.calls
        );
    }
}

#[test]
fn a_failed_or_unreadable_lookup_fails_the_rule_and_creates_nothing() {
    let answers = [
        (500, r#"{"message":"boom"}"#),
        (200, r#"{"id": 1}"#),
        (200, r#"[{"id": 1, "name": "Rule R"}]"#),
        (200, r#"[{"name": "Rule R", "tags": []}]"#),
        (200, "not json"),
    ];
    for (status, text) in answers {
        let stand = Stand::new();
        stand.arm(|held| held.lookup = Some((status, text.to_owned())));
        let ran = run(&stand, adopting(Operation::Create));
        assert_eq!(
            ran.failure().code,
            sysdig::RULE_LOOKUP_FAILED,
            "{status} {text}"
        );
        assert_eq!(ran.writes().len(), 0, "{status} {text}: {:?}", ran.calls);
    }
}

#[test]
fn a_lookup_is_read_once_for_rules_that_share_a_name() {
    let stand = Stand::new();
    stand.hold(7, NAME, &[MARK], json!({}));
    let other = "00000000-0000-4000-8003-0000000000ab";
    let second = request(Operation::Create, other, NAME, false)
        .adopting()
        .marked(other, Vec::new());
    let ran = run_all(&stand, &[adopting(Operation::Create), second], true);
    adopt_event(&ran[0], "7");
    assert_eq!(ran[0].lookups(), 1);
    // The second reads the answer kept: 7 carries the first's marker, so it
    // is not its candidate, and holds the name.
    assert_eq!(ran[1].lookups(), 0, "{:?}", ran[1].calls);
    assert_eq!(ran[1].failure().code, sysdig::RULE_NAME_TAKEN);
    // With no shared run each reads its own.
    let ran = run_all(
        &stand,
        &[adopting(Operation::Create), adopting(Operation::Create)],
        false,
    );
    assert_eq!((ran[0].lookups(), ran[1].lookups()), (1, 1));
}

#[test]
fn a_create_checks_the_name_with_the_lookup_it_made() {
    let stand = Stand::new();
    let ran = run(&stand, adopting(Operation::Create));
    assert_eq!(
        ran.lookups(),
        1,
        "the name check adds no request: {:?}",
        ran.calls
    );
}

#[test]
fn a_recorded_id_is_updated_with_no_lookup() {
    let stand = Stand::new();
    stand.hold(42, NAME, &[MARK], json!({}));
    let ran = run(&stand, bound(Operation::Update, "42"));
    assert_eq!(ran.lookups(), 0, "{:?}", ran.calls);
    assert_eq!(ran.count("PUT /api/secure/rules/42"), 1);
    assert!(
        ran.events_or_empty()
            .iter()
            .all(|e| e != "sysdig_rule_adopted")
    );
    assert_eq!(ran.done().remote_id.as_deref(), Some("42"));
    assert_eq!(ran.ended(), (vec![], vec![]));
}

#[test]
fn an_adopted_disable_leaves_the_policies_and_records_the_id() {
    let stand = Stand::new();
    stand.hold(7, NAME, &[MARK], json!({}));
    stand.arm(|held| held.policy_names = vec![NAME.to_owned(), "keep".to_owned()]);
    let ran = run(&stand, adopting(Operation::Disable));
    adopt_event(&ran, "7");
    assert_eq!(ran.done().remote_id.as_deref(), Some("7"));
    assert_eq!(stand.policy_names(), ["keep"]);
    assert_eq!(
        ran.done().sysdig().unwrap().recorded.policies,
        Vec::<i64>::new()
    );
    assert_eq!(ran.count("POST"), 0);
}

#[test]
fn an_adopted_delete_leaves_the_policies_deletes_the_rule_and_forgets_the_id() {
    let stand = Stand::new();
    stand.hold(7, NAME, &[MARK], json!({}));
    stand.arm(|held| held.policy_names = vec![NAME.to_owned()]);
    let ran = run(&stand, adopting(Operation::Delete));
    adopt_event(&ran, "7");
    assert_eq!(ran.done().remote_id, None);
    assert!(stand.rule(7).is_none());
    assert_eq!(stand.policy_names(), Vec::<String>::new());
    assert_eq!(ran.count("DELETE /api/secure/rules/7"), 1);
}

#[test]
fn a_disable_or_delete_that_finds_none_is_external_id_missing_and_writes_nothing() {
    for operation in [Operation::Disable, Operation::Delete] {
        let stand = Stand::new();
        stand.hold(7, NAME, &["other"], json!({}));
        let ran = run(&stand, adopting(operation));
        assert_eq!(ran.failure().code, "external_id_missing", "{operation:?}");
        assert_eq!(ran.lookups(), 1);
        assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
    }
}

#[test]
fn a_recorded_rule_the_tenant_lost_is_created_again_after_the_lookup() {
    let stand = Stand::new();
    let ran = run(&stand, bound(Operation::Update, "42"));
    let done = ran.done();
    assert_eq!(ran.warnings(), ["sysdig_rule_recreated"]);
    assert_eq!(done.remote_id.as_deref(), Some("500"));
    assert_eq!(ran.events(), ["sysdig_rule_created"]);
    assert_eq!(ran.ended(), (vec![], vec!["42"]));
    assert_eq!((ran.lookups(), ran.count("POST")), (1, 1));
    // The read came first, the lookup before the create.
    let at = |prefix: &str| {
        ran.calls
            .iter()
            .position(|c| c.starts_with(prefix))
            .unwrap()
    };
    assert!(at("GET /api/secure/rules/42") < at("GET /api/secure/rules/groups"));
    assert!(at("GET /api/secure/rules/groups") < at("POST"));
}

#[test]
fn a_recorded_rule_the_tenant_lost_adopts_a_copy_and_replaces_the_id() {
    let stand = Stand::new();
    stand.hold(9, NAME, &[MARK], json!({}));
    let ran = run(&stand, bound(Operation::Update, "42"));
    adopt_event(&ran, "9");
    assert_eq!(ran.done().remote_id.as_deref(), Some("9"));
    assert_eq!(ran.done().sysdig().unwrap().id, "9");
    assert_eq!(ran.ended(), (vec![], vec!["42"]));
    assert!(!ran.warnings().contains(&"sysdig_rule_recreated".to_owned()));
    assert_eq!(ran.count("POST"), 0);
}

/// #4507: the tenant answers 404 for 42 and lists it by its name all the
/// same, marked or not: it is not known to be gone, so nothing is created or
/// adopted beside it, and its id is kept.
#[test]
fn a_recorded_rule_answered_404_that_is_still_listed_fails_and_keeps_its_id() {
    for tags in [json!([MARK]), json!(["other"])] {
        for operation in [Operation::Update, Operation::Disable] {
            let stand = Stand::new();
            stand.arm(|held| {
                held.lookup = Some((
                    200,
                    json!([{"id": 42, "name": NAME, "origin": "Secure UI", "tags": tags}])
                        .to_string(),
                ));
            });
            let ran = run(&stand, bound(operation, "42"));
            assert_eq!(ran.failure().code, "sysdig_rule_lookup_failed");
            assert_eq!(ran.failure().field("rule_id"), Some("42"));
            assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
            assert_eq!(ran.lookups(), 1);
        }
    }
}

/// The same for a tuning, which carries no marker, and for a rule the tenant
/// lists only under the name it was deployed under.
#[test]
fn a_tuning_or_a_renamed_rule_answered_404_that_is_still_listed_fails() {
    for operation in [Operation::Update, Operation::Disable] {
        let stand = Stand::new();
        stand.arm(|held| {
            let listed = json!([{"id": 42, "name": NAME, "details": {"append": true}}]);
            held.lookup = Some((200, listed.to_string()));
        });
        let tuning = request(operation, "42", NAME, true)
            .marked(UUID, Vec::new())
            .with_tunings_bound(vec!["42".into()]);
        let ran = run(&stand, tuning);
        assert_eq!(ran.failure().code, "sysdig_rule_lookup_failed");
        assert_eq!(ran.failure().field("rule_id"), Some("42"));
        assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);

        let stand = Stand::new();
        old_rule(&stand);
        stand.arm(|held| held.unread = Some(42));
        let ran = run(&stand, renaming(operation));
        assert_eq!(ran.failure().code, "sysdig_rule_lookup_failed");
        assert_eq!(ran.failure().field("rule_id"), Some("42"));
        assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
    }
}

#[test]
fn a_recorded_rule_to_disable_the_tenant_lost_is_missing_and_forgotten() {
    let stand = Stand::new();
    let ran = run(&stand, bound(Operation::Disable, "42"));
    assert_eq!(ran.failure().code, "external_id_missing");
    let warnings: Vec<&str> = ran
        .partial()
        .warnings
        .iter()
        .map(|w| w.code.as_str())
        .collect();
    assert_eq!(warnings, ["external_id_missing"]);
    assert_eq!(ran.partial().remote_id, None);
    assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
    assert_eq!(ran.lookups(), 1);
}

#[test]
fn a_recorded_rule_the_tenant_lost_is_not_created_when_state_cannot_record_it() {
    let stand = Stand::new();
    let refusal = DeployFailure::new("deployment_state_ignored", "no shard");
    let ran = run(
        &stand,
        bound(Operation::Update, "42").refusing_recreate(refusal),
    );
    assert_eq!(ran.failure().code, "deployment_state_ignored");
    assert_eq!(ran.lookups(), 0);
    assert_eq!(ran.count("POST"), 0);
    // Nothing is created again, so nothing says it is, and the id is of a rule
    // the tenant no longer has.
    let error = ran.result.as_ref().unwrap_err();
    assert!(error.partial.is_none(), "{:?}", error.partial);
}

#[test]
fn a_delete_of_a_recorded_rule_the_tenant_lost_is_gone() {
    let stand = Stand::new();
    let recorded = opentide_workspace::state::sysdig::Recorded::new(NAME, Vec::<i64>::new());
    let request = bound(Operation::Delete, "42").with_recorded(Some(recorded));
    let ran = run(&stand, request);
    assert_eq!(ran.done().remote_id, None);
    assert_eq!(ran.events(), ["rule_gone"]);
    assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
}

#[test]
fn a_tuning_is_never_adopted_and_is_created_when_no_custom_tuning_holds_the_name() {
    let stand = Stand::new();
    // A rule of the name, and a Sysdig tuning: neither is a custom tuning.
    stand.hold(1, NAME, &[MARK], json!({}));
    stand.hold(
        2,
        NAME,
        &[],
        json!({"origin": "Sysdig", "details": {"append": true}}),
    );
    let tuning = request(Operation::Create, UUID, NAME, true)
        .adopting()
        .marked(UUID, Vec::new());
    let ran = run(&stand, tuning);
    assert_eq!(ran.count("POST"), 1);
    assert_eq!(ran.done().remote_id.as_deref(), Some("500"));
    assert_eq!(ran.lookups(), 1);
    assert!(ran.done().sysdig().unwrap().recorded.tuning);
    assert_eq!(
        stand.rule(500).unwrap()["tags"],
        json!([]),
        "a tuning carries no marker"
    );
}

/// #5070: the snapshot said another source than the tenant has. A `glob` hides
/// nothing on a windows rule, so nothing is written, on a create or an update.
#[test]
fn a_glob_exclusion_on_a_tuned_windows_rule_writes_nothing() {
    let with = |operation: Operation, id: &str, name: &str, comp: &str| {
        let mut body: Value = serde_json::from_slice(&body(NAME, true)).unwrap();
        body["details"]["exceptions"] = json!([
            {"name": name, "fields": ["proc.name"], "comps": [comp], "values": [["x"]]}
        ]);
        DeployRequest::new(id, operation, serde_json::to_vec(&body).unwrap())
            .with_policies(Some(vec!["7".into()]))
            .marked(UUID, vec!["5".into()])
            .with_tunings_bound(vec!["5".into()])
    };
    let stand = |source: &str| {
        let stand = Stand::new();
        stand.hold(1, NAME, &[], json!({"details": {"source": source}}));
        stand.hold_tuning(5, NAME, &[]);
        stand
    };
    for (operation, id) in [(Operation::Create, UUID), (Operation::Update, "5")] {
        let ran = run(&stand("windows"), with(operation, id, "opentide_a", "glob"));
        let failure = ran.failure();
        assert_eq!(failure.code, "exclusion_operator_unsupported");
        assert!(
            failure.message.contains("sync sysdig"),
            "{}",
            failure.message
        );
        assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
        for (source, name, comp) in [
            ("syscall", "opentide_a", "glob"),
            ("windows", "opentide_a", "icontains"),
            // The block's own exception is the author's to judge.
            ("windows", "mine", "glob"),
        ] {
            let ran = run(&stand(source), with(operation, id, name, comp));
            assert_eq!(
                ran.writes().len(),
                1,
                "{source} {name} {comp}: {:?}",
                ran.calls
            );
        }
    }
}

#[test]
fn a_tuning_with_a_custom_tuning_of_its_name_fails_name_taken_unless_a_binding_names_it() {
    // Bound by other rules' bindings, as tunings (sysdig-1.1, line 591).
    let tuning = |elsewhere: Vec<String>| {
        request(Operation::Create, UUID, NAME, true)
            .adopting()
            .marked(UUID, elsewhere.clone())
            .with_tunings_bound(elsewhere)
    };
    // A tuning with the marker is still no candidate: it is taken.
    let stand = Stand::new();
    stand.hold_tuning(5, NAME, &[MARK]);
    stand.hold_tuning(6, NAME, &[]);
    let ran = run(&stand, tuning(Vec::new()));
    assert_eq!(ran.failure().code, sysdig::RULE_NAME_TAKEN);
    assert!(
        ran.failure().message.contains("5, 6"),
        "{}",
        ran.failure().message
    );
    assert_eq!(ran.writes().len(), 0);
    let ran = run(&stand, tuning(vec!["5".into()]));
    assert_eq!(ran.failure().code, sysdig::RULE_NAME_TAKEN);
    assert!(ran.failure().message.contains('6') && !ran.failure().message.contains('5'));
    let ran = run(&stand, tuning(vec!["5".into(), "6".into()]));
    assert_eq!(ran.count("POST"), 1);
}

#[test]
fn a_tuning_to_disable_or_delete_with_no_binding_finds_nothing_to_remove() {
    let stand = Stand::new();
    stand.hold_tuning(5, NAME, &[MARK]);
    for operation in [Operation::Disable, Operation::Delete] {
        let tuning = request(operation, UUID, NAME, true)
            .adopting()
            .marked(UUID, Vec::new());
        let ran = run(&stand, tuning);
        assert_eq!(ran.failure().code, "external_id_missing", "{operation:?}");
        assert_eq!(ran.lookups(), 0);
        assert_eq!(ran.writes().len(), 0);
    }
}

#[test]
fn an_unconfirmed_create_is_not_resent_and_says_the_next_lookup_adopts_it() {
    let stand = Stand::new();
    stand.arm(|held| held.create = Some(502));
    let ran = run(&stand, adopting(Operation::Create));
    assert_eq!(ran.failure().code, sysdig::CREATE_UNCONFIRMED);
    assert!(
        ran.failure().message.contains("adopts it"),
        "{}",
        ran.failure().message
    );
    assert!(!ran.failure().message.contains("name_taken"));
    assert_eq!(ran.count("POST"), 1);
}

#[test]
fn a_request_with_no_marker_is_sent_as_ever() {
    // No uuid, no adopt: a recorded rule the tenant lost is created again by
    // the connector itself, with no lookup beyond the name check.
    let stand = Stand::new();
    let ran = run(&stand, request(Operation::Update, "42", NAME, false));
    assert_eq!(ran.warnings(), ["sysdig_rule_recreated"]);
    assert_eq!(ran.count("POST"), 1);
}

const OTHER: &str = "00000000-0000-4000-8003-0000000000ab";
const OLD: &str = "Rule before";

/// A rule of uuid [`OTHER`] with no id, its body named as [`NAME`].
fn adopting_other(append: bool) -> DeployRequest {
    request(Operation::Create, OTHER, NAME, append)
        .adopting()
        .marked(OTHER, Vec::new())
}

fn recorded(name: &str) -> opentide_workspace::state::sysdig::Recorded {
    opentide_workspace::state::sysdig::Recorded::new(name, vec![7])
}

/// The request of a rename: rule 42 is bound, under [`OLD`].
fn renaming(operation: Operation) -> DeployRequest {
    bound(operation, "42").with_recorded(Some(recorded(OLD)))
}

fn kept() -> DeployWarning {
    DeployWarning::new("deployment_state_shard_kept", "kept")
}

/// Holds rule 42 named [`OLD`], in policy 7.
fn old_rule(stand: &Stand) {
    stand.hold(42, OLD, &[MARK], json!({}));
    stand.arm(|held| held.policy_names.push(OLD.to_owned()));
}

#[test]
fn two_rules_of_one_name_in_a_run_fail_the_second_name_taken() {
    let stand = Stand::new();
    let ran = run_all(
        &stand,
        &[adopting(Operation::Create), adopting_other(false)],
        true,
    );
    assert_eq!(ran[0].done().remote_id.as_deref(), Some("500"));
    assert_eq!(ran[1].failure().code, sysdig::RULE_NAME_TAKEN);
    assert_eq!(ran[1].lookups(), 1, "the create dropped the name's lookup");
    assert_eq!(ran[1].count("POST"), 0);
}

#[test]
fn a_redeploy_in_the_same_run_adopts_the_rule_it_created() {
    let stand = Stand::new();
    let ran = run_all(
        &stand,
        &[adopting(Operation::Create), adopting(Operation::Create)],
        true,
    );
    adopt_event(&ran[1], "500");
    assert_eq!(ran[1].count("POST"), 0, "{:?}", ran[1].calls);
}

#[test]
fn a_create_that_failed_drops_the_names_lookup() {
    let stand = Stand::new();
    stand.arm(|held| held.create = Some(502));
    let ran = run_all(
        &stand,
        &[adopting(Operation::Create), adopting(Operation::Create)],
        true,
    );
    assert_eq!(ran[0].failure().code, sysdig::CREATE_UNCONFIRMED);
    assert_eq!(ran[1].lookups(), 1);
}

#[test]
fn two_tunings_of_one_name_in_a_run_are_both_created() {
    let stand = Stand::new();
    let first = request(Operation::Create, UUID, NAME, true)
        .adopting()
        .marked(UUID, Vec::new());
    let ran = run_all(&stand, &[first.clone(), adopting_other(true)], true);
    assert_eq!(ran[1].done().remote_id.as_deref(), Some("501"));
    // The rule's own tuning is not another's: it is taken.
    let ran = run_all(&Stand::new(), &[first.clone(), first], true);
    assert_eq!(ran[1].failure().code, sysdig::RULE_NAME_TAKEN);
}

#[test]
fn a_rename_takes_the_marked_rule_of_the_new_name_then_retires_the_old_one() {
    let stand = Stand::new();
    old_rule(&stand);
    stand.hold(43, NAME, &[MARK], json!({}));
    let ran = run(&stand, renaming(Operation::Update));
    adopt_event(&ran, "43");
    assert_eq!(ran.events(), [sysdig::RULE_ADOPTED]);
    assert_eq!(ran.done().remote_id.as_deref(), Some("43"));
    assert_eq!(ran.done().sysdig().unwrap().recorded.replaces, None);
    assert_eq!(ran.ended(), (vec!["42"], vec![]));
    assert_eq!(ran.count("POST"), 0, "{:?}", ran.calls);
    assert_eq!(ran.count("PUT /api/secure/rules/43"), 1);
    assert_eq!(ran.count("DELETE /api/secure/rules/42"), 1);
    assert_eq!(stand.policy_names(), [NAME]);
    assert!(stand.rule(42).is_none());
}

#[test]
fn a_kept_rename_takes_the_marked_rule_and_keeps_the_old_one() {
    let stand = Stand::new();
    old_rule(&stand);
    stand.hold(43, NAME, &[MARK], json!({}));
    let ran = run(&stand, renaming(Operation::Update).keeping_bound(kept()));
    assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
    assert!(
        ran.done().warnings[0].message.contains("stays beside it"),
        "{}",
        ran.done().warnings[0].message
    );
    assert_eq!(ran.done().remote_id.as_deref(), Some("43"));
    // Rule 42 stays on the tenant: neither retired nor gone.
    assert_eq!(ran.ended(), (vec![], vec![]));
    assert_eq!((ran.count("POST"), ran.count("DELETE")), (0, 0));
    assert_eq!(stand.policy_names(), [OLD, NAME]);
}

/// sysdig-1.1 1.29: the record binds another open change's copy, 43 or 44,
/// made before production moved on to 42. A rename to the marked rule 43 is
/// made when 43 is that copy, which the changes then share, or when the record
/// binds 42 as the shard does, which stays the shard's. It waits when it would
/// take the place of 44; so does one whose rule 42 the tenant lost.
#[test]
fn a_kept_rename_takes_a_marked_rule_only_in_the_records_own_place() {
    for (record, held, made) in [
        ("43", true, true),
        ("42", true, true),
        ("44", true, false),
        ("44", false, false),
    ] {
        let stand = Stand::new();
        if held {
            old_rule(&stand);
            stand.hold(43, NAME, &[MARK], json!({}));
        }
        let request = renaming(Operation::Update)
            .keeping_bound(kept())
            .with_shard_bound("42")
            .with_record_bound(Some(record.to_owned()))
            .with_shared_with(vec!["#52".to_owned()]);
        let ran = run(&stand, request);
        let case = format!("{record} {held}: {:?}", ran.calls);
        assert_eq!(ran.writes().is_empty(), !made, "{case}");
        let bound = if made { "43" } else { "42" };
        assert_eq!(ran.done().sysdig().unwrap().id, bound, "{case}");
        assert_eq!(ran.done().waits().is_some(), !made, "{case}");
        assert!(!ran.done().unchanged(), "{case}");
    }
}

/// sysdig-1.26 (deployment-state 1.35, row 3c): a run that cannot persist state
/// creates no rule for a rule it is to disable.
#[test]
fn a_kept_disable_of_a_renamed_rule_with_no_copy_writes_nothing() {
    let stand = Stand::new();
    old_rule(&stand);
    let ran = run(&stand, renaming(Operation::Disable).keeping_bound(kept()));
    assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
    assert_eq!(
        ran.done().warnings[0].message,
        "the rule is disabled and renamed to 'Rule R', and this run cannot persist state, so it \
         keeps rule 42 ('Rule before'), which deployment state binds: nothing was written; the \
         production run retires it after merge"
    );
    assert!(ran.writes().is_empty(), "{:?}", ran.calls);
    assert_eq!(ran.events(), [sysdig::RULE_KEPT], "{:?}", ran.calls);
    // The id stays the bound rule's, with no binding written beside it.
    assert_eq!(ran.done().remote_id.as_deref(), Some("42"));
    assert!(ran.done().sysdig().is_none());
    assert_eq!(stand.policy_names(), [OLD]);
    assert!(stand.rule(500).is_none());
    // The name check still runs first: another rule holds the new name.
    stand.hold(43, NAME, &[], json!({}));
    let ran = run(&stand, renaming(Operation::Disable).keeping_bound(kept()));
    assert_eq!(ran.failure().code, sysdig::RULE_NAME_TAKEN);
    assert!(ran.writes().is_empty(), "{:?}", ran.calls);
}

#[test]
fn a_kept_disable_of_a_renamed_rule_disables_the_marked_copy() {
    let stand = Stand::new();
    old_rule(&stand);
    stand.arm(|held| held.policy_names.push(NAME.to_owned()));
    stand.hold(43, NAME, &[MARK], json!({}));
    let ran = run(&stand, renaming(Operation::Disable).keeping_bound(kept()));
    adopt_event(&ran, "43");
    assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
    assert_eq!(ran.done().remote_id.as_deref(), Some("43"));
    assert_eq!(
        ran.writes(),
        ["PUT /api/secure/rules/43", "PUT /api/v2/policies/7"]
    );
    assert_eq!(stand.policy_names(), [OLD]);
    assert!(stand.rule(42).is_some());
}

/// A block that stops being a tuning while disabled: the bound tuning, whose
/// name is its base rule's, stays, and nothing is created.
#[test]
fn a_kept_disable_of_a_tuning_that_stops_being_one_writes_nothing() {
    let stand = Stand::new();
    stand.hold_tuning(42, NAME, &[]);
    stand.arm(|held| held.policy_names.push(NAME.to_owned()));
    let binding = recorded(NAME).with_tuning(true);
    let request = bound(Operation::Disable, "42").with_recorded(Some(binding));
    let ran = run(&stand, request.keeping_bound(kept()));
    assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
    let message = &ran.done().warnings[0].message;
    assert!(
        message.starts_with("the rule is disabled and no longer a tuning,"),
        "{message}"
    );
    assert!(ran.writes().is_empty(), "{:?}", ran.calls);
    assert!(ran.done().sysdig().is_none());
    assert_eq!(stand.policy_names(), [NAME]);
}

#[test]
fn a_renamed_rule_to_disable_leaves_the_policies_of_the_rule_it_takes() {
    let stand = Stand::new();
    old_rule(&stand);
    stand.arm(|held| held.policy_names.push(NAME.to_owned()));
    stand.hold(43, NAME, &[MARK], json!({}));
    let ran = run(&stand, renaming(Operation::Disable));
    adopt_event(&ran, "43");
    assert!(
        stand.policy_names().is_empty(),
        "{:?}",
        stand.policy_names()
    );
    assert!(stand.rule(42).is_none());
}

/// A marked rule of the new name that the request excludes (bound elsewhere,
/// or under a record's `displaced` or `duplicates`, as a version-only fold
/// leaves the rule a pull request's run created) is never taken: the rename
/// finds its name taken and writes nothing.
#[test]
fn a_rename_never_takes_an_excluded_marked_rule() {
    let stand = Stand::new();
    old_rule(&stand);
    stand.hold(43, NAME, &[MARK], json!({}));
    let bound = renaming(Operation::Update).marked(UUID, vec!["43".to_owned()]);
    // The same when a record retires it.
    let retiring = bound.clone().with_retiring(vec!["43".to_owned()]);
    for request in [bound, retiring] {
        let ran = run(&stand, request);
        assert_eq!(ran.failure().code, sysdig::RULE_NAME_TAKEN);
        assert!(ran.writes().is_empty(), "{:?}", ran.calls);
        assert!(stand.rule(42).is_some());
    }
}

/// The request of a tuning's rename: tuning 42 is bound, under [`OLD`], and
/// the block's base rule is now [`NAME`]; *elsewhere*, *tunings* and
/// *retiring* as the command line sends them.
fn renaming_tuning(elsewhere: &[&str], tunings: &[&str], retiring: &[&str]) -> DeployRequest {
    let ids = |ids: &[&str]| ids.iter().map(|id| (*id).to_owned()).collect();
    request(Operation::Update, "42", NAME, true)
        .marked(UUID, ids(elsewhere))
        .with_tunings_bound(ids(tunings))
        .with_retiring(ids(retiring))
        .with_recorded(Some(recorded(OLD).with_tuning(true)))
}

#[test]
fn a_renamed_tuning_fails_name_taken_for_a_custom_tuning_no_binding_names() {
    let stand = Stand::new();
    stand.hold_tuning(42, OLD, &[]);
    stand.hold_tuning(43, NAME, &[]);
    // Named by nothing; bound by another rule, but not as a tuning
    // (sysdig-1.1, line 591: only a tuning's binding names its tuning); bound
    // as a tuning, but also listed by a record to be deleted.
    for request in [
        renaming_tuning(&[], &[], &[]),
        renaming_tuning(&["43"], &[], &[]),
        renaming_tuning(&["43"], &["43"], &["43"]),
    ] {
        let ran = run(&stand, request);
        assert_eq!(ran.failure().code, sysdig::RULE_NAME_TAKEN);
        assert!(
            ran.failure().message.contains("tuning(s) 43 "),
            "{}",
            ran.failure().message
        );
        assert!(ran.writes().is_empty(), "{:?}", ran.calls);
        assert!(stand.rule(42).is_some());
    }
}

#[test]
fn a_renamed_tuning_is_replaced_beside_another_rules_tuning_of_the_new_name() {
    let stand = Stand::new();
    stand.hold_tuning(42, OLD, &[]);
    stand.hold_tuning(43, NAME, &[]);
    // Another id retiring leaves 43 the other rule's.
    let ran = run(&stand, renaming_tuning(&["43", "41"], &["43"], &["41"]));
    assert_eq!(ran.done().remote_id.as_deref(), Some("500"));
    assert_eq!(ran.count("POST"), 1, "{:?}", ran.calls);
    assert_eq!(ran.count("DELETE /api/secure/rules/42"), 1);
    assert!(stand.rule(43).is_some());
}

/// sysdig-1.1, line 591: a binding in any record names its tuning, this
/// rule's own included. A pull request's record binds tuning 43 under the
/// new name; production renames the same tuning another way: 43 is no
/// holder, so production's replacement of 42 is created beside it (the
/// pull request's copy is the staging cleanup's).
#[test]
fn a_renamed_tuning_is_replaced_beside_its_own_records_tuning_of_the_new_name() {
    let stand = Stand::new();
    stand.hold_tuning(42, OLD, &[]);
    stand.hold_tuning(43, NAME, &[]);
    // This rule's own ids are never in `elsewhere`; 43 is a tuning binding.
    let ran = run(&stand, renaming_tuning(&[], &["43"], &[]));
    assert_eq!(ran.done().remote_id.as_deref(), Some("500"));
    assert_eq!(ran.count("POST"), 1, "{:?}", ran.calls);
    assert_eq!(ran.count("DELETE /api/secure/rules/42"), 1);
    assert!(stand.rule(43).is_some());
}

#[test]
fn a_rename_with_two_marked_rules_or_a_failed_lookup_writes_nothing() {
    let stand = Stand::new();
    old_rule(&stand);
    stand.hold(43, NAME, &[MARK], json!({}));
    stand.hold(44, NAME, &[MARK], json!({}));
    let ran = run(&stand, renaming(Operation::Update));
    assert_eq!(ran.failure().code, sysdig::RULE_DUPLICATED);
    assert!(ran.failure().message.contains("43, 44"));
    assert!(
        ran.failure()
            .fields
            .contains(&("ids".into(), "43,44".to_owned())),
        "{:?}",
        ran.failure().fields
    );
    assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);

    for request in [
        renaming(Operation::Update),
        renaming(Operation::Update).bound_unknown("a state file does not read"),
    ] {
        let failing = request.bound_unknown.is_none();
        if failing {
            stand.arm(|held| held.lookup = Some((500, "boom".into())));
        } else {
            stand.arm(|held| held.lookup = None);
        }
        let ran = run(&stand, request);
        assert_eq!(ran.failure().code, sysdig::RULE_LOOKUP_FAILED);
        assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
    }
}

/// A tuning to disable is deleted, but not one another change uses too: it is
/// kept, before the replacement its binding still names is finished.
#[test]
fn a_shared_tuning_to_disable_is_kept_with_nothing_written() {
    use opentide_workspace::state::delete::{Clearance, Reason};
    let pending = opentide_workspace::state::sysdig::Replaced::new("41", OLD);
    for replaces in [None, Some(pending)] {
        let stand = Stand::new();
        stand.hold_tuning(42, NAME, &[]);
        let clearance = Clearance {
            reason: Reason::Asked,
            persists: false,
            production: Vec::new(),
            others: Some(Vec::new()),
            shared: vec!["42".to_owned()],
        };
        let request = request(Operation::Disable, "42", NAME, true)
            .marked(UUID, Vec::new())
            .with_recorded(Some(recorded(NAME).with_tuning(true).replacing(replaces)))
            .with_clearance(clearance);
        let ran = run(&stand, request);
        assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
        assert_eq!(ran.events(), [sysdig::RULE_KEPT], "{:?}", ran.calls);
        assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
        assert!(stand.rule(42).is_some());
    }
}

#[test]
fn a_kept_tuning_to_disable_and_a_kept_delete_write_nothing() {
    let stand = Stand::new();
    stand.hold_tuning(42, NAME, &[]);
    let disable = request(Operation::Disable, "42", NAME, true)
        .marked(UUID, Vec::new())
        .with_recorded(Some(recorded(NAME).with_tuning(true)));
    let pending = recorded(NAME).replacing(Some(opentide_workspace::state::sysdig::Replaced::new(
        "41", OLD,
    )));
    let delete = bound(Operation::Delete, "42").with_recorded(Some(pending));
    // #4549 and #4725: each says the rule was kept, so it is reported neither
    // disabled nor deleted, and its id is not forgotten.
    for request in [disable, delete] {
        let ran = run(&stand, request.keeping_bound(kept()));
        assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
        assert_eq!(ran.events(), [sysdig::RULE_KEPT], "{:?}", ran.calls);
        assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
        assert_eq!(ran.done().remote_id.as_deref(), Some("42"));
        assert_eq!(Applied::of(ran.done()), Applied::Unchanged);
        let plan = Plan {
            stored: Some("42"),
            keeps: keeps(PlatformId::Sysdig),
            refusal: None,
            absent_on_not_found: false,
        };
        assert_eq!(StateChange::of(ran.done(), &plan), StateChange::Keep);
        assert!(stand.rule(42).is_some());
    }
}

#[test]
fn an_adopted_rule_is_no_tuning_whatever_the_stale_binding_says() {
    let stand = Stand::new();
    stand.hold(9, NAME, &[MARK], json!({}));
    let stale =
        bound(Operation::Update, "42").with_recorded(Some(recorded(NAME).with_tuning(true)));
    let ran = run(&stand, stale);
    adopt_event(&ran, "9");
    assert_eq!(ran.done().remote_id.as_deref(), Some("9"));
    assert_eq!((ran.count("POST"), ran.count("DELETE")), (0, 0));
    assert!(!ran.done().sysdig().unwrap().recorded.tuning);
}

#[test]
fn a_lost_rule_with_a_replacement_pending_is_looked_up_and_finished() {
    let pending = || {
        recorded(NAME).replacing(Some(opentide_workspace::state::sysdig::Replaced::new(
            "42", OLD,
        )))
    };
    let request = || bound(Operation::Update, "43").with_recorded(Some(pending()));
    // A marked copy is taken, then the old rule retired.
    let stand = Stand::new();
    old_rule(&stand);
    stand.hold(9, NAME, &[MARK], json!({}));
    let ran = run(&stand, request());
    adopt_event(&ran, "9");
    assert_eq!(ran.ended(), (vec!["42"], vec!["43"]));
    assert_eq!(ran.count("POST"), 0, "{:?}", ran.calls);
    assert!(stand.rule(42).is_none());
    assert_eq!(ran.done().sysdig().unwrap().recorded.replaces, None);
    // None found: created again, then the old rule retired.
    let stand = Stand::new();
    old_rule(&stand);
    let ran = run(&stand, request());
    assert_eq!(ran.warnings(), ["sysdig_rule_recreated"]);
    assert_eq!(ran.ended(), (vec!["42"], vec!["43"]));
    assert_eq!(ran.done().remote_id.as_deref(), Some("500"));
    assert!(stand.rule(42).is_none());
    assert_eq!(stand.policy_names(), [NAME]);
}

/// The request of a disable whose replacement of rule 42 is pending, the new
/// rule bound as 43.
fn disabling_pending() -> DeployRequest {
    let pending = recorded(NAME).replacing(Some(opentide_workspace::state::sysdig::Replaced::new(
        "42", OLD,
    )));
    bound(Operation::Disable, "43").with_recorded(Some(pending))
}

/// [`old_rule`], and a marked copy 9 of the new name in policy 7.
fn old_rule_and_copy(stand: &Stand) {
    old_rule(stand);
    stand.hold(9, NAME, &[MARK], json!({}));
    stand.arm(|held| held.policy_names.push(NAME.to_owned()));
}

#[test]
fn a_lost_rule_to_disable_with_a_replacement_pending_disables_the_marked_copy() {
    let stand = Stand::new();
    old_rule_and_copy(&stand);
    let ran = run(&stand, disabling_pending());
    adopt_event(&ran, "9");
    assert_eq!(ran.events(), [sysdig::RULE_ADOPTED]);
    assert!(ran.warnings().is_empty(), "{:?}", ran.warnings());
    assert_eq!(ran.done().remote_id.as_deref(), Some("9"));
    let binding = ran.done().sysdig().unwrap();
    assert_eq!(binding.id, "9");
    assert_eq!(ran.ended(), (vec!["42"], vec!["43"]));
    assert_eq!(binding.recorded.policies, Vec::<i64>::new());
    assert_eq!(binding.recorded.replaces, None);
    assert_eq!(ran.count("PUT /api/secure/rules/9"), 1);
    assert_eq!(stand.rule(9).unwrap()["details"]["output"], "out");
    assert!(
        stand.policy_names().is_empty(),
        "{:?}",
        stand.policy_names()
    );
    assert!(stand.rule(42).is_none());
    assert_eq!(ran.count("POST"), 0, "{:?}", ran.calls);
}

#[test]
fn a_kept_disable_with_a_replacement_pending_keeps_the_old_rule_beside_the_copy() {
    let stand = Stand::new();
    old_rule_and_copy(&stand);
    let ran = run(&stand, disabling_pending().keeping_bound(kept()));
    assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
    assert!(
        ran.done().warnings[0].message.contains("stays beside it"),
        "{}",
        ran.done().warnings[0].message
    );
    assert_eq!(ran.done().remote_id.as_deref(), Some("9"));
    assert_eq!(ran.count("DELETE"), 0, "{:?}", ran.calls);
    assert_eq!(stand.policy_names(), [OLD]);
    assert!(stand.rule(42).is_some());
}

const BETWEEN: &str = "Rule between";

/// A disable that renames the rule a third time in a run that keeps the
/// shard's rule: 43, which the run goes by, is recorded as [`BETWEEN`] in
/// policy 7 with the shard's 42 as `replaces`.
fn disabling_third_name(shard: &str) -> DeployRequest {
    let pending = recorded(BETWEEN).replacing(Some(
        opentide_workspace::state::sysdig::Replaced::new("42", OLD),
    ));
    bound(Operation::Disable, "43")
        .with_recorded(Some(pending))
        .keeping_bound(kept())
        .with_shard_bound(shard)
}

/// The shard's 42, 43 of [`BETWEEN`], and the marked rule 9 of the third name,
/// all three in policy 7.
fn third_name_stand() -> Stand {
    let stand = Stand::new();
    old_rule_and_copy(&stand);
    stand.hold(43, BETWEEN, &[MARK], json!({}));
    stand.arm(|held| held.policy_names.push(BETWEEN.to_owned()));
    stand
}

/// #4535: 43 is the rule this change made under an earlier name. Under a marked
/// rule of the third name it leaves its policies too: nothing else would stop
/// it before the change closes. The shard's rule stays where it is.
#[test]
fn a_kept_disable_that_adopts_a_third_name_disables_the_rule_the_change_made() {
    for (shard, running) in [
        ("42", &[OLD][..]),
        // The shard binds 43 itself: it is production's and keeps running.
        ("43", &[OLD, BETWEEN][..]),
    ] {
        let stand = third_name_stand();
        let ran = run(&stand, disabling_third_name(shard));
        assert_eq!(ran.done().remote_id.as_deref(), Some("9"), "{shard}");
        assert_eq!(ran.count("DELETE"), 0, "{:?}", ran.calls);
        assert!(stand.rule(42).is_some() && stand.rule(43).is_some());
        assert_eq!(stand.policy_names(), running, "{shard}: {:?}", ran.calls);
        let binding = ran.done().sysdig().unwrap();
        assert_eq!(binding.recorded.name, NAME, "{shard}");
        assert!(binding.recorded.policies.is_empty(), "{shard}");
        if shard == "42" {
            assert_eq!(binding.recorded.replaces.as_ref().unwrap().id, "42");
            assert_eq!(ran.warnings(), ["deployment_state_shard_kept"]);
            let warning = &ran.done().warnings[0].message;
            assert!(warning.contains("rule 42 ('Rule before')"), "{warning}");
            assert!(
                warning.ends_with(
                    "rule 43 ('Rule between'), which this change made before, is disabled"
                ),
                "{warning}"
            );
        }
    }
}

/// #4535: a tuning this change made leaves no policy: its name there is the
/// tuned rule's.
#[test]
fn a_kept_disable_that_adopts_a_third_name_leaves_a_tunings_base_rule_running() {
    let stand = third_name_stand();
    stand.hold_tuning(43, BETWEEN, &[]);
    let mut request = disabling_third_name("42");
    request.recorded = request.recorded.map(|recorded| recorded.with_tuning(true));
    let ran = run(&stand, request);
    assert_eq!(ran.done().remote_id.as_deref(), Some("9"));
    assert_eq!(stand.policy_names(), [OLD, BETWEEN], "{:?}", ran.calls);
}

/// #4535: whichever policy update fails, the rerun from what the run recorded
/// still takes both rules out of the policy.
#[test]
fn a_kept_disable_of_a_third_name_cut_short_is_finished_by_the_rerun() {
    for taken in [0, 1] {
        let stand = third_name_stand();
        stand.arm(|held| held.policy_fails_after = Some(taken));
        let ran = run(&stand, disabling_third_name("42"));
        let failure = &ran.result.as_ref().unwrap_err().failure;
        assert_eq!(failure.code, "sysdig_deploy_partial", "{taken}");
        assert_eq!(
            failure.message.contains("remove 'Rule between' from"),
            taken == 0,
            "{}",
            failure.message
        );
        let partial = ran.result.as_ref().unwrap_err().partial.as_deref();
        let next = match partial.and_then(DeployOutcome::sysdig) {
            None => disabling_third_name("42"),
            Some(binding) => bound(Operation::Disable, &binding.id)
                .with_recorded(Some(binding.recorded.clone()))
                .keeping_bound(kept())
                .with_shard_bound("42"),
        };
        let ran = run(&stand, next);
        assert_eq!(ran.done().remote_id.as_deref(), Some("9"), "{taken}");
        assert_eq!(stand.policy_names(), [OLD], "{taken}: {:?}", ran.calls);
    }
}

/// #4507: with a replacement pending too, a new rule the tenant still lists is
/// not gone: neither it nor the old rule is touched, and no copy is taken.
#[test]
fn a_rule_to_disable_still_listed_with_a_replacement_pending_writes_nothing() {
    let stand = Stand::new();
    old_rule_and_copy(&stand);
    stand.arm(|held| {
        held.lookup = Some((
            200,
            json!([
                {"id": 43, "name": NAME, "origin": "Secure UI", "tags": [MARK]},
                {"id": 9, "name": NAME, "origin": "Secure UI", "tags": [MARK]},
            ])
            .to_string(),
        ));
    });
    let ran = run(&stand, disabling_pending());
    assert_eq!(ran.failure().code, sysdig::RULE_LOOKUP_FAILED);
    assert!(ran.failure().message.contains("Sysdig rule 43"));
    assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
}

#[test]
fn a_lost_rule_to_disable_with_two_copies_or_a_failed_lookup_writes_nothing() {
    let stand = Stand::new();
    old_rule_and_copy(&stand);
    stand.hold(10, NAME, &[MARK], json!({}));
    let ran = run(&stand, disabling_pending());
    assert_eq!(ran.failure().code, sysdig::RULE_DUPLICATED);
    assert!(ran.failure().message.contains("9, 10"));
    assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);

    stand.arm(|held| held.lookup = Some((500, "boom".into())));
    let ran = run(&stand, disabling_pending());
    assert_eq!(ran.failure().code, sysdig::RULE_LOOKUP_FAILED);
    assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
}

#[test]
fn a_lost_rule_to_disable_with_no_copy_or_no_marker_retires_the_old_rule_only() {
    let unmarked =
        request(Operation::Disable, "43", NAME, false).with_recorded(disabling_pending().recorded);
    // Each run looks up the old rule's name before it leaves the policies
    // (sysdig-1.25, Retire one rule); a marked request also looks up its own.
    for (request, lookups) in [(disabling_pending(), 2), (unmarked, 1)] {
        let stand = Stand::new();
        old_rule(&stand);
        // A rule of the name that carries no marker is no copy.
        stand.hold(9, NAME, &[], json!({}));
        let ran = run(&stand, request);
        assert_eq!(ran.warnings(), ["sysdig_rule_missing"]);
        assert!(ran.events().is_empty(), "{:?}", ran.events());
        assert_eq!(ran.done().remote_id, None);
        assert_eq!(ran.lookups(), lookups, "{:?}", ran.calls);
        assert_eq!(
            ran.count("GET /api/secure/rules/groups?name=Rule+before"),
            1,
            "{:?}",
            ran.calls
        );
        assert_eq!(ran.count("PUT /api/secure/rules/9"), 0);
        assert_eq!(ran.count("DELETE /api/secure/rules/42"), 1);
        assert_eq!(ran.count("POST"), 0);
        assert!(stand.rule(42).is_none());
    }
}

#[test]
fn a_request_with_no_marker_recreates_a_lost_rule_and_forgets_one_to_disable() {
    let stand = Stand::new();
    // A marked copy is not looked for.
    stand.hold(9, "Elsewhere", &[MARK], json!({}));
    let ran = run(&stand, request(Operation::Update, "42", NAME, false));
    assert_eq!(ran.warnings(), ["sysdig_rule_recreated"]);
    assert_eq!(ran.done().remote_id.as_deref(), Some("500"));

    let ran = run(
        &Stand::new(),
        request(Operation::Disable, "42", NAME, false),
    );
    assert_eq!(ran.warnings(), ["sysdig_rule_missing"]);
    assert_eq!(ran.done().remote_id, None);
    assert_eq!(ran.writes().len(), 0, "{:?}", ran.calls);
}
