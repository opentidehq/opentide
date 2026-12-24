//! Sysdig's policy membership against deployment state (#3448, sysdig-1.1
//! Reconcile, Disable, Delete and prune): a stand-in tenant with several
//! policies that, as Sysdig does, refuses to delete a rule a policy still
//! holds (`400`, `still being used by policies`). The cases are the live
//! review's: T5 (a move from policy A to B leaves A), T6 (a disable leaves
//! every recorded and desired policy), T7 (a delete leaves every policy that
//! holds the rule first) and T17 (a prune, which has no block, does too).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

use opentide_connectors::Platform as _;
use opentide_connectors::connector::{DeployRequest, Operation, TenantContext};
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{
    self, Action, Client, IdChange, PolicyIndex, RuleDeploy, RuleOutcome,
};
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use opentide_workspace::state::sysdig::Recorded;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");
const NAME: &str = "Shell in container (opentide)";

/// What the stand-in tenant holds.
#[derive(Default)]
struct Held {
    rules: BTreeMap<i64, Value>,
    next_id: i64,
    policies: BTreeMap<i64, Value>,
    /// Policies the listing names that answer `404` by id (deleted since).
    gone: BTreeSet<i64>,
    /// Policies whose `PUT` answers this status.
    broken: BTreeMap<i64, u16>,
    /// `DELETE`s refused `400` whatever the policies hold (a policy joined
    /// the rule after it was listed).
    joined_meanwhile: u32,
    /// `DELETE`s refused `400` for another reason.
    refused: bool,
    /// What a `GET` of a rule answers instead of the rule, when set.
    read: Option<wiremock::ResponseTemplate>,
    /// What the rule-name lookup answers instead of the rules, when set.
    lookup: Option<wiremock::ResponseTemplate>,
}

#[derive(Clone, Default)]
struct Stand(Arc<Mutex<Held>>);

fn policy(id: i64, names: &[&str]) -> Value {
    json!({
        "id": id,
        "name": format!("policy {id}"),
        "type": "falco",
        "version": 1,
        "isDefault": false,
        "templateId": 0,
        "ruleNames": names,
        "rules": names.iter().map(|name| json!({"ruleName": name, "enabled": true})).collect::<Vec<_>>(),
    })
}

fn rule_body(name: &str, append: bool) -> Value {
    json!({
        "name": name,
        "description": "Detects a shell.",
        "tags": ["container"],
        "details": {
            "ruleType": "FALCO",
            "append": append,
            "source": "syscall",
            "condition": {"condition": "spawned_process and container", "components": []},
            "output": "shell (user=%user.name)",
            "priority": "warning",
        },
    })
}

impl Stand {
    /// A tenant with *policies* (`(id, rule names)`) and rule 42, named
    /// [`NAME`].
    fn new(policies: &[(i64, &[&str])]) -> Self {
        let stand = Self::default();
        {
            let mut held = stand.0.lock().unwrap();
            held.next_id = 43;
            let mut rule = rule_body(NAME, false);
            rule["id"] = 42.into();
            rule["version"] = 3.into();
            held.rules.insert(42, rule);
            for (id, names) in policies {
                held.policies.insert(*id, policy(*id, names));
            }
        }
        stand
    }

    fn with(self, change: impl FnOnce(&mut Held)) -> Self {
        change(&mut self.0.lock().unwrap());
        self
    }

    /// The policies holding *name*, by id.
    fn holding(&self, name: &str) -> Vec<i64> {
        let held = self.0.lock().unwrap();
        held.policies
            .iter()
            .filter(|(_, policy)| {
                policy["ruleNames"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|held| held == name)
            })
            .map(|(id, _)| *id)
            .collect()
    }

    fn has_rule(&self, id: i64) -> bool {
        self.0.lock().unwrap().rules.contains_key(&id)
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

impl wiremock::Respond for Stand {
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        use wiremock::ResponseTemplate;
        let mut held = self.0.lock().unwrap();
        let verb = request.method.as_str();
        let path = request.url.path();
        let body = || request.body_json::<Value>().unwrap();
        let tail = |prefix: &str| {
            path.strip_prefix(prefix)
                .and_then(|id| id.parse::<i64>().ok())
        };
        if let Some(id) = tail("/api/v2/policies/") {
            if held.gone.contains(&id) || !held.policies.contains_key(&id) {
                return ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#);
            }
            return match verb {
                "GET" => ResponseTemplate::new(200).set_body_json(&held.policies[&id]),
                "PUT" if held.broken.contains_key(&id) => {
                    ResponseTemplate::new(held.broken[&id]).set_body_string(r#"{"message":"down"}"#)
                }
                "PUT" => {
                    let mut taken = body();
                    let version = held.policies[&id]["version"].as_i64().unwrap() + 1;
                    taken["version"] = version.into();
                    held.policies.insert(id, taken.clone());
                    ResponseTemplate::new(200).set_body_json(taken)
                }
                _ => ResponseTemplate::new(405),
            };
        }
        if let Some(id) = tail("/api/secure/rules/") {
            if verb == "GET"
                && let Some(read) = held.read.clone()
            {
                return read;
            }
            let Some(rule) = held.rules.get(&id).cloned() else {
                return ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#);
            };
            return match verb {
                "GET" => ResponseTemplate::new(200).set_body_json(rule),
                "DELETE" => {
                    // A tuning shares its base rule's name: the policies
                    // holding that name hold the base rule.
                    let name = rule["name"].as_str().unwrap().to_owned();
                    let tuning = rule["details"]["append"] == true;
                    let holds = !tuning
                        && held.policies.values().any(|policy| {
                            policy["ruleNames"]
                                .as_array()
                                .unwrap()
                                .iter()
                                .any(|held| *held == name)
                        });
                    if held.refused {
                        return ResponseTemplate::new(400)
                            .set_body_string(r#"{"message":"Rule is managed by Sysdig"}"#);
                    }
                    if held.joined_meanwhile > 0 || holds {
                        held.joined_meanwhile = held.joined_meanwhile.saturating_sub(1);
                        return ResponseTemplate::new(400).set_body_string(
                            r#"{"message":"Rule is still being used by policies: policy 9"}"#,
                        );
                    }
                    held.rules.remove(&id);
                    ResponseTemplate::new(204)
                }
                "PUT" => {
                    let mut taken = body();
                    taken["name"] = rule["name"].clone();
                    taken["version"] = (rule["version"].as_i64().unwrap() + 1).into();
                    held.rules.insert(id, taken.clone());
                    ResponseTemplate::new(200).set_body_json(taken)
                }
                _ => ResponseTemplate::new(405),
            };
        }
        match (verb, path) {
            // The preflight's name check (#3451): the rules of that name.
            ("GET", "/api/secure/rules/groups") => named(&held, request),
            ("GET", "/api/v2/policies") => {
                let listed: Vec<Value> = held.policies.values().cloned().collect();
                ResponseTemplate::new(200).set_body_json(listed)
            }
            ("POST", "/api/secure/rules") => {
                let id = held.next_id;
                held.next_id += 1;
                let mut rule = body();
                rule["id"] = id.into();
                rule["version"] = 1.into();
                held.rules.insert(id, rule.clone());
                ResponseTemplate::new(200).set_body_json(rule)
            }
            _ => ResponseTemplate::new(404).set_body_string(r#"{"message":"no route"}"#),
        }
    }
}

/// The rule-name lookup (#3451, the preflight's name check): the rules of
/// the name asked for, or what the stand is told to answer instead.
fn named(held: &Held, request: &wiremock::Request) -> wiremock::ResponseTemplate {
    if let Some(lookup) = &held.lookup {
        return lookup.clone();
    }
    let name = request
        .url
        .query_pairs()
        .find(|(key, _)| key == "name")
        .map(|(_, value)| value.into_owned())
        .unwrap_or_default();
    let named: Vec<Value> = held
        .rules
        .values()
        .filter(|rule| rule["name"] == name.as_str())
        .cloned()
        .collect();
    wiremock::ResponseTemplate::new(200).set_body_json(named)
}

/// The tenant *server* serves, its setup's policies *setup* (ids as TOML).
fn tenant(
    server: &wiremock::MockServer,
    setup: &str,
) -> (opentide_connectors::Tenant, opentide_connectors::HttpClient) {
    tenant_at(&server.uri(), setup)
}

/// The tenant at *url*, its setup's policies *setup* (ids as TOML).
fn tenant_at(
    url: &str,
    setup: &str,
) -> (opentide_connectors::Tenant, opentide_connectors::HttpClient) {
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n{setup}"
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
    (tenant, http)
}

/// What deployment state recorded for rule 42: [`NAME`] in *policies*.
fn recorded(policies: &[i64]) -> Option<Recorded> {
    Some(Recorded::new(NAME, policies))
}

/// A rule of *action* wanting *desired*, with what state *recorded*.
fn rule(action: Action, desired: &[i64], recorded: Option<Recorded>) -> RuleDeploy {
    RuleDeploy {
        action,
        body: serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
        name: NAME.to_owned(),
        tuning: false,
        disable: false,
        policies: desired.iter().map(i64::to_string).collect(),
        by_type: None,
        recorded,
        recreate_refusal: None,
    }
}

fn update() -> Action {
    Action::Update("42".to_owned())
}

/// *rules* deployed in order through one client (one tenant run, one policy
/// listing): their outcomes and the requests sent.
fn deploy(stand: &Stand, rules: &[RuleDeploy]) -> (Vec<RuleOutcome>, Vec<String>) {
    let (rt, server) = stand.serve();
    let (tenant, http) = tenant(&server, "");
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let index = PolicyIndex::default();
    let client = Client::new(cx, &index);
    let outcomes = rules
        .iter()
        .map(|rule| block_on(client.deploy(rule)).unwrap().unwrap())
        .collect();
    let requests = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect();
    (outcomes, requests)
}

fn policies_of(outcome: &RuleOutcome) -> Option<Vec<i64>> {
    outcome
        .binding
        .as_ref()
        .map(|binding| binding.policies.clone())
}

/// T5: the block's policies change from 101 to 102: the rule joins 102 and
/// leaves 101, where it would keep alerting, and 102 is recorded.
#[test]
fn a_move_joins_the_new_policy_and_leaves_the_recorded_one() {
    let stand = Stand::new(&[(101, &[NAME, "Other"]), (102, &["Other"])]);
    let (outcomes, requests) = deploy(&stand, &[rule(update(), &[102], recorded(&[101]))]);
    let outcome = &outcomes[0];
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(policies_of(outcome), Some(vec![102]));
    assert_eq!(outcome.warnings, []);
    assert_eq!(stand.holding(NAME), [102]);
    assert_eq!(stand.holding("Other"), [101, 102], "other rules stay");
    // The rule is unchanged: no rule PUT, the policies only; one listing.
    assert_eq!(
        requests,
        [
            "GET /api/secure/rules/42",
            "GET /api/v2/policies",
            "GET /api/v2/policies/102",
            "PUT /api/v2/policies/102",
            "GET /api/v2/policies/102",
            "GET /api/v2/policies/101",
            "PUT /api/v2/policies/101",
            "GET /api/v2/policies/101",
        ]
    );
}

/// Reconcile never leaves a policy state does not record: one joined by hand
/// keeps the rule, and is named by `sysdig_policy_unrecorded`.
#[test]
fn a_policy_joined_by_hand_is_left_alone_and_named() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[]), (103, &[NAME])]);
    let (outcomes, _) = deploy(&stand, &[rule(update(), &[102], recorded(&[101]))]);
    let outcome = &outcomes[0];
    assert_eq!(policies_of(outcome), Some(vec![102]));
    assert_eq!(stand.holding(NAME), [102, 103]);
    assert_eq!(outcome.warnings.len(), 1, "{:?}", outcome.warnings);
    assert_eq!(outcome.warnings[0].event, "sysdig_policy_unrecorded");
    assert_eq!(
        outcome.warnings[0].detail,
        "the rule is also in policies deployment state does not record, which deploy leaves \
         alone: 103 ('policy 103')"
    );
}

/// A desired policy that already held the rule by hand is adopted: recorded,
/// with no write; a later move leaves it.
#[test]
fn a_desired_policy_already_holding_the_rule_is_adopted_without_a_write() {
    let stand = Stand::new(&[(101, &[NAME])]);
    let (outcomes, requests) = deploy(&stand, &[rule(update(), &[101], recorded(&[]))]);
    assert_eq!(policies_of(&outcomes[0]), Some(vec![101]));
    assert_eq!(outcomes[0].warnings, []);
    assert!(
        !requests.iter().any(|request| request.starts_with("PUT")),
        "{requests:?}"
    );
}

/// A request with no binding recorded (the SDK's, with no state) has no
/// policy to leave: it joins, leaves nothing, and names every other policy
/// holding the rule.
#[test]
fn a_request_with_no_binding_joins_and_leaves_nothing() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[])]);
    let (outcomes, _) = deploy(&stand, &[rule(update(), &[102], None)]);
    let outcome = &outcomes[0];
    assert_eq!(outcome.failure, None);
    assert_eq!(policies_of(outcome), Some(vec![102]));
    assert_eq!(stand.holding(NAME), [101, 102]);
    assert_eq!(outcome.warnings[0].event, "sysdig_policy_unrecorded");
    assert!(outcome.warnings[0].detail.ends_with("101 ('policy 101')"));
}

/// A recorded policy deleted in the console counts as left: one the listing
/// no longer names gets no request, one that answers `404` by id is read
/// once; neither stays recorded.
#[test]
fn a_recorded_policy_gone_counts_as_left() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[]), (103, &[NAME])]).with(|held| {
        held.gone.insert(103);
    });
    let (outcomes, requests) = deploy(
        &stand,
        &[rule(update(), &[102], recorded(&[101, 103, 104]))],
    );
    let outcome = &outcomes[0];
    assert_eq!(outcome.failure, None);
    assert_eq!(policies_of(outcome), Some(vec![102]));
    assert!(requests.contains(&"GET /api/v2/policies/103".to_owned()));
    assert!(
        !requests.iter().any(|request| request.contains("/104")),
        "{requests:?}"
    );
}

/// T6: a disable leaves every policy recorded or desired, a desired one
/// joined by hand included, and records none; a policy in neither keeps the
/// rule, which still runs there, and is named.
#[test]
fn a_disable_leaves_every_recorded_and_desired_policy() {
    let stand = Stand::new(&[
        (101, &[NAME]),
        (102, &[NAME]),
        (103, &[NAME]),
        (104, &["Other"]),
    ]);
    let mut disabled = rule(update(), &[102], recorded(&[101]));
    disabled.disable = true;
    let (outcomes, _) = deploy(&stand, &[disabled]);
    let outcome = &outcomes[0];
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(policies_of(outcome), Some(vec![]));
    assert_eq!(stand.holding(NAME), [103]);
    assert!(stand.has_rule(42), "a disable deletes nothing");
    assert_eq!(outcome.warnings[0].event, "sysdig_policy_unrecorded");
    assert!(
        outcome.warnings[0]
            .detail
            .starts_with(&format!("the rule '{NAME}' is still active in policies")),
        "{}",
        outcome.warnings[0].detail
    );
}

/// T7: a delete leaves every policy whose rule names hold the rule, recorded
/// or not (Sysdig refuses the delete otherwise), then deletes it.
#[test]
fn a_delete_leaves_every_holding_policy_first() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[]), (104, &[NAME, "Other"])]);
    let (outcomes, requests) = deploy(
        &stand,
        &[rule(Action::Delete(permit("42")), &[102], recorded(&[101]))],
    );
    let outcome = &outcomes[0];
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Forget);
    assert!(!stand.has_rule(42));
    assert_eq!(stand.holding(NAME), Vec::<i64>::new());
    assert_eq!(stand.holding("Other"), [104]);
    assert_eq!(
        requests.last().map(String::as_str),
        Some("DELETE /api/secure/rules/42")
    );
    // The desired policy that does not hold it is not read.
    assert!(
        !requests.iter().any(|request| request.contains("/102")),
        "{requests:?}"
    );
}

/// A tuning's name is its base rule's: its delete leaves no policy, whose
/// rule names hold the rule it tunes, and looks up no other rule of the name
/// (sysdig-1.25, Retire one rule).
#[test]
fn a_tuning_delete_leaves_the_policies_of_the_rule_it_tunes_alone() {
    let stand = Stand::new(&[(101, &["Base rule"])]).with(|held| {
        let mut tuning = rule_body("Base rule", true);
        tuning["id"] = 50.into();
        tuning["version"] = 1.into();
        held.rules.insert(50, tuning);
    });
    let mut tuning = rule(Action::Delete(permit("50")), &[], None);
    tuning.name = "Base rule".to_owned();
    tuning.tuning = true;
    tuning.body = serde_json::to_vec(&rule_body("Base rule", true)).unwrap();
    let (outcomes, requests) = deploy(&stand, &[tuning]);
    assert_eq!(outcomes[0].state, IdChange::Forget);
    assert_eq!(stand.holding("Base rule"), [101]);
    assert_eq!(
        requests,
        ["GET /api/secure/rules/50", "DELETE /api/secure/rules/50"]
    );
}

/// Retire one rule, step 1 (sysdig-1.25): a delete whose name another rule
/// that is not a tuning holds, custom or Sysdig's own, fails with
/// `sysdig_rule_name_taken` naming it, writes nothing and keeps the binding:
/// leaving the policies would take that rule out of them too.
#[test]
fn a_delete_whose_name_another_rule_holds_fails_with_nothing_written() {
    for origin in ["Secure UI", "Sysdig"] {
        let stand = Stand::new(&[(101, &[NAME])]).with(|held| {
            let mut other = rule_body(NAME, false);
            other["id"] = 60.into();
            other["origin"] = origin.into();
            held.rules.insert(60, other);
        });
        let (outcomes, requests) = deploy(
            &stand,
            &[rule(Action::Delete(permit("42")), &[], recorded(&[101]))],
        );
        let outcome = &outcomes[0];
        assert_eq!(outcome.state, IdChange::Keep, "{origin}");
        assert!(outcome.landed.is_empty(), "{:?}", outcome.landed);
        let failure = outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, "sysdig_rule_name_taken");
        assert!(
            failure.message.contains("with rule(s) 60"),
            "{}",
            failure.message
        );
        assert_eq!(
            requests,
            ["GET /api/secure/rules/42", "GET /api/secure/rules/groups"]
        );
        assert!(stand.has_rule(42));
        assert_eq!(stand.holding(NAME), [101]);
    }
}

/// The retire's lookup is sent afresh (sysdig-1.25, Retire one rule): the
/// [`PolicyIndex`] outlives a run, so the lookup an earlier step kept, which
/// listed the rule alone, is not what a delete decides from once a second
/// rule of the name was made in Sysdig.
#[test]
fn a_delete_looks_the_name_up_again_whatever_the_run_kept() {
    let stand = Stand::new(&[(101, &[NAME])]);
    let (rt, server) = stand.serve();
    let (tenant, http) = tenant(&server, "");
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let index = PolicyIndex::default();
    let client = Client::new(cx, &index);
    // A create of the name is refused: its lookup, rule 42 alone, is kept.
    let created = block_on(client.deploy(&rule(Action::Create, &[101], None)))
        .unwrap()
        .unwrap();
    assert_eq!(created.failure.unwrap().code, "sysdig_rule_name_taken");
    drop(stand.clone().with(|held| {
        let mut other = rule_body(NAME, false);
        other["id"] = 60.into();
        held.rules.insert(60, other);
    }));
    let delete = rule(Action::Delete(permit("42")), &[], recorded(&[101]));
    let deleted = block_on(client.deploy(&delete)).unwrap().unwrap();
    let failure = deleted.failure.unwrap();
    assert_eq!(failure.code, "sysdig_rule_name_taken");
    assert!(
        failure.message.contains("with rule(s) 60"),
        "{}",
        failure.message
    );
    assert_eq!(deleted.state, IdChange::Keep);
    let requests: Vec<String> = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect();
    assert_eq!(
        requests,
        [
            "GET /api/v2/policies",
            "GET /api/secure/rules/groups",
            "GET /api/secure/rules/42",
            "GET /api/secure/rules/groups",
        ]
    );
    assert!(stand.has_rule(42));
    assert_eq!(stand.holding(NAME), [101]);
}

/// A tuning of the name holds it with the rule it tunes, not against it: the
/// delete goes on.
#[test]
fn a_delete_whose_name_only_a_tuning_shares_retires_the_rule() {
    let stand = Stand::new(&[(101, &[NAME])]).with(|held| {
        let mut tuning = rule_body(NAME, true);
        tuning["id"] = 61.into();
        held.rules.insert(61, tuning);
    });
    let (outcomes, _) = deploy(
        &stand,
        &[rule(Action::Delete(permit("42")), &[], recorded(&[101]))],
    );
    assert_eq!(outcomes[0].failure, None);
    assert_eq!(outcomes[0].state, IdChange::Forget);
    assert!(!stand.has_rule(42));
    assert_eq!(stand.holding(NAME), Vec::<i64>::new());
}

/// A rule-name lookup that fails, or does not answer a list of rules each
/// with an id (a `name`, where listed, being text), fails the delete with `sysdig_rule_lookup_failed`:
/// nothing is written and the binding stays.
#[test]
fn a_delete_whose_name_lookup_fails_writes_nothing() {
    let answers = [
        wiremock::ResponseTemplate::new(500).set_body_string(r#"{"message":"boom"}"#),
        wiremock::ResponseTemplate::new(200).set_body_json(json!({"rules": []})),
        wiremock::ResponseTemplate::new(200).set_body_json(json!([{"id": 42, "name": 7}])),
    ];
    for answer in answers {
        let stand = Stand::new(&[(101, &[NAME])]).with(|held| held.lookup = Some(answer));
        let (outcomes, requests) = deploy(
            &stand,
            &[rule(Action::Delete(permit("42")), &[], recorded(&[101]))],
        );
        let outcome = &outcomes[0];
        assert_eq!(outcome.state, IdChange::Keep);
        let failure = outcome.failure.as_ref().unwrap();
        assert_eq!(
            failure.code, "sysdig_rule_lookup_failed",
            "{}",
            failure.message
        );
        assert!(
            requests.iter().all(|request| request.starts_with("GET ")),
            "{requests:?}"
        );
        assert!(stand.has_rule(42));
        assert_eq!(stand.holding(NAME), [101]);
    }
}

/// A delete Sysdig still refuses (a policy joined the rule after the listing)
/// fails with `sysdig_rule_in_use`, and the binding stays.
#[test]
fn a_delete_refused_as_in_use_fails_with_its_code() {
    let stand = Stand::new(&[(101, &[])]).with(|held| held.joined_meanwhile = 1);
    let (outcomes, _) = deploy(
        &stand,
        &[rule(Action::Delete(permit("42")), &[], recorded(&[]))],
    );
    let outcome = &outcomes[0];
    assert_eq!(outcome.state, IdChange::Keep);
    let failure = outcome.failure.as_ref().unwrap();
    assert_eq!(failure.code, "sysdig_rule_in_use");
    assert_eq!(failure.status, Some(400));
    assert!(
        failure.message.contains("still being used by policies"),
        "{}",
        failure.message
    );
    assert!(stand.has_rule(42));
}

/// A join that fails part-way records the created rule in the policies it
/// joined before, and in the one whose write a `500` answered: it may have
/// landed (#4783). One the tenant refused did not.
#[test]
fn a_failed_join_records_the_policies_that_landed() {
    for (status, policies) in [(500, &[101, 102][..]), (400, &[101]), (422, &[101])] {
        let stand = Stand::new(&[(101, &[]), (102, &[])]).with(|held| {
            held.broken.insert(102, status);
            // A create's name must be free (the preflight, #3451).
            held.rules.remove(&42);
        });
        let (outcomes, _) = deploy(&stand, &[rule(Action::Create, &[101, 102], None)]);
        let outcome = &outcomes[0];
        assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
        assert_eq!(policies_of(outcome), Some(policies.to_vec()), "{status}");
        assert_eq!(outcome.failure.as_ref().unwrap().status, Some(status));
    }
}

/// A create records the rule in no policy before it joins any, then the
/// desired ones; a tuning records none.
#[test]
fn a_create_records_its_desired_policies_and_a_tuning_none() {
    let stand = Stand::new(&[(101, &[])]).with(|held| {
        // A create's name must be free (the preflight, #3451).
        held.rules.remove(&42);
    });
    let mut tuning = rule(Action::Create, &[101], None);
    tuning.tuning = true;
    tuning.name = "Base rule".to_owned();
    tuning.body = serde_json::to_vec(&rule_body("Base rule", true)).unwrap();
    let (outcomes, _) = deploy(&stand, &[rule(Action::Create, &[101], None), tuning]);
    assert_eq!(policies_of(&outcomes[0]), Some(vec![101]));
    assert_eq!(policies_of(&outcomes[1]), Some(vec![]));
    assert_eq!(outcomes[1].binding.as_ref().unwrap().name, "Base rule");
    assert_eq!(stand.holding("Base rule"), Vec::<i64>::new());
}

/// The run lists the policies once and decides from that listing plus its
/// own writes: after a move from 101 to 102, a delete in the same run leaves
/// 102, which the listing did not show holding the rule, and not 101.
#[test]
fn a_run_decides_from_its_one_listing_and_its_own_writes() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[])]);
    let (outcomes, requests) = deploy(
        &stand,
        &[
            rule(update(), &[102], recorded(&[101])),
            rule(Action::Delete(permit("42")), &[], recorded(&[102])),
        ],
    );
    assert_eq!(outcomes[1].failure, None);
    assert!(!stand.has_rule(42));
    let listings = requests
        .iter()
        .filter(|request| *request == "GET /api/v2/policies")
        .count();
    assert_eq!(listings, 1, "{requests:?}");
    let after_move = requests
        .iter()
        .position(|request| request == "GET /api/secure/rules/42")
        .unwrap();
    let delete_part: Vec<&String> = requests[after_move + 1..]
        .iter()
        .skip_while(|request| !request.ends_with("/101"))
        .skip_while(|request| request.ends_with("/101"))
        .collect();
    // The delete reads the rule first, to tell it held from gone (#3849),
    // then looks up the rules of its name (sysdig-1.25, Retire one rule).
    assert_eq!(
        delete_part,
        [
            "GET /api/secure/rules/42",
            "GET /api/secure/rules/groups",
            "GET /api/v2/policies/102",
            "PUT /api/v2/policies/102",
            "GET /api/v2/policies/102",
            "DELETE /api/secure/rules/42",
        ]
    );
}

/// What Sysdig answers the read of a rule it does not have.
fn not_found() -> wiremock::ResponseTemplate {
    wiremock::ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#)
}

/// #3849: a delete of a rule Sysdig no longer has. Its read answers `404`,
/// which a route answers too, so the tenant's rule-name lookup is read: a
/// list in which no rule has the id confirms it gone. Nothing is written:
/// no policy is left (Sysdig refuses to delete a rule a policy holds, so a
/// policy that holds the name holds another rule of that name) and no
/// `DELETE` is sent. The id is forgotten and the deploy is `RULE_GONE`.
#[test]
fn a_delete_of_a_rule_sysdig_no_longer_has_writes_nothing_and_is_gone() {
    // No rule of the name at all, or another rule of the name (77).
    for other in [false, true] {
        let stand = Stand::new(&[(101, &[NAME])]).with(|held| {
            held.rules.remove(&42);
            if other {
                let mut rule = rule_body(NAME, false);
                rule["id"] = 77.into();
                held.rules.insert(77, rule);
            }
        });
        let (outcomes, requests) = deploy(
            &stand,
            &[rule(Action::Delete(permit("42")), &[], recorded(&[101]))],
        );
        let outcome = &outcomes[0];
        assert_eq!(outcome.failure, None, "{other}");
        assert_eq!(outcome.state, IdChange::Forget, "{other}");
        assert!(outcome.gone, "{other}");
        assert_eq!(outcome.landed, Vec::<String>::new(), "{other}");
        assert_eq!(
            requests,
            ["GET /api/secure/rules/42", "GET /api/secure/rules/groups"],
            "{other}"
        );
        assert_eq!(stand.holding(NAME), [101], "{other}");

        // Through the deployer: `RULE_GONE`, naming the rule.
        let request = DeployRequest::delete("42").with_recorded(recorded(&[101]));
        let done = through_deployer(&stand, "", request).unwrap();
        assert!(done.gone(), "{other}");
        let events: Vec<_> = done
            .events
            .iter()
            .map(|event| (event.name.as_str(), event.fields.clone()))
            .collect();
        assert_eq!(
            events,
            [("rule_gone", vec![("rule_id".to_owned(), "42".to_owned())])]
        );
    }
}

/// A delete of a rule Sysdig holds is no gone rule: its read answers it,
/// and, once the rule-name lookup lists no other rule of its name
/// (sysdig-1.25, Retire one rule), it leaves its policies and is deleted.
#[test]
fn a_delete_of_a_rule_the_read_answers_retires_it() {
    let stand = Stand::new(&[(101, &[NAME])]);
    let (outcomes, requests) = deploy(
        &stand,
        &[rule(Action::Delete(permit("42")), &[], recorded(&[101]))],
    );
    let outcome = &outcomes[0];
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Forget);
    assert!(!outcome.gone);
    assert_eq!(
        outcome.landed,
        [
            "left policy 101 ('policy 101')".to_owned(),
            "rule 42 deleted".to_owned()
        ]
    );
    assert!(!stand.has_rule(42));
    assert_eq!(stand.holding(NAME), Vec::<i64>::new());
    assert_eq!(
        requests,
        [
            "GET /api/secure/rules/42",
            "GET /api/secure/rules/groups",
            "GET /api/v2/policies",
            "GET /api/v2/policies/101",
            "PUT /api/v2/policies/101",
            "GET /api/v2/policies/101",
            "DELETE /api/secure/rules/42",
        ]
    );
}

/// A read that answers `404` while the rule-name lookup still lists the id
/// is the read path's, not an absent rule (#3849): the rule fails with
/// nothing written and keeps its binding, since the `DELETE` on that same
/// path would take its own `404` for done.
#[test]
fn a_delete_whose_read_says_404_but_the_lookup_lists_the_id_fails() {
    let stand = Stand::new(&[(101, &[NAME])]).with(|held| held.read = Some(not_found()));
    let (outcomes, requests) = deploy(
        &stand,
        &[rule(Action::Delete(permit("42")), &[], recorded(&[101]))],
    );
    let outcome = &outcomes[0];
    assert_eq!(outcome.state, IdChange::Keep);
    assert!(!outcome.gone);
    assert_eq!(outcome.landed, Vec::<String>::new());
    let failure = outcome.failure.as_ref().unwrap();
    assert_eq!(failure.status, Some(404));
    assert_eq!(
        failure.message,
        "read rule 42 answered 404, but the rule-name lookup still lists it"
    );
    assert_eq!(
        requests,
        ["GET /api/secure/rules/42", "GET /api/secure/rules/groups"]
    );
    assert!(stand.has_rule(42));
    assert_eq!(stand.holding(NAME), [101]);
}

/// A delete whose read or lookup does not confirm the rule gone fails it,
/// writes nothing and keeps the binding (#3849): a read refused otherwise
/// than `404`, a lookup that fails, one that is not a list, or that lists a
/// rule without an id.
#[test]
fn a_delete_the_tenant_does_not_confirm_gone_fails_and_writes_nothing() {
    let reply = |status: u16, body: &str| {
        wiremock::ResponseTemplate::new(status).set_body_string(body.to_owned())
    };
    let unreadable = "look up rule name 'Shell in container (opentide)' to confirm rule 42 gone: \
                      the response is not a list of rules with their ids";
    for (read, lookup, status, message) in [
        (
            Some(reply(500, r#"{"message":"down"}"#)),
            None,
            Some(500),
            "read rule 42",
        ),
        (
            None,
            Some(reply(500, r#"{"message":"down"}"#)),
            Some(500),
            "look up rule name 'Shell in container (opentide)'",
        ),
        (None, Some(reply(200, "{}")), None, unreadable),
        (
            None,
            Some(reply(200, r#"[{"name": "x"}]"#)),
            None,
            unreadable,
        ),
    ] {
        let looked_up = lookup.is_some();
        let stand = Stand::new(&[(101, &[NAME])]).with(|held| {
            held.rules.remove(&42);
            held.read = read;
            held.lookup = lookup;
        });
        let (outcomes, requests) = deploy(
            &stand,
            &[rule(Action::Delete(permit("42")), &[], recorded(&[101]))],
        );
        let outcome = &outcomes[0];
        assert_eq!(outcome.state, IdChange::Keep, "{message}");
        assert!(!outcome.gone, "{message}");
        assert_eq!(outcome.landed, Vec::<String>::new(), "{message}");
        let failure = outcome.failure.as_ref().unwrap();
        assert_eq!(failure.status, status, "{message}");
        assert!(
            failure.message.starts_with(message),
            "{message}: {}",
            failure.message
        );
        let mut expected = vec!["GET /api/secure/rules/42"];
        if looked_up {
            expected.push("GET /api/secure/rules/groups");
        }
        assert_eq!(requests, expected, "{message}");
        assert_eq!(stand.holding(NAME), [101], "{message}");
    }
}

/// The platform's `Deployer` (what `opentide deploy` and `--prune` send
/// through) for a request on rule 42 with *recorded* and *operation*.
fn through_deployer(
    stand: &Stand,
    setup: &str,
    request: DeployRequest,
) -> Result<
    opentide_connectors::connector::DeployOutcome,
    opentide_connectors::connector::DeployError,
> {
    through_deployer_seen(stand, setup, request).0
}

/// [`through_deployer`], and the requests the tenant received.
fn through_deployer_seen(
    stand: &Stand,
    setup: &str,
    request: DeployRequest,
) -> (
    Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    >,
    Vec<String>,
) {
    let (rt, server) = stand.serve();
    let (tenant, http) = tenant(&server, setup);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = sysdig::Sysdig::default();
    let result = block_on(platform.deployer().unwrap().deploy(cx, &request)).unwrap();
    let requests = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect();
    (result, requests)
}

/// T17: `--prune` of a rule whose file is gone sends no body and no
/// policies; the rule leaves every policy that holds it, a policy its block
/// named included, and is deleted.
#[test]
fn a_prune_leaves_every_holding_policy_and_deletes() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[NAME])]);
    let request = DeployRequest::delete("42").with_recorded(recorded(&[101]));
    let done = through_deployer(&stand, "policies = [{ id = 102 }]", request).unwrap();
    assert_eq!(done.remote_id, None);
    assert_eq!(done.sysdig(), None, "a delete leaves no binding");
    assert!(!stand.has_rule(42));
    assert_eq!(stand.holding(NAME), Vec::<i64>::new());
}

/// The `Deployer`'s outcome carries the binding deployment state records:
/// the stored id and the policies reconciled.
#[test]
fn the_deployer_hands_back_the_binding_to_record() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[])]);
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
    )
    .with_policies(Some(vec!["102".to_owned()]))
    .with_recorded(recorded(&[101]));
    let done = through_deployer(&stand, "", request).unwrap();
    let binding = done.sysdig().unwrap();
    assert_eq!(binding.id, "42");
    assert_eq!(binding.recorded, recorded(&[102]).unwrap());
    assert_eq!(stand.holding(NAME), [102]);
}

/// The policies any other entry of deployment state names for the rule count
/// as recorded (#4780, #4781): it leaves those the block does not name. What
/// is known of another rule, or of this one under another name, is not its.
#[test]
fn a_rule_leaves_every_policy_deployment_state_knows_it_in() {
    let stand = Stand::new(&[
        (101, &[NAME]),
        (102, &[]),
        (103, &[NAME]),
        (104, &[NAME]),
        (105, &[NAME]),
    ]);
    let named = |name: &str, policy: i64| {
        opentide_workspace::state::sysdig::Recorded::new(name, vec![policy])
    };
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
    )
    .with_policies(Some(vec!["102".to_owned()]))
    .with_recorded(recorded(&[101]))
    .with_policies_known(vec![
        ("42".to_owned(), named(NAME, 103)),
        ("41".to_owned(), named(NAME, 104)),
        ("42".to_owned(), named("Earlier", 105)),
    ]);
    let done = through_deployer(&stand, "", request).unwrap();
    assert_eq!(done.sysdig().unwrap().recorded, recorded(&[102]).unwrap());
    assert_eq!(stand.holding(NAME), [102, 104, 105]);
}

/// A run that cannot write the shard records of the shard's rule only the
/// policies it put it in: one a person did is production's to adopt, since the
/// change may close (#4780). Any other run adopts it.
#[test]
fn a_pull_request_does_not_record_what_a_person_joined_productions_rule_to() {
    let request = || {
        DeployRequest::new(
            "42",
            Operation::Update,
            serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
        )
        .with_policies(Some(vec!["102".to_owned(), "103".to_owned()]))
        .with_recorded(recorded(&[101]))
    };
    let kept = || {
        let warning =
            opentide_connectors::connector::DeployWarning::new("deployment_state_shard_kept", "");
        request().keeping_bound(warning)
    };
    for (request, policies) in [
        (request(), &[102, 103][..]),
        (kept().with_shard_bound("42"), &[103]),
        // The change's own copy.
        (kept().with_shard_bound("40"), &[102, 103]),
    ] {
        let stand = Stand::new(&[(101, &[NAME]), (102, &[NAME]), (103, &[])]);
        let done = through_deployer(&stand, "", request).unwrap();
        assert_eq!(done.sysdig().unwrap().recorded.policies, policies);
        assert_eq!(stand.holding(NAME), [102, 103]);
    }
}

/// The address of a relay to *server* that cuts the end off the answer to
/// every `PUT`, which *server* has taken by then.
fn cutting_puts(server: std::net::SocketAddr) -> String {
    use std::io::{Read as _, Write as _};
    let relay = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", relay.local_addr().unwrap());
    std::thread::spawn(move || {
        for mut stream in relay.incoming().flatten() {
            let (mut asked, mut byte) = (Vec::new(), [0]);
            while !asked.ends_with(b"\r\n\r\n") && stream.read(&mut byte).unwrap() == 1 {
                asked.push(byte[0]);
            }
            let head = String::from_utf8(asked).unwrap().to_ascii_lowercase();
            let length = head
                .lines()
                .find_map(|line| line.strip_prefix("content-length: "))
                .map_or(0, |length| length.parse().unwrap());
            let mut body = vec![0; length];
            stream.read_exact(&mut body).unwrap();
            // The method and the path are compared as they were sent.
            let (line, headers) = head.split_once("\r\n").unwrap();
            let line = line.replacen(" http/", " HTTP/", 1);
            let (method, rest) = line.split_once(' ').unwrap();
            let method = method.to_ascii_uppercase();
            let mut up = std::net::TcpStream::connect(server).unwrap();
            write!(up, "{method} {rest}\r\nconnection: close\r\n{headers}").unwrap();
            up.write_all(&body).unwrap();
            let mut answer = Vec::new();
            up.read_to_end(&mut answer).unwrap();
            if method == "PUT" {
                answer.truncate(answer.len() - 5);
            }
            stream.write_all(&answer).unwrap();
        }
    });
    url
}

/// #4783: a join whose answer is cut off after its status may have landed, so
/// the failed deploy records it, though the deploy did nothing else.
#[test]
fn a_join_whose_answer_is_cut_off_is_recorded() {
    let stand = Stand::new(&[(101, &[])]);
    let (_rt, server) = stand.serve();
    let (tenant, http) = tenant_at(&cutting_puts(*server.address()), "");
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
    )
    .with_policies(Some(vec!["101".to_owned()]))
    .with_recorded(recorded(&[]));
    let platform = sysdig::Sysdig::default();
    let deployed = block_on(platform.deployer().unwrap().deploy(cx, &request)).unwrap();
    let error = deployed.unwrap_err();
    assert_eq!(stand.holding(NAME), [101]);
    let binding = error.partial.as_deref().unwrap().sysdig().unwrap();
    assert_eq!(binding.recorded.policies, [101]);
}

/// A failed deploy's partial carries the binding as far as it may have got.
#[test]
fn a_failed_deploy_hands_back_the_binding_it_reached() {
    let stand = Stand::new(&[(101, &[]), (102, &[])]).with(|held| {
        held.broken.insert(102, 500);
        // A create's name must be free (the preflight, #3451).
        held.rules.remove(&42);
    });
    let request = DeployRequest::new(
        "ignored",
        Operation::Create,
        serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
    )
    .with_policies(Some(vec!["101".to_owned(), "102".to_owned()]));
    let error = through_deployer(&stand, "", request).unwrap_err();
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some("43"));
    let binding = partial.sysdig().unwrap();
    assert_eq!(binding.id, "43");
    assert_eq!(binding.recorded.policies, [101, 102]);
}

/// An update that fails at a join leaves no new id, warning or event: its
/// partial still carries the binding, with the policies it is or may be in.
#[test]
fn a_failed_update_hands_back_the_binding_alone() {
    let stand = Stand::new(&[(101, &[]), (102, &[])]).with(|held| {
        held.broken.insert(102, 500);
    });
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
    )
    .with_policies(Some(vec!["101".to_owned(), "102".to_owned()]))
    .with_recorded(recorded(&[]));
    let error = through_deployer(&stand, "", request).unwrap_err();
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(partial.warnings, []);
    let binding = partial.sysdig().unwrap();
    assert_eq!(binding.id, "42");
    assert_eq!(binding.recorded.policies, [101, 102]);
}

/// A `400` on the delete for another reason keeps its own failure, not
/// `sysdig_rule_in_use`.
#[test]
fn a_delete_refused_for_another_reason_is_not_in_use() {
    let stand = Stand::new(&[(101, &[])]).with(|held| held.refused = true);
    let (outcomes, _) = deploy(
        &stand,
        &[rule(Action::Delete(permit("42")), &[], recorded(&[]))],
    );
    let failure = outcomes[0].failure.as_ref().unwrap();
    assert_ne!(failure.code, "sysdig_rule_in_use");
    assert_eq!(failure.status, Some(400));
    assert!(stand.has_rule(42));
}

/// A rule in no policy recorded or desired (a disable on a tenant that names
/// none) is still compared with the run's listing once there is one: a
/// policy holding it is named.
#[test]
fn a_rule_in_no_known_policy_is_compared_with_the_run_s_listing() {
    let stand = Stand::new(&[(101, &[NAME])]);
    let mut disable = rule(update(), &[], recorded(&[]));
    disable.disable = true;
    let (outcomes, requests) = deploy(&stand, &[rule(update(), &[101], recorded(&[101])), disable]);
    assert!(
        requests.contains(&"GET /api/v2/policies".to_owned()),
        "{requests:?}"
    );
    let warnings = &outcomes[1].warnings;
    assert_eq!(warnings.len(), 1, "{warnings:?}");
    assert_eq!(warnings[0].event, "sysdig_policy_unrecorded");
    assert!(
        warnings[0].detail.contains("101 ('policy 101')"),
        "{}",
        warnings[0].detail
    );
}

/// A delete sent with a body takes the name from it, not from the rule read:
/// the tenant's rule answers another name here, which no policy holds, while
/// the lookup of the body's name lists it.
#[test]
fn a_delete_with_a_body_leaves_the_policies_holding_its_name() {
    let stand = Stand::new(&[(101, &[NAME])]).with(|held| {
        held.rules.get_mut(&42).unwrap()["name"] = "Renamed on the tenant".into();
        held.lookup = Some(
            wiremock::ResponseTemplate::new(200).set_body_json(json!([{"id": 42, "name": NAME}])),
        );
    });
    let request = DeployRequest::new(
        "42",
        Operation::Delete,
        serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
    );
    through_deployer(&stand, "", request).unwrap();
    assert_eq!(stand.holding(NAME), Vec::<i64>::new());
    assert!(!stand.has_rule(42));
}

/// An update joins under the block's name, not the name the binding
/// recorded (which only a delete prefers).
#[test]
fn an_update_joins_under_the_block_s_name() {
    let stand = Stand::new(&[(101, &[])]);
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&rule_body(NAME, false)).unwrap(),
    )
    .with_policies(Some(vec!["101".to_owned()]))
    .with_recorded(Some(Recorded::new("Old name", Vec::new())));
    through_deployer(&stand, "", request).unwrap();
    assert_eq!(stand.holding(NAME), [101]);
    assert_eq!(stand.holding("Old name"), Vec::<i64>::new());
}

/// A rule to run that names no policy (neither the block nor the tenant) is
/// refused before any write: an update leaves no recorded policy, and a
/// create sends nothing (#3448 review).
#[test]
fn a_rule_to_run_in_no_policy_is_refused_before_any_write() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[NAME])]);
    let (outcomes, requests) = deploy(
        &stand,
        &[
            rule(update(), &[], recorded(&[101, 102])),
            rule(Action::Create, &[], None),
        ],
    );
    for outcome in &outcomes {
        let failure = outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, "sysdig_policy_required", "{failure:?}");
        assert_eq!(outcome.binding, None);
    }
    // Reads only (the rule, the policies): nothing is written.
    assert!(
        requests.iter().all(|request| request.starts_with("GET ")),
        "{requests:?}"
    );
    assert_eq!(stand.holding(NAME), [101, 102]);
}

/// A rule created again (the tenant lost it) is back in every policy that
/// still lists its name: it leaves the recorded ones no longer desired, and
/// none of them is named unrecorded.
#[test]
fn a_rule_created_again_leaves_its_recorded_policies_no_longer_desired() {
    let stand = Stand::new(&[(101, &[NAME]), (102, &[])]).with(|held| {
        held.rules.remove(&42);
    });
    let (outcomes, _) = deploy(&stand, &[rule(update(), &[102], recorded(&[101]))]);
    let outcome = &outcomes[0];
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert_eq!(policies_of(outcome), Some(vec![102]));
    assert_eq!(stand.holding(NAME), [102]);
    let events: Vec<&str> = outcome
        .warnings
        .iter()
        .map(|warning| warning.event)
        .collect();
    assert_eq!(events, ["sysdig_rule_recreated"]);
}

/// A tuning whose binding records a policy (one built by hand: a read
/// refuses it) leaves none: its name is its base rule's, which stays in the
/// policy; it records none.
#[test]
fn a_tuning_leaves_no_policy_its_binding_records() {
    let stand = Stand::new(&[(101, &["Base rule"])]);
    let bound = Recorded::new("Base rule", [101]).with_tuning(true);
    let mut tuning = rule(update(), &[], Some(bound));
    tuning.tuning = true;
    tuning.name = "Base rule".to_owned();
    tuning.body = serde_json::to_vec(&rule_body("Base rule", true)).unwrap();
    stand.0.lock().unwrap().rules.insert(42, {
        let mut held = rule_body("Base rule", true);
        held["id"] = 42.into();
        held["version"] = 1.into();
        held
    });
    let (outcomes, requests) = deploy(&stand, &[tuning]);
    assert_eq!(outcomes[0].failure, None);
    assert_eq!(policies_of(&outcomes[0]), Some(vec![]));
    assert_eq!(stand.holding("Base rule"), [101]);
    assert!(
        !requests
            .iter()
            .any(|request| request.starts_with("PUT /api/v2")),
        "{requests:?}"
    );
}

/// A prune decides from the binding, never from the tenant's rule
/// (deployment-state 1.15): one that is no tuning leaves every policy
/// holding its recorded name, then is deleted. The rule is read first only
/// to tell it held from gone (#3849).
#[test]
fn a_prune_decides_from_the_binding_and_leaves_the_policies_holding_its_name() {
    let stand = Stand::new(&[(101, &[NAME])]);
    let request = DeployRequest::delete("42").with_recorded(recorded(&[101]));
    let (done, requests) = through_deployer_seen(&stand, "", request);
    done.unwrap();
    assert!(!stand.has_rule(42));
    assert_eq!(stand.holding(NAME), Vec::<i64>::new());
    // The read of the rule (held), the lookup of its name (sysdig-1.25,
    // Retire one rule), the listing, the leave (read, write, read back),
    // then the delete.
    assert_eq!(
        requests,
        [
            "GET /api/secure/rules/42",
            "GET /api/secure/rules/groups",
            "GET /api/v2/policies",
            "GET /api/v2/policies/101",
            "PUT /api/v2/policies/101",
            "GET /api/v2/policies/101",
            "DELETE /api/secure/rules/42",
        ]
    );
}

/// A prune of a tuning, which its binding says it is, leaves no policy (they
/// hold the tuned rule, by the same name); the rule is read only to tell it
/// held from gone.
#[test]
fn a_pruned_tuning_leaves_the_tuned_rules_policies_alone() {
    let stand = Stand::new(&[(101, &["Base rule"])]).with(|held| {
        let mut tuning = rule_body("Base rule", true);
        tuning["id"] = 42.into();
        tuning["version"] = 1.into();
        held.rules.insert(42, tuning);
    });
    let binding = Recorded::new("Base rule", []).with_tuning(true);
    let request = DeployRequest::delete("42").with_recorded(Some(binding));
    let (done, requests) = through_deployer_seen(&stand, "", request);
    done.unwrap();
    assert!(!stand.has_rule(42));
    assert_eq!(stand.holding("Base rule"), [101]);
    assert_eq!(
        requests,
        ["GET /api/secure/rules/42", "DELETE /api/secure/rules/42"]
    );
}

/// A tuning's create records `tuning`, and a rule's does not.
#[test]
fn a_tuning_s_binding_says_it_is_one() {
    let stand = Stand::new(&[(101, &[])]).with(|held| {
        held.rules.remove(&42);
    });
    let mut tuning = rule(Action::Create, &[], None);
    tuning.tuning = true;
    tuning.name = "Base rule".to_owned();
    tuning.body = serde_json::to_vec(&rule_body("Base rule", true)).unwrap();
    let (outcomes, _) = deploy(&stand, &[rule(Action::Create, &[101], None), tuning]);
    assert!(!outcomes[0].binding.as_ref().unwrap().tuning);
    let tuned = outcomes[1].binding.as_ref().unwrap();
    assert!(tuned.tuning);
    assert_eq!(tuned.policies, Vec::<i64>::new());
}

/// A block that became a tuning, or stopped being one, as the binding says
/// (not the tenant's copy), is replaced (#3449): the replacement's create is
/// sent, either way, where the stopgap refused before any write.
/// `sysdig_replace.rs` holds the whole sequence.
#[test]
fn an_update_flipping_tuning_is_a_replacement() {
    for (bound, block) in [(true, false), (false, true)] {
        let stand = Stand::new(&[(101, &[NAME])]);
        let mut update = rule(
            update(),
            if block { &[] } else { &[101] },
            Some(Recorded::new(NAME, []).with_tuning(bound)),
        );
        update.tuning = block;
        let (_, requests) = deploy(&stand, &[update]);
        assert!(
            requests.contains(&"POST /api/secure/rules".to_owned()),
            "{bound} -> {block}: {requests:?}"
        );
    }
}
