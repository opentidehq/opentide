//! Sysdig's replacement of a renamed rule (#3449, sysdig-1.1 Replacement):
//! Sysdig keeps a rule's name on update, so a block whose name changed gets
//! a new rule, which joins the desired policies, and only then is the old
//! rule taken out of every policy that holds it and deleted. Each step is
//! failed in turn on a stand-in tenant, to show that a detection is never in
//! zero policies, that what ran is reported (`sysdig_deploy_partial`), and
//! that the next deploy finishes the replacement from deployment state's
//! `replaces`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use opentide_connectors::Platform as _;
use opentide_connectors::connector::{DeployRequest, Operation, TenantContext};
use opentide_connectors::deploy::outcome::Applied;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{
    self, Action, IdChange, RuleDeploy, RuleOutcome, Warning, deploy_rule,
};
use opentide_workspace::state::delete::{
    Clearance, DeletePermit, Deploys, Identity, Production, Reason,
};
use opentide_workspace::state::sysdig::{OffTenant, Recorded, Replaced};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");
const OLD: &str = "opentide-scratch rule";
/// The lookup of the rules of [`OLD`] before the old rule leaves its
/// policies.
const OLD_LOOKUP: &str = "GET /api/secure/rules/groups?name=opentide-scratch+rule";
const NEW: &str = "opentide-scratch rule (renamed)";
const NEWER: &str = "opentide-scratch rule renamed twice";

/// A failure armed on the stand-in: the method and path it answers (the
/// path and query, as sent), its status and body, and how many times.
struct Fault {
    method: &'static str,
    path: String,
    status: u16,
    body: &'static str,
    left: u32,
}

/// A stand-in Sysdig tenant with rules and several policies. As the live
/// tenant does (10 December 2026): a rule `PUT` keeps the rule's name, the
/// rule-name lookup (`/api/secure/rules/groups?name=`) answers the rules
/// with exactly that name, and a rule a policy holds cannot be deleted
/// (`400`, `still being used by policies`).
#[derive(Clone, Default)]
struct Stand(Arc<Mutex<Held>>);

#[derive(Default)]
struct Held {
    rules: BTreeMap<i64, Value>,
    next_id: i64,
    policies: BTreeMap<i64, Value>,
    faults: Vec<Fault>,
    /// Policies deleted at a read: the id, and the reads before it.
    vanish: Vec<(i64, u32)>,
}

impl Stand {
    /// The tenant with policies 7 and 9, holding *seven* and *nine*.
    fn new(seven: &[&str], nine: &[&str]) -> Self {
        let stand = Self::default();
        {
            let mut held = stand.0.lock().unwrap();
            held.next_id = 43;
            for (id, names) in [(7, seven), (9, nine)] {
                held.policies.insert(
                    id,
                    json!({
                        "id": id, "name": format!("policy {id}"), "type": "falco",
                        "version": 1, "ruleNames": names,
                        "rules": names.iter().map(|name| json!({"ruleName": name, "enabled": true})).collect::<Vec<_>>(),
                    }),
                );
            }
        }
        stand
    }

    /// Holds rule *id* named *name* (a tuning when *tuning*).
    fn hold(&self, id: i64, name: &str, tuning: bool) -> &Self {
        let mut rule = body(name, tuning);
        rule["id"] = id.into();
        rule["version"] = 3.into();
        self.0.lock().unwrap().rules.insert(id, rule);
        self
    }

    /// Fails *method* on *path* with *status* and *body*, *left* times.
    fn fail(&self, method: &'static str, path: &str, status: u16, body: &'static str, left: u32) {
        self.0.lock().unwrap().faults.push(Fault {
            method,
            path: path.to_owned(),
            status,
            body,
            left,
        });
    }

    /// Deletes policy *id* (as the console would) when it is read the
    /// time after *skip* reads, so that read answers `404`.
    fn vanish(&self, id: i64, skip: u32) {
        self.0.lock().unwrap().vanish.push((id, skip));
    }

    /// Sets *key* to *value* on policy *id* (`isDefault`, `type`).
    fn set_policy(&self, id: i64, key: &str, value: Value) {
        self.0.lock().unwrap().policies.get_mut(&id).unwrap()[key] = value;
    }

    /// Policy *id*'s rule names now.
    fn names(&self, id: i64) -> Value {
        self.0.lock().unwrap().policies[&id]["ruleNames"].clone()
    }

    /// The ids of the rules the tenant holds now.
    fn rules(&self) -> Vec<i64> {
        self.0.lock().unwrap().rules.keys().copied().collect()
    }
}

impl Held {
    /// A request for rule *id*: read, deleted (refused while a policy holds
    /// it), or updated, keeping its name.
    fn rule_request(
        &mut self,
        verb: &str,
        id: i64,
        sent: impl FnOnce() -> Value,
    ) -> wiremock::ResponseTemplate {
        use wiremock::ResponseTemplate;
        let held = self;
        let Some(rule) = held.rules.get(&id).cloned() else {
            return ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#);
        };
        match verb {
            "GET" => ResponseTemplate::new(200).set_body_json(rule),
            "DELETE" => {
                let name = &rule["name"];
                let tuning = rule["details"]["append"] == true;
                if !tuning
                    && held.policies.values().any(|policy| {
                        policy["ruleNames"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .any(|held| held == name)
                    })
                {
                    return ResponseTemplate::new(400)
                        .set_body_string(r#"{"message":"Rule is still being used by policies"}"#);
                }
                held.rules.remove(&id);
                ResponseTemplate::new(204)
            }
            _ => {
                // Sysdig keeps a rule's name on update.
                let mut taken = sent();
                taken["name"] = rule["name"].clone();
                taken["version"] = (rule["version"].as_i64().unwrap() + 1).into();
                held.rules.insert(id, taken.clone());
                ResponseTemplate::new(200).set_body_json(taken)
            }
        }
    }
}

impl wiremock::Respond for Stand {
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        use wiremock::ResponseTemplate;
        let mut held = self.0.lock().unwrap();
        let verb = request.method.as_str();
        let path = request.url.path().to_owned();
        let full = match request.url.query() {
            Some(query) => format!("{path}?{query}"),
            None => path.clone(),
        };
        if let Some(fault) = held
            .faults
            .iter_mut()
            .find(|fault| fault.method == verb && fault.path == full && fault.left > 0)
        {
            fault.left -= 1;
            return ResponseTemplate::new(fault.status).set_body_string(fault.body);
        }
        let sent = || request.body_json::<Value>().unwrap();
        if verb == "GET" && path == "/api/secure/rules/groups" {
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
            return ResponseTemplate::new(200).set_body_json(named);
        }
        if verb == "POST" && path == "/api/secure/rules" {
            let id = held.next_id;
            held.next_id += 1;
            let mut rule = sent();
            rule["id"] = id.into();
            rule["version"] = 1.into();
            held.rules.insert(id, rule.clone());
            return ResponseTemplate::new(200).set_body_json(rule);
        }
        if let Some(id) = path
            .strip_prefix("/api/secure/rules/")
            .and_then(|id| id.parse::<i64>().ok())
        {
            return held.rule_request(verb, id, sent);
        }
        if verb == "GET" && path == "/api/v2/policies" {
            let listed: Vec<Value> = held.policies.values().cloned().collect();
            return ResponseTemplate::new(200).set_body_json(listed);
        }
        if let Some(id) = path
            .strip_prefix("/api/v2/policies/")
            .and_then(|id| id.parse::<i64>().ok())
        {
            if verb == "GET"
                && let Some(gone) = held.vanish.iter_mut().find(|(gone, _)| *gone == id)
            {
                if gone.1 == 0 {
                    held.policies.remove(&id);
                } else {
                    gone.1 -= 1;
                }
            }
            let Some(policy) = held.policies.get(&id).cloned() else {
                return ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#);
            };
            if verb == "GET" {
                return ResponseTemplate::new(200).set_body_json(policy);
            }
            let mut taken = sent();
            taken["version"] = (policy["version"].as_i64().unwrap() + 1).into();
            held.policies.insert(id, taken.clone());
            return ResponseTemplate::new(200).set_body_json(taken);
        }
        ResponseTemplate::new(404).set_body_string(r#"{"message":"no route"}"#)
    }
}

/// A compiled rule's body: a Falco rule named *name*, or a tuning of it.
fn body(name: &str, tuning: bool) -> Value {
    if tuning {
        return json!({
            "name": name, "description": "", "tags": [],
            "details": {
                "ruleType": "FALCO", "append": true,
                "condition": {"condition": "and proc.name != sh", "components": []},
            },
        });
    }
    json!({
        "name": name, "description": "A scratch rule.", "tags": ["opentide"],
        "details": {
            "ruleType": "FALCO", "append": false, "source": "syscall",
            "condition": {"condition": "evt.type = execve", "components": []},
            "output": "exec (proc.name=%proc.name)", "priority": "warning",
        },
    })
}

/// The deploy of rule *id* (an update) named *name*, joining *policies*.
fn update(id: &str, name: &str, policies: &[&str]) -> RuleDeploy {
    RuleDeploy {
        action: Action::Update(id.to_owned()),
        body: serde_json::to_vec(&body(name, false)).unwrap(),
        name: name.to_owned(),
        tuning: false,
        disable: false,
        policies: policies.iter().map(|policy| (*policy).to_owned()).collect(),
        by_type: None,
        recorded: None,
        recreate_refusal: None,
    }
}

/// *rule*, bound to a tuning named *name* (deployment-state 1.15: the
/// binding, not the tenant, says the rule is a tuning).
fn bound_to_tuning(mut rule: RuleDeploy, name: &str) -> RuleDeploy {
    rule.recorded = Some(Recorded::new(name, Vec::new()).with_tuning(true));
    rule
}

/// *rule*, recorded in *policies* and finishing the replacement of rule
/// 42, `OLD`.
fn replacing(mut rule: RuleDeploy, policies: &[i64]) -> RuleDeploy {
    rule.recorded = Some(pending(policies));
    rule
}

/// The binding of `NEW` in *policies*, rule 42 pending.
fn pending(policies: &[i64]) -> Recorded {
    Recorded::new(NEW, policies).replacing(Some(old()))
}

/// The binding of `NEW` in *policies*, nothing pending.
fn bound(policies: &[i64]) -> Option<Recorded> {
    Some(Recorded::new(NEW, policies))
}

fn old() -> Replaced {
    Replaced::new("42", OLD)
}

/// What a run that retired rule *id* reports it ended.
fn retired(id: &str) -> OffTenant {
    OffTenant {
        retired: vec![id.to_owned()],
        gone: Vec::new(),
    }
}

/// What deploying *rule* on *stand* came to, and the requests sent, as
/// `METHOD path?query`.
fn deploy(stand: &Stand, rule: &RuleDeploy) -> (RuleOutcome, Vec<String>) {
    let (outcome, requests) = deploy_with(stand, |cx| {
        block_on(async { deploy_rule(cx, rule).await })
            .unwrap()
            .unwrap()
    });
    (outcome, requests)
}

/// *run* against *stand*, served, and the requests sent.
fn deploy_with<T>(
    stand: &(impl wiremock::Respond + Clone + 'static),
    run: impl FnOnce(TenantContext<'_>) -> T,
) -> (T, Vec<String>) {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(stand.clone())
            .mount(&server),
    );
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
    let result = run(cx);
    let requests = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| match request.url.query() {
            Some(query) => format!("{} {}?{query}", request.method, request.url.path()),
            None => format!("{} {}", request.method, request.url.path()),
        })
        .collect();
    (result, requests)
}

/// The rule-name lookup of `NEW`.
const LOOKUP: &str = "GET /api/secure/rules/groups?name=opentide-scratch+rule+%28renamed%29";

/// A policy's read, write and read back.
fn edited(id: i64) -> [String; 3] {
    [
        format!("GET /api/v2/policies/{id}"),
        format!("PUT /api/v2/policies/{id}"),
        format!("GET /api/v2/policies/{id}"),
    ]
}

/// The requests of a whole replacement of rule 42 by rule 43 that joins
/// policy 7, the old rule held by 7 and 9.
fn whole_sequence() -> Vec<String> {
    let mut sent = vec![
        "GET /api/secure/rules/42".to_owned(),
        "GET /api/v2/policies".to_owned(),
        LOOKUP.to_owned(),
        "POST /api/secure/rules".to_owned(),
    ];
    sent.extend(edited(7)); // join 43
    sent.push(OLD_LOOKUP.to_owned()); // the old name held by 42 alone
    sent.extend(edited(7)); // leave 42
    sent.extend(edited(9)); // leave 42
    sent.push("DELETE /api/secure/rules/42".to_owned());
    sent
}

/// The `sysdig_policy_unrecorded` warning of policy 9.
fn unrecorded_nine() -> Warning {
    Warning {
        event: sysdig::POLICY_UNRECORDED,
        detail: format!(
            "policy 'policy 9' (9) held the old rule '{OLD}', which deployment state does not \
             record for this block: the rule '{NEW}' was not added to it"
        ),
    }
}

#[test]
fn sysdig_a_rename_creates_the_new_rule_joins_its_policies_then_retires_the_old_one() {
    let stand = Stand::new(&["Other rule", OLD], &[OLD]);
    stand.hold(42, OLD, false);
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(
        outcome,
        RuleOutcome {
            state: IdChange::Record("43".to_owned()),
            binding: bound(&[7]),
            warnings: vec![unrecorded_nine()],
            failure: None,
            replaces: None,
            landed: [
                "rule 43 created",
                "joined policy 7 ('policy 7')",
                "left policy 7 ('policy 7')",
                "left policy 9 ('policy 9')",
                "rule 42 deleted",
            ]
            .map(str::to_owned)
            .to_vec(),
            gone: false,
            marked: Vec::new(),
            kept: false,
            lost: false,
            ended: retired("42"),
            released: None,
            beside: None,
        }
    );
    assert_eq!(sent, whole_sequence());
    assert_eq!(stand.names(7), json!(["Other rule", NEW]));
    assert_eq!(stand.names(9), json!([]));
    assert_eq!(stand.rules(), [43]);
}

#[test]
fn sysdig_a_rename_to_a_name_another_rule_has_fails_before_any_write() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false).hold(50, NEW, false);
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.replaces, None);
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, sysdig::RULE_NAME_TAKEN);
    assert_eq!(
        failure.message,
        format!(
            "preflight on tenant staging: the rule name '{NEW}' is taken by rule 50; nothing was \
             written. Rename the block's rule, or, if that rule is this one, record its id in \
             deployment state"
        )
    );
    assert_eq!(
        sent,
        ["GET /api/secure/rules/42", "GET /api/v2/policies", LOOKUP]
    );
    assert_eq!(stand.names(7), json!([OLD]));
}

/// Retire one rule, step 1 (sysdig-1.25), in a replacement: another rule
/// that holds the old name, not a tuning, would lose the policies with it.
/// The new rule stays created and joined, the old one is neither taken out
/// of a policy nor deleted, and `replaces` stays for the next deploy to
/// finish. A lookup that fails does the same with its own code.
#[test]
fn sysdig_a_replacement_whose_old_name_another_rule_holds_retires_nothing() {
    for (other, code) in [
        (true, "sysdig_rule_name_taken"),
        (false, "sysdig_rule_lookup_failed"),
    ] {
        let stand = Stand::new(&["Other rule", OLD], &[OLD]);
        stand.hold(42, OLD, false);
        if other {
            stand.hold(60, OLD, false);
        } else {
            stand.fail(
                "GET",
                OLD_LOOKUP.trim_start_matches("GET "),
                500,
                r#"{"message":"boom"}"#,
                9,
            );
        }
        let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
        let failure = outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, code, "{}", failure.message);
        if other {
            assert!(
                failure.message.contains("with rule(s) 60"),
                "{}",
                failure.message
            );
        }
        assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
        assert_eq!(
            outcome.replaces.as_ref().map(|old| old.id.as_str()),
            Some("42")
        );
        assert_eq!(
            outcome.landed,
            ["rule 43 created", "joined policy 7 ('policy 7')"]
        );
        // After the lookup, nothing is sent.
        let looked_up = sent.iter().position(|line| line == OLD_LOOKUP).unwrap();
        assert!(
            sent[looked_up..]
                .iter()
                .all(|line| line.starts_with("GET ")),
            "{sent:?}"
        );
        assert_eq!(stand.names(7), json!(["Other rule", OLD, NEW]));
        assert_eq!(stand.names(9), json!([OLD]));
        assert!(stand.rules().contains(&42));
    }
}

#[test]
fn sysdig_a_tuning_or_the_rule_bound_with_the_new_name_is_no_clash() {
    // A tuning of a rule named `NEW` shares its name: no clash.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false).hold(50, NEW, true);
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert_eq!(stand.rules(), [43, 50]);
}

#[test]
fn sysdig_the_name_lookup_reads_only_the_rules_with_that_name() {
    // A lookup that answered another name's rule too reads only its own.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "GET",
        "/api/secure/rules/groups?name=opentide-scratch+rule+%28renamed%29",
        200,
        r#"[{"id": 42, "name": "opentide-scratch rule", "details": {"append": false}}]"#,
        1,
    );
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(outcome.failure, None);
    // An answer that is not a list is the request's failure.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "GET",
        "/api/secure/rules/groups?name=opentide-scratch+rule+%28renamed%29",
        200,
        r#"{"rules": []}"#,
        1,
    );
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, sysdig::REQUEST_FAILED);
    assert_eq!(
        failure.message,
        format!("look up rule name '{NEW}': the response is not a list of rules")
    );
    assert_eq!(sent.len(), 3);
    // A refused lookup is the request's failure.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "GET",
        "/api/secure/rules/groups?name=opentide-scratch+rule+%28renamed%29",
        500,
        r#"{"message":"boom"}"#,
        3,
    );
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(
        outcome.failure.unwrap().message,
        format!("look up rule name '{NEW}': HTTP 500: boom")
    );
    assert_eq!(sent.len(), 3);
}

#[test]
fn sysdig_a_rename_whose_policy_is_missing_fails_before_any_write() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["8"]));
    assert_eq!(outcome.state, IdChange::Keep);
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, sysdig::POLICY_MISSING);
    assert!(
        failure.message.starts_with(
            "preflight on tenant staging: policy 8 is not on the tenant; nothing was written"
        ),
        "{}",
        failure.message
    );
    assert_eq!(sent, ["GET /api/secure/rules/42", "GET /api/v2/policies"]);
    assert_eq!(stand.rules(), [42]);
}

#[test]
fn sysdig_a_rename_that_joins_no_policy_retires_nothing() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &[]));
    assert_eq!(outcome.state, IdChange::Keep);
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, sysdig::POLICY_REQUIRED);
    assert!(
        failure.message.starts_with(&format!(
            "sysdig_policy_required: the rule '{NEW}' names no runtime"
        )),
        "{}",
        failure.message
    );
    // Refused before any write (the rule is read): the old rule keeps running.
    assert_eq!(sent, ["GET /api/secure/rules/42"]);
    assert_eq!(stand.names(7), json!([OLD]));
}

#[test]
fn sysdig_a_rename_whose_create_fails_changes_nothing() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "POST",
        "/api/secure/rules",
        422,
        r#"{"message":"bad condition"}"#,
        1,
    );
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.replaces, None);
    assert_eq!(
        outcome.failure.unwrap().message,
        "create rule: HTTP 422: bad condition"
    );
    assert_eq!(stand.names(7), json!([OLD]));
    assert_eq!(stand.rules(), [42]);
}

/// The outcome of a replacement that failed after its create: rule 43
/// recorded, rule 42 still pending as `replaces`, the writes *landed*, and
/// the failing step's *code* and *message*, which names what the next
/// deploy finishes (the deploy reports it as `sysdig_deploy_partial`).
fn assert_partial(outcome: &RuleOutcome, code: &str, landed: &[&str], message: &str) {
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert_eq!(outcome.replaces, Some(old()));
    assert_eq!(
        outcome.binding.as_ref().unwrap().replaces,
        Some(old()),
        "the binding keeps the old rule pending"
    );
    assert_eq!(outcome.landed, landed);
    let failure = outcome.failure.as_ref().unwrap();
    assert_eq!(failure.code, code);
    assert_eq!(failure.message, message);
}

#[test]
fn sysdig_a_failed_join_keeps_the_old_rule_in_its_policies() {
    let stand = Stand::new(&[OLD], &[OLD]);
    stand.hold(42, OLD, false);
    stand.fail("PUT", "/api/v2/policies/7", 500, r#"{"message":"boom"}"#, 1);
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_partial(
        &outcome,
        sysdig::REQUEST_FAILED,
        &["rule 43 created"],
        &format!(
            "update policy 'policy 7': HTTP 500: boom; the replacement still has to add the new \
             rule to policy 'policy 7' (7), then remove '{OLD}' from the policies that hold it, \
             then delete rule 42"
        ),
    );
    assert_eq!(outcome.failure.unwrap().status, Some(500));
    // The old rule still runs: no policy was left, no rule deleted.
    assert_eq!(stand.names(7), json!([OLD]));
    assert_eq!(stand.names(9), json!([OLD]));
    assert_eq!(stand.rules(), [42, 43]);
    assert!(!sent.iter().any(|line| line.starts_with("DELETE")));
}

#[test]
fn sysdig_a_failed_leave_keeps_the_replacement_pending() {
    let stand = Stand::new(&[OLD], &[OLD]);
    stand.hold(42, OLD, false);
    stand.fail("PUT", "/api/v2/policies/9", 500, r#"{"message":"boom"}"#, 1);
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_partial(
        &outcome,
        sysdig::REQUEST_FAILED,
        &[
            "rule 43 created",
            "joined policy 7 ('policy 7')",
            "left policy 7 ('policy 7')",
        ],
        &format!(
            "update policy 'policy 9': HTTP 500: boom; the replacement still has to remove \
             '{OLD}' from the policies that hold it, then delete rule 42"
        ),
    );
    assert_eq!(outcome.warnings, [unrecorded_nine()]);
    assert_eq!(stand.names(7), json!([NEW]));
    assert_eq!(stand.names(9), json!([OLD]));
    assert_eq!(stand.rules(), [42, 43]);
}

#[test]
fn sysdig_a_failed_delete_keeps_the_replacement_pending() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "DELETE",
        "/api/secure/rules/42",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_partial(
        &outcome,
        sysdig::REQUEST_FAILED,
        &[
            "rule 43 created",
            "joined policy 7 ('policy 7')",
            "left policy 7 ('policy 7')",
        ],
        "delete rule 42: HTTP 500: boom; the replacement still has to delete rule 42",
    );
    assert_eq!(stand.names(7), json!([NEW]));
    assert_eq!(stand.rules(), [42, 43]);
    // Rule 42 is still there: a run that failed to delete it did not end it.
    assert_eq!(outcome.ended, OffTenant::default());
}

#[test]
fn sysdig_a_delete_refused_for_a_policy_that_joined_meanwhile_is_in_use() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "DELETE",
        "/api/secure/rules/42",
        400,
        r#"{"message":"Rule 42 is Still Being Used By Policies: 11"}"#,
        1,
    );
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_partial(
        &outcome,
        sysdig::RULE_IN_USE,
        &[
            "rule 43 created",
            "joined policy 7 ('policy 7')",
            "left policy 7 ('policy 7')",
        ],
        "delete rule 42: a policy still holds the rule (HTTP 400: Rule 42 is Still Being Used \
         By Policies: 11): it joined the rule after the policies were read; deploy again; the \
         replacement still has to delete rule 42",
    );
    // Another `400` on a delete is the request's failure.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "DELETE",
        "/api/secure/rules/42",
        400,
        r#"{"message":"no"}"#,
        1,
    );
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    assert!(
        outcome
            .failure
            .unwrap()
            .message
            .starts_with("delete rule 42: "),
    );
}

#[test]
fn sysdig_the_next_deploy_finishes_a_pending_replacement() {
    // The replacement's create and join landed; the old rule is still in
    // policies 7 and 9.
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let (outcome, sent) = deploy(&stand, &replacing(update("43", NEW, &["7"]), &[7]));
    // The binding's recorded policies are the new rule's: policy 9, which
    // held the old rule, is left without a claim that it was joined by hand.
    assert_eq!(
        outcome,
        RuleOutcome {
            state: IdChange::Keep,
            binding: bound(&[7]),
            warnings: Vec::new(),
            failure: None,
            replaces: None,
            landed: [
                "left policy 7 ('policy 7')",
                "left policy 9 ('policy 9')",
                "rule 42 deleted",
            ]
            .map(str::to_owned)
            .to_vec(),
            gone: false,
            marked: Vec::new(),
            kept: false,
            lost: false,
            ended: retired("42"),
            released: None,
            beside: None,
        }
    );
    let mut expected = vec![
        "GET /api/secure/rules/43".to_owned(),
        "GET /api/v2/policies".to_owned(),
        // The join already landed: the policy is read and not written.
        "GET /api/v2/policies/7".to_owned(),
        // The old name is held by rule 42 alone (sysdig-1.25, Retire one
        // rule).
        OLD_LOOKUP.to_owned(),
    ];
    expected.extend(edited(7));
    expected.extend(edited(9));
    expected.push("DELETE /api/secure/rules/42".to_owned());
    // Then the rule, unchanged, is sent no `PUT`; its policy is read.
    expected.push("GET /api/v2/policies/7".to_owned());
    assert_eq!(sent, expected);
    assert_eq!(stand.names(7), json!([NEW]));
    assert_eq!(stand.names(9), json!([]));
    assert_eq!(stand.rules(), [43]);
}

#[test]
fn sysdig_a_pending_replacement_retires_nothing_until_its_join_lands() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    stand.fail("PUT", "/api/v2/policies/7", 500, r#"{"message":"boom"}"#, 1);
    let (outcome, sent) = deploy(&stand, &replacing(update("43", NEW, &["7"]), &[]));
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.replaces, Some(old()));
    assert_eq!(outcome.landed, Vec::<String>::new());
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, sysdig::REQUEST_FAILED);
    assert_eq!(
        failure.message,
        format!(
            "update policy 'policy 7': HTTP 500: boom; the replacement still has to add '{NEW}' \
             to policy 'policy 7' (7), then remove '{OLD}' from the policies that hold it, then \
             delete rule 42"
        )
    );
    assert_eq!(stand.names(7), json!([OLD]));
    assert_eq!(stand.rules(), [42, 43]);
    assert!(!sent.iter().any(|line| line.starts_with("DELETE")));
    // A desired policy gone: nothing is done either.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let (outcome, _) = deploy(&stand, &replacing(update("43", NEW, &["8"]), &[]));
    assert_eq!(outcome.replaces, Some(old()));
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, sysdig::POLICY_MISSING);
    assert!(
        failure.message.ends_with(&format!(
            "; the replacement still has to remove '{OLD}' from the policies that hold it, then \
             delete rule 42"
        )),
        "{}",
        failure.message
    );
    assert_eq!(stand.rules(), [42, 43]);
    // Nothing changed: the binding is left as it was.
    assert_eq!(outcome.binding, None);
}

#[test]
fn sysdig_a_pending_replacement_whose_old_rule_is_gone_is_finished() {
    // The old rule was deleted by hand: the delete's `404` counts as done,
    // and a policy gone counts as left.
    let stand = Stand::new(&[NEW], &[]);
    stand.hold(43, NEW, false);
    let (outcome, _) = deploy(&stand, &replacing(update("43", NEW, &["7"]), &[7]));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.replaces, None);
    assert!(outcome.warnings.is_empty());
    assert_eq!(outcome.ended, retired("42"));
}

/// Retire one rule, step 1 (sysdig-1.25): a pending replacement whose old
/// rule was deleted by hand, while another rule, not a tuning, now holds the
/// old name. The lookup lists no rule 42, so it is gone already: the
/// replacement completes, its `replaces` dropped, with the other rule left in
/// its policies and no `DELETE` sent.
#[test]
fn sysdig_a_replacement_whose_old_rule_is_gone_and_name_retaken_is_finished() {
    let stand = Stand::new(&[NEW, OLD], &[OLD]);
    stand.hold(43, NEW, false).hold(60, OLD, false);
    let (outcome, sent) = deploy(&stand, &replacing(update("43", NEW, &["7"]), &[7]));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.replaces, None);
    // The binding is written without `replaces`, its name and tuning.
    assert_eq!(outcome.binding, bound(&[7]));
    assert_eq!(outcome.landed, Vec::<String>::new());
    assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
    assert_eq!(
        sent,
        [
            "GET /api/secure/rules/43",
            "GET /api/v2/policies",
            "GET /api/v2/policies/7",
            OLD_LOOKUP,
            "GET /api/v2/policies/7",
        ]
    );
    assert_eq!(stand.names(7), json!([NEW, OLD]));
    assert_eq!(stand.names(9), json!([OLD]));
    assert_eq!(stand.rules(), [43, 60]);
}

/// The same binding under a `DELETION` (sysdig-1.25): the old rule is gone,
/// so only the bound rule leaves its policies and is deleted, and the other
/// rule of the old name keeps its policies.
#[test]
fn sysdig_a_delete_of_a_binding_whose_old_rule_is_gone_retires_the_bound_rule_only() {
    let stand = Stand::new(&[NEW, OLD], &[OLD]);
    stand.hold(43, NEW, false).hold(60, OLD, false);
    let mut rule = replacing(update("43", NEW, &["7"]), &[7]);
    rule.action = Action::Delete(permit("43"));
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(outcome.replaces, None);
    assert!(!outcome.gone);
    assert_eq!(
        outcome.landed,
        ["left policy 7 ('policy 7')", "rule 43 deleted"]
    );
    let written: Vec<&str> = sent
        .iter()
        .filter(|line| !line.starts_with("GET "))
        .map(String::as_str)
        .collect();
    assert_eq!(
        written,
        ["PUT /api/v2/policies/7", "DELETE /api/secure/rules/43"]
    );
    assert_eq!(stand.names(7), json!([OLD]));
    assert_eq!(stand.names(9), json!([OLD]));
    assert_eq!(stand.rules(), [60]);
}

#[test]
fn sysdig_a_policy_deleted_meanwhile_counts_as_left() {
    let stand = Stand::new(&[OLD], &[OLD]);
    stand.hold(42, OLD, false);
    stand.vanish(9, 0);
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(outcome.failure, None);
    assert!(!sent.contains(&"PUT /api/v2/policies/9".to_owned()));
    // Gone after the write, on the read back: left too.
    let stand = Stand::new(&[OLD], &[OLD]);
    stand.hold(42, OLD, false);
    stand.vanish(9, 1);
    let (outcome, sent) = deploy(&stand, &update("42", NEW, &["7"]));
    assert_eq!(outcome.failure, None);
    assert!(sent.contains(&"PUT /api/v2/policies/9".to_owned()));
    // The leave landed before the policy went: it is listed.
    assert!(
        outcome
            .landed
            .contains(&"left policy 9 ('policy 9')".to_owned()),
        "{:?}",
        outcome.landed
    );
    // A desired policy gone on a join's read back is the policy missing.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.vanish(7, 1);
    let (outcome, _) = deploy(&stand, &update("42", NEW, &["7"]));
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, sysdig::POLICY_MISSING);
    assert!(
        failure
            .message
            .starts_with("no runtime policy named 'policy 7' on tenant staging"),
        "{}",
        failure.message
    );
}

#[test]
fn sysdig_a_replacement_whose_new_rule_is_gone_creates_it_again_then_retires_the_old_one() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    let (outcome, _) = deploy(&stand, &replacing(update("43", NEW, &["7"]), &[7]));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert_eq!(outcome.replaces, None);
    assert_eq!(outcome.warnings[0].event, "sysdig_rule_recreated");
    assert_eq!(stand.names(7), json!([NEW]));
    assert_eq!(stand.rules(), [43]);
    assert_eq!(
        outcome.ended,
        OffTenant {
            retired: vec!["42".to_owned()],
            gone: vec!["43".to_owned()],
        }
    );
    // To disable: the old rule is retired, the binding forgotten.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    let mut disabled = replacing(update("43", NEW, &["7"]), &[]);
    disabled.disable = true;
    let (outcome, _) = deploy(&stand, &disabled);
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(outcome.replaces, None);
    assert_eq!(stand.names(7), json!([]));
    assert_eq!(stand.rules(), Vec::<i64>::new());
}

#[test]
fn sysdig_a_renamed_tuning_is_replaced_without_a_name_check_or_policies() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, true);
    let mut rule = update("42", NEW, &["7"]);
    rule.tuning = true;
    rule.body = serde_json::to_vec(&body(NEW, true)).unwrap();
    let rule = bound_to_tuning(rule, OLD);
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert_eq!(
        sent,
        [
            "GET /api/secure/rules/42",
            "POST /api/secure/rules",
            "DELETE /api/secure/rules/42",
        ]
    );
    // The policy holds the tuned rule's name: left as it was.
    assert_eq!(stand.names(7), json!([OLD]));
}

#[test]
fn sysdig_a_renamed_rule_to_disable_joins_nothing_and_retires_the_old_one() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    let mut rule = update("42", NEW, &["7"]);
    rule.disable = true;
    let (outcome, _) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert_eq!(outcome.replaces, None);
    // Policy 7 is the block's: no warning.
    assert!(outcome.warnings.is_empty());
    assert_eq!(stand.names(7), json!([]));
    assert_eq!(stand.rules(), [43]);
}

#[test]
fn sysdig_a_delete_retires_a_pending_replacement_first() {
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let mut rule = replacing(update("43", NEW, &["7"]), &[7]);
    rule.action = Action::Delete(permit("43"));
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(outcome.replaces, None);
    // The binding is removed, not written again without `replaces`.
    assert_eq!(outcome.binding, None);
    // A delete reports no membership: every policy is left.
    assert!(outcome.warnings.is_empty());
    let first_delete = sent
        .iter()
        .position(|line| line.starts_with("DELETE"))
        .unwrap();
    assert_eq!(sent[first_delete], "DELETE /api/secure/rules/42");
    assert_eq!(stand.names(7), json!([]));
    assert_eq!(stand.names(9), json!([]));
    assert_eq!(stand.rules(), Vec::<i64>::new());
    // The old rule's retire failing keeps the binding, and the rule.
    let stand = Stand::new(&[OLD, NEW], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    stand.fail(
        "DELETE",
        "/api/secure/rules/42",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let (outcome, _) = deploy(&stand, &rule);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.replaces, Some(old()));
    assert_eq!(stand.rules(), [42, 43]);
}

/// #3849: a delete that retires its pending replacement's old rule, then
/// finds its own rule gone (confirmed by the name lookup), sends that rule
/// no `DELETE` and forgets it; having written (the old rule left its
/// policies and was deleted), it is a delete, not a rule gone already.
#[test]
fn sysdig_a_delete_that_retired_a_replacement_and_found_its_rule_gone_is_a_delete() {
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, false);
    let mut rule = replacing(update("43", NEW, &["7"]), &[7]);
    rule.action = Action::Delete(permit("43"));
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, IdChange::Forget);
    assert!(!outcome.gone);
    assert_eq!(outcome.replaces, None);
    assert!(
        outcome
            .landed
            .iter()
            .any(|write| write == "rule 42 deleted"),
        "{:?}",
        outcome.landed
    );
    assert!(
        !sent
            .iter()
            .any(|line| line == "DELETE /api/secure/rules/43"),
        "{sent:?}"
    );
    assert_eq!(stand.rules(), Vec::<i64>::new());
}

#[test]
fn sysdig_the_generic_deployer_replaces_a_renamed_rule_and_finishes_a_pending_one() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&body(NEW, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]));
    let (done, _) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("43"));
    assert_eq!(stand.names(7), json!([NEW]));
    assert_eq!(stand.rules(), [43]);

    // A pending replacement the request carries is finished.
    let stand = Stand::new(&[OLD, NEW], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let request = DeployRequest::new(
        "43",
        Operation::Update,
        serde_json::to_vec(&body(NEW, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(pending(&[7])));
    let (done, _) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    assert_eq!(done.unwrap().remote_id.as_deref(), Some("43"));
    assert_eq!(stand.rules(), [43]);

    // A replacement that failed after its create keeps the new id.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "DELETE",
        "/api/secure/rules/42",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&body(NEW, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]));
    let (error, _) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let error = error.unwrap_err();
    assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL);
    assert_eq!(error.failure.field("cause"), Some("sysdig_request_failed"));
    assert!(
        error.failure.message.starts_with(
            "applied: rule 43 created, joined policy 7 ('policy 7'), left policy 7 ('policy 7'); \
             not applied (sysdig_request_failed): delete rule 42: HTTP 500: boom; the \
             replacement still has to delete rule 42"
        ),
        "{}",
        error.failure.message
    );
    let partial = error.partial.unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some("43"));
    let binding = partial.sysdig().unwrap();
    assert_eq!(binding.id, "43");
    assert_eq!(binding.recorded.replaces, Some(old()));
}

/// A rename creates a rule too, so it raises `sysdig_rule_created`; it
/// reads as an update, since the old rule was there. Only a recorded rule the
/// tenant lost reads as a create.
#[test]
fn sysdig_a_rename_applies_as_an_update_and_a_lost_rule_as_a_create() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for tuning in [false, true] {
        for (held, expected) in [(true, Applied::Updated), (false, Applied::Created)] {
            let stand = Stand::new(&[], &[]);
            if held {
                stand.hold(42, OLD, tuning);
            }
            let request = DeployRequest::new(
                "42",
                Operation::Update,
                serde_json::to_vec(&body(NEW, tuning)).unwrap(),
            )
            .with_policies(Some(vec!["7".to_owned()]))
            .with_recorded(Some(
                Recorded::new(OLD, Vec::<i64>::new()).with_tuning(tuning),
            ));
            let (done, _) = deploy_with(&stand, |cx| {
                block_on(deployer.deploy(cx, &request)).unwrap()
            });
            let done = done.unwrap();
            assert_eq!(done.remote_id.as_deref(), Some("43"));
            assert_eq!(Applied::of(&done), expected, "tuning {tuning}, held {held}");
        }
    }
}

/// A tenant that fails after the replacement's create (its token refused on
/// a policy write) keeps the new rule's id and the pending old one: the
/// rule's failure is a partial deploy, and the next deploy finishes it.
#[test]
fn sysdig_a_tenant_failure_after_the_create_keeps_the_replacement() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail(
        "PUT",
        "/api/v2/policies/7",
        403,
        r#"{"message":"Forbidden"}"#,
        1,
    );
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&body(NEW, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]));
    let (error, _) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let error = error.unwrap_err();
    assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL);
    assert_eq!(
        error.failure.field("cause"),
        Some(sysdig::TENANT_UNAUTHORIZED)
    );
    assert!(
        error.failure.message.contains(&format!(
            "; the replacement still has to add the new rule to policy 'policy 7' (7), then \
             remove '{OLD}' from the policies that hold it, then delete rule 42"
        )),
        "{}",
        error.failure.message
    );
    let partial = error.partial.unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some("43"));
    assert_eq!(partial.sysdig().unwrap().recorded.replaces, Some(old()));
    // The old rule still runs where it was.
    assert_eq!(stand.names(7), json!([OLD]));
    assert_eq!(stand.rules(), [42, 43]);
}

#[test]
fn sysdig_a_replacement_finished_before_a_failure_is_dropped_from_the_binding() {
    // The pending replacement is finished, then the rule's own update fails:
    // the binding still drops `replaces`, so the next deploy does not
    // retire again.
    let stand = Stand::new(&[OLD, NEW], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    stand.fail(
        "PUT",
        "/api/secure/rules/43",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let mut rule = replacing(update("43", NEW, &["7"]), &[7]);
    let mut body: Value = serde_json::from_slice(&rule.body).unwrap();
    body["details"]["output"] = "changed (proc.name=%proc.name)".into();
    rule.body = serde_json::to_vec(&body).unwrap();
    let (outcome, _) = deploy(&stand, &rule);
    assert_eq!(
        outcome.failure.unwrap().message,
        "update rule 43: HTTP 500: boom"
    );
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.replaces, None);
    assert_eq!(outcome.binding, bound(&[7]));
    assert_eq!(stand.rules(), [43]);
}

/// A tuning of `OLD` that becomes a rule of its own under the same name
/// (sysdig-1.1 1.8): a replacement, whose retire leaves no policy, since the
/// policies that hold the name now hold the new rule.
#[test]
fn sysdig_a_tuning_that_becomes_a_rule_is_replaced_without_leaving_policies() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, true);
    let (outcome, sent) = deploy(&stand, &bound_to_tuning(update("42", OLD, &["7"]), OLD));
    assert_eq!(outcome.failure, None, "{sent:?}");
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert_eq!(outcome.replaces, None);
    assert_eq!(stand.names(7), json!([OLD]), "the new rule's name stays");
    assert_eq!(stand.rules(), [43]);
    assert!(
        !sent.iter().any(|line| line == "PUT /api/v2/policies/7"),
        "the name was already in the policy: {sent:?}"
    );
}

/// The same flip, with the tuned rule still on the tenant: its name is
/// taken, and nothing changes.
#[test]
fn sysdig_a_tuning_that_becomes_a_rule_of_a_taken_name_changes_nothing() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, true).hold(10, OLD, false);
    let (outcome, sent) = deploy(&stand, &bound_to_tuning(update("42", OLD, &["7"]), OLD));
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.failure.unwrap().code, sysdig::RULE_NAME_TAKEN);
    assert!(
        !sent.iter().any(|line| line.starts_with("POST")),
        "{sent:?}"
    );
    assert_eq!(stand.rules(), [10, 42]);
}

/// A rule that becomes a tuning of another name: a replacement. The new
/// tuning joins no policy and its name is not checked; the old rule leaves
/// its policies, then is deleted.
#[test]
fn sysdig_a_rule_that_becomes_a_tuning_is_replaced() {
    let stand = Stand::new(&[OLD, NEW], &[]);
    stand.hold(42, OLD, false).hold(10, NEW, false);
    let mut rule = update("42", NEW, &["7"]);
    rule.tuning = true;
    rule.body = serde_json::to_vec(&body(NEW, true)).unwrap();
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None, "{sent:?}");
    assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
    assert!(!sent.contains(&LOOKUP.to_owned()), "{sent:?}");
    assert_eq!(stand.names(7), json!([NEW]));
    assert_eq!(stand.rules(), [10, 43]);
}

/// A replacement of a tuning that stops after the create records the old
/// rule as a tuning (`replaces_tuning`), and the next deploy retires it
/// without leaving the policies that hold its name.
#[test]
fn sysdig_a_pending_replacement_of_a_tuning_leaves_no_policy() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, true).hold(10, OLD, false);
    let mut rule = update("42", NEW, &["7"]);
    rule.tuning = true;
    rule.body = serde_json::to_vec(&body(NEW, true)).unwrap();
    stand.fail(
        "DELETE",
        "/api/secure/rules/42",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let rule = bound_to_tuning(rule, OLD);
    let (outcome, _) = deploy(&stand, &rule);
    let pending = Replaced::new("42", OLD).with_tuning(true);
    assert_eq!(outcome.replaces, Some(pending.clone()));
    assert_eq!(
        outcome.binding.as_ref().unwrap().replaces,
        Some(pending.clone())
    );

    // The next deploy: the tuning 43 named NEW, rule 42 pending as a tuning.
    let mut next = update("43", NEW, &["7"]);
    next.tuning = true;
    next.body = serde_json::to_vec(&body(NEW, true)).unwrap();
    next.recorded = Some(
        Recorded::new(NEW, Vec::new())
            .with_tuning(true)
            .replacing(Some(pending)),
    );
    let (outcome, sent) = deploy(&stand, &next);
    assert_eq!(outcome.failure, None, "{sent:?}");
    assert_eq!(outcome.replaces, None);
    assert!(
        sent.contains(&"DELETE /api/secure/rules/42".to_owned()),
        "{sent:?}"
    );
    assert!(
        !sent
            .iter()
            .any(|line| line.starts_with("PUT /api/v2/policies")),
        "a tuning's name is the tuned rule's: {sent:?}"
    );
    assert_eq!(stand.names(7), json!([OLD]));
}

/// #4626: a tuning whose own replacement is pending becomes a rule of its
/// own. The pending one is finished first, and the tuning's name, the tuned
/// rule's, joins no policy: only the new rule does.
#[test]
fn sysdig_a_pending_tuning_that_becomes_a_rule_joins_no_tuned_rule() {
    const THIRD: &str = "Third";
    let stand = Stand::new(&[], &[]);
    stand.hold(42, OLD, true).hold(43, NEW, true);
    stand.hold(10, OLD, false).hold(11, NEW, false);
    stand.0.lock().unwrap().next_id = 44;
    let mut rule = update("43", THIRD, &["7"]);
    rule.recorded = Some(
        Recorded::new(NEW, Vec::new())
            .with_tuning(true)
            .replacing(Some(old().with_tuning(true))),
    );
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None, "{sent:?}");
    assert_eq!(outcome.state, IdChange::Record("44".to_owned()));
    assert_eq!(outcome.replaces, None);
    assert_eq!(outcome.binding, Some(Recorded::new(THIRD, vec![7])));
    assert_eq!(stand.names(7), json!([THIRD]), "{sent:?}");
    assert_eq!(stand.rules(), [10, 11, 44]);
}

/// The tuning 43 of [`NEW`], whose replacement of the rule 42 is pending, on
/// a tenant where 42 still runs in policy 7: what a deploy that stopped before
/// it retired 42 leaves (#4627).
fn half_tuned() -> Stand {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, true);
    stand.hold(11, NEW, false);
    stand.0.lock().unwrap().next_id = 44;
    stand
}

/// *rule* bound to the tuning of [`half_tuned`].
fn half_tuned_binding(mut rule: RuleDeploy) -> RuleDeploy {
    rule.recorded = Some(
        Recorded::new(NEW, Vec::new())
            .with_tuning(true)
            .replacing(Some(old())),
    );
    rule
}

/// #4627: a rule became a tuning, whose deploy stopped before it retired the
/// rule, then a rule of its own again under a third name. The old rule runs
/// until the new one has joined its policies: whatever step fails, one of the
/// block's rules is in policy 7.
#[test]
fn sysdig_a_rule_turned_tuning_and_back_is_never_in_no_policy() {
    // (what fails, the rules left, policy 7's names, the id bound after)
    type Fails = Option<(&'static str, &'static str)>;
    type Case = (Fails, &'static [i64], Value, &'static str, Option<Replaced>);
    let cases: [Case; 5] = [
        (None, &[11, 44], json!([NEWER]), "44", None),
        // The tuning's delete: nothing changed.
        (
            Some(("DELETE", "/api/secure/rules/43")),
            &[11, 42, 43],
            json!([OLD]),
            "43",
            Some(old()),
        ),
        // The create, once the tuning is gone: the old rule is bound again.
        (
            Some(("POST", "/api/secure/rules")),
            &[11, 42],
            json!([OLD]),
            "42",
            None,
        ),
        // The join: the old rule still runs, and the replacement is pending.
        (
            Some(("PUT", "/api/v2/policies/7")),
            &[11, 42, 44],
            json!([OLD]),
            "44",
            Some(old()),
        ),
        (
            Some(("DELETE", "/api/secure/rules/42")),
            &[11, 42, 44],
            json!([NEWER]),
            "44",
            Some(old()),
        ),
    ];
    for (fails, rules, names, bound, replaces) in cases {
        let stand = half_tuned();
        if let Some((method, path)) = fails {
            stand.fail(method, path, 500, r#"{"message":"boom"}"#, 1);
        }
        let rule = half_tuned_binding(update("43", NEWER, &["7"]));
        let (outcome, sent) = deploy(&stand, &rule);
        assert_eq!(outcome.failure.is_some(), fails.is_some(), "{sent:?}");
        assert_eq!(stand.rules(), rules, "{fails:?}: {sent:?}");
        assert_eq!(stand.names(7), names, "{fails:?}: {sent:?}");
        assert_eq!(outcome.replaces, replaces, "{fails:?}");
        let state = match &outcome.state {
            IdChange::Record(id) => id.as_str(),
            IdChange::Keep => "43",
            IdChange::Forget => "",
        };
        assert_eq!(state, bound, "{fails:?}");

        // The next deploy, from what was recorded, ends it.
        let mut next = update(bound, NEWER, &["7"]);
        next.recorded = outcome.binding.or(rule.recorded);
        let (outcome, sent) = deploy(&stand, &next);
        assert_eq!(outcome.failure, None, "{fails:?}: {sent:?}");
        assert_eq!(outcome.replaces, None, "{fails:?}");
        assert_eq!(stand.names(7), json!([NEWER]), "{fails:?}: {sent:?}");
        assert_eq!(stand.rules().len(), 2, "{fails:?}: {sent:?}");
    }
}

/// #4627: what the preflight of the block's rule refuses (its name taken, its
/// policy missing) is refused before any write, the old rule still running.
#[test]
fn sysdig_a_rule_turned_tuning_and_back_is_preflighted_before_any_write() {
    for (policy, taken, code) in [
        ("7", true, sysdig::RULE_NAME_TAKEN),
        ("404", false, sysdig::POLICY_MISSING),
    ] {
        let stand = half_tuned();
        if taken {
            stand.hold(50, NEWER, false);
        }
        let rule = half_tuned_binding(update("43", NEWER, &[policy]));
        let before = stand.rules();
        let (outcome, sent) = deploy(&stand, &rule);
        assert_eq!(outcome.failure.unwrap().code, code);
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(outcome.replaces, Some(old()));
        assert!(sent.iter().all(|line| line.starts_with("GET")), "{sent:?}");
        assert_eq!(stand.rules(), before);
        assert_eq!(stand.names(7), json!([OLD]));
    }
}

/// #4627: back under its first name, the rule is the one that still runs: it
/// is taken again, updated, and only the tuning is deleted.
#[test]
fn sysdig_a_rule_turned_tuning_and_back_under_its_name_is_taken_again() {
    let stand = half_tuned();
    let rule = half_tuned_binding(update("43", OLD, &["7"]));
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None, "{sent:?}");
    assert_eq!(outcome.state, IdChange::Record("42".to_owned()));
    assert_eq!(outcome.binding, Some(Recorded::new(OLD, vec![7])));
    assert_eq!(outcome.ended, retired("43"));
    assert_eq!(stand.rules(), [11, 42]);
    assert_eq!(stand.names(7), json!([OLD]));
    assert!(
        !sent
            .iter()
            .any(|line| line.starts_with("POST") || line.starts_with("PUT /api/v2/policies")),
        "{sent:?}"
    );
}

/// #4627: when the old rule left its policies already, or is gone, there is
/// none to keep: the pending replacement is finished as before.
#[test]
fn sysdig_a_rule_turned_tuning_and_back_finishes_what_the_old_rule_left() {
    for gone in [false, true] {
        let stand = Stand::new(&[], &[]);
        stand.hold(43, NEW, true).hold(11, NEW, false);
        if !gone {
            stand.hold(42, OLD, false);
        }
        stand.0.lock().unwrap().next_id = 44;
        let rule = half_tuned_binding(update("43", NEWER, &["7"]));
        let (outcome, sent) = deploy(&stand, &rule);
        assert_eq!(outcome.failure, None, "{sent:?}");
        assert_eq!(outcome.state, IdChange::Record("44".to_owned()));
        assert_eq!(stand.rules(), [11, 44], "{sent:?}");
        assert_eq!(stand.names(7), json!([NEWER]));
    }
}

/// #4627 the other way: a renamed rule whose join failed becomes a tuning
/// whose name a hand-made one holds. The old rule, the only one in a policy,
/// is not retired for a tuning that is not made.
#[test]
fn sysdig_a_half_renamed_rule_turned_tuning_keeps_the_rule_that_runs() {
    for taken in [true, false] {
        let stand = Stand::new(&[OLD], &[]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        stand.hold(12, NEWER, false);
        if taken {
            stand.hold(50, NEWER, true);
        }
        stand.0.lock().unwrap().next_id = 60;
        let mut request = DeployRequest::new(
            "43",
            Operation::Update,
            serde_json::to_vec(&body(NEWER, true)).unwrap(),
        )
        .with_recorded(Some(pending(&[])))
        .marked("00000000-0000-4000-8099-000000000042", Vec::new());
        request.policies = Some(Vec::new());
        let platform = sysdig::Sysdig::default();
        let deployer = platform.deployer().unwrap();
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        if taken {
            assert_eq!(done.unwrap_err().failure.code, sysdig::RULE_NAME_TAKEN);
            assert_eq!(stand.names(7), json!([OLD]), "{sent:?}");
            assert_eq!(stand.rules(), [12, 42, 43, 50]);
        } else {
            assert_eq!(done.unwrap().remote_id.as_deref(), Some("60"), "{sent:?}");
            assert_eq!(stand.rules(), [12, 60], "{sent:?}");
            assert_eq!(stand.names(7), json!([]));
        }
    }
}

/// A pending replacement whose new rule was deleted by hand, the block back
/// under the old rule's name: the old rule is found by its marker, updated or
/// disabled, and is not then retired as the one replaced.
#[test]
fn sysdig_the_old_rule_found_in_place_of_a_lost_new_one_is_kept() {
    const UUID: &str = "00000000-0000-4000-8099-000000000042";
    for (tuning, operation) in [
        (false, Operation::Update),
        (true, Operation::Update),
        (false, Operation::Disable),
        (true, Operation::Disable),
    ] {
        let held: &[i64] = if operation == Operation::Disable {
            &[]
        } else {
            &[7]
        };
        let stand = Stand::new(&[OLD], &[]);
        stand.hold(42, OLD, false);
        stand.0.lock().unwrap().rules.get_mut(&42).unwrap()["tags"] =
            json!([format!("opentide_uuid:{UUID}")]);
        let request = DeployRequest::new(
            "43",
            operation,
            serde_json::to_vec(&body(OLD, false)).unwrap(),
        )
        .with_policies(Some(vec!["7".to_owned()]))
        .with_recorded(Some(
            Recorded::new(NEW, Vec::new())
                .with_tuning(tuning)
                .replacing(Some(old())),
        ))
        .marked(UUID, Vec::new());
        let platform = sysdig::Sysdig::default();
        let deployer = platform.deployer().unwrap();
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        assert_eq!(stand.rules(), [42], "{sent:?}");
        let names: &[&str] = if held.is_empty() { &[] } else { &[OLD] };
        assert_eq!(stand.names(7), json!(names), "{sent:?}");
        let bound = done.sysdig().unwrap();
        assert_eq!(bound.id, "42");
        assert_eq!(bound.recorded, Recorded::new(OLD, held));
    }
}

/// #4626 with nothing failed before: a run that keeps the bound rule leaves
/// the tuning's replacement pending (row 3c), and the next one finds the block
/// a rule of its own.
#[test]
fn sysdig_a_kept_tuning_that_becomes_a_rule_joins_no_tuned_rule() {
    const THIRD: &str = "Third";
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[], &[]);
    stand.hold(42, OLD, true).hold(43, NEW, true);
    stand.hold(10, OLD, false).hold(11, NEW, false);
    stand.0.lock().unwrap().next_id = 44;
    let request = DeployRequest::new(
        "43",
        Operation::Update,
        serde_json::to_vec(&body(THIRD, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(
        Recorded::new(NEW, Vec::new())
            .with_tuning(true)
            .replacing(Some(old().with_tuning(true))),
    ))
    .keeping_bound(opentide_connectors::connector::DeployWarning::new(
        "deployment_state_shard_kept",
        "this run cannot persist state: the bound rule is kept",
    ))
    .with_shard_bound("42");
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    assert_eq!(done.unwrap().remote_id.as_deref(), Some("44"), "{sent:?}");
    assert_eq!(stand.names(7), json!([THIRD]), "{sent:?}");
    assert!(stand.rules().contains(&42), "the shard's stays");
}

/// A pending replacement runs the preflight again before its joins: a
/// desired policy Sysdig now manages, or of another type, is refused, and
/// nothing is written (sysdig-1.1, Replacement).
#[test]
fn sysdig_a_pending_replacement_is_preflighted_before_its_joins() {
    for (key, value, code) in [
        ("isDefault", json!(true), sysdig::POLICY_MANAGED),
        ("type", json!("awscloudtrail"), sysdig::POLICY_TYPE_MISMATCH),
    ] {
        let stand = Stand::new(&[OLD], &[]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        stand.set_policy(7, key, value);
        let (outcome, sent) = deploy(&stand, &replacing(update("43", NEW, &["7"]), &[]));
        assert_eq!(outcome.failure.unwrap().code, code, "{key}");
        assert_eq!(outcome.replaces, Some(old()), "{key}");
        assert!(
            !sent
                .iter()
                .any(|line| line.starts_with("PUT") || line.starts_with("DELETE")),
            "{key}: {sent:?}"
        );
        assert_eq!(stand.rules(), [42, 43], "{key}");
    }
}

/// A block that becomes a tuning and is disabled in the same change still
/// holds a rule of its own, which policies hold: it is retired, out of them
/// then deleted, not deleted while held (which Sysdig refuses for good).
#[test]
fn sysdig_a_rule_that_becomes_a_disabled_tuning_is_retired() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    let mut rule = update("42", OLD, &["7"]);
    rule.tuning = true;
    rule.disable = true;
    rule.body = serde_json::to_vec(&body(OLD, true)).unwrap();
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(outcome.failure, None, "{sent:?}");
    assert_eq!(outcome.state, IdChange::Forget);
    assert_eq!(stand.names(7), json!([]));
    assert_eq!(stand.rules(), Vec::<i64>::new());
}

/// The joins a pending replacement makes are recorded as they land: a
/// failure at the old rule's delete leaves a binding that lists them, with
/// the replacement still pending (sysdig-1.1, Replacement, step 3).
#[test]
fn sysdig_a_pending_replacements_joins_are_recorded() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    stand.fail(
        "DELETE",
        "/api/secure/rules/42",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let (outcome, _) = deploy(&stand, &replacing(update("43", NEW, &["7"]), &[]));
    assert_eq!(outcome.failure.unwrap().code, sysdig::REQUEST_FAILED);
    assert_eq!(
        outcome.binding,
        Some(Recorded::new(NEW, [7]).replacing(Some(old())))
    );
    assert_eq!(stand.names(7), json!([NEW]));
}

/// A pending replacement of a tuning (which joins no policy) finished, then
/// the tuning's own update fails: the binding is written again without
/// `replaces`, though nothing else changed it, so the next deploy does not
/// retire the old rule again.
#[test]
fn sysdig_a_finished_replacement_with_no_join_drops_replaces_from_the_binding() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, true).hold(43, NEW, true);
    stand.fail(
        "PUT",
        "/api/secure/rules/43",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let mut rule = update("43", NEW, &["7"]);
    rule.tuning = true;
    let mut sent_body = body(NEW, true);
    sent_body["details"]["condition"]["condition"] = "and proc.name != bash".into();
    rule.body = serde_json::to_vec(&sent_body).unwrap();
    rule.recorded = Some(
        Recorded::new(NEW, Vec::new())
            .with_tuning(true)
            .replacing(Some(Replaced::new("42", OLD).with_tuning(true))),
    );
    let (outcome, _) = deploy(&stand, &rule);
    assert_eq!(outcome.failure.unwrap().code, sysdig::REQUEST_FAILED);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.replaces, None);
    assert_eq!(
        outcome.binding,
        Some(Recorded::new(NEW, Vec::new()).with_tuning(true))
    );
    assert_eq!(stand.rules(), [43]);
}

/// A tenant failure while a pending replacement is finished stays the
/// tenant's: this run created nothing, so there is no new id to keep, and
/// the tenant stops.
#[test]
fn sysdig_a_tenant_failure_while_finishing_stops_the_tenant() {
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    stand.fail(
        "PUT",
        "/api/v2/policies/7",
        403,
        r#"{"message":"Forbidden"}"#,
        1,
    );
    let rule = replacing(update("43", NEW, &["7"]), &[]);
    let (result, _) = deploy_with(&stand, |cx| {
        block_on(async { deploy_rule(cx, &rule).await }).unwrap()
    });
    let error = result.unwrap_err();
    assert!(
        matches!(error, opentide_connectors::ConnectorError::Refused { .. }),
        "{error}"
    );
    assert_eq!(stand.rules(), [42, 43]);
}

/// Row 3c: a run that cannot persist state, on a tenant that accepts
/// RELEASE, keeps the rule deployment state binds. A rename creates the new
/// rule and joins its policies, records it with the rule it replaces (so a
/// rerun takes it), and leaves the old rule where it is (in its policies, not
/// deleted), warning
/// `deployment_state_shard_kept`. A pending replacement is not finished
/// either.
#[test]
fn sysdig_a_rename_that_must_keep_the_bound_rule_retires_nothing() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let kept = opentide_connectors::connector::DeployWarning::new(
        "deployment_state_shard_kept",
        "this run cannot persist state: the bound rule is kept",
    );
    let stand = Stand::new(&[OLD], &[OLD]);
    stand.hold(42, OLD, false);
    let request = DeployRequest::new(
        "42",
        Operation::Update,
        serde_json::to_vec(&body(NEW, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .keeping_bound(kept.clone());
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("43"));
    let notes: Vec<&str> = done
        .warnings
        .iter()
        .filter(|w| w.code == "deployment_state_shard_kept")
        .map(|w| w.message.as_str())
        .collect();
    assert_eq!(notes.len(), 1, "{:?}", done.warnings);
    assert!(
        notes[0].contains(&format!("keeps rule 42 ('{OLD}')")),
        "{notes:?}"
    );
    let binding = done.sysdig().unwrap();
    assert_eq!(binding.id, "43");
    assert_eq!(binding.recorded.replaces, Some(old()));
    // Both rules on the tenant; the old one still in its policies.
    assert_eq!(stand.rules(), [42, 43]);
    assert_eq!(stand.names(7), json!([OLD, NEW]));
    assert_eq!(stand.names(9), json!([OLD]));
    assert!(
        !sent.iter().any(|line| line.starts_with("DELETE")),
        "{sent:?}"
    );

    // A pending replacement in the bound rule's binding is left pending on
    // the tenant: the old rule is neither left nor deleted.
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let request = DeployRequest::new(
        "43",
        Operation::Update,
        serde_json::to_vec(&body(NEW, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(pending(&[7])))
    .keeping_bound(kept);
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    let codes: Vec<&str> = done.warnings.iter().map(|w| w.code.as_str()).collect();
    assert!(codes.contains(&"deployment_state_shard_kept"), "{codes:?}");
    assert_eq!(stand.rules(), [42, 43]);
    assert_eq!(stand.names(9), json!([OLD]));
    assert!(
        !sent.iter().any(|line| line.starts_with("DELETE")),
        "{sent:?}"
    );
}

/// Row 3c's bound on a kept rename taken back (sysdig-1.1 1.28, #4534): one
/// `DELETE`, of 43, after every policy write (43 leaves its policies first),
/// and no write that names 42 but the `PUT` of its update or disable (none
/// when the rule already reads as the block does).
fn taken_back_writes(sent: &[String]) {
    let writes: Vec<&String> = sent
        .iter()
        .filter(|line| !line.starts_with("GET"))
        .collect();
    let deletes: Vec<usize> = (0..writes.len())
        .filter(|&i| writes[i].starts_with("DELETE"))
        .collect();
    assert_eq!(deletes.len(), 1, "{writes:?}");
    assert_eq!(
        writes[deletes[0]].as_str(),
        "DELETE /api/secure/rules/43",
        "{writes:?}"
    );
    assert!(
        writes[..deletes[0]]
            .iter()
            .any(|line| line.starts_with("PUT /api/v2/policies/")),
        "43 leaves its policies before it is deleted: {writes:?}"
    );
    assert!(
        writes[deletes[0]..]
            .iter()
            .all(|line| !line.contains("/policies/")),
        "{writes:?}"
    );
    let on_42: Vec<&&String> = writes
        .iter()
        .filter(|line| line.contains("/rules/42"))
        .collect();
    assert!(
        on_42.len() <= 1
            && on_42
                .iter()
                .all(|line| line.as_str() == "PUT /api/secure/rules/42"),
        "{writes:?}"
    );
}

/// Row 3c, renamed again in the same change: the replacement still names the
/// rule deployment state binds (42), not the one between, and writes no
/// `DELETE`. A block back under that rule's name takes the rule again,
/// replacing nothing, and retires the rule between, this change's own (43):
/// out of its policies, then deleted (sysdig-1.1 1.28, #4534). 42 is never
/// deleted.
#[test]
fn sysdig_a_kept_rename_renamed_again_or_taken_back_still_names_the_bound_rule() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (name, id, replaces, posts, deletes) in
        [(NEWER, "44", Some(old()), 1, 0), (OLD, "42", None, 0, 1)]
    {
        let stand = Stand::new(&[OLD, NEW], &[OLD]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        stand.0.lock().unwrap().next_id = 44;
        let request = DeployRequest::new(
            "43",
            Operation::Update,
            serde_json::to_vec(&body(name, false)).unwrap(),
        )
        .with_policies(Some(vec!["7".to_owned()]))
        .with_recorded(Some(pending(&[7])))
        .keeping_bound(opentide_connectors::connector::DeployWarning::new(
            "deployment_state_shard_kept",
            "this run cannot persist state: the bound rule is kept",
        ))
        .with_shard_bound("42");
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        if deletes == 1 {
            released(&done);
        } else {
            let binding = done.sysdig().unwrap();
            assert_eq!(
                (binding.id.as_str(), &binding.recorded.replaces),
                (id, &replaces),
                "{name}: {sent:?}"
            );
        }
        let count = |method: &str| sent.iter().filter(|line| line.starts_with(method)).count();
        assert_eq!(
            (count("POST"), count("DELETE")),
            (posts, deletes),
            "{name}: {sent:?}"
        );
        if deletes == 1 {
            taken_back_writes(&sent);
            assert_eq!(stand.rules(), [42], "{sent:?}");
            assert_eq!(stand.names(7), json!([OLD]), "{sent:?}");
            assert_eq!(stand.names(9), json!([OLD]), "{sent:?}");
        } else {
            assert!(stand.rules().contains(&42), "{sent:?}");
        }
    }
}

/// The same, back under the bound rule's name once that rule is gone from the
/// tenant: a rule of the name is created, for a tuning too, rather than fail
/// on the one that is not there.
#[test]
fn sysdig_a_kept_rename_taken_back_after_its_rule_is_gone_creates_it() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for tuning in [false, true] {
        let stand = Stand::new(&[NEW], &[]);
        stand.hold(43, NEW, tuning);
        stand.0.lock().unwrap().next_id = 44;
        let replaced = old().with_tuning(tuning);
        let recorded = Recorded::new(NEW, Vec::new()).with_tuning(tuning);
        let request = DeployRequest::new(
            "43",
            Operation::Update,
            serde_json::to_vec(&body(OLD, tuning)).unwrap(),
        )
        .with_policies((!tuning).then(|| vec!["7".to_owned()]))
        .with_recorded(Some(recorded.replacing(Some(replaced.clone()))))
        .keeping_bound(opentide_connectors::connector::DeployWarning::new(
            "deployment_state_shard_kept",
            "this run cannot persist state: the bound rule is kept",
        ));
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        let binding = done.sysdig().unwrap();
        assert_eq!(binding.id, "44", "{sent:?}");
        assert_eq!(binding.recorded.replaces, Some(replaced));
        assert_eq!(done.sysdig_ended().unwrap().gone, ["42"]);
        assert_eq!(stand.rules(), [43, 44]);
    }
}

/// The same, but the tenant still lists the rule it answers not found: it is
/// not known to be gone, so nothing is written.
#[test]
fn sysdig_a_kept_rename_taken_back_keeps_a_rule_still_listed() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[NEW], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    stand.fail("GET", "/api/secure/rules/42", 404, "{}", 1);
    let request = DeployRequest::new(
        "43",
        Operation::Update,
        serde_json::to_vec(&body(OLD, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(pending(&[7])))
    .keeping_bound(opentide_connectors::connector::DeployWarning::new(
        "deployment_state_shard_kept",
        "this run cannot persist state: the bound rule is kept",
    ));
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    assert_eq!(done.unwrap_err().failure.code, "sysdig_rule_lookup_failed");
    assert!(sent.iter().all(|line| line.starts_with("GET")), "{sent:?}");
}

/// A tuning its rule's own record lists is taken back by a rename and by a
/// deploy with no id: when the tenant holds that id as a custom tuning of the
/// listed name that no other rule holds, and only for that name. Any other
/// tuning of the name stays a clash (deployment-state 1.39).
#[test]
fn sysdig_a_listed_tuning_is_taken_back_by_its_id_name_and_kind() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let listed = |id: &str, name: &str| vec![(id.to_owned(), name.to_owned())];
    // The binding: held, none, or of a tuning the tenant lost.
    for (bound, held) in [(true, true), (false, false), (true, false)] {
        for (list, elsewhere, tuning, taken) in [
            (listed("50", NEW), None, true, Ok("50")),
            (vec![], None, true, Err("sysdig_rule_name_taken")),
            (listed("51", NEW), None, true, Err("sysdig_rule_name_taken")),
            (listed("50", OLD), None, true, Err("sysdig_rule_name_taken")),
            (
                listed("50", NEW),
                Some("50"),
                true,
                Err("sysdig_rule_name_taken"),
            ),
            // The id is a rule now, whose name a tuning shares.
            (listed("50", NEW), None, false, Ok("60")),
        ] {
            let stand = Stand::new(&[], &[]);
            stand.hold(50, NEW, tuning);
            if held {
                stand.hold(42, OLD, true);
            }
            stand.0.lock().unwrap().next_id = 60;
            let case = format!("{bound} {held} {list:?} {elsewhere:?} {tuning}");
            let sent = serde_json::to_vec(&body(NEW, true)).unwrap();
            let request = if bound {
                DeployRequest::new("42", Operation::Update, sent)
                    .with_recorded(Some(Recorded::new(OLD, Vec::new()).with_tuning(true)))
            } else {
                DeployRequest::new("", Operation::Create, sent).adopting()
            }
            .marked(
                "00000000-0000-4000-8099-000000000042",
                elsewhere.map(str::to_owned).into_iter().collect(),
            )
            .with_tunings_listed(list);
            let (done, sent) = deploy_with(&stand, |cx| {
                block_on(deployer.deploy(cx, &request)).unwrap()
            });
            match taken {
                Ok(id) => {
                    let done = done.unwrap();
                    assert_eq!(done.sysdig().unwrap().id, id, "{case}: {sent:?}");
                    assert!(done.sysdig().unwrap().recorded.tuning, "{case}");
                    let created = sent.iter().any(|line| line.starts_with("POST"));
                    assert_eq!(created, id == "60", "{case}: {sent:?}");
                }
                Err(code) => {
                    assert_eq!(done.unwrap_err().failure.code, code, "{case}");
                    assert!(sent.iter().all(|line| line.starts_with("GET")), "{case}");
                }
            }
        }
    }
}

/// #4702: a rule its own record lists as displaced is taken back by a rename
/// and by a deploy with no id, without its marker, by its id and the name it
/// is listed by. Any other rule of the name stays a clash.
#[test]
fn sysdig_a_displaced_rule_is_taken_back_without_its_marker() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for bound in [true, false] {
        for (id, name, elsewhere, taken) in [
            ("50", NEW, None, true),
            ("51", NEW, None, false),
            ("50", OLD, None, false),
            ("50", NEW, Some("50"), false),
        ] {
            let stand = Stand::new(&[OLD], &[]);
            stand.hold(50, NEW, false);
            stand.hold(42, OLD, false);
            let case = format!("{bound} {id} {name} {elsewhere:?}");
            let sent = serde_json::to_vec(&body(NEW, false)).unwrap();
            let request = if bound {
                DeployRequest::new("42", Operation::Update, sent)
                    .with_recorded(Some(Recorded::new(OLD, [7])))
            } else {
                DeployRequest::new("", Operation::Create, sent).adopting()
            }
            .with_policies(Some(vec!["7".to_owned()]))
            .marked(
                "00000000-0000-4000-8099-000000000042",
                elsewhere.map(str::to_owned).into_iter().collect(),
            )
            .with_rules_displaced(vec![(id.to_owned(), Recorded::new(name, [7]))]);
            let (done, sent) = deploy_with(&stand, |cx| {
                block_on(deployer.deploy(cx, &request)).unwrap()
            });
            if taken {
                let done = done.unwrap();
                assert_eq!(done.sysdig().unwrap().id, "50", "{case}: {sent:?}");
                assert!(!sent.iter().any(|line| line.starts_with("POST")), "{case}");
                assert!(stand.names(7).as_array().unwrap().contains(&json!(NEW)));
                assert_eq!(stand.rules().contains(&42), !bound, "{case}");
            } else {
                let code = done.unwrap_err().failure.code;
                assert_eq!(code, "sysdig_rule_name_taken", "{case}");
                assert!(sent.iter().all(|line| line.starts_with("GET")), "{case}");
            }
        }
    }
}

/// #4702: a displaced rule taken back leaves the policies its entry records
/// that the block does not name, every one when the block is disabled in the
/// same push: found again in them, it would go on running.
#[test]
fn sysdig_a_displaced_rule_taken_back_leaves_its_old_policies() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (bound, disable) in [(true, true), (false, true), (false, false)] {
        let case = format!("{bound} {disable}");
        // 50 runs in 9, which its entry records; the block names 7.
        let stand = Stand::new(&[OLD], &[NEW, "Another"]);
        stand.hold(50, NEW, false);
        stand.hold(42, OLD, false);
        let sent = serde_json::to_vec(&body(NEW, false)).unwrap();
        let operation = match (disable, bound) {
            (true, _) => Operation::Disable,
            (false, true) => Operation::Update,
            (false, false) => Operation::Create,
        };
        let request = if bound {
            DeployRequest::new("42", operation, sent).with_recorded(Some(Recorded::new(OLD, [7])))
        } else {
            DeployRequest::new("", operation, sent).adopting()
        }
        .with_policies(Some(vec!["7".to_owned()]))
        .marked("00000000-0000-4000-8099-000000000042", Vec::new())
        .with_rules_displaced(vec![("50".to_owned(), Recorded::new(NEW, [9]))]);
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        let now = done.sysdig().unwrap();
        assert_eq!(now.id, "50", "{case}: {sent:?}");
        assert_eq!(stand.names(9), json!(["Another"]), "{case}: {sent:?}");
        let joined = stand.names(7).as_array().unwrap().contains(&json!(NEW));
        assert_eq!(joined, !disable, "{case}");
        let recorded = if disable { vec![] } else { vec![7] };
        assert_eq!(now.recorded.policies, recorded, "{case}");
    }
}

/// #4534 (sysdig-1.1 1.28): a kept rename taken back while the rule is
/// disabled takes 42 again and disables it, and retires 43, this change's own
/// rule, as the enabled one does. 42 is never deleted.
#[test]
fn sysdig_a_kept_rename_taken_back_while_disabled_retires_the_changes_rule() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let request = DeployRequest::new(
        "43",
        Operation::Disable,
        serde_json::to_vec(&body(OLD, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(pending(&[7])))
    .keeping_bound(opentide_connectors::connector::DeployWarning::new(
        "deployment_state_shard_kept",
        "this run cannot persist state: the bound rule is kept",
    ))
    .with_shard_bound("42");
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    let count = |prefix: &str| sent.iter().filter(|line| line.starts_with(prefix)).count();
    taken_back_writes(&sent);
    assert_eq!(count("POST"), 0, "{sent:?}");
    assert_eq!(stand.rules(), [42], "{sent:?}");
    released(&done);
    assert!(
        !stand.names(7).as_array().unwrap().contains(&json!(NEW)),
        "{sent:?}"
    );
}

/// A kept rename taken back, as a rerun sends it: the change's rule 43, which
/// the record binds with `replaces` 42, the shard binding *shard*.
fn taken_back(shard: Option<&str>) -> DeployRequest {
    let request = DeployRequest::new(
        "43",
        Operation::Update,
        serde_json::to_vec(&body(OLD, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(pending(&[7])))
    .keeping_bound(opentide_connectors::connector::DeployWarning::new(
        "deployment_state_shard_kept",
        "this run cannot persist state: the bound rule is kept",
    ));
    match shard {
        Some(id) => request.with_shard_bound(id),
        None => request,
    }
}

/// A take back's outcome (sysdig-1.1 1.28): the rule deployed is the shard's
/// (42), and no binding is left to write: the record's is released. Nothing
/// says the rule stays renamed: the replacement pending is undone, not
/// finished (`deployment_state_shard_kept`).
fn released(done: &opentide_connectors::connector::DeployOutcome) {
    assert_eq!(done.remote_id.as_deref(), Some("42"));
    assert!(done.sysdig().is_none(), "{:?}", done.sysdig());
    assert!(
        done.warnings
            .iter()
            .all(|warning| warning.code != "deployment_state_shard_kept"),
        "{:?}",
        done.warnings
    );
}

/// #4534: a take back does not finish the replacement it undoes: the
/// change's rule 43, in policy 9 only, is not first joined to policy 7, the
/// block's. Its only writes are 43 leaving policy 9, then its `DELETE`.
#[test]
fn sysdig_a_kept_rename_taken_back_joins_the_changes_rule_to_nothing() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD], &[OLD, NEW]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let request = taken_back(Some("42"));
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    released(&done.unwrap());
    let writes: Vec<&String> = sent
        .iter()
        .filter(|line| !line.starts_with("GET"))
        .collect();
    assert_eq!(
        writes,
        ["PUT /api/v2/policies/9", "DELETE /api/secure/rules/43"],
        "{sent:?}"
    );
    assert_eq!(stand.rules(), [42]);
    assert_eq!(stand.names(7), json!([OLD]));
    assert_eq!(stand.names(9), json!([OLD]));
}

/// #4855: another open change put the shard's rule 42 in policy 9. Taken back
/// for policy 7, it leaves 9 as an update would; a membership no state knows of
/// stays, and the run says so. The run reports 7 as its own only when it joined it: a person's is
/// production's to adopt.
#[test]
fn sysdig_a_kept_rename_taken_back_leaves_another_changes_policy() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (seven, known, nine, own) in [
        (&[NEW][..], true, json!([]), Some(vec![7])),
        (&[NEW], false, json!([OLD]), Some(vec![7])),
        (&[NEW, OLD], true, json!([]), Some(vec![])),
        (&[NEW, OLD], false, json!([OLD]), None),
    ] {
        let stand = Stand::new(seven, &[OLD]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        let mut request = taken_back(Some("42"));
        if known {
            request = request.with_policies_known(vec![("42".to_owned(), Recorded::new(OLD, [9]))]);
        }
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        released(&done);
        assert_eq!(stand.names(7), json!([OLD]), "{sent:?}");
        assert_eq!(stand.names(9), nine, "{sent:?}");
        let codes: Vec<&str> = (done.warnings.iter()).map(|it| it.code.as_str()).collect();
        let unsaid = [sysdig::POLICY_UNRECORDED];
        assert_eq!(codes, if known { &[][..] } else { &unsaid[..] });
        let beside = done.sysdig_beside();
        assert!(beside.is_none_or(|beside| beside.id == "42"));
        assert_eq!(beside.map(|beside| beside.recorded.policies.clone()), own);
    }
}

/// #4855: the same while no shard binds the rule. Nothing else would name 42
/// or the policies it is in, so the record binds it in the place of 43, which
/// is gone, with those it is in and no replacement pending.
#[test]
fn sysdig_a_kept_rename_taken_back_with_no_shard_binds_the_rule() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (seven, known, own) in [
        (&[NEW][..], vec![9], vec![7]),
        (&[NEW, OLD], vec![7, 9], vec![7]),
        (&[NEW, OLD], vec![9], vec![]),
    ] {
        let stand = Stand::new(seven, &[OLD]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        let request = taken_back(None)
            .with_unwritten_bound(Some("42".to_owned()))
            .with_policies_known(vec![("42".to_owned(), Recorded::new(OLD, known))]);
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some("42"));
        let binding = done.sysdig().expect("a binding");
        assert_eq!(binding.id, "42", "{sent:?}");
        assert_eq!(binding.recorded, Recorded::new(OLD, own), "{sent:?}");
        assert!(done.sysdig_ended().is_some_and(|ended| ended.holds("43")));
        assert!(done.sysdig_beside().is_none());
        assert_eq!(stand.names(9), json!([]));
    }
}

/// The same when 43 may be production's as well as 42: a merged change lists
/// it too, and production may have taken it before its state was written. Both
/// stay, and 43 is not said to be gone, so the record lists it for the cleanup.
#[test]
fn sysdig_a_kept_rename_taken_back_leaves_a_rule_that_may_be_productions() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[NEW], &[]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let request = taken_back(None)
        .with_unwritten_bound(Some("42".to_owned()))
        .with_clearance(Clearance {
            reason: Reason::Asked,
            persists: false,
            production: vec![Production {
                bound: None,
                replaces: None,
                deploys: Deploys::Yes,
            }],
            others: Some(Vec::new()),
            shared: Vec::new(),
        });
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("42"));
    let binding = done.sysdig().expect("a binding");
    assert_eq!(binding.id, "42", "{sent:?}");
    assert!(binding.recorded.replaces.is_none());
    assert!(!done.sysdig_ended().is_some_and(|ended| ended.holds("43")));
    assert!(
        sent.iter().all(|call| !call.starts_with("DELETE")),
        "{sent:?}"
    );
    assert_eq!(stand.names(7), json!([NEW, OLD]));
    let kept: Vec<&str> = (done.warnings.iter())
        .filter(|warning| warning.code == "deployment_state_shard_kept")
        .map(|warning| warning.message.as_str())
        .collect();
    assert!(
        matches!(kept.as_slice(), [told] if told.contains("rule 43")),
        "{kept:?}"
    );
}

/// #4534: a tuning renamed back under the shard's tuning's name while
/// disabled: the shard's tuning (42) is kept, since its removal is a
/// `DELETION` of a binding the shard holds (`deployment_state_shard_kept`),
/// and the change's own tuning (43) is deleted, in no policy to leave.
#[test]
fn sysdig_a_kept_tuning_taken_back_while_disabled_deletes_the_changes_tuning() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, true).hold(43, NEW, true);
    let request = DeployRequest::new(
        "43",
        Operation::Disable,
        serde_json::to_vec(&body(OLD, true)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(
        Recorded::new(NEW, Vec::<i64>::new())
            .with_tuning(true)
            .replacing(Some(old().with_tuning(true))),
    ))
    .keeping_bound(opentide_connectors::connector::DeployWarning::new(
        "deployment_state_shard_kept",
        "this run cannot persist state: the bound rule is kept",
    ))
    .with_shard_bound("42");
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    let writes: Vec<&String> = sent
        .iter()
        .filter(|line| !line.starts_with("GET"))
        .collect();
    assert_eq!(writes, ["DELETE /api/secure/rules/43"], "{sent:?}");
    assert_eq!(stand.rules(), [42]);
    assert_eq!(done.remote_id.as_deref(), Some("42"));
    assert!(done.sysdig().is_none(), "{:?}", done.sysdig());
    let kept: Vec<&str> = done
        .warnings
        .iter()
        .filter(|warning| warning.code == "deployment_state_shard_kept")
        .map(|warning| warning.message.as_str())
        .collect();
    assert_eq!(kept.len(), 1, "{:?}", done.warnings);
    assert!(kept[0].contains("42"), "{}", kept[0]);
}

/// #4534: the rule taken back is retired only when the record's binding
/// replaces the shard's own rule. A shard that binds 43 itself (its own
/// replacement of 42 not yet finished), or whose id the run does not know,
/// leaves both rules where they are.
#[test]
fn sysdig_a_kept_rename_taken_back_never_retires_the_shards_rule() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for shard in [Some("43"), None] {
        let stand = Stand::new(&[OLD, NEW], &[OLD]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        let request = taken_back(shard);
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        done.unwrap();
        assert!(
            !sent.iter().any(|line| line.starts_with("DELETE")),
            "{shard:?}: {sent:?}"
        );
        assert_eq!(stand.rules(), [42, 43], "{shard:?}");
        assert!(
            stand.names(7).as_array().unwrap().contains(&json!(NEW)),
            "{shard:?}: {sent:?}"
        );
    }
}

/// #4534: the shard mid-replacement, binding 43 with `replaces` 42 (a
/// production replacement not yet finished), and the record binding 44, this
/// change's, with `replaces` 43. Back under 43's name, the run takes 43 again
/// and retires only 44: 42, the id the shard's own binding replaces, is
/// never written, and neither is 43 but for its update.
#[test]
fn sysdig_a_take_back_from_a_shard_mid_replacement_retires_only_the_changes_rule() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD, NEW, NEWER], &[OLD]);
    stand
        .hold(42, OLD, false)
        .hold(43, NEW, false)
        .hold(44, NEWER, false);
    let request = DeployRequest::new(
        "44",
        Operation::Update,
        serde_json::to_vec(&body(NEW, false)).unwrap(),
    )
    .with_policies(Some(vec!["7".to_owned()]))
    .with_recorded(Some(
        Recorded::new(NEWER, [7]).replacing(Some(Replaced::new("43", NEW))),
    ))
    .keeping_bound(opentide_connectors::connector::DeployWarning::new(
        "deployment_state_shard_kept",
        "this run cannot persist state: the bound rule is kept",
    ))
    .with_shard_bound("43");
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("43"));
    assert!(done.sysdig().is_none(), "{:?}", done.sysdig());
    let writes: Vec<&String> = sent
        .iter()
        .filter(|line| !line.starts_with("GET"))
        .collect();
    assert_eq!(
        writes
            .iter()
            .filter(|line| line.starts_with("DELETE"))
            .collect::<Vec<_>>(),
        [&&"DELETE /api/secure/rules/44".to_owned()],
        "{sent:?}"
    );
    assert!(
        writes.iter().all(|line| !line.contains("/rules/42")),
        "{sent:?}"
    );
    assert_eq!(stand.rules(), [42, 43]);
    assert!(
        !stand.names(7).as_array().unwrap().contains(&json!(NEWER)),
        "{sent:?}"
    );
}

/// #4534: a take back whose retire fails is `sysdig_deploy_partial`, and
/// leaves the binding as it was (no binding written), so the rerun, sent as
/// before, takes the back path again and finishes the retire; 42 is never
/// deleted.
#[test]
fn sysdig_a_kept_rename_taken_back_whose_retire_fails_is_finished_by_the_rerun() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    stand.fail(
        "DELETE",
        "/api/secure/rules/43",
        500,
        r#"{"message":"boom"}"#,
        1,
    );
    let request = taken_back(Some("42"));
    let (error, _) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let error = error.unwrap_err();
    assert_eq!(
        error.failure.code,
        sysdig::DEPLOY_PARTIAL,
        "{}",
        error.failure.message
    );
    assert!(
        error
            .partial
            .as_deref()
            .and_then(|partial| partial.sysdig())
            .is_none(),
        "{:?}",
        error.partial
    );
    assert_eq!(stand.rules(), [42, 43]);

    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    assert_eq!(stand.rules(), [42], "{sent:?}");
    assert!(
        !sent
            .iter()
            .any(|line| line.contains("DELETE /api/secure/rules/42")),
        "{sent:?}"
    );
    released(&done);
}

/// #4534 (sysdig-1.1 1.28): a rule of this change another open change also
/// lists is that change's staging copy too: taken back, it is left where it
/// is, the run reports `sysdig_rule_shared` naming the other change, and
/// only this change leaves the binding.
#[test]
fn sysdig_a_kept_rename_taken_back_leaves_a_rule_another_change_holds() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let stand = Stand::new(&[OLD, NEW], &[OLD]);
    stand.hold(42, OLD, false).hold(43, NEW, false);
    let request = taken_back(Some("42")).with_shared_with(vec!["#52".to_owned()]);
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let done = done.unwrap();
    assert!(
        !sent.iter().any(|line| line.starts_with("DELETE")),
        "{sent:?}"
    );
    assert_eq!(stand.rules(), [42, 43]);
    assert!(
        stand.names(7).as_array().unwrap().contains(&json!(NEW)),
        "{sent:?}"
    );
    released(&done);
    let shared: Vec<&str> = done
        .warnings
        .iter()
        .filter(|warning| warning.code == sysdig::RULE_SHARED)
        .map(|warning| warning.message.as_str())
        .collect();
    assert_eq!(shared.len(), 1, "{:?}", done.warnings);
    assert!(shared[0].contains("#52"), "{}", shared[0]);
}

/// sysdig-1.1 1.31: the shard binds 42 and its binding still replaces 43,
/// which this change's record binds. Back under 42's name, the run leaves 43,
/// production's to retire, in its policy, and says so, whatever other change
/// lists it. A shard that replaces another rule changes nothing: 43 is retired.
#[test]
fn sysdig_a_kept_rename_taken_back_leaves_the_rule_the_shard_still_replaces() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for operation in [Operation::Update, Operation::Disable] {
        for tuning in [false, true] {
            for (replaces, shared, left) in [
                (Some("43"), false, true),
                (Some("43"), true, true),
                // Another rule production has not retired: 43 may run too.
                (Some("41"), false, true),
                (None, false, false),
            ] {
                let held: &[&str] = if tuning { &[] } else { &[NEW] };
                let stand = Stand::new(held, &[]);
                stand.hold(42, OLD, tuning).hold(43, NEW, tuning);
                let mut request = taken_back(Some("42"))
                    .with_recorded(Some(
                        Recorded::new(NEW, if tuning { vec![] } else { vec![7] })
                            .with_tuning(tuning)
                            .replacing(Some(old().with_tuning(tuning))),
                    ))
                    .with_shard_replaces(replaces.map(str::to_owned));
                request.operation = operation;
                request.body = serde_json::to_vec(&body(OLD, tuning)).unwrap();
                if tuning {
                    request = request.with_policies(None);
                }
                if shared {
                    request = request.with_shared_with(vec!["#52".to_owned()]);
                }
                let (done, sent) = deploy_with(&stand, |cx| {
                    block_on(deployer.deploy(cx, &request)).unwrap()
                });
                let case = format!("{operation:?} {tuning} {replaces:?} {shared}: {sent:?}");
                let done = done.unwrap_or_else(|error| panic!("{case}: {error:?}"));
                let rules: &[i64] = if left { &[42, 43] } else { &[42] };
                assert_eq!(stand.rules(), rules, "{case}");
                let in_policy = stand.names(7).as_array().unwrap().contains(&json!(NEW));
                assert_eq!(in_policy, left && !tuning, "{case}");
                assert_eq!(done.remote_id.as_deref(), Some("42"), "{case}");
                assert!(done.sysdig().is_none(), "{case}");
                let told = done
                    .warnings
                    .iter()
                    .filter(|warning| warning.code == "deployment_state_shard_kept")
                    .filter(|warning| warning.message.contains("leaves rule 43"))
                    .count();
                assert_eq!(told, usize::from(left), "{case}: {:?}", done.warnings);
            }
        }
    }
}

/// sysdig-1.1 1.29: a rename of the shard's rule while the record binds
/// another open change's older copy would push that copy to the cleanup's
/// list: nothing is written. With no other change it is made, and so is one
/// of a rule the shard does not bind.
#[test]
fn sysdig_a_rename_leaves_the_record_to_the_change_that_holds_it() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (others, bound, made) in [
        (vec!["#52".to_owned()], "42", false),
        (vec![], "42", true),
        (vec!["#52".to_owned()], "41", true),
    ] {
        let stand = Stand::new(&[OLD], &[]);
        stand.hold(42, OLD, false);
        let request = DeployRequest::new(
            "42",
            Operation::Update,
            serde_json::to_vec(&body(NEW, false)).unwrap(),
        )
        .with_policies(Some(vec!["7".to_owned()]))
        .with_recorded(Some(Recorded::new(OLD, [7])))
        .keeping_bound(opentide_connectors::connector::DeployWarning::new(
            "deployment_state_shard_kept",
            "this run cannot persist state: the bound rule is kept",
        ))
        .with_shard_bound(bound.to_owned())
        .with_shared_with(others.clone());
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        let case = format!("{others:?} {bound}: {sent:?}");
        assert_eq!(
            sent.iter().all(|line| line.starts_with("GET")),
            !made,
            "{case}"
        );
        // Not made, the binding is still the shard's, which the run went by.
        let id = &done.sysdig().unwrap().id;
        assert_eq!(id == "42", !made, "{case}");
        assert_eq!(done.waits().is_some(), !made, "{case}");
        let shared: Vec<&str> = done
            .warnings
            .iter()
            .filter(|warning| warning.code == sysdig::RULE_SHARED)
            .map(|warning| warning.message.as_str())
            .collect();
        assert_eq!(shared.len(), usize::from(!made), "{case}");
        for told in shared {
            assert!(
                told.contains("wait until #52 is merged or closed"),
                "{told}"
            );
            assert!(told.contains("rule 42"), "{told}");
        }
    }
}

/// sysdig-1.1 1.39 (#4943): while no shard binds the rule, a change whose block
/// has another name than the one rule the open changes share writes nothing,
/// whether the tenant holds the name or not: the record has one binding, and
/// would no longer list one of them. Alone, or beside the shard's rule, it
/// makes the rename.
#[test]
fn sysdig_a_rename_beside_no_shard_leaves_the_rule_another_change_uses() {
    const UUID: &str = "00000000-0000-4000-8099-000000000061";
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (operation, name, shared, unwritten, waits) in [
        (Operation::Update, OLD, true, true, true),
        (Operation::Disable, OLD, true, true, true),
        (Operation::Update, OLD, false, true, false),
        (Operation::Update, OLD, true, false, false),
        (Operation::Update, "Rule 9", true, true, true),
        (Operation::Update, "Rule 9", false, true, false),
        (Operation::Update, NEW, true, true, false),
    ] {
        let stand = Stand::new(&[OLD, NEW], &[]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        stand.0.lock().unwrap().rules.get_mut(&42).unwrap()["tags"] =
            json!([format!("opentide_uuid:{UUID}")]);
        let request = DeployRequest::new(
            "43",
            operation,
            serde_json::to_vec(&body(name, false)).unwrap(),
        )
        .with_policies(Some(vec!["7".to_owned()]))
        .with_recorded(Some(Recorded::new(NEW, [7])))
        .keeping_bound(opentide_connectors::connector::DeployWarning::new(
            "deployment_state_shard_kept",
            "this run cannot persist state: the bound rule is kept",
        ))
        .with_record_bound(Some("43".to_owned()))
        .marked(UUID.to_owned(), Vec::new());
        let mut request = if unwritten {
            request.with_unwritten_bound(Some("43".to_owned()))
        } else {
            request.with_shard_bound("43".to_owned())
        };
        if shared {
            request = request.with_shared_with(vec!["#52".to_owned()]);
        }
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let case = format!("{operation:?} {name} {shared} {unwritten}: {sent:?}");
        let done = done.unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_eq!(done.waits().is_some(), waits, "{case}");
        let read_only = sent.iter().all(|line| line.starts_with("GET"));
        assert_eq!(read_only, waits || name == NEW, "{case}");
        assert!(stand.rules().starts_with(&[42, 43]), "{case}");
        let told = done.warnings.iter().any(|warning| {
            warning.code == sysdig::RULE_SHARED
                && warning
                    .message
                    .contains("wait until #52 is merged or closed")
                && warning.message.contains("rule 43")
        });
        assert_eq!(told, waits, "{case}: {:?}", done.warnings);
    }
}

/// sysdig-1.1 1.29: a kept rename taken back whose rule 42 is gone from the
/// tenant makes another in its place and lists 43. When another open change
/// uses 43, nothing is written, and the run says so. A tuning does as a rule
/// does; a disabled one makes no rule: 43 leaves its policy.
#[test]
fn sysdig_a_kept_rename_taken_back_after_its_rule_is_gone_leaves_a_shared_rule() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (operation, tuning, shared, bound) in [
        (Operation::Update, false, true, None),
        (Operation::Update, true, true, None),
        (Operation::Disable, false, true, None),
        (Operation::Update, false, false, Some("44")),
        (Operation::Update, true, false, Some("44")),
        (Operation::Disable, false, false, Some("43")),
    ] {
        let stand = Stand::new(&[NEW], &[]);
        stand.hold(43, NEW, tuning);
        stand.0.lock().unwrap().next_id = 44;
        let mut request = taken_back(Some("42")).with_recorded(Some(
            Recorded::new(NEW, [7])
                .with_tuning(tuning)
                .replacing(Some(old().with_tuning(tuning))),
        ));
        request.operation = operation;
        request.body = serde_json::to_vec(&body(OLD, tuning)).unwrap();
        if tuning {
            request = request.with_policies(None);
        }
        if shared {
            request = request.with_shared_with(vec!["#52".to_owned()]);
        }
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let case = format!("{operation:?} {tuning} {shared}: {sent:?}");
        let done = done.unwrap_or_else(|error| panic!("{case}: {error:?}"));
        let wrote = sent.iter().any(|line| !line.starts_with("GET"));
        assert_eq!(wrote, !shared, "{case}");
        let made = bound == Some("44");
        let rules: &[i64] = if made { &[43, 44] } else { &[43] };
        assert_eq!(stand.rules(), rules, "{case}");
        let recorded = done.sysdig().map(|binding| binding.id.as_str());
        assert_eq!(recorded, bound, "{case}");
        let warned = done
            .warnings
            .iter()
            .filter(|warning| warning.code == sysdig::RULE_SHARED)
            .count();
        assert_eq!(warned, usize::from(shared), "{case}");
    }
}

/// sysdig-1.1 1.29: a kept rename renamed again, whose rule 43 another open
/// change also lists, is that change's staging copy: enabled or disabled, a
/// tuning or not, nothing is written, no rule is taken by its marker, and the
/// run reports `sysdig_rule_shared`. Without the other change, with a shard
/// that does not bind the rule replaced, or one the run does not know, the
/// rename is made.
#[test]
fn sysdig_a_kept_rename_renamed_again_leaves_a_rule_another_change_holds() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (operation, tuning) in [
        (Operation::Update, false),
        (Operation::Update, true),
        (Operation::Disable, false),
    ] {
        for (shared, shard, left) in [
            (true, Some("42"), true),
            (false, Some("42"), false),
            (true, Some("9"), false),
            (true, None, false),
        ] {
            let case = format!("{operation:?} {tuning} {shared} {shard:?}");
            let stand = Stand::new(&[OLD], &[OLD]);
            stand.hold(42, OLD, tuning).hold(43, NEW, tuning);
            stand.0.lock().unwrap().next_id = 44;
            let recorded = Recorded::new(NEW, [7])
                .with_tuning(tuning)
                .replacing(Some(old().with_tuning(tuning)));
            let mut request = DeployRequest::new(
                "43",
                operation,
                serde_json::to_vec(&body(NEWER, tuning)).unwrap(),
            )
            .with_policies((!tuning).then(|| vec!["7".to_owned()]))
            .with_recorded(Some(recorded))
            .keeping_bound(opentide_connectors::connector::DeployWarning::new(
                "deployment_state_shard_kept",
                "this run cannot persist state: the bound rule is kept",
            ))
            .with_shared_with(if shared {
                vec!["#52".to_owned()]
            } else {
                vec![]
            });
            if let Some(id) = shard {
                request = request.with_shard_bound(id);
            }
            let (done, sent) = deploy_with(&stand, |cx| {
                block_on(deployer.deploy(cx, &request)).unwrap()
            });
            let done = done.unwrap();
            let warned: Vec<&str> = done
                .warnings
                .iter()
                .filter(|warning| warning.code == sysdig::RULE_SHARED)
                .map(|warning| warning.message.as_str())
                .collect();
            if !left {
                assert!(warned.is_empty(), "{case}: {warned:?}");
                if operation == Operation::Update {
                    assert_eq!(stand.rules(), [42, 43, 44], "{case}: {sent:?}");
                }
                continue;
            }
            assert_eq!(warned.len(), 1, "{case}: {:?}", done.warnings);
            for named in [
                "#52",
                "rule 43",
                NEWER,
                "nothing was written",
                "wait until #52 is merged or closed, or close it",
            ] {
                assert!(warned[0].contains(named), "{case}: {}", warned[0]);
            }
            assert!(
                sent.iter().all(|line| line.starts_with("GET")),
                "{case}: {sent:?}"
            );
            assert_eq!(stand.rules(), [42, 43], "{case}");
            assert!(done.sysdig().is_none(), "{case}");
        }
    }
}

/// sysdig-1.26 (deployment-state 1.35, row 3c): the rule this change made, renamed again while disabled,
/// leaves its policies under the name it holds, and no third rule is made.
/// Where this change made a tuning, its name is the tuned rule's: nothing is
/// written.
#[test]
fn sysdig_a_kept_disable_renamed_again_disables_the_rule_the_change_made() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for tuning in [false, true] {
        let stand = Stand::new(&[OLD, NEW], &[OLD]);
        stand.hold(42, OLD, false).hold(43, NEW, tuning);
        let request = DeployRequest::new(
            "43",
            Operation::Disable,
            serde_json::to_vec(&body(NEWER, false)).unwrap(),
        )
        .with_policies(Some(vec!["7".to_owned()]))
        .with_recorded(Some(pending(&[7]).with_tuning(tuning)))
        .keeping_bound(opentide_connectors::connector::DeployWarning::new(
            "deployment_state_shard_kept",
            "this run cannot persist state: the bound rule is kept",
        ))
        .with_shard_bound("42");
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        let writes: Vec<&String> = sent
            .iter()
            .filter(|line| !line.starts_with("GET"))
            .collect();
        let seven = if tuning {
            assert!(writes.is_empty(), "{sent:?}");
            json!([OLD, NEW])
        } else {
            assert_eq!(writes, ["PUT /api/v2/policies/7"], "{sent:?}");
            let binding = done.sysdig().unwrap();
            assert_eq!(
                (binding.id.as_str(), binding.recorded.name.as_str()),
                ("43", NEW)
            );
            assert!(binding.recorded.policies.is_empty());
            assert_eq!(binding.recorded.replaces, Some(old()));
            json!([OLD])
        };
        // Kept only where nothing was written (#4549).
        assert_eq!(
            done.events
                .iter()
                .any(|event| event.name == sysdig::RULE_KEPT),
            tuning,
            "{:?}",
            done.events
        );
        assert_eq!(stand.names(7), seven);
        assert_eq!(stand.names(9), json!([OLD]));
        assert_eq!(stand.rules(), [42, 43]);
        // One warning: the pending replacement's own does not say the rule
        // the run disables "stays beside" the kept one.
        assert_eq!(done.warnings.len(), 1, "{:?}", done.warnings);
        let last = &done.warnings[0].message;
        assert!(last.contains("creates no further rule"), "{last}");
    }
}

/// sysdig-1.1 1.31: the record binds 43, which the shard's binding of 42 still
/// replaces: 43 is no rule of this change, so a disable under a third name
/// writes nothing. When the shard replaces another rule, 43 leaves policy 7.
#[test]
fn sysdig_a_kept_disable_renamed_again_leaves_the_rule_the_shard_still_replaces() {
    const NEWER: &str = "opentide-scratch rule renamed twice";
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (replaces, told) in [
        (Some("43"), "still replaces: nothing was written"),
        (Some("41"), "binds: nothing was written"),
        (None, "it disables rule 43"),
    ] {
        let left = replaces.is_some();
        let case = format!("{replaces:?}");
        let stand = Stand::new(&[NEW], &[]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        let mut request = taken_back(Some("42")).with_shard_replaces(replaces.map(str::to_owned));
        request.operation = Operation::Disable;
        request.body = serde_json::to_vec(&body(NEWER, false)).unwrap();
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        assert_eq!(stand.rules(), [42, 43], "{case}: {sent:?}");
        let wrote = sent.iter().any(|line| !line.starts_with("GET"));
        assert_eq!(wrote, !left, "{case}: {sent:?}");
        let in_policy = stand.names(7).as_array().unwrap().contains(&json!(NEW));
        assert_eq!(in_policy, left, "{case}: {sent:?}");
        assert_eq!(done.remote_id.as_deref(), Some("43"), "{case}");
        let last = &done.warnings.last().unwrap().message;
        assert!(last.contains(told), "{case}: {last}");
    }
}

/// #4341 review: a shard binding can carry a replacement of its own, a
/// production replacement not yet finished (43 replacing 42). A run that keeps
/// the shard's rule, renaming it again while disabled, writes nothing: 43
/// stays in its policies, as it does when the shard's id is not known.
#[test]
fn sysdig_a_kept_disable_of_the_shards_rule_with_its_replacement_pending_writes_nothing() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for shard in [Some("43"), None] {
        let stand = Stand::new(&[OLD, NEW], &[OLD]);
        stand.hold(42, OLD, false).hold(43, NEW, false);
        let request = DeployRequest::new(
            "43",
            Operation::Disable,
            serde_json::to_vec(&body(NEWER, false)).unwrap(),
        )
        .with_policies(Some(vec!["7".to_owned()]))
        .with_recorded(Some(pending(&[7])))
        .keeping_bound(opentide_connectors::connector::DeployWarning::new(
            "deployment_state_shard_kept",
            "this run cannot persist state: the bound rule is kept",
        ));
        let request = match shard {
            Some(id) => request.with_shard_bound(id),
            None => request,
        };
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap();
        let writes: Vec<&String> = sent
            .iter()
            .filter(|line| !line.starts_with("GET"))
            .collect();
        assert!(writes.is_empty(), "{shard:?}: {sent:?}");
        assert_eq!(stand.names(7), json!([OLD, NEW]), "{shard:?}");
        assert_eq!(stand.rules(), [42, 43], "{shard:?}");
        assert!(done.sysdig().is_none(), "{shard:?}");
        let notes: Vec<&str> = done
            .warnings
            .iter()
            .filter(|w| w.code == "deployment_state_shard_kept")
            .map(|w| w.message.as_str())
            .collect();
        assert_eq!(notes.len(), 1, "{shard:?}: {:?}", done.warnings);
        assert!(
            notes[0].contains(&format!(
                "keeps rule 43 ('{NEW}'), which deployment state binds: nothing was written"
            )),
            "{shard:?}: {notes:?}"
        );
    }
}

/// #4535: a kept run of a block renamed to [`NEWER`], which a marked rule 44
/// has already: the record binds 43 (`NEW`) in policies 7 and 9 with `replaces`
/// 42, and the block names policy 9 alone. Policy 7 holds 42 and 43, policy 9
/// holds 43 and 44.
fn renamed_to_a_marked_rule(operation: Operation) -> (Stand, DeployRequest) {
    let uuid = "00000000-0000-4000-8003-0000000000aa";
    let stand = Stand::new(&[OLD, NEW], &[NEW, NEWER]);
    stand
        .hold(42, OLD, false)
        .hold(43, NEW, false)
        .hold(44, NEWER, false);
    let mut sent = body(NEWER, false);
    sent["tags"] = json!(["opentide", format!("opentide_uuid:{uuid}")]);
    let mut marked = sent.clone();
    marked["id"] = 44.into();
    marked["version"] = 1.into();
    stand.0.lock().unwrap().rules.insert(44, marked);
    let request = DeployRequest::new("43", operation, serde_json::to_vec(&sent).unwrap())
        .with_policies(Some(vec!["9".to_owned()]))
        .with_recorded(Some(pending(&[7, 9])))
        .marked(uuid, Vec::new())
        .keeping_bound(opentide_connectors::connector::DeployWarning::new(
            "deployment_state_shard_kept",
            "this run cannot persist state: the bound rule is kept",
        ))
        .with_shard_bound("42");
    (stand, request)
}

/// #4535: when 43 left policy 7 and not policy 9, the binding recorded stays,
/// with both policies, and nothing says 44 was adopted. The rerun takes 43 and
/// 44 out of both.
#[test]
fn sysdig_a_kept_disable_cut_short_keeps_every_recorded_policy() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let (stand, request) = renamed_to_a_marked_rule(Operation::Disable);
    stand.fail("PUT", "/api/v2/policies/9", 400, r#"{"message":"boom"}"#, 1);
    let (failed, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let error = failed.unwrap_err();
    assert_eq!(error.failure.code, "sysdig_deploy_partial", "{sent:?}");
    assert!(
        error.failure.message.contains(&format!(
            "the replacement still has to remove '{NEW}' from the policies that hold it, then \
             remove '{NEWER}' from the policies that hold it"
        )),
        "{}",
        error.failure.message
    );
    assert_eq!(stand.names(7), json!([OLD]));
    // No binding to record, and no event.
    assert!(error.partial.is_none(), "{:?}", error.partial);

    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    assert_eq!(done.unwrap().remote_id.as_deref(), Some("44"));
    assert_eq!(stand.names(7), json!([OLD]), "{sent:?}");
    assert_eq!(stand.names(9), json!([]), "{sent:?}");
    assert_eq!(stand.rules(), [42, 43, 44]);
}

/// #4535: a tenant that refuses the first write has written nothing, so the
/// failure is the tenant's, not the rule's.
#[test]
fn sysdig_a_kept_disable_refused_before_any_write_is_the_tenants_failure() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let (stand, request) = renamed_to_a_marked_rule(Operation::Disable);
    stand.fail("PUT", "/api/v2/policies/7", 401, "", 1);
    let (failed, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    let error = failed.unwrap_err();
    assert_eq!(
        error.scope,
        opentide_connectors::connector::DeployScope::Tenant,
        "{sent:?}"
    );
    assert_eq!(stand.names(7), json!([OLD, NEW]));
}

/// #4535: an enabled rule leaves the change's earlier rule (43) where it is:
/// only a disable takes it out of its policies.
#[test]
fn sysdig_a_kept_rename_to_a_marked_rule_leaves_the_earlier_rule_in_its_policies() {
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let (stand, request) = renamed_to_a_marked_rule(Operation::Update);
    let (done, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    assert_eq!(done.unwrap().remote_id.as_deref(), Some("44"));
    assert_eq!(stand.names(7), json!([OLD, NEW]), "{sent:?}");
    assert_eq!(stand.names(9), json!([NEW, NEWER]), "{sent:?}");
}

/// Every history of one rule's production deploys on a stand-in tenant, each
/// deploy whole or cut short at any of its writes: the block is one of two
/// rules, one of two tunings, or one of them disabled, and each deploy starts from
/// what the last one recorded (#4626, #4627).
mod histories {
    use super::*;
    use std::collections::BTreeSet;

    const UUID: &str = "00000000-0000-4000-8099-000000000042";
    /// The tuned rules, Sysdig's: in no policy, never touched.
    const BASES: [(i64, &str); 2] = [(11, "Base one"), (12, "Base two")];

    /// A block: its name, whether it is a tuning, whether it is disabled.
    type Block = (&'static str, bool, bool);
    const BLOCKS: [Block; 6] = [
        (OLD, false, false),
        (NEW, false, false),
        ("Base one", true, false),
        ("Base two", true, false),
        (NEW, false, true),
        ("Base one", true, true),
    ];

    /// How a write is cut short: refused, or done with its answer lost.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Cut {
        Refused,
        Answer,
    }

    /// A binding: the rule's id, name and policies, whether it is a tuning,
    /// and the id, name and kind of the rule it replaces.
    type Bound = (
        String,
        String,
        Vec<i64>,
        bool,
        Option<(String, String, bool)>,
    );

    /// The tenant's rules and policy 7's names, and the binding.
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct World {
        rules: BTreeMap<i64, (String, bool)>,
        names: Vec<String>,
        binding: Option<Bound>,
    }

    impl World {
        /// The rules that are the block's own, in place of [`BASES`].
        fn own(&self) -> BTreeSet<i64> {
            let bases = BASES.map(|(id, _)| id);
            let own = self.rules.keys().filter(|id| !bases.contains(id));
            own.copied().collect()
        }

        /// The same world with its own ids counted from 42, in their order, so
        /// that the worlds are finitely many.
        fn renumbered(mut self) -> Self {
            let mut ids = self.own();
            ids.extend(self.named());
            let to = |id: i64| match ids.iter().position(|held| *held == id) {
                Some(at) => 42 + i64::try_from(at).unwrap(),
                None => id,
            };
            let text = |id: &mut String| *id = to(id.parse().unwrap()).to_string();
            self.rules = (self.rules.into_iter())
                .map(|(id, rule)| (to(id), rule))
                .collect();
            if let Some(binding) = &mut self.binding {
                text(&mut binding.0);
                if let Some(old) = &mut binding.4 {
                    text(&mut old.0);
                }
            }
            self
        }

        /// The same world once a person deletes the rule *id*, out of its
        /// policy first unless it is a tuning.
        fn without(&self, id: i64) -> Self {
            let mut world = self.clone();
            if let Some((name, false)) = world.rules.remove(&id) {
                world.names.retain(|held| *held != name);
            }
            world
        }

        /// The ids the binding names: the rule's, and the one it replaces.
        fn named(&self) -> BTreeSet<i64> {
            (self.binding.iter())
                .flat_map(|(id, .., old)| [Some(id), old.as_ref().map(|old| &old.0)])
                .flatten()
                .map(|id| id.parse().unwrap())
                .collect()
        }

        /// Whether one of the block's own rules, not a tuning, is in policy 7.
        fn rule_runs(&self) -> bool {
            self.own().iter().any(|id| {
                let (name, tuning) = &self.rules[id];
                !tuning && self.names.contains(name)
            })
        }

        /// Whether one of them runs, a tuning included.
        fn runs(&self) -> bool {
            self.rule_runs() || self.own().iter().any(|id| self.rules[id].1)
        }
    }

    /// The tenant of *stand*, with no binding.
    fn seen(stand: &Held) -> World {
        let rule = |rule: &Value| {
            let name = rule["name"].as_str().unwrap().to_owned();
            (name, rule["details"]["append"] == true)
        };
        let mut names: Vec<String> =
            serde_json::from_value(stand.policies[&7]["ruleNames"].clone()).unwrap();
        names.sort();
        World {
            rules: stand
                .rules
                .iter()
                .map(|(id, held)| (*id, rule(held)))
                .collect(),
            names,
            binding: None,
        }
    }

    /// The one tenant every world is put on: [`Stand`], cutting its *n*th
    /// write short, and what the tenant held after each write.
    #[derive(Clone, Default)]
    struct Cutting {
        stand: Stand,
        at: Arc<Mutex<Option<(usize, Cut)>>>,
        writes: Arc<Mutex<Vec<World>>>,
    }

    impl wiremock::Respond for Cutting {
        fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
            if request.method.as_str() == "GET" {
                return self.stand.respond(request);
            }
            let mut writes = self.writes.lock().unwrap();
            let cut = (*self.at.lock().unwrap())
                .filter(|(at, _)| *at == writes.len())
                .map(|(_, cut)| cut);
            // A create whose answer is lost is `sysdig_create_unconfirmed`, not
            // this test's: a tuning's cannot be found again.
            let cut = cut.map(|cut| match request.method.as_str() {
                "POST" => Cut::Refused,
                _ => cut,
            });
            let answer = match cut {
                Some(Cut::Refused) => None,
                _ => Some(self.stand.respond(request)),
            };
            writes.push(seen(&self.stand.0.lock().unwrap()));
            match answer {
                Some(answer) if cut.is_none() => answer,
                _ => wiremock::ResponseTemplate::new(500).set_body_string(r#"{"message":"boom"}"#),
            }
        }
    }

    /// The request of *block* from *world*'s binding.
    fn request(world: &World, (name, tuning, disabled): Block) -> DeployRequest {
        let mut body = body(name, tuning);
        if !tuning {
            body["tags"] = json!([format!("opentide_uuid:{UUID}")]);
        }
        let body = serde_json::to_vec(&body).unwrap();
        let request = match &world.binding {
            Some((id, name, policies, tuning, replaces)) => {
                let operation = if disabled {
                    Operation::Disable
                } else {
                    Operation::Update
                };
                let replaces = replaces
                    .as_ref()
                    .map(|(id, name, tuning)| Replaced::new(id, name).with_tuning(*tuning));
                DeployRequest::new(id, operation, body).with_recorded(Some(
                    Recorded::new(name, policies.clone())
                        .with_tuning(*tuning)
                        .replacing(replaces),
                ))
            }
            None => DeployRequest::new(UUID, Operation::Create, body).adopting(),
        };
        let bound = world.binding.iter().filter(|binding| binding.3);
        request
            .with_policies(Some(if tuning {
                Vec::new()
            } else {
                vec!["7".to_owned()]
            }))
            .marked(UUID, Vec::new())
            .with_tunings_bound(bound.map(|binding| binding.0.clone()).collect())
    }

    /// *world* after a deploy of *block* cut short *at* a write, what the
    /// tenant held after each write, and its failure's code.
    fn after(
        tenant: &Cutting,
        cx: TenantContext<'_>,
        world: &World,
        block: Block,
        at: Option<(usize, Cut)>,
    ) -> (World, Vec<World>, Option<String>) {
        let names: Vec<&str> = world.names.iter().map(String::as_str).collect();
        let stand = &tenant.stand;
        *stand.0.lock().unwrap() = std::mem::take(&mut *Stand::new(&names, &[]).0.lock().unwrap());
        *tenant.at.lock().unwrap() = at;
        tenant.writes.lock().unwrap().clear();
        for (id, (name, tuning)) in &world.rules {
            stand.hold(*id, name, *tuning);
            if !tuning {
                stand.0.lock().unwrap().rules.get_mut(id).unwrap()["tags"] =
                    json!([format!("opentide_uuid:{UUID}")]);
            }
        }
        for (id, _) in BASES {
            let mut held = stand.0.lock().unwrap();
            let base = held.rules.get_mut(&id).unwrap();
            base["tags"] = json!([]);
            base["origin"] = json!("Sysdig");
        }
        // Never an id given before, as on Sysdig.
        stand.0.lock().unwrap().next_id = 45;
        let platform = sysdig::Sysdig::default();
        let deployer = platform.deployer().unwrap();
        let request = request(world, block);
        let done = block_on(deployer.deploy(cx, &request)).unwrap();
        let (outcome, code) = match done {
            Ok(done) => (Some(done), None),
            Err(error) => (
                error.partial.map(|partial| *partial),
                Some(error.failure.code.to_owned()),
            ),
        };
        // A rule to disable that is gone: its id is forgotten.
        let missing = code.as_deref() == Some("external_id_missing");
        let mut left = seen(&stand.0.lock().unwrap());
        left.binding.clone_from(&world.binding);
        if let Some(outcome) = outcome {
            if let Some(bound) = outcome.sysdig() {
                let held = &bound.recorded;
                left.binding = Some((
                    bound.id.clone(),
                    held.name.clone(),
                    held.policies.clone(),
                    held.tuning,
                    (held.replaces.as_ref())
                        .map(|old| (old.id.clone(), old.name.clone(), old.tuning)),
                ));
            } else if code.is_none() && outcome.remote_id.is_none() {
                left.binding = None;
            }
        }
        if missing {
            left.binding = None;
        }
        let writes = tenant.writes.lock().unwrap().clone();
        (left, writes, code.filter(|_| !missing))
    }

    /// Whatever the history: a rule that runs is retired only once another of
    /// the block's runs, no rule is forgotten, the tuned rules join nothing,
    /// and a whole deploy leaves the block's rule alone.
    #[test]
    fn sysdig_no_history_leaves_a_detection_in_no_policy() {
        let bases = BASES.map(|(id, name)| (id, (name.to_owned(), false)));
        let start = World {
            rules: bases.into_iter().collect(),
            names: Vec::new(),
            binding: None,
        };
        let mut met = BTreeSet::from([start.clone()]);
        let mut found = vec![(start, String::new())];
        while !found.is_empty() {
            // Each world's next ones, a few worlds at a time.
            let next: Vec<(World, String)> = std::thread::scope(|scope| {
                let share = found.len().div_ceil(4);
                let walks: Vec<_> = found
                    .chunks(share)
                    .map(|worlds| scope.spawn(|| walk(worlds)))
                    .collect();
                walks
                    .into_iter()
                    .flat_map(|walk| walk.join().unwrap())
                    .collect()
            });
            found = next
                .into_iter()
                .filter(|(world, _)| met.insert(world.clone()))
                .collect();
        }
        assert!(met.len() > 100, "{} worlds", met.len());
    }

    /// The worlds one step after each of *worlds*, with the way there.
    fn walk(worlds: &[(World, String)]) -> Vec<(World, String)> {
        let tenant = Cutting::default();
        let (next, _) = deploy_with(&tenant, |cx| {
            let mut next = Vec::new();
            for (world, path) in worlds {
                for id in world.own() {
                    let path = format!("{path}\n  {id} deleted by hand");
                    next.push((world.without(id).renumbered(), path));
                }
                for block in BLOCKS {
                    // Nothing to disable.
                    if block.2 && world.binding.is_none() {
                        continue;
                    }
                    let path = format!("{path}\n  {block:?}");
                    next.extend(deploys(&tenant, cx, world, block, &path));
                }
            }
            next
        });
        next
    }

    /// What *world* is after a deploy of *block*, whole and cut short at each
    /// of its writes, each checked.
    fn deploys(
        tenant: &Cutting,
        cx: TenantContext<'_>,
        world: &World,
        block: Block,
        path: &str,
    ) -> Vec<(World, String)> {
        let (name, tuning, disabled) = block;
        let whole = after(tenant, cx, world, block, None);
        let (left, writes, code) = &whole;
        assert_eq!(*code, None, "{path}\n{world:?}");
        let own: Vec<_> = left.own().iter().map(|id| left.rules[id].clone()).collect();
        // A rule to disable that is gone is not made again, and a tuning,
        // which cannot be disabled, is removed.
        let removed = disabled && tuning;
        assert!(
            own.is_empty() && disabled || own == [(name.to_owned(), tuning)] && !removed,
            "{path}\n{left:?}"
        );
        let held: &[&str] = if tuning || disabled { &[] } else { &[name] };
        assert_eq!(left.names, held, "{path}\n{left:?}");
        let cuts: Vec<(usize, Cut)> = (0..writes.len())
            .flat_map(|at| [(at, Cut::Refused), (at, Cut::Answer)])
            .collect();
        let mut next = Vec::new();
        let cut = cuts.into_iter().map(|at| {
            let (left, writes, _) = after(tenant, cx, world, block, Some(at));
            (left, writes, format!("{path} {at:?}"))
        });
        let whole = (whole.0, whole.1, path.to_owned());
        for (left, writes, path) in std::iter::once(whole).chain(cut) {
            for held in writes.iter().chain([&left]) {
                for (id, base) in BASES {
                    assert!(held.rules.contains_key(&id), "{path}\n{held:?}");
                    let joined = held.names.iter().any(|name| name == base);
                    assert!(!joined, "{path}\n{held:?}");
                }
                let detects = held.runs() || !world.runs();
                let in_policy = tuning || held.rule_runs() || !world.rule_runs();
                assert!(
                    disabled || detects && in_policy,
                    "{path}\n{world:?}\n{held:?}"
                );
            }
            assert!(left.own().is_subset(&left.named()), "{path}\n{left:?}");
            next.push((left.renumbered(), path));
        }
        next
    }
}

/// The failure message of a replacement cut short names the steps still to do,
/// and no other: the new name leaves its policies only for a rule to disable
/// that took one already on the tenant.
#[test]
fn sysdig_a_partial_replacement_names_only_the_steps_left() {
    // A rule to disable creates its new rule in no policy: none to leave.
    let stand = Stand::new(&[OLD], &[]);
    stand.hold(42, OLD, false);
    stand.fail("PUT", "/api/v2/policies/7", 500, r#"{"message":"boom"}"#, 1);
    let mut rule = update("42", NEW, &["7"]);
    rule.disable = true;
    let (outcome, sent) = deploy(&stand, &rule);
    assert_eq!(
        outcome.failure.unwrap().message,
        format!(
            "update policy 'policy 7': HTTP 500: boom; the replacement still has to remove \
             '{OLD}' from the policies that hold it, then delete rule 42"
        ),
        "{sent:?}"
    );

    // An enabled rule that takes one already there joins it to its policies.
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    let (stand, marked) = renamed_to_a_marked_rule(Operation::Update);
    stand.fail("PUT", "/api/v2/policies/9", 500, r#"{"message":"boom"}"#, 1);
    let request = DeployRequest::new("42", Operation::Update, marked.body)
        .with_policies(Some(vec!["9".to_owned()]))
        .with_recorded(Some(Recorded::new(OLD, [7])))
        .marked("00000000-0000-4000-8003-0000000000aa", Vec::new());
    stand.0.lock().unwrap().rules.remove(&43);
    stand.0.lock().unwrap().policies.get_mut(&9).unwrap()["ruleNames"] = json!([]);
    let (failed, sent) = deploy_with(&stand, |cx| {
        block_on(deployer.deploy(cx, &request)).unwrap()
    });
    assert_eq!(
        failed.unwrap_err().failure.message,
        format!(
            "update policy 'policy 9': HTTP 500: boom; the replacement still has to add the new \
             rule to policy 'policy 9' (9), then remove '{OLD}' from the policies that hold it, \
             then delete rule 42"
        ),
        "{sent:?}"
    );
}

/// The lookup of the rules of [`NEW`].
const NEW_LOOKUP: &str = "/api/secure/rules/groups?name=opentide-scratch+rule+%28renamed%29";

/// The rule being replaced is never taken as its own replacement, though the
/// lookup lists it under the new name with the marker, and one rule listed
/// twice is one rule, not two that carry the marker.
#[test]
fn sysdig_a_replacement_takes_a_marked_rule_once_and_never_the_rule_it_replaces() {
    let uuid = "00000000-0000-4000-8003-0000000000aa";
    let listed = |id: i64| {
        let mut rule = body(NEW, false);
        rule["tags"] = json!(["opentide", format!("opentide_uuid:{uuid}")]);
        rule["id"] = id.into();
        rule["version"] = 1.into();
        rule
    };
    let platform = sysdig::Sysdig::default();
    let deployer = platform.deployer().unwrap();
    for (lookup, taken, rules) in [
        // Only the replaced rule: a new one is created.
        (json!([listed(42)]), "43", vec![43]),
        (json!([listed(42), listed(44), listed(44)]), "44", vec![44]),
    ] {
        let stand = Stand::new(&[OLD], &[]);
        stand.hold(42, OLD, false);
        if taken == "44" {
            stand.0.lock().unwrap().rules.insert(44, listed(44));
        }
        stand.fail("GET", NEW_LOOKUP, 200, lookup.to_string().leak(), 1);
        let request = DeployRequest::new(
            "42",
            Operation::Update,
            serde_json::to_vec(&body(NEW, false)).unwrap(),
        )
        .with_policies(Some(vec!["7".to_owned()]))
        .with_recorded(Some(Recorded::new(OLD, [7])))
        .marked(uuid, Vec::new());
        let (done, sent) = deploy_with(&stand, |cx| {
            block_on(deployer.deploy(cx, &request)).unwrap()
        });
        let done = done.unwrap_or_else(|error| panic!("{sent:?}: {error:?}"));
        assert_eq!(done.remote_id.as_deref(), Some(taken), "{sent:?}");
        assert_eq!(stand.rules(), rules, "{sent:?}");
        assert_eq!(stand.names(7), json!([NEW]), "{sent:?}");
    }
}
