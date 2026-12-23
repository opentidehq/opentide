//! Sysdig's staging delete (#4232, sysdig-1.1 "The inflight id record"):
//! `retire_staged` reads the copy a closed pull request left, checks it is
//! the one its binding names, takes a rule out of every policy that holds its
//! name and deletes it. Every request a stand-in tenant receives is compared.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use opentide_connectors::Platform as _;
use opentide_connectors::connector::{
    DeployError, DeployScope, Retired, StagedDelete, TenantContext,
};
use opentide_connectors::sysdig::{self, Sysdig};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");
const UUID: &str = "00000000-0000-4000-8099-000000000a01";
const OTHER: &str = "00000000-0000-4000-8099-000000000a02";
const NAME: &str = "Staged rule";
const ID: &str = "42";

const READ: &str = "GET /api/secure/rules/42";
const DELETE: &str = "DELETE /api/secure/rules/42";
const LOOKUP: &str = "GET /api/secure/rules/groups?name=Staged+rule";
const LIST: &str = "GET /api/v2/policies";
const GET_7: &str = "GET /api/v2/policies/7";
const PUT_7: &str = "PUT /api/v2/policies/7";
const GET_9: &str = "GET /api/v2/policies/9";
const PUT_9: &str = "PUT /api/v2/policies/9";

fn marker(uuid: &str) -> String {
    format!("opentide_uuid:{uuid}")
}

/// Rule [`ID`] as Sysdig answers it: custom, named [`NAME`], marked as
/// [`UUID`]'s.
fn rule() -> Value {
    json!({"id": 42, "name": NAME, "origin": "Secure UI", "version": 3,
        "tags": ["opentide", marker(UUID)], "details": {"append": false}})
}

/// Rule [`ID`] as a tuning of [`NAME`], which carries no marker.
fn tuning() -> Value {
    json!({"id": 42, "name": NAME, "origin": "Secure UI", "version": 3,
        "tags": [], "details": {"append": true}})
}

/// [`rule`] with *key* set to *value*.
fn with(key: &str, value: Value) -> Value {
    let mut changed = rule();
    changed[key] = value;
    changed
}

fn binding() -> StagedDelete {
    StagedDelete::new(ID, UUID).named(NAME)
}

fn displaced() -> StagedDelete {
    StagedDelete::displaced(ID, UUID).named(NAME)
}

#[derive(Default)]
struct State {
    /// What the rule's read answers: `None` is a `404`.
    rule: Option<Value>,
    /// What the rule-name lookup answers.
    lookup: Value,
    /// The policies held, by id.
    policies: BTreeMap<i64, Value>,
    /// A status and body a request (`METHOD path`) is answered with instead.
    faults: BTreeMap<String, (u16, &'static str)>,
}

#[derive(Clone, Default)]
struct Fake(Arc<Mutex<State>>);

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let mut state = self.0.lock().unwrap();
        let verb = request.method.as_str();
        let path = request.url.path();
        if let Some((status, body)) = state.faults.get(&format!("{verb} {path}")) {
            return ResponseTemplate::new(*status).set_body_string(*body);
        }
        let ok = |body: &Value| ResponseTemplate::new(200).set_body_json(body);
        let policy = path
            .strip_prefix("/api/v2/policies/")
            .and_then(|id| id.parse::<i64>().ok());
        match (verb, path, policy) {
            ("GET", "/api/secure/rules/groups", _) => ok(&state.lookup),
            ("GET", "/api/v2/policies", _) => {
                ok(&json!(state.policies.values().cloned().collect::<Vec<_>>()))
            }
            ("GET", _, Some(id)) => ok(&state.policies[&id]),
            ("PUT", _, Some(id)) => {
                let taken: Value = request.body_json().unwrap();
                state.policies.insert(id, taken.clone());
                ok(&taken)
            }
            ("GET", _, None) => state.rule.as_ref().map_or_else(
                || ResponseTemplate::new(404).set_body_string(r#"{"message":"not found"}"#),
                ok,
            ),
            ("DELETE", _, None) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        }
    }
}

/// A stand-in tenant holding [`ID`] as *rule*, listed by the rule-name
/// lookup, policies 7 and 9 naming
/// [`NAME`] and policy 8 naming another rule.
struct Stand {
    server: MockServer,
    fake: Fake,
}

impl Stand {
    async fn holding(rule: Option<Value>) -> Self {
        let fake = Fake::default();
        {
            let mut state = fake.0.lock().unwrap();
            // The rule-name lookup lists the rule held, unless a test says
            // otherwise.
            state.lookup = json!(rule.iter().collect::<Vec<_>>());
            state.rule = rule;
            for (id, names) in [
                (7, vec![NAME, "kept"]),
                (8, vec!["Staged rule 2"]),
                (9, vec![NAME]),
            ] {
                state.policies.insert(
                    id,
                    json!({"id": id, "name": format!("policy {id}"), "type": "falco",
                        "version": 1, "ruleNames": names,
                        "rules": names.iter()
                            .map(|name| json!({"ruleName": name, "enabled": true}))
                            .collect::<Vec<_>>()}),
                );
            }
        }
        let server = MockServer::start().await;
        Mock::given(wiremock::matchers::any())
            .respond_with(fake.clone())
            .mount(&server)
            .await;
        Self { server, fake }
    }

    fn fail(&self, request: &str, status: u16, body: &'static str) {
        self.fake
            .0
            .lock()
            .unwrap()
            .faults
            .insert(request.to_owned(), (status, body));
    }

    fn look_up(&self, answer: Value) {
        self.fake.0.lock().unwrap().lookup = answer;
    }

    fn names(&self, id: i64) -> Value {
        self.fake.0.lock().unwrap().policies[&id]["ruleNames"].clone()
    }

    async fn retire(&self, request: &StagedDelete) -> Result<Retired, DeployError> {
        self.retire_on(&Sysdig::new(), request).await
    }

    /// [`retire`](Self::retire) through *platform*, which a run's retires
    /// share.
    async fn retire_on(
        &self,
        platform: &Sysdig,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let (tenant, http) = self.tenant();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        platform
            .deployer()
            .unwrap()
            .retire_staged(cx, request)
            .await
    }

    /// Opens the tenant for a new run of *platform* (`Deployer::begin`).
    async fn begin_on(&self, platform: &Sysdig) {
        let (tenant, http) = self.tenant();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        platform.deployer().unwrap().begin(cx).await.unwrap();
    }

    fn tenant(&self) -> (opentide_connectors::Tenant, opentide_connectors::HttpClient) {
        let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            self.server.uri()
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

    /// The requests received, as `METHOD path[?query]`.
    async fn sent(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|request| match request.url.query() {
                Some(query) => format!("{} {}?{query}", request.method, request.url.path()),
                None => format!("{} {}", request.method, request.url.path()),
            })
            .collect()
    }
}

/// A rule's failure: its scope, code, status and what it says before the
/// line every one ends with.
fn assert_rule_failure(error: &DeployError, code: &str, status: Option<u16>, said: &str) {
    assert_eq!(error.scope, DeployScope::Rule, "{error:?}");
    assert_eq!(error.failure.code, code);
    assert_eq!(error.failure.status, status);
    assert!(
        error.failure.message.contains(said)
            && error
                .failure
                .message
                .ends_with("; rule 42 of tenant \"staging\" is left for the next run"),
        "{}",
        error.failure.message
    );
    assert_eq!(error.failure.field("platform"), Some("sysdig"));
    assert_eq!(error.failure.field("tenant"), Some("staging"));
}

#[test]
fn sysdig_makes_the_ownership_check() {
    assert!(Sysdig::new().deployer().unwrap().retires_staged());
}

#[tokio::test]
async fn a_marked_rule_leaves_every_policy_that_names_it_then_is_deleted() {
    // The marker as written, and with white space around the tag.
    for held in [rule(), with("tags", json!([format!(" {} ", marker(UUID))]))] {
        let stand = Stand::holding(Some(held)).await;
        assert_eq!(stand.retire(&binding()).await.unwrap(), Retired::Deleted);
        assert_eq!(
            stand.sent().await,
            [
                READ, LOOKUP, LIST, GET_7, PUT_7, GET_7, GET_9, PUT_9, GET_9, DELETE
            ]
        );
        assert_eq!(stand.names(7), json!(["kept"]));
        assert_eq!(stand.names(8), json!(["Staged rule 2"]));
        assert_eq!(stand.names(9), json!([]));
    }
}

#[tokio::test]
async fn a_tuning_is_only_deleted_and_needs_no_marker() {
    for request in [binding(), displaced()] {
        let stand = Stand::holding(Some(tuning())).await;
        let request = request.tuning(true);
        assert_eq!(stand.retire(&request).await.unwrap(), Retired::Deleted);
        assert_eq!(stand.sent().await, [READ, DELETE]);
        assert_eq!(stand.names(7), json!([NAME, "kept"]));
    }
}

#[tokio::test]
async fn a_displaced_rule_needs_no_marker() {
    let stand = Stand::holding(Some(with("tags", json!([])))).await;
    assert_eq!(stand.retire(&displaced()).await.unwrap(), Retired::Deleted);
    assert_eq!(
        stand.sent().await,
        [
            READ, LOOKUP, LIST, GET_7, PUT_7, GET_7, GET_9, PUT_9, GET_9, DELETE
        ]
    );
}

#[tokio::test]
async fn a_copy_that_fails_the_check_is_left_with_nothing_written() {
    let tagged = |tag: String| with("tags", json!([tag]));
    let unmarked = [
        with("tags", json!([])),
        tagged(marker(OTHER)),
        tagged(marker(&UUID.to_uppercase())),
        tagged(format!("OPENTIDE_UUID:{UUID}")),
        tagged(format!("{}0", marker(UUID))),
        tagged(format!("x {}", marker(UUID))),
        tagged(marker(UUID.trim_end_matches('1'))),
        tagged(UUID.to_owned()),
    ];
    let mut cases: Vec<(Value, StagedDelete, String)> = unmarked
        .into_iter()
        .map(|held| {
            let said = format!(
                "Sysdig rule 42 does not carry the marker of its rule, the tag {}",
                marker(UUID)
            );
            (held, binding(), said)
        })
        .collect();
    for request in [binding(), displaced()] {
        cases.push((
            with("origin", json!("Sysdig")),
            request.clone(),
            "Sysdig rule 42 is Sysdig's own (origin Sysdig), which opentide never deletes"
                .to_owned(),
        ));
        cases.push((
            with("details", json!({"append": true})),
            request.clone(),
            "Sysdig rule 42 is a tuning, not the rule the record binds".to_owned(),
        ));
        cases.push((
            rule(),
            request.clone().tuning(true),
            "Sysdig rule 42 is a rule, not the tuning the record binds".to_owned(),
        ));
        for name in ["staged rule", "Staged rule ", "Staged"] {
            cases.push((
                with("name", json!(name)),
                request.clone(),
                "Sysdig rule 42 is not named \"Staged rule\"".to_owned(),
            ));
        }
    }
    for (held, request, said) in cases {
        let stand = Stand::holding(Some(held.clone())).await;
        assert_eq!(
            stand.retire(&request).await.unwrap(),
            Retired::Left(said),
            "{held} {request:?}"
        );
        assert_eq!(stand.sent().await, [READ], "{held}");
    }
}

#[tokio::test]
async fn an_id_that_is_not_a_canonical_decimal_integer_sends_nothing() {
    let stand = Stand::holding(Some(rule())).await;
    for id in [
        "",
        " ",
        "42 ",
        " 42",
        "42\n",
        "+42",
        "-42",
        "042",
        "00",
        "4a2",
        "4.2",
        "42/..",
        "../42",
        "42?x=1",
        "9223372036854775808",
        "\u{ff14}\u{ff12}",
    ] {
        for request in [
            StagedDelete::new(id, UUID).named(NAME),
            StagedDelete::displaced(id, UUID).named(NAME),
        ] {
            assert_eq!(
                stand.retire(&request).await.unwrap(),
                Retired::Left(format!(
                    "{id:?} is not a Sysdig rule id (a canonical decimal integer)"
                )),
                "{id:?}"
            );
        }
    }
    assert_eq!(stand.sent().await, Vec::<String>::new());
}

#[tokio::test]
async fn the_least_and_greatest_canonical_ids_are_read() {
    for id in ["0", "9223372036854775807"] {
        let stand = Stand::holding(None).await;
        let request = StagedDelete::new(id, UUID).named(NAME);
        assert_eq!(stand.retire(&request).await.unwrap(), Retired::Gone);
        assert_eq!(
            stand.sent().await,
            [format!("GET /api/secure/rules/{id}"), LOOKUP.to_owned()]
        );
    }
}

#[tokio::test]
async fn a_binding_without_a_name_sends_nothing() {
    let stand = Stand::holding(Some(rule())).await;
    for request in [
        StagedDelete::new(ID, UUID),
        StagedDelete::displaced(ID, UUID),
        StagedDelete::new(ID, UUID).named(""),
        StagedDelete::new(ID, UUID).tuning(true),
    ] {
        assert_eq!(
            stand.retire(&request).await.unwrap(),
            Retired::Left(
                "the record names no rule for Sysdig rule 42, so it is not known to be the copy"
                    .to_owned()
            )
        );
    }
    assert_eq!(stand.sent().await, Vec::<String>::new());
}

#[tokio::test]
async fn a_404_the_lookup_confirms_is_gone_with_no_delete() {
    // No rule of the name, or only others of it.
    for lookup in [json!([]), json!([{"id": 420, "name": NAME, "tags": []}])] {
        let stand = Stand::holding(None).await;
        stand.look_up(lookup);
        assert_eq!(stand.retire(&binding()).await.unwrap(), Retired::Gone);
        assert_eq!(stand.sent().await, [READ, LOOKUP]);
    }
}

#[tokio::test]
async fn a_404_the_lookup_does_not_confirm_fails_the_rule_with_nothing_written() {
    let cases = [
        (
            json!([{"id": 7, "name": NAME}, {"id": 42, "name": NAME}]),
            Some(404),
            "read rule 42 answered 404, but the rule-name lookup still lists it",
        ),
        (
            json!({}),
            None,
            "the response is not a list of rules with their ids",
        ),
        (
            json!([{"name": NAME}]),
            None,
            "the response is not a list of rules with their ids",
        ),
    ];
    for (lookup, status, said) in cases {
        let stand = Stand::holding(None).await;
        stand.look_up(lookup);
        let error = stand.retire(&binding()).await.unwrap_err();
        assert_rule_failure(&error, "sysdig_request_failed", status, said);
        assert_eq!(stand.sent().await, [READ, LOOKUP]);
    }
    let stand = Stand::holding(None).await;
    stand.fail("GET /api/secure/rules/groups", 500, r#"{"message":"boom"}"#);
    let error = stand.retire(&binding()).await.unwrap_err();
    assert_rule_failure(&error, "sysdig_request_failed", Some(500), "boom");
    assert_eq!(stand.sent().await, [READ, LOOKUP]);
}

#[tokio::test]
async fn a_read_that_is_not_the_rule_asked_for_fails_and_writes_nothing() {
    for held in [
        json!({}),
        json!([]),
        with("id", json!(420)),
        with("name", Value::Null),
        // Partly readable: every Sysdig rule is read with a name, `details`
        // and `tags` (a tuning's `tags: []`).
        with("name", json!("")),
        with("details", Value::Null),
        with("details", json!([])),
        with("tags", Value::Null),
        with("tags", json!("opentide")),
        json!({"id": 42, "name": NAME}),
    ] {
        let stand = Stand::holding(Some(held.clone())).await;
        let error = stand.retire(&displaced()).await.unwrap_err();
        assert_rule_failure(
            &error,
            "sysdig_request_failed",
            Some(200),
            "read rule 42: the answer is not the rule asked for",
        );
        assert_eq!(stand.sent().await, [READ], "{held}");
    }
    for (status, body) in [(400, r#"{"message":"boom"}"#), (200, "not json")] {
        let stand = Stand::holding(Some(rule())).await;
        stand.fail("GET /api/secure/rules/42", status, body);
        let error = stand.retire(&binding()).await.unwrap_err();
        assert_rule_failure(
            &error,
            "sysdig_request_failed",
            Some(status),
            "read rule 42",
        );
        assert_eq!(stand.sent().await, [READ]);
    }
}

#[tokio::test]
async fn a_refused_token_stops_the_tenant_at_whichever_request_it_is() {
    let cases: [(&str, bool, &[&str]); 5] = [
        ("GET /api/secure/rules/42", true, &[READ]),
        ("GET /api/secure/rules/groups", false, &[READ, LOOKUP]),
        ("GET /api/v2/policies", true, &[READ, LOOKUP, LIST]),
        (
            "PUT /api/v2/policies/7",
            true,
            &[READ, LOOKUP, LIST, GET_7, PUT_7],
        ),
        (
            "DELETE /api/secure/rules/42",
            true,
            &[
                READ, LOOKUP, LIST, GET_7, PUT_7, GET_7, GET_9, PUT_9, GET_9, DELETE,
            ],
        ),
    ];
    for status in [401, 403] {
        for (refused, held, sent) in cases {
            let stand = Stand::holding(held.then(rule)).await;
            stand.fail(refused, status, r#"{"message":"no"}"#);
            let error = stand.retire(&binding()).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Tenant, "{status} {refused}");
            assert_eq!(error.failure.code, "sysdig_tenant_unauthorized");
            assert_eq!(stand.sent().await, sent, "{status} {refused}");
        }
    }
}

#[tokio::test]
async fn a_delete_answered_404_is_done() {
    let stand = Stand::holding(Some(tuning())).await;
    stand.fail("DELETE /api/secure/rules/42", 404, "{}");
    let request = binding().tuning(true);
    assert_eq!(stand.retire(&request).await.unwrap(), Retired::Deleted);
    assert_eq!(stand.sent().await, [READ, DELETE]);
}

#[tokio::test]
async fn a_rule_a_policy_still_holds_is_kept_as_in_use() {
    let stand = Stand::holding(Some(rule())).await;
    stand.fail(
        "DELETE /api/secure/rules/42",
        400,
        r#"{"message":"Rule is still being used by policies"}"#,
    );
    let error = stand.retire(&binding()).await.unwrap_err();
    assert_rule_failure(
        &error,
        "sysdig_rule_in_use",
        Some(400),
        "a policy still holds the rule",
    );
    assert_eq!(stand.sent().await.last().unwrap(), DELETE);
}

#[tokio::test]
async fn a_policy_that_cannot_be_left_keeps_the_rule() {
    let stand = Stand::holding(Some(rule())).await;
    stand.fail("PUT /api/v2/policies/7", 500, r#"{"message":"boom"}"#);
    let error = stand.retire(&binding()).await.unwrap_err();
    assert_rule_failure(&error, "sysdig_request_failed", Some(500), "boom");
    assert_eq!(stand.sent().await, [READ, LOOKUP, LIST, GET_7, PUT_7]);
}

/// Retire one rule, step 1 (sysdig-1.25): a rule of the same name that is
/// not a tuning, custom or Sysdig's own, would lose its policies with the
/// name, so nothing is written. Tunings of the name, the rule itself and a
/// rule the lookup matched loosely do not hold it.
#[tokio::test]
async fn a_rule_that_shares_its_name_with_another_is_kept_with_nothing_written() {
    for other in [
        json!({"id": 43, "name": NAME, "origin": "Secure UI", "tags": [],
            "details": {"append": false}}),
        json!({"id": 43, "name": NAME, "origin": "Sysdig", "tags": [],
            "details": {"append": false}}),
        json!({"id": "43", "name": NAME, "tags": []}),
    ] {
        let stand = Stand::holding(Some(rule())).await;
        stand.look_up(json!([rule(), other]));
        let error = stand.retire(&binding()).await.unwrap_err();
        assert_rule_failure(
            &error,
            "sysdig_rule_name_taken",
            None,
            "rule 42 shares the name 'Staged rule' with rule(s) 43",
        );
        assert_eq!(stand.sent().await, [READ, LOOKUP]);
        assert_eq!(stand.names(7), json!([NAME, "kept"]));
    }
    // Every other rule of the name is named.
    let stand = Stand::holding(Some(rule())).await;
    stand.look_up(json!([
        rule(),
        {"id": 43, "name": NAME, "tags": [], "details": {"append": false}},
        {"id": 44, "name": NAME, "tags": [], "details": {"append": false}},
    ]));
    let error = stand.retire(&binding()).await.unwrap_err();
    assert!(
        error.failure.message.contains("rule(s) 43, 44"),
        "{error:?}"
    );
    // The check holds for a displaced id too.
    let stand = Stand::holding(Some(rule())).await;
    stand.look_up(json!([
        rule(),
        {"id": 43, "name": NAME, "tags": [], "details": {"append": false}},
    ]));
    let error = stand.retire(&displaced()).await.unwrap_err();
    assert_eq!(error.failure.code, "sysdig_rule_name_taken");
    assert_eq!(stand.sent().await, [READ, LOOKUP]);
    // Only tunings of the name, the rule itself and another name besides.
    let stand = Stand::holding(Some(rule())).await;
    stand.look_up(json!([
        rule(),
        {"id": 44, "name": NAME, "tags": [], "details": {"append": true}},
        {"id": 45, "name": "Staged rule 2", "tags": [], "details": {"append": false}},
    ]));
    assert_eq!(stand.retire(&binding()).await.unwrap(), Retired::Deleted);
}

/// Retire one rule, step 1 (sysdig-1.25), asks each rule of the answer for
/// an id, not for `tags` or `details`: a rule listed without them still holds
/// its name, and the rule itself listed without them alone lets the retire go
/// on.
#[tokio::test]
async fn a_lookup_of_rules_without_tags_is_read() {
    let stand = Stand::holding(Some(rule())).await;
    stand.look_up(json!([{"id": 42, "name": NAME}, {"id": 43, "name": NAME}]));
    let error = stand.retire(&binding()).await.unwrap_err();
    assert_rule_failure(
        &error,
        "sysdig_rule_name_taken",
        None,
        "rule 42 shares the name 'Staged rule' with rule(s) 43",
    );
    assert_eq!(stand.sent().await, [READ, LOOKUP]);
    let stand = Stand::holding(Some(rule())).await;
    stand.look_up(json!([{"id": 42, "name": NAME}]));
    assert_eq!(stand.retire(&binding()).await.unwrap(), Retired::Deleted);
}

/// A rule listed without a `name` holds it: the lookup was by that name, so
/// it is not read as absent (sysdig-1.25). One named otherwise does not.
#[tokio::test]
async fn a_rule_listed_without_a_name_holds_the_name() {
    let stand = Stand::holding(Some(rule())).await;
    stand.look_up(json!([rule(), {"id": 43}]));
    let error = stand.retire(&binding()).await.unwrap_err();
    assert_rule_failure(
        &error,
        "sysdig_rule_name_taken",
        None,
        "rule 42 shares the name 'Staged rule' with rule(s) 43",
    );
    assert_eq!(stand.sent().await, [READ, LOOKUP]);
}

/// Retire one rule, step 1 (sysdig-1.25): a copy its read found that the
/// lookup of its name does not list fails with `sysdig_rule_lookup_failed`,
/// whatever else holds the name: the read and the lookup disagree, so no
/// policy is left and no `DELETE` is sent.
#[tokio::test]
async fn a_copy_its_read_found_that_the_lookup_does_not_list_fails_with_nothing_written() {
    for listed in [
        json!([]),
        json!([{"id": 43, "name": NAME, "details": {"append": false}}]),
    ] {
        let stand = Stand::holding(Some(rule())).await;
        stand.look_up(listed.clone());
        let error = stand.retire(&binding()).await.unwrap_err();
        assert_rule_failure(
            &error,
            "sysdig_rule_lookup_failed",
            None,
            "its read found rule 42, but the lookup does not list it",
        );
        assert_eq!(stand.sent().await, [READ, LOOKUP], "{listed}");
        assert_eq!(stand.names(7), json!([NAME, "kept"]));
    }
}

/// A lookup that fails, or that is not a list of rules each with an id (a
/// `name`, where listed, being text), fails the rule with `sysdig_rule_lookup_failed`, nothing written.
#[tokio::test]
async fn a_lookup_that_fails_or_does_not_read_writes_nothing() {
    for answer in [
        json!({}),
        json!([{"name": NAME, "tags": []}]),
        json!([{"id": "  ", "name": NAME, "tags": []}]),
        json!([rule(), {"id": 43, "name": null}]),
        json!([rule(), {"id": 43, "name": 7}]),
        json!([rule(), "not a rule"]),
    ] {
        let stand = Stand::holding(Some(rule())).await;
        stand.look_up(answer.clone());
        let error = stand.retire(&binding()).await.unwrap_err();
        assert_rule_failure(
            &error,
            "sysdig_rule_lookup_failed",
            None,
            "the response is not a list of rules, each with its id (and a name that is text)",
        );
        assert_eq!(stand.sent().await, [READ, LOOKUP], "{answer}");
    }
    let stand = Stand::holding(Some(rule())).await;
    stand.fail("GET /api/secure/rules/groups", 500, r#"{"message":"boom"}"#);
    let error = stand.retire(&binding()).await.unwrap_err();
    assert_rule_failure(&error, "sysdig_rule_lookup_failed", Some(500), "boom");
    assert_eq!(stand.sent().await, [READ, LOOKUP]);
}

/// The policies are listed once a tenant run (sysdig-1.1, Write safety):
/// a second retire reads the listing as the first one's writes left it, and
/// a new run of the tenant lists them again.
#[tokio::test]
async fn the_retires_of_a_run_share_one_policy_listing() {
    let stand = Stand::holding(Some(rule())).await;
    let platform = Sysdig::new();
    for _ in 0..2 {
        assert_eq!(
            stand.retire_on(&platform, &binding()).await.unwrap(),
            Retired::Deleted
        );
    }
    assert_eq!(
        stand.sent().await,
        [
            READ, LOOKUP, LIST, GET_7, PUT_7, GET_7, GET_9, PUT_9, GET_9, DELETE, READ, LOOKUP,
            DELETE
        ]
    );
    let before = stand.sent().await.len();
    stand.begin_on(&platform).await;
    let opened = stand.sent().await.len();
    stand.retire_on(&platform, &binding()).await.unwrap();
    assert_eq!(
        stand.sent().await[opened..],
        [READ, LOOKUP, LIST, DELETE],
        "{before}"
    );
}
