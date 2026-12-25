//! Exabeam against a stand-in tenant (wiremock): the token, the name check
//! before a create, every create, update, disable and delete with the
//! bodies of `tests/fixtures/exabeam/*.api.json`, what each failure does to
//! the rule and to the tenant, `429`s, and Search for `opentide query` and
//! `validate query --live`. Ported from 0.28.0's
//! `tests/test_platforms/test_exabeam_{deployer,runner}.py`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "support/stand.rs"]
mod shared;

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use opentide_compile::Json;
use opentide_connectors::connector::{
    DeployError, DeployEvent, DeployRequest, DeployScope, Deployer as _, Operation, QueryRequest,
    Retired, StagedDelete, TenantContext, TimeWindow,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::deploy::adopt::Listing;
use opentide_connectors::exabeam::{
    self, Action, Exabeam, IdChange, Listings, RuleDeploy, RuleOutcome, Session, deploy_rule,
};
use opentide_connectors::pace::Pacer;
use opentide_connectors::{ConnectorError, Environment, HttpClient, Platform, Tenant};
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_partial_json, header, method, path, query_param};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

use shared::Recorded;

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

/// The ids `exabeam::rules_marked` finds for a rule with no recorded id.
async fn rules_marked(
    session: &Session<'_>,
    listings: &Listings,
    uuid: &str,
) -> Result<Vec<String>, exabeam::Failure> {
    match exabeam::rules_marked(session, listings, uuid, None).await? {
        Listing::Complete(ids) => Ok(ids),
        other => panic!("a whole listing, not {other:?}"),
    }
}

/// The status and the reason of the answer that failed a lookup.
fn listing_refused(found: Result<Vec<String>, exabeam::Failure>) -> (u16, String) {
    match found {
        Err(exabeam::Failure::Api(error)) => (error.status, error.detail),
        other => panic!("a failed listing, not {other:?}"),
    }
}

const FIRST_ID: &str = "016dbc1d-a727-43df-a143-9546dcc81a5a";
const NAME: &str = "Password spraying from outside the network";
const RULES: &str = "/correlation-rules/v2/rules";

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/exabeam")
}

/// The `body` of a fixture request.
fn golden(name: &str) -> Json {
    let text = std::fs::read_to_string(fixtures().join(name)).unwrap();
    let request: Json = serde_json::from_str(&text).unwrap();
    request.get("body").unwrap().clone()
}

fn as_json(value: &Json) -> serde_json::Value {
    serde_json::to_value(value).unwrap()
}

/// A stand-in tenant and what a call needs.
struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    clock: Arc<Recorded>,
    pacer: Arc<Pacer>,
}

impl Stand {
    async fn start() -> Self {
        Self::start_with("").await
    }

    /// A tenant with `extra` setup lines (TOML).
    async fn start_with(extra: &str) -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "ssl = true\nregion = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\n\
             client_secret = \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"{}/\"\n{extra}",
            server.uri()
        );
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let env = Environment::default()
            .with("EXABEAM_CLIENT_ID", "client-id")
            .with("EXABEAM_CLIENT_SECRET", "client-secret");
        let tenant = Tenant::from_setup(
            "exabeam",
            "exabeam-eu",
            &setup,
            &env,
            Resolve::Required,
            &exabeam::http_defaults(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let clock = Arc::new(Recorded::default());
        Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            clock: Arc::clone(&clock),
            pacer: Arc::new(Pacer::with_clock(
                exabeam::PACED_CALLS,
                exabeam::PACE_WINDOW,
                clock,
            )),
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    fn session(&self) -> Session<'_> {
        Session::new(self.cx(), Arc::clone(&self.pacer)).unwrap()
    }

    /// Answers the token endpoint with `t1`.
    async fn token(&self) {
        Mock::given(method("POST"))
            .and(path(exabeam::TOKEN_PATH))
            .and(body_partial_json(serde_json::json!({
                "client_id": "client-id",
                "client_secret": "client-secret",
                "grant_type": "client_credentials",
            })))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "access_token": "t1", "token_type": "Bearer", "expires_in": 14400
            })))
            .mount(&self.server)
            .await;
    }

    async fn on(&self, verb: &str, route: &str, answer: ResponseTemplate) {
        Mock::given(method(verb))
            .and(path(route))
            .respond_with(answer)
            .mount(&self.server)
            .await;
    }

    async fn requests(&self) -> Vec<Request> {
        self.server.received_requests().await.unwrap_or_default()
    }

    /// `METHOD path` of every request, in order.
    async fn routes(&self) -> Vec<String> {
        self.requests()
            .await
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    }

    /// The JSON body of the `index`th request.
    async fn sent(&self, index: usize) -> serde_json::Value {
        serde_json::from_slice(&self.requests().await[index].body).unwrap()
    }
}

fn rule(action: Action, body: Json) -> RuleDeploy {
    let name = body
        .get("name")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned();
    let disable = body.get("enabled") == Some(&Json::Bool(false));
    RuleDeploy {
        action,
        body,
        name,
        disable,
        recreate_refusal: None,
        marked: false,
    }
}

fn create_rule() -> RuleDeploy {
    rule(
        Action::Create,
        golden("rule-exabeam-threshold-1.0.create.api.json"),
    )
}

fn update_rule() -> RuleDeploy {
    rule(
        Action::Update(FIRST_ID.to_owned()),
        golden("rule-exabeam-threshold-1.0.update.api.json"),
    )
}

fn created() -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": FIRST_ID, "name": NAME}))
}

fn failure_code(outcome: &RuleOutcome) -> Option<&str> {
    outcome.failure.as_ref().map(|failure| failure.code)
}

fn warnings(outcome: &RuleOutcome) -> Vec<&str> {
    outcome
        .warnings
        .iter()
        .map(|warning| warning.code)
        .collect()
}

#[tokio::test]
async fn create_checks_the_name_sends_the_golden_and_records_the_id() {
    let stand = Stand::start().await;
    stand.token().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .and(query_param("nameContains", NAME))
        .and(header("Authorization", "Bearer t1"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!([])))
        .mount(&stand.server)
        .await;
    stand.on("POST", RULES, created()).await;
    let outcome = deploy_rule(&stand.session(), &create_rule()).await.unwrap();
    assert_eq!(
        stand.routes().await,
        [
            "POST /auth/v1/token",
            &format!("GET {RULES}"),
            &format!("POST {RULES}")
        ]
    );
    assert_eq!(
        stand.sent(2).await,
        as_json(&golden("rule-exabeam-threshold-1.0.create.api.json"))
    );
    assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
    assert_eq!(
        outcome.done,
        Some(("exabeam_rule_created", FIRST_ID.to_owned()))
    );
    assert_eq!(outcome.failure, None);
}

#[tokio::test]
async fn update_and_disable_send_the_whole_body_and_keep_the_binding() {
    for (golden_name, done) in [
        (
            "rule-exabeam-threshold-1.0.update.api.json",
            "exabeam_rule_updated",
        ),
        (
            "rule-exabeam-threshold-1.0.disable.api.json",
            "exabeam_rule_disabled",
        ),
    ] {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on(
                "PUT",
                &format!("{RULES}/{FIRST_ID}"),
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": FIRST_ID})),
            )
            .await;
        let deploy = rule(Action::Update(FIRST_ID.to_owned()), golden(golden_name));
        let outcome = deploy_rule(&stand.session(), &deploy).await.unwrap();
        assert_eq!(stand.sent(1).await, as_json(&golden(golden_name)));
        assert_eq!(outcome.state, IdChange::Keep);
        assert_eq!(outcome.done, Some((done, FIRST_ID.to_owned())));
        assert!(outcome.failure.is_none() && outcome.warnings.is_empty());
    }
}

#[tokio::test]
async fn deletion_deletes_and_forgets_the_rule() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "DELETE",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(204),
        )
        .await;
    let deploy = rule(Action::Delete(permit(FIRST_ID)), Json::Null);
    let outcome = deploy_rule(&stand.session(), &deploy).await.unwrap();
    assert_eq!(outcome.state, IdChange::Forget);
    assert!(outcome.failure.is_none());
    assert_eq!(
        outcome.done,
        Some(("exabeam_rule_deleted", FIRST_ID.to_owned()))
    );
    assert!(warnings(&outcome).is_empty());
    assert!(!stand.routes().await.contains(&format!("GET {RULES}")));
}

/// The two writes whose `404` can mean the rule is gone: a DELETION's
/// `DELETE` and a DISABLEMENT's `PUT`.
fn gone_writes() -> [(&'static str, RuleDeploy); 2] {
    [
        ("DELETE", rule(Action::Delete(permit(FIRST_ID)), Json::Null)),
        (
            "PUT",
            rule(
                Action::Update(FIRST_ID.to_owned()),
                golden("rule-exabeam-threshold-1.0.disable.api.json"),
            ),
        ),
    ]
}

/// *deploy*, whose *verb* to the rule answers `404`, against the tenant's
/// rule list *list*: the outcome, every route, and the listing's requests.
async fn write_404(
    verb: &str,
    deploy: &RuleDeploy,
    list: ResponseTemplate,
) -> (RuleOutcome, Vec<String>, Vec<Request>) {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            verb,
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    stand.on("GET", RULES, list).await;
    let outcome = deploy_rule(&stand.session(), deploy).await.unwrap();
    let listings = stand
        .requests()
        .await
        .into_iter()
        .filter(|request| request.method.as_str() == "GET" && request.url.path() == RULES)
        .collect();
    (outcome, stand.routes().await, listings)
}

/// A DELETION's `DELETE` or a DISABLEMENT's `PUT` answered `404`, which a
/// route answers too, is confirmed against the tenant's rule list,
/// unfiltered (a `--prune` delete has no name) and matched on `id` (#3849):
/// a list without the id (bare or under `rules`) makes the rule gone,
/// nothing deleted or created, and its id forgotten. Only the deletion is
/// [`RULE_GONE`](opentide_connectors::connector::RULE_GONE).
#[tokio::test]
async fn a_404_to_a_delete_or_a_disable_the_rule_list_confirms_is_gone() {
    for (verb, deploy) in gone_writes() {
        for list in [
            serde_json::json!([{"id": "other-rule", "name": "x"}]),
            serde_json::json!([]),
            serde_json::json!({"rules": [{"id": format!("{FIRST_ID}0")}]}),
        ] {
            let case = format!("{verb} {list}");
            let (outcome, routes, listings) = write_404(
                verb,
                &deploy,
                ResponseTemplate::new(200).set_body_json(list),
            )
            .await;
            assert_eq!(outcome.state, IdChange::Forget, "{case}");
            assert!(outcome.failure.is_none(), "{case}");
            assert_eq!(
                outcome.done,
                (verb == "DELETE").then(|| (
                    opentide_connectors::connector::RULE_GONE,
                    FIRST_ID.to_owned()
                )),
                "{case}"
            );
            assert_eq!(warnings(&outcome), ["exabeam_rule_missing"], "{case}");
            assert_eq!(
                routes[1..],
                [format!("{verb} {RULES}/{FIRST_ID}"), format!("GET {RULES}")],
                "{case}"
            );
            assert_eq!(listings.len(), 1, "{case}");
            assert_eq!(listings[0].url.query(), None, "{case}");
        }
    }
}

/// A `404` the rule list does not confirm fails the rule and keeps its id
/// (#3849), to a DELETION's `DELETE` as to a DISABLEMENT's `PUT`: the list
/// still holds the id, the listing fails, or it is not a list of rules with
/// their ids.
#[tokio::test]
async fn a_404_to_a_delete_or_a_disable_the_rule_list_does_not_confirm_fails() {
    let failed =
        |why: &str| format!("listing the tenant's rules to confirm it gone failed ({why})");
    for (verb, deploy) in gone_writes() {
        let head = format!(
            "{verb} {RULES}/{FIRST_ID}: HTTP 404, which a route answers too, so Exabeam rule \
             {FIRST_ID} is not known gone: "
        );
        for (list, shown) in [
            (
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!([{"id": "other"}, {"id": FIRST_ID}])),
                "the tenant's rule list still holds the rule".to_owned(),
            ),
            (
                ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "boom"})),
                failed(&format!("GET {RULES}: HTTP 500: boom")),
            ),
            (
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"page": []})),
                failed(&format!(
                    "GET {RULES}: HTTP 200: the answer is not a list of rules"
                )),
            ),
            (
                ResponseTemplate::new(200).set_body_json(serde_json::json!([{"name": "no id"}])),
                failed(&format!(
                    "GET {RULES}: HTTP 200: the answer lists a rule that is not an object with \
                     an id"
                )),
            ),
            (
                ResponseTemplate::new(200).set_body_json(serde_json::json!(["x"])),
                failed(&format!(
                    "GET {RULES}: HTTP 200: the answer lists a rule that is not an object with \
                     an id"
                )),
            ),
        ] {
            let case = format!("{verb}: {shown}");
            let (outcome, routes, listings) = write_404(verb, &deploy, list).await;
            assert_eq!(outcome.state, IdChange::Keep, "{case}");
            assert_eq!(outcome.done, None, "{case}");
            assert!(warnings(&outcome).is_empty(), "{case}");
            let failure = outcome.failure.as_ref().unwrap();
            assert_eq!(failure.code, "exabeam_request_failed", "{case}");
            assert_eq!(
                failure.message,
                format!("{head}{shown}; its id is kept"),
                "{case}"
            );
            assert_eq!(
                routes[1..],
                [format!("{verb} {RULES}/{FIRST_ID}"), format!("GET {RULES}")],
                "{case}"
            );
            assert_eq!(listings.len(), 1, "{case}");
        }
    }
}

#[tokio::test]
async fn a_failed_delete_keeps_the_binding() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "DELETE",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "boom"})),
        )
        .await;
    let deploy = rule(Action::Delete(permit(FIRST_ID)), Json::Null);
    let outcome = deploy_rule(&stand.session(), &deploy).await.unwrap();
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(failure_code(&outcome), Some("exabeam_request_failed"));
}

/// A marked update whose recorded rule answers `404` writes nothing more
/// and reports it gone: the deployer looks it up by its marker (row 3b).
#[tokio::test]
async fn an_update_of_a_marked_rule_gone_reports_it_gone() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    let marked = RuleDeploy {
        marked: true,
        ..update_rule()
    };
    let outcome = deploy_rule(&stand.session(), &marked).await.unwrap();
    assert!(outcome.gone);
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(warnings(&outcome), Vec::<&str>::new());
    assert_eq!(failure_code(&outcome), None);
    assert_eq!(stand.routes().await.len(), 2);
}

/// An unmarked update (an SDK request naming no uuid) whose recorded rule
/// answers `404` keeps the by-id answer: it is created again
/// (`exabeam_rule_recreated`), never reported gone; a state that cannot take
/// the new id refuses the create.
#[tokio::test]
async fn an_update_of_an_unmarked_rule_gone_creates_it_again() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([])),
        )
        .await;
    stand.on("POST", RULES, created()).await;
    let outcome = deploy_rule(&stand.session(), &update_rule()).await.unwrap();
    assert!(!outcome.gone);
    assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
    assert_eq!(warnings(&outcome), ["exabeam_rule_recreated"]);

    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    let mut refused = update_rule();
    refused.recreate_refusal = Some((
        "deployment_state_ignored",
        ".opentide/states/deployment/ is ignored".to_owned(),
    ));
    let outcome = deploy_rule(&stand.session(), &refused).await.unwrap();
    assert!(!outcome.gone);
    assert_eq!(failure_code(&outcome), Some("deployment_state_ignored"));
    assert_eq!(stand.routes().await.len(), 2);
}

/// A recorded rule gone, and no rule holding its marker: the deployer creates
/// it again (`exabeam_rule_recreated`), after the unfiltered lookup and with
/// the name check of any create.
#[tokio::test]
async fn an_update_of_a_rule_gone_creates_it_again() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"rules": []})),
        )
        .await;
    stand.on("POST", RULES, created()).await;
    let done = stand
        .platform()
        .deploy(stand.cx(), &recorded_update())
        .await
        .unwrap();
    assert_eq!(
        stand.routes().await[1..],
        [
            format!("PUT {RULES}/{FIRST_ID}"),
            format!("GET {RULES}"),
            format!("GET {RULES}"),
            format!("POST {RULES}")
        ]
    );
    // The lookup by marker is the unfiltered listing; the name check follows.
    let requests = stand.requests().await;
    assert_eq!(requests[2].url.query(), None);
    assert!(
        requests[3]
            .url
            .query()
            .unwrap()
            .starts_with("nameContains=")
    );
    assert_eq!(done.remote_id.as_deref(), Some(FIRST_ID));
    let codes: Vec<&str> = done.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["exabeam_rule_recreated"]);
}

#[tokio::test]
async fn an_existing_name_is_never_adopted_but_a_longer_one_is_no_conflict() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([
                {"id": "a", "name": NAME.to_uppercase()},
                {"id": "b", "name": format!("{NAME} (copy)")},
            ])),
        )
        .await;
    stand.on("POST", RULES, created()).await;
    let outcome = deploy_rule(&stand.session(), &create_rule()).await.unwrap();
    assert_eq!(failure_code(&outcome), Some("exabeam_name_conflict"));
    let failure = outcome.failure.unwrap();
    assert!(failure.message.contains("(id a)"), "{}", failure.message);
    assert_eq!(
        failure.fields,
        [("existing_id", "a".to_owned()), ("name", NAME.to_owned())]
    );
    assert_eq!(outcome.state, IdChange::Keep);
    assert!(!stand.routes().await.contains(&format!("POST {RULES}")));

    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"items": [
                {"id": "b", "name": format!("{NAME} (copy)")},
            ]})),
        )
        .await;
    stand.on("POST", RULES, created()).await;
    let outcome = deploy_rule(&stand.session(), &create_rule()).await.unwrap();
    assert_eq!(outcome.state, IdChange::Record(FIRST_ID.to_owned()));
}

#[tokio::test]
async fn a_name_check_answer_of_another_shape_refuses_the_create() {
    for answer in [
        ResponseTemplate::new(200).set_body_json(serde_json::json!({"rules": [], "items": []})),
        ResponseTemplate::new(200).set_body_json(serde_json::json!({"data": []})),
        ResponseTemplate::new(200).set_body_string("<html></html>"),
        ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "boom"})),
    ] {
        let stand = Stand::start().await;
        stand.token().await;
        stand.on("GET", RULES, answer).await;
        stand.on("POST", RULES, created()).await;
        let outcome = deploy_rule(&stand.session(), &create_rule()).await.unwrap();
        assert_eq!(failure_code(&outcome), Some("exabeam_request_failed"));
        assert!(!stand.routes().await.contains(&format!("POST {RULES}")));
    }
}

#[tokio::test]
async fn creates_that_cannot_be_bound() {
    for (answer, code) in [
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": "17"})),
            "exabeam_create_no_id",
        ),
        (
            ResponseTemplate::new(201).set_body_string("created"),
            "exabeam_create_no_id",
        ),
        (
            ResponseTemplate::new(200).set_body_json(serde_json::json!({})),
            "exabeam_create_no_id",
        ),
        (
            ResponseTemplate::new(502).set_body_string("bad gateway"),
            "exabeam_create_unconfirmed",
        ),
        (
            ResponseTemplate::new(400).set_body_json(serde_json::json!({
                "errors": [{"code": "INVALID_QUERY", "message": "bad", "fields": ["query"]}],
                "traceId": "trace-1",
            })),
            "exabeam_request_rejected",
        ),
        (
            ResponseTemplate::new(422).set_body_json(serde_json::json!({"message": "no"})),
            "exabeam_request_failed",
        ),
    ] {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on(
                "GET",
                RULES,
                ResponseTemplate::new(200).set_body_json(serde_json::json!([])),
            )
            .await;
        stand.on("POST", RULES, answer).await;
        let outcome = deploy_rule(&stand.session(), &create_rule()).await.unwrap();
        assert_eq!(failure_code(&outcome), Some(code));
        assert_eq!(outcome.state, IdChange::Keep, "{code}");
        let posts = stand
            .routes()
            .await
            .iter()
            .filter(|route| *route == &format!("POST {RULES}"))
            .count();
        assert_eq!(posts, 1, "a create is never sent again");
        if code == "exabeam_request_rejected" {
            let failure = outcome.failure.unwrap();
            assert!(
                failure
                    .message
                    .contains("INVALID_QUERY: bad (fields: query)")
            );
            assert!(failure.fields.contains(&("trace_id", "trace-1".to_owned())));
        }
    }
}

#[tokio::test]
async fn a_create_with_no_answer_is_unconfirmed_and_not_sent_again() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([])),
        )
        .await;
    stand
        .on("POST", RULES, created().set_delay(Duration::from_secs(5)))
        .await;
    let session = stand.session();
    let deploy = create_rule();
    // The run is cancelled while the create waits for its answer: once the stand holds the
    // POST, never on a timer that could fire before it was sent. The 10 s only keep a deploy
    // that never sends it from hanging the test; it then fails on the outcome.
    let cancelled_once_sent = async {
        let backstop = tokio::time::Instant::now() + Duration::from_secs(10);
        while tokio::time::Instant::now() < backstop
            && !stand
                .requests()
                .await
                .iter()
                .any(|request| request.method.as_str() == "POST" && request.url.path() == RULES)
        {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        stand.cancel.cancel();
    };
    let (outcome, ()) = tokio::join!(deploy_rule(&session, &deploy), cancelled_once_sent);
    let outcome = outcome.unwrap();
    assert_eq!(failure_code(&outcome), Some("exabeam_create_unconfirmed"));
    let failure = outcome.failure.unwrap();
    assert!(
        failure.message.contains("got no answer"),
        "{}",
        failure.message
    );
}

#[tokio::test]
async fn a_retained_schedule_and_an_auto_disabled_rule_are_reported() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "id": FIRST_ID,
                "autoDisabled": true,
                "scheduleConfig": {"recurrences": [{"recurrenceType": "DAILY"}]},
            })),
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &update_rule()).await.unwrap();
    assert_eq!(
        warnings(&outcome),
        ["exabeam_schedule_retained", "exabeam_rule_auto_disabled"]
    );
    assert!(outcome.failure.is_none());
}

#[tokio::test]
async fn a_rejected_update_fails_and_keeps_the_binding() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(400).set_body_json(serde_json::json!({"message": "bad"})),
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &update_rule()).await.unwrap();
    assert_eq!(failure_code(&outcome), Some("exabeam_request_rejected"));
    assert_eq!(outcome.state, IdChange::Keep);
}

#[tokio::test]
async fn a_name_longer_than_128_is_never_sent() {
    let stand = Stand::start().await;
    let mut deploy = create_rule();
    deploy.name = "x".repeat(129);
    let outcome = deploy_rule(&stand.session(), &deploy).await.unwrap();
    assert_eq!(failure_code(&outcome), Some("exabeam_name_length"));
    assert!(stand.routes().await.is_empty());
}

#[tokio::test]
async fn one_token_serves_the_run_and_an_expired_one_is_renewed_once() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(exabeam::TOKEN_PATH))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"access_token": "t1"})),
        )
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("POST"))
        .and(path(exabeam::TOKEN_PATH))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"access_token": "t2"})),
        )
        .with_priority(2)
        .mount(&stand.server)
        .await;
    Mock::given(method("PUT"))
        .and(header("Authorization", "Bearer t1"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": FIRST_ID})))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    Mock::given(method("PUT"))
        .and(header("Authorization", "Bearer t1"))
        .respond_with(
            ResponseTemplate::new(401)
                .set_body_json(serde_json::json!({"message": "Jwt is expired"})),
        )
        .with_priority(2)
        .mount(&stand.server)
        .await;
    Mock::given(method("PUT"))
        .and(header("Authorization", "Bearer t2"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": FIRST_ID})))
        .mount(&stand.server)
        .await;
    let session = stand.session();
    deploy_rule(&session, &update_rule()).await.unwrap();
    let outcome = deploy_rule(&session, &update_rule()).await.unwrap();
    assert!(outcome.failure.is_none());
    let routes = stand.routes().await;
    let put = format!("PUT {RULES}/{FIRST_ID}");
    assert_eq!(
        routes,
        [
            "POST /auth/v1/token",
            put.as_str(),
            put.as_str(),
            "POST /auth/v1/token",
            put.as_str()
        ]
    );
    let last = stand.requests().await.last().cloned().unwrap();
    assert_eq!(
        last.headers.get("authorization").unwrap().to_str().unwrap(),
        "Bearer t2"
    );
}

#[tokio::test]
async fn a_second_expired_token_stops_the_tenant() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(401).set_body_string("token expired"),
        )
        .await;
    let failure = deploy_rule(&stand.session(), &update_rule())
        .await
        .unwrap_err();
    assert_eq!(failure.code, exabeam::UNAUTHORIZED);
    assert!(
        failure.message.contains("HTTP 401 ("),
        "{}",
        failure.message
    );
    assert!(
        failure.message.contains("token expired"),
        "{}",
        failure.message
    );
    assert_eq!(stand.routes().await.len(), 4);
}

#[tokio::test]
async fn a_refusing_tenant_stops() {
    for (status, code) in [
        (403, exabeam::UNAUTHORIZED),
        (409, exabeam::FEATURE_UNAVAILABLE),
    ] {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on(
                "GET",
                RULES,
                ResponseTemplate::new(status)
                    .set_body_json(serde_json::json!({"message": "Feature is not enabled"})),
            )
            .await;
        let failure = deploy_rule(&stand.session(), &create_rule())
            .await
            .unwrap_err();
        assert_eq!(failure.code, code);
        assert!(
            failure
                .message
                .starts_with(&format!("{code}: tenant exabeam-eu ")),
            "{}",
            failure.message
        );
        assert!(failure.error.is_none());
    }
}

#[tokio::test]
async fn a_refused_or_failing_token_stops_the_tenant() {
    for (status, code) in [
        (401, exabeam::UNAUTHORIZED),
        (400, exabeam::UNAUTHORIZED),
        (500, exabeam::UNREACHABLE),
    ] {
        let stand = Stand::start().await;
        stand
            .on(
                "POST",
                exabeam::TOKEN_PATH,
                ResponseTemplate::new(status).set_body_string("no"),
            )
            .await;
        let failure = deploy_rule(&stand.session(), &create_rule())
            .await
            .unwrap_err();
        assert_eq!(failure.code, code, "{status}");
        assert_eq!(stand.routes().await, ["POST /auth/v1/token"]);
    }
    for body in [
        serde_json::json!({"token_type": "Bearer"}),
        serde_json::json!({"access_token": ""}),
    ] {
        let stand = Stand::start().await;
        stand
            .on(
                "POST",
                exabeam::TOKEN_PATH,
                ResponseTemplate::new(200).set_body_json(body),
            )
            .await;
        let failure = deploy_rule(&stand.session(), &create_rule())
            .await
            .unwrap_err();
        assert_eq!(failure.code, exabeam::UNREACHABLE);
        assert!(
            failure.message.contains("no access_token"),
            "{}",
            failure.message
        );
    }
    let stand = Stand::start().await;
    stand
        .on(
            "POST",
            exabeam::TOKEN_PATH,
            ResponseTemplate::new(200).set_body_string("<html/>"),
        )
        .await;
    let failure = deploy_rule(&stand.session(), &create_rule())
        .await
        .unwrap_err();
    assert!(failure.message.contains("not JSON"), "{}", failure.message);
}

#[tokio::test]
async fn an_unreachable_tenant_stops() {
    // A port held but never listening: a connect is refused, and no other
    // server can take the port while the test runs. (Dropping a
    // `MockServer` is no such address: wiremock pools its servers, and a
    // dropped one goes on listening for the next test that takes it.)
    let closed = tokio::net::TcpSocket::new_v4().unwrap();
    closed.bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let address = closed.local_addr().unwrap();
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "region = \"eu\"\nclient_id = \"$A\"\nclient_secret = \"$B\"\napi_url = \"http://{address}\"\n"
    ))
    .unwrap();
    let env = Environment::default().with("A", "a").with("B", "b");
    let tenant = Tenant::from_setup(
        "exabeam",
        "exabeam-eu",
        &setup,
        &env,
        Resolve::Required,
        &exabeam::http_defaults(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let session = Session::new(
        cx,
        Arc::new(Pacer::new(exabeam::PACED_CALLS, exabeam::PACE_WINDOW)),
    )
    .unwrap();
    let failure = deploy_rule(&session, &create_rule()).await.unwrap_err();
    assert_eq!(failure.code, exabeam::UNREACHABLE);
    assert!(
        failure.message.contains("no token for GET"),
        "{}",
        failure.message
    );
    // Refused before any answer: no HTTP status was read.
    assert!(!failure.message.contains("HTTP"), "{}", failure.message);
    drop(closed);
}

#[tokio::test]
async fn a_429_waits_and_resends_the_same_request() {
    let stand = Stand::start().await;
    Mock::given(method("POST"))
        .and(path(exabeam::TOKEN_PATH))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "0"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({})),
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &update_rule()).await.unwrap();
    assert!(outcome.failure.is_none());
    assert_eq!(
        stand.routes().await[..2],
        ["POST /auth/v1/token", "POST /auth/v1/token"]
    );
}

#[tokio::test]
async fn a_long_or_endless_rate_limit_fails_the_rule() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(429).insert_header("Retry-After", "301"),
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &update_rule()).await.unwrap();
    let failure = outcome.failure.unwrap();
    assert_eq!(failure.code, "exabeam_request_failed");
    assert!(
        failure
            .message
            .contains("still rate limited after 10 waits"),
        "{}",
        failure.message
    );
    // A long Retry-After is waited for at most 120 s, as on every platform.
    assert_eq!(
        *stand.clock.slept.lock().unwrap(),
        [Duration::from_secs(120); 10]
    );

    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(429).insert_header("Retry-After", "0"),
        )
        .await;
    let outcome = deploy_rule(&stand.session(), &update_rule()).await.unwrap();
    let failure = outcome.failure.unwrap();
    assert!(
        failure
            .message
            .contains("still rate limited after 10 waits"),
        "{}",
        failure.message
    );
    assert_eq!(stand.routes().await.len(), 12);
}

#[tokio::test]
async fn an_unset_credential_fails_before_any_call() {
    let stand = Stand::start().await;
    let setup: opentide_core::json::Object = toml::from_str(
        "region = \"eu\"\nclient_id = \"$UNSET_ID\"\nclient_secret = \"$UNSET_SECRET\"\n",
    )
    .unwrap();
    let tenant = Tenant::from_setup(
        "exabeam",
        "exabeam-eu",
        &setup,
        &Environment::default(),
        Resolve::Counting,
        &exabeam::http_defaults(),
    )
    .unwrap();
    let cx = TenantContext {
        tenant: &tenant,
        http: &stand.http,
        cancel: &stand.cancel,
    };
    let error = Session::new(
        cx,
        Arc::new(Pacer::new(exabeam::PACED_CALLS, exabeam::PACE_WINDOW)),
    )
    .unwrap_err();
    assert!(matches!(error, ConnectorError::MissingCredential { .. }));
    assert!(stand.routes().await.is_empty());
}

#[tokio::test]
async fn the_region_names_the_api_host() {
    let server = MockServer::start().await;
    let _ = server;
    let setup: opentide_core::json::Object =
        toml::from_str("region = \"us-east\"\nclient_id = \"$A\"\nclient_secret = \"$B\"\n")
            .unwrap();
    let env = Environment::default().with("A", "a").with("B", "b");
    let tenant = Tenant::from_setup(
        "exabeam",
        "t",
        &setup,
        &env,
        Resolve::Required,
        &exabeam::http_defaults(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    assert_eq!(
        exabeam::base_url(cx).unwrap(),
        "https://api.us-east.exabeam.cloud"
    );
    let stand = Stand::start().await;
    assert_eq!(stand.session().base(), stand.server.uri());
}

// ---------------------------------------------------------------------------
// Search.
// ---------------------------------------------------------------------------

fn window() -> TimeWindow {
    TimeWindow {
        start: "2026-11-11T11:00:00Z".parse().unwrap(),
        end: "2026-11-11T12:00:00Z".parse().unwrap(),
    }
}

#[tokio::test]
async fn a_query_runs_through_search() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "POST",
            "/search/v2/events",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "rows": [{"user": "a", "host": {"name": "h1"}}, {"user": "b"}, {"user": "c"}],
                "totalRows": 40,
            })),
        )
        .await;
    let mut request = QueryRequest::new("SELECT user, host WHERE x", "exabeam", window());
    request.limit = 2;
    let outcome = Exabeam::with_pacer(Arc::clone(&stand.pacer))
        .query_runner()
        .unwrap()
        .run(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(outcome.rows.len(), 2);
    assert!(outcome.truncated);
    assert!(outcome.rows[0].contains_key("host.name"));
    assert_eq!(outcome.language.as_deref(), Some("exabeam"));
    assert!(outcome.warnings.is_empty());
    assert_eq!(
        stand.sent(1).await,
        serde_json::json!({
            "filter": "SELECT user, host WHERE x",
            "fields": ["user", "host"],
            "startTime": "2026-11-11T11:00:00Z",
            "endTime": "2026-11-11T12:00:00Z",
            "limit": 3,
        })
    );
    // At most 3,000 rows a search.
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "POST",
            "/search/v2/events",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"rows": []})),
        )
        .await;
    let mut request = QueryRequest::new("x", "exabeam", window());
    request.limit = 5000;
    let outcome = exabeam::run_query(&stand.session(), &request)
        .await
        .unwrap();
    assert!(!outcome.truncated);
    assert_eq!(
        outcome.warnings,
        ["Exabeam returns at most 3,000 rows per search"]
    );
    assert_eq!(stand.sent(1).await["limit"], 3000);
    assert_eq!(stand.sent(1).await["fields"], serde_json::json!(["*"]));
}

#[tokio::test]
async fn the_live_check_reads_200_400_and_anything_else() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "POST",
            "/search/v2/events",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"rows": [{"a": 1}]})),
        )
        .await;
    let request = QueryRequest::new(" activity_type:\"app-login\" ", "exabeam", window());
    let check = Exabeam::with_pacer(Arc::clone(&stand.pacer))
        .live_validator()
        .unwrap()
        .validate(stand.cx(), &request)
        .await
        .unwrap();
    assert_eq!(check.result.unwrap().rows.len(), 1);
    assert_eq!(stand.sent(1).await["limit"], 1);
    assert_eq!(stand.sent(1).await["filter"], "activity_type:\"app-login\"");

    for (answer, message) in [
        (
            ResponseTemplate::new(400).set_body_json(serde_json::json!({
                "errors": [{"code": "BAD_FILTER", "message": "unexpected token"}]
            })),
            "Exabeam refused the query on exabeam-eu: BAD_FILTER: unexpected token",
        ),
        (
            ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "down"})),
            "Exabeam answered HTTP 500 to the search on exabeam-eu: down",
        ),
        (
            ResponseTemplate::new(200).set_body_string("<html/>"),
            "Exabeam did not answer the search with JSON on exabeam-eu",
        ),
        (
            ResponseTemplate::new(429).insert_header("Retry-After", "900"),
            "Exabeam could not run the search on exabeam-eu: still rate limited after 10 waits",
        ),
    ] {
        let stand = Stand::start().await;
        stand.token().await;
        stand.on("POST", "/search/v2/events", answer).await;
        let error = exabeam::check_query(&stand.session(), &request)
            .await
            .unwrap_err();
        // A `200` that is not understood is no verdict on the query (#4683).
        if message.contains("with JSON") {
            assert!(
                matches!(error, ConnectorError::Inconclusive { .. }),
                "{error:?}"
            );
        } else {
            assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
        }
        assert!(error.text().starts_with(message), "{}", error.text());
    }
    for status in [401, 403] {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on("POST", "/search/v2/events", ResponseTemplate::new(status))
            .await;
        let error = exabeam::check_query(&stand.session(), &request)
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{status}: {error:?}"
        );
    }
}

#[tokio::test]
async fn the_platform_deploys_through_the_generic_interface() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([])),
        )
        .await;
    stand.on("POST", RULES, created()).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({})),
        )
        .await;
    stand
        .on(
            "DELETE",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(204),
        )
        .await;
    let platform = Exabeam::with_pacer(Arc::clone(&stand.pacer));
    assert_eq!(platform.id(), "exabeam");
    let deployer = platform.deployer().unwrap();
    let body = serde_json::to_vec(&golden("rule-exabeam-threshold-1.0.create.api.json")).unwrap();
    let mut request = DeployRequest::new(String::new(), Operation::Create, body.clone());
    let outcome = deployer.deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
    request.rule_id = FIRST_ID.to_owned();
    request.operation = Operation::Disable;
    let outcome = deployer.deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some(FIRST_ID));
    request.operation = Operation::Delete;
    let outcome = deployer.deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(outcome.remote_id, None);
    assert!(!outcome.gone());
    // One token for the run, across the three calls.
    let tokens = stand
        .routes()
        .await
        .iter()
        .filter(|route| route.ends_with("/auth/v1/token"))
        .count();
    assert_eq!(tokens, 1);
    // A rule failure is an error through this interface.
    request.operation = Operation::Create;
    request.body = b"{\"name\": \"x\"}".to_vec();
    let stand2 = Stand::start().await;
    stand2.token().await;
    stand2
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([{"id": "z", "name": "x"}])),
        )
        .await;
    // A rule failure keeps its code and its fields.
    let error = deployer.deploy(stand2.cx(), &request).await.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "exabeam_name_conflict");
    assert_eq!(error.failure.field("existing_id"), Some("z"));
    assert_eq!(error.failure.field("name"), Some("x"));
    assert_eq!(error.failure.field("platform"), Some("exabeam"));
    assert_eq!(error.partial, None);
    request.body = b"not json".to_vec();
    let error = deployer.deploy(stand2.cx(), &request).await.unwrap_err();
    assert!(error.failure.message.contains("not JSON"), "{error}");
    // Only a delete takes an empty body: a create without one sends nothing.
    let sent = stand2.requests().await.len();
    request.body = Vec::new();
    let error = deployer.deploy(stand2.cx(), &request).await.unwrap_err();
    assert!(error.failure.message.contains("not JSON"), "{error}");
    assert_eq!(stand2.requests().await.len(), sent);
    // A delete takes no body.
    stand2
        .on(
            "DELETE",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(204),
        )
        .await;
    let deleted = deployer
        .deploy(stand2.cx(), &DeployRequest::delete(FIRST_ID))
        .await
        .unwrap();
    assert_eq!(deleted.remote_id, None);
    assert_eq!(
        deleted.events,
        [DeployEvent::new("exabeam_rule_deleted").with_field("rule_id", FIRST_ID)]
    );
}

/// A refused key fails the tenant through the generic interface, with
/// Exabeam's own code.
#[tokio::test]
async fn a_refused_key_fails_the_tenant_through_the_generic_interface() {
    let stand3 = Stand::start().await;
    stand3.token().await;
    stand3
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(401).set_body_string("token expired"),
        )
        .await;
    let body = serde_json::to_vec(&golden("rule-exabeam-threshold-1.0.create.api.json")).unwrap();
    let request = DeployRequest::new(FIRST_ID, Operation::Update, body);
    let error = Exabeam::with_pacer(Arc::clone(&stand3.pacer))
        .deploy(stand3.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, exabeam::UNAUTHORIZED);
}

/// #2662: a rule id is one segment of the path it is asked for by: `a/b?c#d`
/// asked for `/rules/a/b`, with a query, another endpoint of the tenant.
#[tokio::test]
async fn a_rule_id_is_one_segment_of_the_path_it_is_asked_for_by() {
    let stand = Stand::start().await;
    stand.token().await;
    Mock::given(method("DELETE"))
        .respond_with(ResponseTemplate::new(204))
        .mount(&stand.server)
        .await;
    stand
        .session()
        .delete_rule(permit("a/b?c#d"))
        .await
        .unwrap();
    let received = stand.server.received_requests().await.unwrap();
    let deleted: Vec<&Request> = received
        .iter()
        .filter(|request| request.method.as_str() == "DELETE")
        .collect();
    assert_eq!(deleted.len(), 1, "{received:?}");
    assert_eq!(deleted[0].url.path(), format!("{RULES}/a%2Fb%3Fc%23d"));
    assert_eq!(deleted[0].url.query(), None);
}

/// #2662: an empty rule id is no segment: `DELETE /rules/` would ask for
/// the collection. The request is refused and never sent.
#[tokio::test]
async fn an_empty_rule_id_is_refused_and_not_sent() {
    let stand = Stand::start().await;
    stand.token().await;
    Mock::given(method("DELETE"))
        .respond_with(ResponseTemplate::new(204))
        .mount(&stand.server)
        .await;
    for id in ["", ".", ".."] {
        assert!(
            stand.session().delete_rule(permit(id)).await.is_err(),
            "{id:?}"
        );
    }
    let received = stand.server.received_requests().await.unwrap();
    assert!(
        received
            .iter()
            .all(|request| request.method.as_str() != "DELETE"),
        "{received:?}"
    );
}

// ---------------------------------------------------------------------------
// Drift's read-back.
// ---------------------------------------------------------------------------

mod drift {
    use super::*;
    const OTHER_ID: &str = "ffffffff-a727-43df-a143-9546dcc81a5a";
    use opentide_connectors::connector::{
        AuditError, AuditFailure, AuditRequest, AuditState, Expect,
    };

    fn drift_fixture(name: &str) -> Json {
        let file = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/drift/exabeam")
            .join(format!("{name}.json"));
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
    }

    fn request(disabled: bool) -> AuditRequest {
        AuditRequest {
            uuid: None,
            rule_id: FIRST_ID.into(),
            expect: Expect::Present,
            disabled,
            body: drift_fixture(if disabled {
                "compiled/disable"
            } else {
                "compiled"
            }),
            compiled: None,
        }
    }

    /// Exabeam's `404` for the rule `id`: an error that names it.
    fn not_found(id: &str) -> ResponseTemplate {
        ResponseTemplate::new(404).set_body_json(serde_json::json!({
            "errors": [{"code": "NOT_FOUND", "message": format!("Rule {id} not found")}],
            "traceId": "t"
        }))
    }

    async fn audit(stand: &Stand, request: &AuditRequest) -> Result<AuditState, AuditError> {
        let platform = Exabeam::with_pacer(Arc::clone(&stand.pacer));
        platform
            .auditor()
            .unwrap()
            .audit(stand.cx(), request)
            .await
            .map(|audit| audit.state)
    }

    #[tokio::test]
    async fn a_rule_held_as_deployed_is_in_sync_and_only_read() {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on(
                "GET",
                &format!("{RULES}/{FIRST_ID}"),
                ResponseTemplate::new(200)
                    .set_body_json(as_json(&drift_fixture("held/as_exabeam_answers"))),
            )
            .await;
        assert_eq!(audit(&stand, &request(false)).await, Ok(AuditState::InSync));
        assert_eq!(
            stand.routes().await,
            [
                format!("POST {}", exabeam::TOKEN_PATH),
                format!("GET {RULES}/{FIRST_ID}")
            ]
        );
    }

    #[tokio::test]
    async fn an_edited_rule_is_drifted_and_a_stopped_one_too() {
        for case in ["query_edited_by_hand", "auto_disabled_while_still_enabled"] {
            let stand = Stand::start().await;
            stand.token().await;
            stand
                .on(
                    "GET",
                    &format!("{RULES}/{FIRST_ID}"),
                    ResponseTemplate::new(200)
                        .set_body_json(as_json(&drift_fixture(&format!("held/{case}")))),
                )
                .await;
            assert_eq!(
                audit(&stand, &request(false)).await,
                Ok(AuditState::Drifted),
                "{case}"
            );
        }
    }

    #[tokio::test]
    async fn a_404_for_the_rule_is_missing_unless_a_disablement_expects_it_gone() {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on("GET", &format!("{RULES}/{FIRST_ID}"), not_found(FIRST_ID))
            .await;
        assert_eq!(
            audit(&stand, &request(false)).await,
            Ok(AuditState::Missing)
        );
        assert_eq!(audit(&stand, &request(true)).await, Ok(AuditState::InSync));
        let mut gone = request(false);
        gone.expect = Expect::Absent;
        assert_eq!(audit(&stand, &gone).await, Ok(AuditState::InSync));
    }

    #[tokio::test]
    async fn a_404_that_is_not_exabeams_for_the_rule_is_the_routes_and_stops_the_tenant() {
        for answer in [
            ResponseTemplate::new(404),
            ResponseTemplate::new(404).set_body_string("<html>not found</html>"),
            ResponseTemplate::new(404).set_body_json(serde_json::json!({"message": "x"})),
            // An error body that names no rule (a gateway's, another rule's).
            ResponseTemplate::new(404).set_body_json(serde_json::json!({
                "errors": [{"code": "NOT_FOUND", "message": "no route"}],
                "traceId": "t"
            })),
            ResponseTemplate::new(404).set_body_json(serde_json::json!({
                "errors": [{"code": "NOT_FOUND", "message": format!("Rule {OTHER_ID} not found")}],
            })),
        ] {
            let stand = Stand::start().await;
            stand.token().await;
            stand
                .on("GET", &format!("{RULES}/{FIRST_ID}"), answer)
                .await;
            // Even a disablement does not read a route's 404 as "gone".
            for disabled in [false, true] {
                let error = audit(&stand, &request(disabled)).await.unwrap_err();
                assert_eq!(error.class, AuditFailure::Route);
                assert!(error.stops_the_tenant());
            }
        }
    }

    #[tokio::test]
    async fn refused_credentials_and_unreadable_answers_are_never_in_sync() {
        for (status, class, stops) in [
            (401, AuditFailure::Authentication, true),
            (403, AuditFailure::Authentication, true),
            (409, AuditFailure::Setup, true),
            (500, AuditFailure::Unavailable, false),
        ] {
            let stand = Stand::start().await;
            stand.token().await;
            stand
                .on(
                    "GET",
                    &format!("{RULES}/{FIRST_ID}"),
                    ResponseTemplate::new(status),
                )
                .await;
            // A disablement does not turn a refusal into "absent".
            let error = audit(&stand, &request(true)).await.unwrap_err();
            assert_eq!(error.class, class, "{status}");
            assert_eq!(error.status, Some(status), "{status}");
            assert_eq!(error.stops_the_tenant(), stops, "{status}");
        }
        for body in ["[]", "null", "\"x\"", "not json"] {
            let stand = Stand::start().await;
            stand.token().await;
            stand
                .on(
                    "GET",
                    &format!("{RULES}/{FIRST_ID}"),
                    ResponseTemplate::new(200).set_body_string(body),
                )
                .await;
            let error = audit(&stand, &request(true)).await.unwrap_err();
            assert_eq!(error.class, AuditFailure::Unreadable, "{body}");
        }
    }

    #[tokio::test]
    async fn an_id_is_one_path_segment_and_the_read_is_paced() {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on(
                "GET",
                "/correlation-rules/v2/rules/a%2Fb%3F%23..",
                not_found("a/b?#.."),
            )
            .await;
        let mut odd = request(false);
        odd.rule_id = "a/b?#..".into();
        assert_eq!(audit(&stand, &odd).await, Ok(AuditState::Missing));
        // Past the hundredth read of the minute it waits on the shared pacer.
        for _ in 0..exabeam::PACED_CALLS {
            let _ = audit(&stand, &odd).await;
        }
        assert!(!stand.clock.slept.lock().unwrap().is_empty());
    }
}

const MARK_UUID: &str = "0e0b1c1e-5f4b-4c3a-9a56-1d2f3a4b5c6d";

fn marked(id: &str) -> serde_json::Value {
    serde_json::json!({"id": id, "name": id, "description": format!("Text.\nopentide: {MARK_UUID}")})
}

fn unmarked(id: &str, description: &str) -> serde_json::Value {
    serde_json::json!({"id": id, "name": id, "description": description})
}

/// A stand whose unfiltered listing answers `body` with `status`.
async fn listing_stand(status: u16, body: serde_json::Value) -> Stand {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(status).set_body_json(body),
        )
        .await;
    stand
}

async fn listing_gets(stand: &Stand) -> usize {
    stand
        .routes()
        .await
        .iter()
        .filter(|route| *route == &format!("GET {RULES}"))
        .count()
}

#[tokio::test]
async fn rules_marked_returns_the_one_marked_rule() {
    let stand = listing_stand(
        200,
        serde_json::json!([unmarked("a", "plain"), marked("b"), unmarked("c", "")]),
    )
    .await;
    let found = rules_marked(&stand.session(), &Listings::default(), MARK_UUID).await;
    assert_eq!(found.unwrap(), ["b"]);
}

#[tokio::test]
async fn rules_marked_returns_two_in_listing_order() {
    let stand = listing_stand(
        200,
        serde_json::json!([marked("z"), unmarked("a", "plain"), marked("m")]),
    )
    .await;
    let found = rules_marked(&stand.session(), &Listings::default(), MARK_UUID).await;
    assert_eq!(found.unwrap(), ["z", "m"]);
}

#[tokio::test]
async fn rules_marked_returns_nothing_for_an_empty_tenant_or_no_marker() {
    for body in [
        serde_json::json!([]),
        serde_json::json!([unmarked("a", "plain")]),
    ] {
        let stand = listing_stand(200, body).await;
        let found = rules_marked(&stand.session(), &Listings::default(), MARK_UUID).await;
        assert_eq!(found.unwrap(), Vec::<String>::new());
    }
}

#[tokio::test]
async fn rules_marked_ignores_a_uuid_met_only_as_a_substring() {
    let stand = listing_stand(
        200,
        serde_json::json!([
            unmarked("a", &format!("opentide: {MARK_UUID}-extra")),
            unmarked("b", &format!("see opentide: {MARK_UUID}")),
            unmarked("c", &format!("opentide: {MARK_UUID}0")),
            unmarked("d", &format!("copied from {MARK_UUID}")),
            marked("e"),
        ]),
    )
    .await;
    let found = rules_marked(&stand.session(), &Listings::default(), MARK_UUID).await;
    assert_eq!(found.unwrap(), ["e"]);
}

#[tokio::test]
async fn rules_marked_lists_the_tenant_once_for_two_lookups() {
    let stand = listing_stand(200, serde_json::json!([marked("b")])).await;
    let session = stand.session();
    let listings = Listings::default();
    let other = "11111111-2222-3333-4444-555555555555";
    assert_eq!(
        rules_marked(&session, &listings, MARK_UUID).await.unwrap(),
        ["b"]
    );
    assert_eq!(
        rules_marked(&session, &listings, other).await.unwrap(),
        Vec::<String>::new()
    );
    assert_eq!(listing_gets(&stand).await, 1);
    // A run's second session on the same tenant shares the listing too.
    assert_eq!(
        rules_marked(&stand.session(), &listings, MARK_UUID)
            .await
            .unwrap(),
        ["b"]
    );
    assert_eq!(listing_gets(&stand).await, 1);
    // The listing is the unfiltered one.
    let requests = stand.requests().await;
    let listing = requests
        .iter()
        .find(|request| request.method.as_str() == "GET")
        .unwrap();
    assert_eq!(listing.url.query(), None);
}

#[tokio::test]
async fn a_listing_answered_500_is_the_error_and_is_not_kept() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(500).set_body_string("boom"),
        )
        .await;
    let session = stand.session();
    let listings = Listings::default();
    let failed = rules_marked(&session, &listings, MARK_UUID).await;
    assert_eq!(listing_refused(failed).0, 500);
    let after_first = listing_gets(&stand).await;
    assert!(after_first >= 1);
    let failed = rules_marked(&session, &listings, MARK_UUID).await;
    assert_eq!(listing_refused(failed).0, 500);
    assert!(
        listing_gets(&stand).await > after_first,
        "the failure was not kept: the next lookup lists again"
    );
}

#[tokio::test]
async fn a_failed_listing_is_retried_and_then_kept_once_it_succeeds() {
    let stand = Stand::start().await;
    stand.token().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(400).set_body_string("no"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([marked("b")])),
        )
        .await;
    let session = stand.session();
    let listings = Listings::default();
    let failed = rules_marked(&session, &listings, MARK_UUID).await;
    assert_eq!(listing_refused(failed).0, 400);
    assert_eq!(
        rules_marked(&session, &listings, MARK_UUID).await.unwrap(),
        ["b"]
    );
    assert_eq!(
        rules_marked(&session, &listings, MARK_UUID).await.unwrap(),
        ["b"]
    );
    assert_eq!(listing_gets(&stand).await, 2);
}

#[tokio::test]
async fn a_listing_that_is_not_a_list_of_rules_is_an_error() {
    for (body, reason) in [
        (serde_json::json!({"unexpected": []}), "not a list of rules"),
        (serde_json::json!("rules"), "not a list of rules"),
        (
            serde_json::json!([marked("b"), "not a rule"]),
            "not an object with an id",
        ),
        (
            serde_json::json!([{"name": "no id", "description": format!("opentide: {MARK_UUID}")}]),
            "not an object with an id",
        ),
    ] {
        let stand = listing_stand(200, body.clone()).await;
        let found = rules_marked(&stand.session(), &Listings::default(), MARK_UUID).await;
        let (status, detail) = listing_refused(found);
        assert_eq!(status, 200, "{body}");
        assert!(detail.contains(reason), "{body}: {detail}");
    }
}

#[tokio::test]
async fn a_listing_with_rules_and_no_description_fails_the_lookup() {
    let stand = listing_stand(
        200,
        serde_json::json!([{"id": "a", "name": "a"}, {"id": "b", "description": null}]),
    )
    .await;
    let found = rules_marked(&stand.session(), &Listings::default(), MARK_UUID).await;
    let (_, detail) = listing_refused(found);
    assert!(detail.contains("carries no rule description"), "{detail}");
}

#[tokio::test]
async fn a_listing_where_only_some_rules_have_a_description_is_read() {
    let stand = listing_stand(
        200,
        serde_json::json!([{"id": "a", "name": "a"}, marked("b"), {"id": "c", "description": null}]),
    )
    .await;
    let found = rules_marked(&stand.session(), &Listings::default(), MARK_UUID).await;
    assert_eq!(found.unwrap(), ["b"]);
}

#[test]
fn the_lookup_codes_are_the_spec_s() {
    assert_eq!(exabeam::RULE_ADOPTED, "exabeam_rule_adopted");
    assert_eq!(exabeam::RULE_DUPLICATED, "exabeam_rule_duplicated");
    assert_eq!(exabeam::RULE_LOOKUP_FAILED, "exabeam_rule_lookup_failed");
}

// ---------------------------------------------------------------------------
// Adoption by the `opentide:` marker (RFC 0041, exabeam-1.0 1.3, #4228).
// ---------------------------------------------------------------------------

/// The golden rule's uuid, which its description's last line carries.
const RULE_UUID: &str = "00000000-0000-4000-8003-000000000071";
const ADOPTED_ID: &str = "7a1b2c3d-0000-4000-8000-00000000000a";
const OTHER_ID: &str = "7a1b2c3d-0000-4000-8000-00000000000b";

/// A listed rule carrying the golden rule's marker.
fn held(id: &str) -> serde_json::Value {
    serde_json::json!({
        "id": id, "name": format!("rule {id}"),
        "description": format!("Text.\nopentide: {RULE_UUID}")
    })
}

fn plain(id: &str, name: &str) -> serde_json::Value {
    serde_json::json!({"id": id, "name": name, "description": "no marker"})
}

fn adopting(operation: Operation) -> DeployRequest {
    let body = match operation {
        Operation::Delete => Vec::new(),
        Operation::Disable => serde_json::to_vec(&as_json(&golden(
            "rule-exabeam-threshold-1.0.disable.api.json",
        )))
        .unwrap(),
        _ => serde_json::to_vec(&as_json(&golden(
            "rule-exabeam-threshold-1.0.create.api.json",
        )))
        .unwrap(),
    };
    DeployRequest::new(RULE_UUID, operation, body).adopting()
}

fn event_names(done: &opentide_connectors::connector::DeployOutcome) -> Vec<&str> {
    done.events
        .iter()
        .map(|event| event.name.as_str())
        .collect()
}

fn event_field<'a>(event: &'a DeployEvent, key: &str) -> Option<&'a str> {
    event
        .fields
        .iter()
        .find(|(held, _)| held == key)
        .map(|(_, value)| value.as_str())
}

impl Stand {
    /// The tenant's unfiltered listing answers `body`; the name check
    /// (`nameContains`) answers an empty list.
    async fn listing(&self, body: serde_json::Value) {
        self.listing_answer(ResponseTemplate::new(200).set_body_json(body))
            .await;
    }

    async fn listing_answer(&self, answer: ResponseTemplate) {
        self.token().await;
        // Mounted first, so it answers the name check, which the unfiltered
        // listing's mock would answer otherwise.
        Mock::given(method("GET"))
            .and(path(RULES))
            .and(wiremock::matchers::query_param_contains("nameContains", ""))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!([])))
            .mount(&self.server)
            .await;
        self.on("GET", RULES, answer).await;
    }

    /// The unfiltered listings asked for.
    async fn listings_asked(&self) -> usize {
        self.requests()
            .await
            .iter()
            .filter(|request| request.method.as_str() == "GET" && request.url.query().is_none())
            .count()
    }

    async fn writes(&self) -> Vec<String> {
        self.routes()
            .await
            .into_iter()
            .filter(|route| !route.starts_with("GET ") && !route.contains("/auth/"))
            .collect()
    }

    fn platform(&self) -> Exabeam {
        Exabeam::with_pacer(Arc::clone(&self.pacer))
    }
}

#[tokio::test]
async fn a_rule_with_no_marker_on_the_tenant_is_created_with_its_marker() {
    let stand = Stand::start().await;
    stand
        .listing(serde_json::json!([
            plain("a", "other"),
            held_by("x", "elsewhere")
        ]))
        .await;
    stand.on("POST", RULES, created()).await;
    let done = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(event_names(&done), ["exabeam_rule_created"]);
    assert!(done.warnings.is_empty());
    // The listing, the name check, then the create, which sends the marker.
    assert_eq!(
        stand.routes().await[1..],
        [
            format!("GET {RULES}"),
            format!("GET {RULES}"),
            format!("POST {RULES}")
        ]
    );
    let sent = stand.sent(3).await;
    assert!(
        sent["description"]
            .as_str()
            .unwrap()
            .ends_with(&format!("\nopentide: {RULE_UUID}")),
        "{sent}"
    );
}

/// A listed rule whose marker is another rule's.
fn held_by(id: &str, uuid: &str) -> serde_json::Value {
    serde_json::json!({"id": id, "name": id, "description": format!("opentide: {uuid}")})
}

#[tokio::test]
async fn one_rule_holding_the_marker_is_adopted_updated_by_id_and_recorded() {
    let stand = Stand::start().await;
    // Its name is the golden's: adoption makes no name check.
    stand
        .listing(serde_json::json!([
            plain("a", "other"),
            {"id": ADOPTED_ID, "name": NAME,
             "description": format!("Text.\nopentide: {RULE_UUID}\n")},
        ]))
        .await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": ADOPTED_ID})),
        )
        .await;
    let done = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ADOPTED_ID));
    assert_eq!(
        event_names(&done),
        ["exabeam_rule_adopted", "exabeam_rule_updated"]
    );
    assert_eq!(event_field(&done.events[0], "rule_id"), Some(ADOPTED_ID));
    assert_eq!(event_field(&done.events[1], "rule_id"), Some(ADOPTED_ID));
    assert_eq!(
        stand.routes().await[1..],
        [format!("GET {RULES}"), format!("PUT {RULES}/{ADOPTED_ID}")]
    );
    assert_eq!(
        stand.sent(2).await,
        as_json(&golden("rule-exabeam-threshold-1.0.create.api.json"))
    );
}

/// #4305: a rule deleted while another rule's lookup lists the tenant is in
/// that listing's answer, and is not found by its marker afterwards.
#[tokio::test]
async fn a_rule_deleted_while_the_tenant_is_listed_is_not_found_after() {
    let stand = Stand::start().await;
    let listing = ResponseTemplate::new(200)
        .set_body_json(serde_json::json!([held(ADOPTED_ID)]))
        .set_delay(Duration::from_millis(500));
    stand.listing_answer(listing).await;
    let route = format!("{RULES}/{ADOPTED_ID}");
    stand.on("DELETE", &route, ResponseTemplate::new(204)).await;
    let platform = stand.platform();
    let other = delete_by_marker("00000000-0000-4000-8099-0000000000ff");
    let recorded = DeployRequest::new(ADOPTED_ID, Operation::Delete, Vec::new());
    let (lookup, deleted) = tokio::join!(platform.deploy(stand.cx(), &other), async {
        while stand.listings_asked().await == 0 {
            tokio::task::yield_now().await;
        }
        platform.deploy(stand.cx(), &recorded).await
    });
    assert_eq!(lookup.unwrap_err().failure.code, "external_id_missing");
    deleted.unwrap();
    let again = platform
        .deploy(stand.cx(), &delete_by_marker(RULE_UUID))
        .await
        .unwrap_err();
    assert_eq!(again.failure.code, "external_id_missing");
    assert_eq!(stand.listings_asked().await, 1);
    assert_eq!(stand.writes().await, [format!("DELETE {route}")]);
}

#[tokio::test]
async fn several_rules_holding_the_marker_fail_the_rule_and_write_nothing() {
    let stand = Stand::start().await;
    stand
        .listing(serde_json::json!([
            held(OTHER_ID),
            plain("a", "x"),
            held(ADOPTED_ID)
        ]))
        .await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "exabeam_rule_duplicated");
    assert_eq!(
        error.failure.field("ids"),
        Some(format!("{OTHER_ID},{ADOPTED_ID}").as_str())
    );
    assert!(error.failure.message.contains(OTHER_ID));
    assert!(error.failure.message.contains(ADOPTED_ID));
    assert!(stand.writes().await.is_empty());
}

#[tokio::test]
async fn a_listing_that_cannot_be_read_fails_the_rule_and_creates_nothing() {
    for (case, answer) in [
        (
            "500",
            ResponseTemplate::new(500).set_body_json(serde_json::json!({"message": "boom"})),
        ),
        (
            "not a list",
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"data": []})),
        ),
        (
            "not rules",
            ResponseTemplate::new(200).set_body_json(serde_json::json!(["x"])),
        ),
        (
            "no description anywhere",
            ResponseTemplate::new(200).set_body_json(serde_json::json!([
                {"id": "a", "name": "a"}, {"id": "b", "name": "b", "description": null}
            ])),
        ),
        (
            "a paging member",
            ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"rules": [held(ADOPTED_ID)], "nextPageToken": "t"}),
            ),
        ),
        (
            "a total that is not the items",
            ResponseTemplate::new(200)
                .set_body_json(serde_json::json!({"items": [held(ADOPTED_ID)], "total": 2})),
        ),
    ] {
        let stand = Stand::start().await;
        stand.listing_answer(answer).await;
        let error = stand
            .platform()
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{case}");
        assert_eq!(error.failure.code, "exabeam_rule_lookup_failed", "{case}");
        assert_eq!(error.failure.field("tenant"), Some("exabeam-eu"), "{case}");
        assert!(
            error.failure.message.contains(RULE_UUID),
            "{case}: {}",
            error.failure.message
        );
        assert!(stand.writes().await.is_empty(), "{case}");
        // No name check either: the rule is not looked up any other way.
        assert_eq!(
            stand
                .routes()
                .await
                .iter()
                .filter(|route| *route == &format!("GET {RULES}"))
                .count(),
            1,
            "{case}"
        );
    }
}

#[tokio::test]
async fn a_refused_listing_stops_the_tenant() {
    let stand = Stand::start().await;
    stand
        .listing_answer(ResponseTemplate::new(403).set_body_string("no"))
        .await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, exabeam::UNAUTHORIZED);
    assert!(stand.writes().await.is_empty());
}

#[tokio::test]
async fn a_marker_that_is_not_the_last_line_in_exact_case_and_whole_is_not_adopted() {
    // A uuid with letters, so that its upper case differs.
    let uuid = "abcdef01-0000-4000-8003-00000000005a";
    for (case, description) in [
        ("a middle line", format!("opentide: {uuid}\nmore text")),
        (
            "upper case",
            format!("Text.\nopentide: {}", uuid.to_uppercase()),
        ),
        ("a longer uuid", format!("Text.\nopentide: {uuid}0")),
        ("a mention", format!("see opentide: {uuid}")),
        ("the uuid alone", uuid.to_owned()),
    ] {
        let stand = Stand::start().await;
        stand
            .listing(serde_json::json!([
                {"id": ADOPTED_ID, "name": "x", "description": description}
            ]))
            .await;
        stand.on("POST", RULES, created()).await;
        let mut request = adopting(Operation::Create);
        request.rule_id = uuid.to_owned();
        let done = stand.platform().deploy(stand.cx(), &request).await.unwrap();
        assert_eq!(event_names(&done), ["exabeam_rule_created"], "{case}");
        assert_eq!(stand.writes().await, [format!("POST {RULES}")], "{case}");
    }
    // The same marker, as the rule's own, is adopted.
    let stand = Stand::start().await;
    stand
        .listing(serde_json::json!([
            {"id": ADOPTED_ID, "name": "x", "description": format!("Text.\nopentide: {uuid}")}
        ]))
        .await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": ADOPTED_ID})),
        )
        .await;
    let mut request = adopting(Operation::Create);
    request.rule_id = uuid.to_owned();
    let done = stand.platform().deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ADOPTED_ID));
}

#[tokio::test]
async fn a_rule_with_the_name_and_no_marker_is_a_name_conflict_not_an_adoption() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([plain(OTHER_ID, NAME)])),
        )
        .await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "exabeam_name_conflict");
    assert_eq!(error.failure.field("existing_id"), Some(OTHER_ID));
    assert!(stand.writes().await.is_empty());
}

#[tokio::test]
async fn one_listing_serves_every_rule_of_a_tenant() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": ADOPTED_ID})),
        )
        .await;
    stand.on("POST", RULES, created()).await;
    let platform = stand.platform();
    let first = platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(ADOPTED_ID));
    // Another rule, whose marker the listing does not hold: created.
    let mut other = adopting(Operation::Create);
    other.rule_id = "00000000-0000-4000-8003-0000000000ff".to_owned();
    let second = platform.deploy(stand.cx(), &other).await.unwrap();
    assert_eq!(second.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(stand.listings_asked().await, 1);
}

#[tokio::test]
async fn a_failed_listing_is_not_kept_for_the_next_rule() {
    let stand = Stand::start().await;
    stand.token().await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(500).set_body_string("boom"))
        .up_to_n_times(1)
        .mount(&stand.server)
        .await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([held(ADOPTED_ID)])),
        )
        .await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": ADOPTED_ID})),
        )
        .await;
    let platform = stand.platform();
    let request = adopting(Operation::Create);
    let failed = platform.deploy(stand.cx(), &request).await.unwrap_err();
    assert_eq!(failed.failure.code, "exabeam_rule_lookup_failed");
    let done = platform.deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ADOPTED_ID));
    assert_eq!(stand.listings_asked().await, 2);
}

#[tokio::test]
async fn a_recorded_id_is_updated_without_any_listing() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": FIRST_ID})),
        )
        .await;
    let body = serde_json::to_vec(&as_json(&golden(
        "rule-exabeam-threshold-1.0.update.api.json",
    )))
    .unwrap();
    let request = DeployRequest::new(FIRST_ID, Operation::Update, body);
    let done = stand.platform().deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(event_names(&done), ["exabeam_rule_updated"]);
    assert_eq!(
        stand.routes().await[1..],
        [format!("PUT {RULES}/{FIRST_ID}")]
    );
}

#[tokio::test]
async fn an_adopted_rule_is_disabled_by_its_id_and_its_id_recorded() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": ADOPTED_ID})),
        )
        .await;
    let done = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Disable))
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ADOPTED_ID));
    assert_eq!(
        event_names(&done),
        ["exabeam_rule_adopted", "exabeam_rule_disabled"]
    );
    assert_eq!(
        stand.sent(2).await,
        as_json(&golden("rule-exabeam-threshold-1.0.disable.api.json"))
    );
}

#[tokio::test]
async fn an_adopted_rule_is_deleted_by_its_id_and_nothing_is_recorded() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand
        .on(
            "DELETE",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(204),
        )
        .await;
    let done = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Delete))
        .await
        .unwrap();
    assert_eq!(done.remote_id, None);
    assert_eq!(
        event_names(&done),
        ["exabeam_rule_adopted", "exabeam_rule_deleted"]
    );
    assert_eq!(event_field(&done.events[1], "rule_id"), Some(ADOPTED_ID));
    assert_eq!(
        stand.writes().await,
        [format!("DELETE {RULES}/{ADOPTED_ID}")]
    );
}

#[tokio::test]
async fn a_disable_or_delete_that_finds_no_marker_is_external_id_missing() {
    for operation in [Operation::Disable, Operation::Delete] {
        let stand = Stand::start().await;
        stand
            .listing(serde_json::json!([
                plain("a", "x"),
                held_by("b", "other-uuid")
            ]))
            .await;
        let error = stand
            .platform()
            .deploy(stand.cx(), &adopting(operation))
            .await
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{operation:?}");
        assert_eq!(error.failure.code, "external_id_missing", "{operation:?}");
        assert!(stand.writes().await.is_empty(), "{operation:?}");
    }
}

#[tokio::test]
async fn an_adopted_rule_the_tenant_refuses_keeps_its_id_and_the_adoption_event() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(400).set_body_json(serde_json::json!({
                "errors": [{"code": "INVALID", "message": "bad"}]
            })),
        )
        .await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "exabeam_request_rejected");
    let partial = error.partial.unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some(ADOPTED_ID));
    assert_eq!(event_names(&partial), ["exabeam_rule_adopted"]);
}

/// The recorded rule's `PUT` answers `404`: a request that updates it by its
/// id, with the body of the golden create.
fn recorded_update() -> DeployRequest {
    DeployRequest::new(
        FIRST_ID,
        Operation::Update,
        serde_json::to_vec(&as_json(&golden(
            "rule-exabeam-threshold-1.0.create.api.json",
        )))
        .unwrap(),
    )
    // `opentide deploy` names the rule's marker beside its recorded id.
    .marked(RULE_UUID, Vec::new())
}

impl Stand {
    async fn gone(&self, id: &str) {
        self.on("PUT", &format!("{RULES}/{id}"), ResponseTemplate::new(404))
            .await;
    }
}

#[tokio::test]
async fn a_recorded_rule_that_is_gone_adopts_the_one_holding_its_marker() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand.gone(FIRST_ID).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{ADOPTED_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": ADOPTED_ID})),
        )
        .await;
    let done = stand
        .platform()
        .deploy(stand.cx(), &recorded_update())
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(ADOPTED_ID));
    // The adoption is an event the CLI logs, never a warning.
    assert_eq!(
        event_names(&done),
        ["exabeam_rule_adopted", "exabeam_rule_updated"]
    );
    assert_eq!(event_field(&done.events[0], "rule_id"), Some(ADOPTED_ID));
    assert_eq!(event_field(&done.events[1], "rule_id"), Some(ADOPTED_ID));
    assert!(done.warnings.is_empty(), "{:?}", done.warnings);
    assert_eq!(
        stand.writes().await,
        [
            format!("PUT {RULES}/{FIRST_ID}"),
            format!("PUT {RULES}/{ADOPTED_ID}")
        ]
    );
}

/// #4507: Exabeam answers 404 for the recorded rule and still lists it, marked
/// or not: it is not known to be gone, so nothing more is written beside it
/// and its id is kept.
#[tokio::test]
async fn a_recorded_rule_answered_404_that_is_still_listed_fails_the_lookup() {
    for listed in [held(FIRST_ID), plain(FIRST_ID, "by hand")] {
        let stand = Stand::start().await;
        stand
            .listing(serde_json::json!([listed, held(ADOPTED_ID)]))
            .await;
        stand.gone(FIRST_ID).await;
        let error = stand
            .platform()
            .deploy(stand.cx(), &recorded_update())
            .await
            .unwrap_err();
        assert_eq!(error.failure.code, "exabeam_rule_lookup_failed");
        assert_eq!(error.failure.field("rule_id"), Some(FIRST_ID));
        assert!(error.partial.is_none());
        assert_eq!(stand.writes().await, [format!("PUT {RULES}/{FIRST_ID}")]);
    }
}

#[tokio::test]
async fn a_recorded_rule_listed_in_another_case_is_still_listed() {
    let stand = Stand::start().await;
    let id = "7a1e2b3c-0000-4000-8000-00000000000f";
    stand
        .listing(serde_json::json!([plain(&id.to_uppercase(), "by hand")]))
        .await;
    stand.gone(id).await;
    stand.on("POST", RULES, created()).await;
    let mut request = recorded_update();
    request.rule_id = id.to_owned();
    let answer = stand.platform().deploy(stand.cx(), &request).await;
    assert_eq!(
        stand.writes().await,
        [format!("PUT {RULES}/{id}")],
        "{answer:?}"
    );
}

#[tokio::test]
async fn a_recorded_rule_that_is_gone_and_unmarked_elsewhere_is_created_again() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([plain("a", "x")])).await;
    stand.gone(FIRST_ID).await;
    stand.on("POST", RULES, created()).await;
    let done = stand
        .platform()
        .deploy(stand.cx(), &recorded_update())
        .await
        .unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(event_names(&done), ["exabeam_rule_created"]);
    let codes: Vec<&str> = done.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["exabeam_rule_recreated"]);
    assert!(done.warnings[0].raised);
    assert_eq!(
        stand.writes().await,
        [format!("PUT {RULES}/{FIRST_ID}"), format!("POST {RULES}")]
    );
}

#[tokio::test]
async fn a_recorded_rule_that_is_gone_keeps_the_name_check_for_its_create() {
    let stand = Stand::start().await;
    stand.token().await;
    stand
        .on(
            "GET",
            RULES,
            ResponseTemplate::new(200).set_body_json(serde_json::json!([plain("a", NAME)])),
        )
        .await;
    stand.gone(FIRST_ID).await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &recorded_update())
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "exabeam_name_conflict");
    assert_eq!(stand.writes().await, [format!("PUT {RULES}/{FIRST_ID}")]);
}

#[tokio::test]
async fn a_recorded_rule_that_is_gone_with_several_marked_fails_duplicated() {
    let stand = Stand::start().await;
    stand
        .listing(serde_json::json!([held(OTHER_ID), held(ADOPTED_ID)]))
        .await;
    stand.gone(FIRST_ID).await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &recorded_update())
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "exabeam_rule_duplicated");
    assert_eq!(
        error.failure.field("ids"),
        Some(format!("{OTHER_ID},{ADOPTED_ID}").as_str())
    );
    assert_eq!(stand.writes().await, [format!("PUT {RULES}/{FIRST_ID}")]);
}

#[tokio::test]
async fn a_recorded_rule_that_is_gone_with_a_failed_lookup_is_not_created_again() {
    let stand = Stand::start().await;
    stand
        .listing_answer(ResponseTemplate::new(500).set_body_string("boom"))
        .await;
    stand.gone(FIRST_ID).await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &recorded_update())
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "exabeam_rule_lookup_failed");
    assert_eq!(stand.writes().await, [format!("PUT {RULES}/{FIRST_ID}")]);
}

#[tokio::test]
async fn a_recorded_rule_gone_whose_adopted_copy_is_gone_too_is_not_created() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand.gone(FIRST_ID).await;
    stand.gone(ADOPTED_ID).await;
    stand.on("POST", RULES, created()).await;
    let error = stand
        .platform()
        .deploy(stand.cx(), &recorded_update())
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "exabeam_rule_lookup_failed");
    assert_eq!(
        error
            .failure
            .fields
            .iter()
            .find(|(key, _)| key == "rule_id")
            .map(|(_, value)| value.as_str()),
        Some(ADOPTED_ID)
    );
    assert_eq!(
        stand.writes().await,
        [
            format!("PUT {RULES}/{FIRST_ID}"),
            format!("PUT {RULES}/{ADOPTED_ID}")
        ]
    );
}

#[tokio::test]
async fn a_recorded_rule_gone_under_a_refusal_is_not_looked_up() {
    let stand = Stand::start().await;
    stand.token().await;
    stand.gone(FIRST_ID).await;
    let mut request = recorded_update();
    request.recreate_refusal = Some(opentide_connectors::connector::DeployFailure::new(
        "deployment_state_ignored",
        "state is ignored",
    ));
    let error = stand
        .platform()
        .deploy(stand.cx(), &request)
        .await
        .unwrap_err();
    assert_eq!(error.failure.code, "deployment_state_ignored");
    // Nothing to keep: the id is of a rule the tenant no longer has.
    assert!(error.partial.is_none(), "{:?}", error.partial);
    assert_eq!(stand.routes().await.len(), 2);
}

/// An SDK request that names no uuid keeps the by-id answer on a rule gone:
/// an update creates it again with no unfiltered lookup, and a disable
/// forgets the id (`exabeam_rule_missing`).
#[tokio::test]
async fn an_unmarked_request_whose_rule_is_gone_keeps_the_by_id_answer() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    stand.on("POST", RULES, created()).await;
    let request = DeployRequest::new(
        FIRST_ID,
        Operation::Update,
        serde_json::to_vec(&as_json(&golden(
            "rule-exabeam-threshold-1.0.create.api.json",
        )))
        .unwrap(),
    );
    let done = stand.platform().deploy(stand.cx(), &request).await.unwrap();
    assert_eq!(done.remote_id.as_deref(), Some(FIRST_ID));
    let codes: Vec<&str> = done.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["exabeam_rule_recreated"]);
    assert_eq!(event_names(&done), ["exabeam_rule_created"]);
    // Only the create's name check lists: no lookup by marker.
    let unfiltered = stand
        .requests()
        .await
        .iter()
        .filter(|request| request.method.as_str() == "GET" && request.url.query().is_none())
        .count();
    assert_eq!(unfiltered, 0);

    let stand = Stand::start().await;
    stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    let request = DeployRequest::new(
        FIRST_ID,
        Operation::Disable,
        serde_json::to_vec(&as_json(&golden(
            "rule-exabeam-threshold-1.0.disable.api.json",
        )))
        .unwrap(),
    );
    let error = stand.platform().deploy(stand.cx(), &request).await;
    // The listing holds a rule, but not the recorded id: it is gone.
    let done = error.unwrap();
    let codes: Vec<&str> = done.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["exabeam_rule_missing"]);
    assert_eq!(done.remote_id, None);
    assert_eq!(stand.writes().await, [format!("PUT {RULES}/{FIRST_ID}")]);
}

/// A marked rule to disable or delete that is gone, whose marker a copy
/// carries (row 3b): the copy is disabled or deleted in its place, and a
/// disable records its id. The deletion deleted something: it is not gone.
#[tokio::test]
async fn a_marked_rule_gone_under_a_disable_or_delete_acts_on_the_marked_copy() {
    for operation in [Operation::Disable, Operation::Delete] {
        let stand = Stand::start().await;
        stand.listing(serde_json::json!([held(ADOPTED_ID)])).await;
        let (verb, answer) = if operation == Operation::Delete {
            ("DELETE", ResponseTemplate::new(204))
        } else {
            (
                "PUT",
                ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": ADOPTED_ID})),
            )
        };
        stand
            .on(
                verb,
                &format!("{RULES}/{FIRST_ID}"),
                ResponseTemplate::new(404),
            )
            .await;
        stand
            .on(verb, &format!("{RULES}/{ADOPTED_ID}"), answer)
            .await;
        let body = if operation == Operation::Delete {
            Vec::new()
        } else {
            serde_json::to_vec(&as_json(&golden(
                "rule-exabeam-threshold-1.0.disable.api.json",
            )))
            .unwrap()
        };
        let request = DeployRequest::new(FIRST_ID, operation, body).marked(RULE_UUID, Vec::new());
        let done = stand.platform().deploy(stand.cx(), &request).await.unwrap();
        let (event, kept) = if operation == Operation::Delete {
            ("exabeam_rule_deleted", None)
        } else {
            ("exabeam_rule_disabled", Some(ADOPTED_ID))
        };
        // The copy was acted on: a delete says no `rule_gone` (#4345).
        assert_eq!(
            event_names(&done),
            ["exabeam_rule_adopted", event],
            "{operation:?}"
        );
        assert_eq!(done.remote_id.as_deref(), kept, "{operation:?}");
        assert!(done.warnings.is_empty(), "{operation:?}");
        assert_eq!(
            stand.writes().await,
            [
                format!("{verb} {RULES}/{FIRST_ID}"),
                format!("{verb} {RULES}/{ADOPTED_ID}")
            ],
            "{operation:?}"
        );
    }
}

/// A marked rule gone under a disable or a delete, and no copy carries its
/// marker: the disable is `external_id_missing`, the delete is done and
/// deleted nothing.
#[tokio::test]
async fn a_marked_rule_gone_with_no_copy_is_missing_to_disable_and_gone_to_delete() {
    for operation in [Operation::Disable, Operation::Delete] {
        let verb = if operation == Operation::Delete {
            "DELETE"
        } else {
            "PUT"
        };
        let stand = Stand::start().await;
        stand.listing(serde_json::json!([plain("a", "x")])).await;
        stand
            .on(
                verb,
                &format!("{RULES}/{FIRST_ID}"),
                ResponseTemplate::new(404),
            )
            .await;
        let request = DeployRequest::new(
            FIRST_ID,
            operation,
            serde_json::to_vec(&as_json(&golden(
                "rule-exabeam-threshold-1.0.disable.api.json",
            )))
            .unwrap(),
        )
        .marked(RULE_UUID, Vec::new());
        let result = stand.platform().deploy(stand.cx(), &request).await;
        if operation == Operation::Delete {
            assert!(result.unwrap().gone());
        } else {
            assert_eq!(result.unwrap_err().failure.code, "external_id_missing");
        }
        assert_eq!(stand.writes().await, [format!("{verb} {RULES}/{FIRST_ID}")]);
    }
}

/// Two adopting deploys of one rule on one platform: the second finds the
/// rule the first created in the run's listing, and creates no second copy.
/// `begin`, a new run, forgets the listing: the next lookup lists again.
#[tokio::test]
async fn a_rule_created_by_an_adoption_is_found_by_the_next_and_begin_lists_again() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([plain("a", "x")])).await;
    stand.on("POST", RULES, created()).await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": FIRST_ID})),
        )
        .await;
    let platform = stand.platform();
    let first = platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(FIRST_ID));
    let second = platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(second.remote_id.as_deref(), Some(FIRST_ID));
    assert_eq!(event_names(&second)[0], "exabeam_rule_adopted");
    assert_eq!(
        stand
            .writes()
            .await
            .iter()
            .filter(|route| route.starts_with("POST "))
            .count(),
        1
    );
    let unfiltered = |requests: Vec<Request>| {
        requests
            .iter()
            .filter(|request| request.method.as_str() == "GET" && request.url.query().is_none())
            .count()
    };
    assert_eq!(unfiltered(stand.requests().await), 1);
    platform.begin(stand.cx()).await.unwrap();
    // The tenant now lists no copy: the lookup reads it again and creates.
    platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(unfiltered(stand.requests().await), 2);
}

/// The creates a stand-in received.
async fn posts(stand: &Stand) -> usize {
    stand
        .writes()
        .await
        .iter()
        .filter(|route| route.starts_with("POST "))
        .count()
}

/// A rule this run created and then deleted by its id is taken out of the
/// run's listing: a later adopting create makes a new rule rather than adopt
/// the deleted one.
#[tokio::test]
async fn a_rule_deleted_by_its_id_is_not_adopted_later_in_the_run() {
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([plain("a", "x")])).await;
    stand.on("POST", RULES, created()).await;
    stand
        .on(
            "DELETE",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(204),
        )
        .await;
    let platform = stand.platform();
    let first = platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(FIRST_ID));
    let delete =
        DeployRequest::new(FIRST_ID, Operation::Delete, Vec::new()).marked(RULE_UUID, Vec::new());
    platform.deploy(stand.cx(), &delete).await.unwrap();
    let third = platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(event_names(&third), ["exabeam_rule_created"]);
    assert_eq!(posts(&stand).await, 2);
}

/// A rule this run created, then found gone by an update, is taken out of
/// the run's listing: the update creates the rule again, and a later lookup
/// of its marker finds that one alone, not the gone one beside it (which
/// would read as two copies).
#[tokio::test]
async fn a_rule_found_gone_is_not_adopted_by_a_later_lookup() {
    const NEXT_ID: &str = "7a1e2b3c-0000-4000-8000-000000000002";
    let stand = Stand::start().await;
    stand.listing(serde_json::json!([plain("a", "x")])).await;
    for (at, id) in [FIRST_ID, NEXT_ID].into_iter().enumerate() {
        Mock::given(method("POST"))
            .and(path(RULES))
            .respond_with(
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"id": id, "name": NAME})),
            )
            .up_to_n_times(1)
            .with_priority(u8::try_from(at + 1).unwrap())
            .mount(&stand.server)
            .await;
    }
    stand
        .on(
            "PUT",
            &format!("{RULES}/{FIRST_ID}"),
            ResponseTemplate::new(404),
        )
        .await;
    stand
        .on(
            "PUT",
            &format!("{RULES}/{NEXT_ID}"),
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"id": NEXT_ID})),
        )
        .await;
    let platform = stand.platform();
    platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    let body = serde_json::to_vec(&as_json(&golden(
        "rule-exabeam-threshold-1.0.create.api.json",
    )))
    .unwrap();
    let update =
        DeployRequest::new(FIRST_ID, Operation::Update, body).marked(RULE_UUID, Vec::new());
    let updated = platform.deploy(stand.cx(), &update).await.unwrap();
    assert_eq!(updated.remote_id.as_deref(), Some(NEXT_ID));
    let third = platform
        .deploy(stand.cx(), &adopting(Operation::Create))
        .await
        .unwrap();
    assert_eq!(third.remote_id.as_deref(), Some(NEXT_ID));
    assert_eq!(event_names(&third)[0], "exabeam_rule_adopted");
    assert_eq!(posts(&stand).await, 2);
}

// ---------------------------------------------------------------------------
// A closed pull request's staging copy (exabeam-1.0, Retiring a closed pull
// request).
// ---------------------------------------------------------------------------

const TOKEN_ROUTE: &str = "POST /auth/v1/token";

fn read_route(id: &str) -> String {
    format!("GET {RULES}/{id}")
}

fn delete_route(id: &str) -> String {
    format!("DELETE {RULES}/{id}")
}

fn list_route() -> String {
    format!("GET {RULES}")
}

/// The copy `ADOPTED_ID` of the rule `MARK_UUID`, whose marker it must carry.
fn staged() -> StagedDelete {
    StagedDelete::new(ADOPTED_ID, MARK_UUID)
}

/// The rule `ADOPTED_ID` as its read answers it, with *description*.
fn read_as(description: &str) -> serde_json::Value {
    serde_json::json!({"id": ADOPTED_ID, "name": "Staged rule", "description": description})
}

fn marked_read() -> serde_json::Value {
    read_as(&format!("Finds X.\n\nopentide: {MARK_UUID}"))
}

fn answers(status: u16, body: &serde_json::Value) -> ResponseTemplate {
    ResponseTemplate::new(status).set_body_json(body)
}

impl Stand {
    /// A tenant whose token is answered and whose read of `ADOPTED_ID`
    /// answers *read*.
    async fn reading(read: ResponseTemplate) -> Self {
        let stand = Self::start().await;
        stand.token().await;
        stand
            .on("GET", &format!("{RULES}/{ADOPTED_ID}"), read)
            .await;
        stand
    }

    async fn deleting(&self, answer: ResponseTemplate) {
        self.on("DELETE", &format!("{RULES}/{ADOPTED_ID}"), answer)
            .await;
    }

    async fn retire(&self, request: &StagedDelete) -> Result<Retired, DeployError> {
        self.platform().retire_staged(self.cx(), request).await
    }

    /// [`retire`](Self::retire)'s failure, checked as the rule's.
    async fn retire_fails(&self) -> DeployError {
        let error = self.retire(&staged()).await.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{error:?}");
        assert_eq!(error.failure.field("platform"), Some("exabeam"));
        assert_eq!(error.failure.field("tenant"), Some("exabeam-eu"));
        assert_eq!(error.failure.status, None);
        assert!(
            error.failure.message.contains(&format!(
                "rule {ADOPTED_ID} of tenant \"exabeam-eu\" is left for the next run"
            )),
            "{}",
            error.failure.message
        );
        error
    }

    /// [`retire`](Self::retire)'s failure, checked as the tenant's.
    async fn retire_stops(&self, code: &str) -> DeployError {
        let error = self.retire(&staged()).await.unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{error:?}");
        assert_eq!(error.failure.code, code, "{error:?}");
        assert_eq!(error.failure.field("platform"), Some("exabeam"));
        assert_eq!(error.failure.field("tenant"), Some("exabeam-eu"));
        error
    }
}

#[tokio::test]
async fn a_marked_copy_is_read_then_deleted() {
    for (description, status) in [
        (format!("opentide: {MARK_UUID}"), 204),
        (
            format!("Finds X.\r\n\r\n  opentide: {MARK_UUID}  \r\n\r\n"),
            200,
        ),
        // Two markers: the last line is the rule's.
        (
            format!("opentide: 11111111-2222-3333-4444-555555555555\nopentide: {MARK_UUID}"),
            204,
        ),
    ] {
        let stand = Stand::reading(answers(200, &read_as(&description))).await;
        stand.deleting(ResponseTemplate::new(status)).await;
        assert_eq!(stand.retire(&staged()).await.unwrap(), Retired::Deleted);
        assert_eq!(
            stand.routes().await,
            [
                TOKEN_ROUTE.to_owned(),
                read_route(ADOPTED_ID),
                delete_route(ADOPTED_ID)
            ],
            "{description:?}"
        );
    }
    assert!(Exabeam::new().retires_staged());
}

#[tokio::test]
async fn a_copy_without_its_rules_marker_is_left() {
    let upper = MARK_UUID.to_uppercase();
    let mut reads: Vec<serde_json::Value> = [
        String::new(),
        "Finds X.".to_owned(),
        "opentide: 11111111-2222-3333-4444-555555555555".to_owned(),
        format!("opentide: {MARK_UUID}\nEdited in the console."),
        // Two markers: the last line is another rule's.
        format!("opentide: {MARK_UUID}\nopentide: 11111111-2222-3333-4444-555555555555"),
        format!("Opentide: {MARK_UUID}"),
        format!("opentide: {upper}"),
        format!("opentide: {MARK_UUID} (copy)"),
        format!("see opentide: {MARK_UUID}"),
        format!("opentide: {MARK_UUID}0"),
    ]
    .iter()
    .map(|description| read_as(description))
    .collect();
    reads.push(serde_json::json!({"id": ADOPTED_ID}));
    reads.push(serde_json::json!({"id": ADOPTED_ID, "description": null}));
    reads.push(
        serde_json::json!({"id": ADOPTED_ID, "description": [format!("opentide: {MARK_UUID}")]}),
    );
    // The marker elsewhere than the description marks nothing.
    reads.push(serde_json::json!({"id": ADOPTED_ID, "name": format!("opentide: {MARK_UUID}")}));
    for read in reads {
        let stand = Stand::reading(answers(200, &read)).await;
        stand.deleting(ResponseTemplate::new(204)).await;
        assert_eq!(
            stand.retire(&staged()).await.unwrap(),
            Retired::Left(format!(
                "Exabeam rule {ADOPTED_ID} does not carry the marker of its rule, the last line \
                 of its description: opentide: {MARK_UUID}"
            )),
            "{read}"
        );
        assert_eq!(
            stand.routes().await,
            [TOKEN_ROUTE.to_owned(), read_route(ADOPTED_ID)],
            "{read}"
        );
    }
}

#[tokio::test]
async fn a_displaced_copy_is_deleted_without_the_marker() {
    for read in [read_as("no marker"), serde_json::json!({"id": ADOPTED_ID})] {
        let stand = Stand::reading(answers(200, &read)).await;
        stand.deleting(ResponseTemplate::new(204)).await;
        let request = StagedDelete::displaced(ADOPTED_ID, MARK_UUID);
        assert_eq!(stand.retire(&request).await.unwrap(), Retired::Deleted);
        assert_eq!(
            stand.routes().await,
            [
                TOKEN_ROUTE.to_owned(),
                read_route(ADOPTED_ID),
                delete_route(ADOPTED_ID)
            ]
        );
    }
}

#[tokio::test]
async fn an_id_not_in_canonical_form_is_left_and_nothing_is_sent() {
    // One stand for every case: nothing is ever sent to it.
    let stand = Stand::start().await;
    let upper = ADOPTED_ID.to_uppercase();
    for id in [
        String::new(),
        format!(" {ADOPTED_ID}"),
        format!("{ADOPTED_ID} "),
        format!("{ADOPTED_ID}\n"),
        upper,
        format!("{ADOPTED_ID},{OTHER_ID}"),
        format!("x/../{ADOPTED_ID}"),
        format!("{ADOPTED_ID}/.."),
        format!("{{{ADOPTED_ID}}}"),
        ADOPTED_ID.replace('-', ""),
        ADOPTED_ID.chars().take(35).collect(),
        format!("{ADOPTED_ID}0"),
        ".".to_owned(),
        "..".to_owned(),
    ] {
        for request in [
            StagedDelete::new(id.clone(), MARK_UUID),
            StagedDelete::displaced(id.clone(), MARK_UUID),
        ] {
            let Retired::Left(reason) = stand.retire(&request).await.unwrap() else {
                panic!("{id:?} was not left");
            };
            assert_eq!(
                reason,
                format!(
                    "{id:?} is not an Exabeam rule id opentide retires (a lower-case UUID, \
                     8-4-4-4-12)"
                )
            );
            assert!(stand.requests().await.is_empty(), "{id:?}");
        }
    }
}

/// Every lower-case `8-4-4-4-12` UUID is an id, whatever its version
/// (exabeam-1.0, Deploy: the shape of a recorded id).
#[tokio::test]
async fn any_lower_case_uuid_is_an_id() {
    for id in [
        "00000000-0000-0000-0000-000000000000",
        "ffffffff-ffff-ffff-ffff-ffffffffffff",
        FIRST_ID,
    ] {
        let stand = Stand::start().await;
        stand.token().await;
        stand
            .on(
                "GET",
                &format!("{RULES}/{id}"),
                answers(200, &serde_json::json!({"id": id})),
            )
            .await;
        stand
            .on(
                "DELETE",
                &format!("{RULES}/{id}"),
                ResponseTemplate::new(204),
            )
            .await;
        let request = StagedDelete::displaced(id, MARK_UUID);
        assert_eq!(stand.retire(&request).await.unwrap(), Retired::Deleted);
        assert_eq!(
            stand.routes().await,
            [TOKEN_ROUTE.to_owned(), read_route(id), delete_route(id)]
        );
    }
}

#[tokio::test]
async fn a_read_404_the_rule_list_confirms_is_gone_with_no_delete() {
    for listing in [serde_json::json!([]), serde_json::json!([held(OTHER_ID)])] {
        for request in [staged(), StagedDelete::displaced(ADOPTED_ID, MARK_UUID)] {
            let stand = Stand::reading(ResponseTemplate::new(404)).await;
            stand.on("GET", RULES, answers(200, &listing)).await;
            assert_eq!(stand.retire(&request).await.unwrap(), Retired::Gone);
            assert_eq!(
                stand.routes().await,
                [TOKEN_ROUTE.to_owned(), read_route(ADOPTED_ID), list_route()]
            );
            assert_eq!(stand.requests().await[2].url.query(), None);
        }
    }
}

#[tokio::test]
async fn a_delete_404_the_rule_list_confirms_is_gone() {
    let stand = Stand::reading(answers(200, &marked_read())).await;
    stand.deleting(ResponseTemplate::new(404)).await;
    stand
        .on("GET", RULES, answers(200, &serde_json::json!([])))
        .await;
    assert_eq!(stand.retire(&staged()).await.unwrap(), Retired::Gone);
    assert_eq!(
        stand.routes().await,
        [
            TOKEN_ROUTE.to_owned(),
            read_route(ADOPTED_ID),
            delete_route(ADOPTED_ID),
            list_route()
        ]
    );
}

#[tokio::test]
async fn a_404_the_rule_list_does_not_confirm_fails_the_rule() {
    let listings = [
        (
            answers(200, &serde_json::json!([held(ADOPTED_ID)])),
            "the tenant's rule list still holds the rule",
        ),
        (
            ResponseTemplate::new(500).set_body_string("boom"),
            "failed (GET /correlation-rules/v2/rules: HTTP 500: ",
        ),
        (
            answers(200, &serde_json::json!({"unexpected": []})),
            "the answer is not a list of rules",
        ),
    ];
    for (listing, shown) in &listings {
        for on_delete in [false, true] {
            let read = if on_delete {
                answers(200, &marked_read())
            } else {
                ResponseTemplate::new(404)
            };
            let stand = Stand::reading(read).await;
            stand.deleting(ResponseTemplate::new(404)).await;
            stand.on("GET", RULES, listing.clone()).await;
            let error = stand.retire_fails().await;
            assert_eq!(error.failure.code, "exabeam_request_failed");
            let verb = if on_delete { "DELETE" } else { "GET" };
            let message = &error.failure.message;
            assert!(
                message.starts_with(&format!(
                    "{verb} {RULES}/{ADOPTED_ID}: HTTP 404, which a route answers too"
                )),
                "{message}"
            );
            assert!(message.contains(shown), "{message}");
            let mut sent = vec![TOKEN_ROUTE.to_owned(), read_route(ADOPTED_ID)];
            if on_delete {
                sent.push(delete_route(ADOPTED_ID));
            }
            sent.push(list_route());
            assert_eq!(stand.routes().await, sent);
        }
    }
}

#[tokio::test]
async fn a_listing_refused_while_confirming_a_404_stops_the_tenant() {
    for on_delete in [false, true] {
        let read = if on_delete {
            answers(200, &marked_read())
        } else {
            ResponseTemplate::new(404)
        };
        let stand = Stand::reading(read).await;
        stand.deleting(ResponseTemplate::new(404)).await;
        stand.on("GET", RULES, ResponseTemplate::new(403)).await;
        stand.retire_stops(exabeam::UNAUTHORIZED).await;
        assert_eq!(stand.routes().await.last().unwrap(), &list_route());
    }
}

/// The statuses a rule fails on, with the code a deploy gives each.
const RULE_STATUSES: [(u16, &str); 4] = [
    (300, "exabeam_request_failed"),
    (400, "exabeam_request_rejected"),
    (418, "exabeam_request_failed"),
    (500, "exabeam_request_failed"),
];

/// A refusal whose body is the marked rule too: nothing but the status says
/// that it is not the read's answer.
fn refusal() -> serde_json::Value {
    let mut body = marked_read();
    body["errors"] = serde_json::json!([{"code": "bad", "message": "no such thing"}]);
    body["traceId"] = serde_json::json!("abc");
    body
}

#[tokio::test]
async fn a_failed_read_fails_the_rule_and_deletes_nothing() {
    for (status, code) in RULE_STATUSES {
        let stand = Stand::reading(answers(status, &refusal())).await;
        stand.deleting(ResponseTemplate::new(204)).await;
        let error = stand.retire_fails().await;
        assert_eq!(error.failure.code, code, "{status}");
        assert!(
            error.failure.message.starts_with(&format!(
                "GET {RULES}/{ADOPTED_ID}: HTTP {status}: bad: no such thing"
            )),
            "{}",
            error.failure.message
        );
        let rejected = status == 400;
        assert_eq!(error.failure.field("trace_id"), rejected.then_some("abc"));
        assert_eq!(error.failure.field("errors").is_some(), rejected);
        assert_eq!(
            stand.routes().await,
            [TOKEN_ROUTE.to_owned(), read_route(ADOPTED_ID)],
            "{status}"
        );
    }
}

#[tokio::test]
async fn a_refused_delete_fails_the_rule() {
    for (status, code) in RULE_STATUSES {
        let stand = Stand::reading(answers(200, &marked_read())).await;
        stand.deleting(answers(status, &refusal())).await;
        let error = stand.retire_fails().await;
        assert_eq!(error.failure.code, code, "{status}");
        assert!(
            error
                .failure
                .message
                .starts_with(&format!("DELETE {RULES}/{ADOPTED_ID}: HTTP {status}: ")),
            "{}",
            error.failure.message
        );
        assert_eq!(
            stand.routes().await,
            [
                TOKEN_ROUTE.to_owned(),
                read_route(ADOPTED_ID),
                delete_route(ADOPTED_ID)
            ]
        );
    }
}

/// A read still rate limited after its waits is the rule's failure.
#[tokio::test]
async fn an_endlessly_rate_limited_read_fails_the_rule() {
    let stand = Stand::reading(ResponseTemplate::new(429).insert_header("Retry-After", "0")).await;
    let error = stand.retire_fails().await;
    assert_eq!(error.failure.code, "exabeam_request_failed");
    assert!(
        error.failure.message.contains("still rate limited"),
        "{}",
        error.failure.message
    );
    let mut sent = vec![read_route(ADOPTED_ID); exabeam::MAX_RATE_LIMITED as usize + 1];
    sent.insert(0, TOKEN_ROUTE.to_owned());
    assert_eq!(stand.routes().await, sent);
}

#[tokio::test]
async fn a_2xx_that_is_not_the_rule_fails_it_and_deletes_nothing() {
    let marker = format!("opentide: {MARK_UUID}");
    let body =
        |id: serde_json::Value| answers(200, &serde_json::json!({"id": id, "description": marker}));
    let reads = [
        ResponseTemplate::new(200),
        ResponseTemplate::new(200).set_body_string("<html/>"),
        answers(200, &serde_json::json!({})),
        answers(200, &serde_json::json!([marked_read()])),
        answers(200, &serde_json::json!({"rule": marked_read()})),
        answers(299, &serde_json::json!({})),
        body(serde_json::json!(OTHER_ID)),
        body(serde_json::json!(format!(" {ADOPTED_ID}"))),
        body(serde_json::json!(ADOPTED_ID.to_uppercase())),
        body(serde_json::json!(7)),
        body(serde_json::Value::Null),
    ];
    for read in reads {
        for request in [staged(), StagedDelete::displaced(ADOPTED_ID, MARK_UUID)] {
            let stand = Stand::reading(read.clone()).await;
            stand.deleting(ResponseTemplate::new(204)).await;
            let error = stand.retire(&request).await.unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, "exabeam_request_failed");
            assert!(
                error
                    .failure
                    .message
                    .contains("the answer is not the rule asked for"),
                "{}",
                error.failure.message
            );
            assert_eq!(
                stand.routes().await,
                [TOKEN_ROUTE.to_owned(), read_route(ADOPTED_ID)]
            );
        }
    }
}

#[tokio::test]
async fn a_refused_key_stops_the_tenant_of_a_retire() {
    for status in [400, 401, 403] {
        let stand = Stand::start().await;
        stand
            .on("POST", exabeam::TOKEN_PATH, ResponseTemplate::new(status))
            .await;
        stand.retire_stops(exabeam::UNAUTHORIZED).await;
        assert_eq!(stand.routes().await, [TOKEN_ROUTE]);
    }
    for (status, code) in [
        (401, exabeam::UNAUTHORIZED),
        (403, exabeam::UNAUTHORIZED),
        (409, exabeam::FEATURE_UNAVAILABLE),
    ] {
        let stand = Stand::reading(ResponseTemplate::new(status)).await;
        stand.retire_stops(code).await;
        assert_eq!(
            stand.routes().await,
            [TOKEN_ROUTE.to_owned(), read_route(ADOPTED_ID)]
        );
        let stand = Stand::reading(answers(200, &marked_read())).await;
        stand.deleting(ResponseTemplate::new(status)).await;
        stand.retire_stops(code).await;
        assert_eq!(
            stand.routes().await,
            [
                TOKEN_ROUTE.to_owned(),
                read_route(ADOPTED_ID),
                delete_route(ADOPTED_ID)
            ]
        );
    }
}

/// No answer: an interrupted run, whose request is never sent. The
/// connector's error is kept.
#[tokio::test]
async fn a_retire_with_no_answer_stops_the_tenant() {
    let stand = Stand::reading(answers(200, &marked_read())).await;
    let platform = stand.platform();
    platform.begin(stand.cx()).await.unwrap();
    stand.cancel.cancel();
    let error = platform
        .retire_staged(stand.cx(), &staged())
        .await
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, exabeam::UNREACHABLE);
    assert!(matches!(
        error.connector.as_deref(),
        Some(ConnectorError::Cancelled)
    ));
    assert_eq!(stand.routes().await, [TOKEN_ROUTE]);
}

/// The run's token serves every retirement, whether [`Deployer::begin`] or
/// the first of them asked for it.
#[tokio::test]
async fn one_token_serves_every_retirement_of_a_run() {
    for begun in [false, true] {
        let stand = Stand::reading(answers(200, &read_as("no marker"))).await;
        let platform = stand.platform();
        if begun {
            platform.begin(stand.cx()).await.unwrap();
        }
        for _ in 0..2 {
            platform.retire_staged(stand.cx(), &staged()).await.unwrap();
        }
        assert_eq!(
            stand.routes().await,
            [
                TOKEN_ROUTE.to_owned(),
                read_route(ADOPTED_ID),
                read_route(ADOPTED_ID)
            ],
            "{begun}"
        );
    }
}

/// A deletion of the rule *uuid* with no recorded id: looked up by its
/// marker in the run's listing.
fn delete_by_marker(uuid: &str) -> DeployRequest {
    DeployRequest::new(uuid, Operation::Delete, Vec::new()).adopting()
}

/// A copy deleted or gone leaves the run's listing: a later adoption in the
/// run does not find it. One left, or that failed, stays.
#[tokio::test]
async fn a_retired_copy_is_not_adopted_later_in_the_run() {
    #[derive(Clone, Copy, Debug)]
    enum Case {
        Deleted,
        GoneOnRead,
        GoneOnDelete,
        Left,
        Failed,
    }
    for case in [
        Case::Deleted,
        Case::GoneOnRead,
        Case::GoneOnDelete,
        Case::Left,
        Case::Failed,
    ] {
        let read = match case {
            Case::GoneOnRead => ResponseTemplate::new(404),
            Case::Left => answers(200, &read_as("no marker")),
            Case::Failed => ResponseTemplate::new(500),
            _ => answers(200, &marked_read()),
        };
        let stand = Stand::reading(read).await;
        let delete = match case {
            Case::GoneOnDelete => 404,
            _ => 204,
        };
        stand.deleting(ResponseTemplate::new(delete)).await;
        // The run's listing holds the copy; the listing that confirms a
        // `404` no longer does.
        Mock::given(method("GET"))
            .and(path(RULES))
            .respond_with(answers(200, &serde_json::json!([marked(ADOPTED_ID)])))
            .up_to_n_times(1)
            .with_priority(1)
            .mount(&stand.server)
            .await;
        stand
            .on("GET", RULES, answers(200, &serde_json::json!([])))
            .await;
        let platform = stand.platform();
        platform.begin(stand.cx()).await.unwrap();
        // Takes the run's listing, and finds no rule to delete.
        let none = platform
            .deploy(
                stand.cx(),
                &delete_by_marker("11111111-2222-3333-4444-555555555555"),
            )
            .await
            .unwrap_err();
        assert_eq!(none.failure.code, "external_id_missing");
        let retired = platform.retire_staged(stand.cx(), &staged()).await;
        match case {
            Case::Deleted => assert_eq!(retired.unwrap(), Retired::Deleted),
            Case::GoneOnRead | Case::GoneOnDelete => assert_eq!(retired.unwrap(), Retired::Gone),
            Case::Left => assert!(matches!(retired, Ok(Retired::Left(_)))),
            Case::Failed => assert!(retired.is_err()),
        }
        let before = stand.routes().await.len();
        let adopted = platform
            .deploy(stand.cx(), &delete_by_marker(MARK_UUID))
            .await;
        let after = stand.routes().await[before..].to_vec();
        if matches!(case, Case::Left | Case::Failed) {
            assert!(adopted.is_ok(), "{case:?}: {adopted:?}");
            assert_eq!(after, [delete_route(ADOPTED_ID)], "{case:?}");
        } else {
            assert_eq!(
                adopted.unwrap_err().failure.code,
                "external_id_missing",
                "{case:?}"
            );
            assert!(after.is_empty(), "{case:?}: {after:?}");
        }
    }
}

/// A listed rule whose description is there but is no text can't be told from
/// the rule's own copy: the lookup fails and nothing is created beside it.
#[tokio::test]
async fn a_listed_description_that_is_not_text_fails_the_lookup_and_creates_nothing() {
    for odd in [
        serde_json::json!(["x"]),
        serde_json::json!({"text": "x"}),
        serde_json::json!(7),
    ] {
        let stand = Stand::start().await;
        stand
            .listing(serde_json::json!([
                plain("a", "other"),
                {"id": ADOPTED_ID, "name": "held", "description": odd},
            ]))
            .await;
        stand.on("POST", RULES, created()).await;
        let done = stand
            .platform()
            .deploy(stand.cx(), &adopting(Operation::Create))
            .await;
        assert_eq!(stand.writes().await, Vec::<String>::new());
        let failed = done.unwrap_err();
        assert_eq!(failed.failure.code, exabeam::RULE_LOOKUP_FAILED);
    }
}
