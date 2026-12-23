//! Microsoft Defender against recorded cassettes: advanced hunting
//! (`defender/query`, `defender/validate`, recorded from the Python client),
//! whose every request must be the Python client's, in order; and the Graph
//! beta deploy (`golden/deploy-defender-continues`, recorded from the Rust
//! command line against `tests/cassettes/defender/tenant.py`), replayed
//! through the connector: a `GET` before every write (#3404), a `POST` on
//! its `404`, a `PATCH` naming what differed, nothing written for a rule
//! the tenant holds, one more `PATCH` after a `409`, a DISABLEMENT's `404`
//! creating nothing, a DELETE's `404` and a refusal, every rule addressed as
//! `opentide-<uuid>` (#1886); and a `409` whose `PATCH` finds no rule,
//! another rule holding the name.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use opentide_cassette::cassette::Body;
use opentide_compile::json::Json;
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::QueryRequest;
use opentide_connectors::microsoft_defender::{self, DefenderError, MicrosoftDefender};
use opentide_connectors::runtime::block_on;
use support::{Replayed, fixture, items, text, window};

const SETUP: &str = r#"
tenant_id = "contoso-tenant-id"
client_id = "opentide-app-id"
client_secret = "$DEFENDER_CLIENT_SECRET"
"#;

fn replay(scenario: &str) -> Replayed {
    Replayed::start(
        scenario,
        microsoft_defender::PLATFORM,
        SETUP,
        "DEFENDER_CLIENT_SECRET",
        &microsoft_defender::http_settings(),
    )
}

/// *cassette* replayed on the standard retry policy, its waits shortened.
fn replay_with(cassette: opentide_cassette::Cassette) -> Replayed {
    let mut settings = microsoft_defender::http_settings();
    assert_eq!(
        settings.retry,
        opentide_connectors::retry::RetryPolicy::standard()
    );
    settings.retry.base_delay = std::time::Duration::from_millis(1);
    Replayed::start_with(
        cassette,
        microsoft_defender::PLATFORM,
        SETUP,
        "DEFENDER_CLIENT_SECRET",
        &settings,
    )
}

/// `defender/query` with its gateway's 502 answered on every send: a
/// hunting query only reads, so it is sent again three times (#3425).
fn query_retried() -> Replayed {
    let mut cassette = support::cassette("defender/query");
    let gateway = cassette.interactions.pop().unwrap();
    assert_eq!(gateway.response.status, 502);
    cassette
        .interactions
        .extend(std::iter::repeat_n(gateway, 4));
    replay_with(cassette)
}

#[test]
fn defender_query_sends_the_documented_requests() {
    let inputs = fixture("defender");
    let query = inputs.get("query").unwrap();
    let window = window(query.get("window").unwrap());
    let tenant = query_retried();
    let connector = MicrosoftDefender::new();
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for item in items(query.get("queries").unwrap()) {
            let mut request = QueryRequest::new(text(item.get("text").unwrap()), "kql", window);
            request.limit = usize::try_from(match item.get("limit").unwrap() {
                Json::Int(limit) => *limit,
                _ => 100,
            })
            .unwrap();
            outcomes.push(connector.run(tenant.cx(), &request, window.end).await);
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let first = outcomes[0].as_ref().unwrap();
    assert_eq!(
        first
            .columns
            .iter()
            .map(|c| (c.name.as_str(), c.kind.as_deref()))
            .collect::<Vec<_>>(),
        [
            ("Timestamp", Some("DateTime")),
            ("DeviceId", Some("String")),
            ("DeviceName", Some("String")),
            ("ReportId", Some("Int64"))
        ]
    );
    assert_eq!(first.rows.len(), 1);
    assert!(first.truncated);
    assert_eq!(
        first.sent.as_deref(),
        Some("DeviceProcessEvents\n| where FileName =~ 'powershell.exe'\n| take 2")
    );
    // The 403 is the app registration's, not the query's: an
    // authentication failure, which `validate query --live` reports as the
    // tenant's (#1658, E8); the 400 is the query's refusal; the gateway's 502,
    // still there after the retries, says nothing about the query (#3425).
    let failures: Vec<String> = outcomes[1..]
        .iter()
        .map(|outcome| match outcome {
            Err(refused @ ConnectorError::Refused { .. }) => refused.text(),
            Err(ConnectorError::Authentication { message, .. }) => format!("auth: {message}"),
            Err(answer @ ConnectorError::Inconclusive { status, .. }) => {
                format!("inconclusive {status}: {}", answer.text())
            }
            other => panic!("{other:?}"),
        })
        .collect();
    // The cassette redacts Graph's `error.code`: the replay answers the
    // bearer's own value, which the error masks.
    assert_eq!(
        failures,
        [
            "Graph refused the hunting query with HTTP 400 (***) on replayed: Syntax error near \
             'whre'",
            "auth: Graph refused the hunting query with HTTP 403 (***) on replayed: the app \
             registration needs ThreatHunting.Read.All: Insufficient privileges to complete the \
             operation.",
            "inconclusive 502: Graph answered the hunting query with HTTP 502 on replayed: HTTP \
             502 with an HTML page titled \"502 Bad Gateway\": HTTP 502 Bad Gateway is what a \
             gateway or proxy in front of the tenant answers when the tenant does not answer it \
             in time, so the url and port are not at fault when other requests to the same \
             address succeed",
        ]
    );
}

/// A hunting query Graph answers with a 503 and then a 200 is sent again
/// once and passes (#3425).
#[test]
fn defender_a_transient_answer_to_a_hunting_query_is_sent_again() {
    let full = support::cassette("defender/query");
    let mut unavailable = full.interactions[1].clone();
    unavailable.response.status = 503;
    unavailable.response.body =
        Body::Text(r#"{"error":{"code":"ServiceUnavailable","message":"Try later"}}"#.into());
    let cassette = opentide_cassette::Cassette::new(
        &full.scenario,
        full.recorded_from.clone(),
        vec![
            full.interactions[0].clone(),
            unavailable,
            full.interactions[1].clone(),
        ],
    );
    let tenant = replay_with(cassette);
    let inputs = fixture("defender");
    let query = inputs.get("query").unwrap();
    let window = window(query.get("window").unwrap());
    let first = &items(query.get("queries").unwrap())[0];
    let mut request = QueryRequest::new(text(first.get("text").unwrap()), "kql", window);
    request.limit = 1;
    let outcome = block_on(async {
        MicrosoftDefender::new()
            .run(tenant.cx(), &request, window.end)
            .await
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(outcome.unwrap().rows.len(), 1);
}

#[test]
fn defender_query_refuses_a_window_past_retention_without_a_request() {
    let inputs = fixture("defender");
    let window = window(inputs.get("query").unwrap().get("window").unwrap());
    let tenant = replay("defender/query");
    let now = window
        .end
        .checked_add(jiff::SignedDuration::from_hours(24 * 40))
        .unwrap();
    let outcome = block_on(async {
        MicrosoftDefender::new()
            .run(tenant.cx(), &QueryRequest::new("T", "kql", window), now)
            .await
    })
    .unwrap();
    match outcome {
        Err(ConnectorError::Refused { message, .. }) => assert_eq!(
            message,
            "advanced hunting keeps 30 days of data: start the window after 2026-11-06T08:00:00.000Z"
        ),
        other => panic!("{other:?}"),
    }
    let mismatches = tenant.verify();
    assert!(
        mismatches
            .iter()
            .all(|m| m.detail.ends_with("was recorded and never sent")),
        "{mismatches:?}"
    );
}

#[test]
fn defender_validate_checks_one_row_and_the_custom_detection_columns() {
    let inputs = fixture("defender");
    let validate = inputs.get("validate").unwrap();
    let window = window(validate.get("window").unwrap());
    let tenant = replay("defender/validate");
    let connector = MicrosoftDefender::new();
    let errors = block_on(async {
        let mut errors = Vec::new();
        for query in items(validate.get("queries").unwrap()) {
            let check = connector
                .check(
                    tenant.cx(),
                    &QueryRequest::new(text(query), "kql", window),
                    window.end,
                )
                .await
                .unwrap();
            assert_eq!(check.result.as_ref().unwrap().rows.len(), 1);
            errors.push(check.errors);
        }
        errors
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        errors,
        [
            Vec::<String>::new(),
            vec!["the query's output lacks DeviceId; ReportId".to_owned()]
        ]
    );
}

/// The cassette `defender/query`'s sign-in, then one page of the rules
/// whose `@odata.nextLink` is *link*.
fn listing_linking_to(link: &str) -> opentide_cassette::Cassette {
    let full = support::cassette("defender/query");
    let mut page = full.interactions[1].clone();
    page.request.method = "GET".into();
    page.request.url = microsoft_defender::DETECTION_RULES_ENDPOINT.into();
    page.request.body = Body::Text(String::new());
    page.response.status = 200;
    page.response.headers = vec![("content-type".into(), "application/json".into())];
    page.response.body = Body::Text(
        serde_json::json!({"value": [{"id": "42"}], "@odata.nextLink": link}).to_string(),
    );
    opentide_cassette::Cassette::new(
        &full.scenario,
        full.recorded_from,
        vec![full.interactions[0].clone(), page],
    )
}

fn list_through(link: &str) -> (Result<Vec<Json>, DefenderError>, Replayed) {
    let tenant = Replayed::start_with(
        listing_linking_to(link),
        microsoft_defender::PLATFORM,
        SETUP,
        "DEFENDER_CLIENT_SECRET",
        &microsoft_defender::http_settings(),
    );
    let listed =
        block_on(async { MicrosoftDefender::new().list_rules(tenant.cx()).await }).unwrap();
    (listed, tenant)
}

/// #1142: an `@odata.nextLink` to another host is not followed, so Graph's
/// bearer token never reaches it; the listing fails and says why.
#[test]
fn defender_a_next_link_to_another_host_receives_no_token() {
    let (listed, tenant) = list_through("https://evil.example/loop");
    let error = listed.unwrap_err();
    assert!(
        matches!(
            error,
            DefenderError::Connector(ConnectorError::Answer { .. })
        ),
        "{error:?}"
    );
    assert!(
        error
            .to_string()
            .contains("points to https://evil.example, not to https://graph.microsoft.com"),
        "{error}"
    );
    assert_eq!(tenant.verify(), Vec::new(), "nothing sent to evil.example");
}

/// #1142: an `@odata.nextLink` back to the page itself ends the listing
/// with an error, never an endless loop.
#[test]
fn defender_a_next_link_that_loops_is_not_followed() {
    let (listed, tenant) = list_through(microsoft_defender::DETECTION_RULES_ENDPOINT);
    let error = listed.unwrap_err().to_string();
    assert!(error.contains("repeats one already followed"), "{error}");
    assert_eq!(tenant.verify(), Vec::new());
}

/// #1142: a page of the rules that is not JSON is an error naming its
/// content type, never an empty listing.
#[test]
fn defender_a_list_page_that_is_not_json_is_an_error() {
    let full = support::cassette("defender/query");
    let mut page = full.interactions[1].clone();
    page.request.method = "GET".into();
    page.request.url = microsoft_defender::DETECTION_RULES_ENDPOINT.into();
    page.request.body = Body::Text(String::new());
    page.response.status = 200;
    page.response.headers = vec![("content-type".into(), "text/plain".into())];
    page.response.body = Body::Text("maintenance".into());
    let tenant = Replayed::start_with(
        opentide_cassette::Cassette::new(
            &full.scenario,
            full.recorded_from,
            vec![full.interactions[0].clone(), page],
        ),
        microsoft_defender::PLATFORM,
        SETUP,
        "DEFENDER_CLIENT_SECRET",
        &microsoft_defender::http_settings(),
    );
    let listed =
        block_on(async { MicrosoftDefender::new().list_rules(tenant.cx()).await }).unwrap();
    let error = listed.unwrap_err().to_string();
    assert!(
        error.ends_with(
            "listing the detection rules: the page is not JSON (Content-Type text/plain): HTTP \
             200 with a body that is not JSON (\"maintenance\")"
        ),
        "{error}"
    );
    assert_eq!(tenant.verify(), Vec::new());
}

/// The error the Deployer now returns for a token Entra ID does not issue
/// fails the tenant (its other rules would fail the same way), with Entra
/// ID's answer as the detail.
#[test]
fn defender_a_refused_sign_in_fails_the_tenant() {
    use opentide_connectors::connector::{DeployError, DeployScope};
    let refused = DefenderError::Authentication {
        detail: "AADSTS7000215: Invalid client secret".into(),
        status: Some(401),
    };
    let failure = DeployError::from(refused.into_connector("soc"));
    assert_eq!(failure.scope, DeployScope::Tenant);
    assert_eq!(failure.failure.code, "authentication_failed");
    assert_eq!(
        failure.failure.field("detail"),
        Some("AADSTS7000215: Invalid client secret")
    );
    assert!(matches!(
        failure.into_connector(),
        ConnectorError::Authentication {
            status: Some(401),
            ..
        }
    ));
}

/// A sign-in Entra ID answers without a token, and without refusing the
/// credentials (a proxy's 403 page), still fails the tenant through the
/// Deployer, as `opentide deploy` stops it: no rule can deploy without a
/// token, and nothing but the sign-in is sent.
#[test]
fn defender_a_sign_in_without_a_token_fails_the_tenant() {
    use opentide_connectors::connector::{DeployRequest, DeployScope, Deployer};
    let mut cassette = support::cassette("defender/query");
    let mut signed = cassette.interactions[0].clone();
    signed.response.status = 403;
    signed.response.body = Body::Text("<html><title>Forbidden</title></html>".into());
    cassette.interactions = vec![signed];
    let tenant = Replayed::start_with(
        cassette,
        microsoft_defender::PLATFORM,
        SETUP,
        "DEFENDER_CLIENT_SECRET",
        &microsoft_defender::http_settings(),
    );
    let request = DeployRequest::delete("42");
    let error = block_on(async { MicrosoftDefender::new().deploy(tenant.cx(), &request).await })
        .unwrap()
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant, "{error:?}");
    assert!(
        error.failure.message.contains("Entra ID answered HTTP 403"),
        "{error:?}"
    );
    assert_eq!(tenant.verify(), Vec::new());
}

/// The tenant of the golden deploy (`deploy-tenants`' `lab`).
const GOLDEN_SETUP: &str = r#"
tenant_id = "00000000-0000-4000-8000-00000000de1d"
client_id = "00000000-0000-4000-8000-00000000c11d"
client_secret = "$DEFENDER_CLIENT_SECRET"
"#;

/// The create body (without its `id`) the golden deploy sent in its `POST`
/// of rule `number`, if it posted one: what a create sends, which has none
/// of the update's reset values (#1891).
fn posted(cassette: &opentide_cassette::Cassette, number: &str) -> Option<Json> {
    cassette.interactions.iter().find_map(|interaction| {
        if interaction.request.method != "POST"
            || !interaction.request.url.ends_with("detectionRules")
        {
            return None;
        }
        let mut body: Json = serde_json::from_slice(&interaction.request.body.bytes()).ok()?;
        (body.get("id").and_then(Json::as_str) == Some(rule_id(number).as_str())).then(|| {
            body.as_object_mut().unwrap().shift_remove("id");
            body
        })
    })
}

/// The body the golden deploy sent in its `PATCH` of rule `id` (its
/// first), read back from the cassette.
fn recorded_body(cassette: &opentide_cassette::Cassette, id: &str) -> Json {
    let patch = cassette
        .interactions
        .iter()
        .find(|interaction| {
            interaction.request.method == "PATCH" && interaction.request.url.ends_with(id)
        })
        .unwrap();
    serde_json::from_slice(&patch.request.body.bytes()).unwrap()
}

fn rule(number: &str) -> String {
    format!("00000000-0000-4000-8047-0000000000{number}")
}

/// The Defender rule id of [`rule`] *number*: `opentide-<uuid>`.
fn rule_id(number: &str) -> String {
    opentide_compile::microsoft_defender::rule_id_of(&rule(number))
}

/// The update and create bodies of the golden deploy's rules d1, d2, d3,
/// d4, d6 and d7, and its tenant without d8's read. The rules the tenant
/// holds were written with these bodies (their `PATCH`); one it lacks is
/// only read (`GET` 404), so any body serves. The last rule, d8, which the
/// tenant holds as sent, is read by the command line's tests: its body is
/// compiled there.
fn golden_deploy() -> (Vec<Json>, Vec<Json>, Replayed) {
    let mut cassette = support::cassette("golden/deploy-defender-continues");
    let patched = |number: &str| recorded_body(&cassette, &rule(number));
    let created = posted(&cassette, "d1").unwrap();
    let bodies: Vec<Json> = vec![
        created.clone(),
        patched("d2"),
        patched("d3"),
        patched("d2"),
        patched("d6"),
        patched("d7"),
    ];
    let post_bodies: Vec<Json> = vec![
        created,
        patched("d2"),
        posted(&cassette, "d3").unwrap(),
        patched("d2"),
        patched("d6"),
        posted(&cassette, "d7").unwrap(),
    ];
    let last = cassette.interactions.pop().unwrap();
    assert!(
        last.request.url.ends_with(&rule_id("d8")),
        "{}",
        last.request.url
    );
    let tenant = Replayed::start_with(
        opentide_cassette::Cassette::new(
            &cassette.scenario,
            cassette.recorded_from.clone(),
            cassette.interactions,
        ),
        microsoft_defender::PLATFORM,
        GOLDEN_SETUP,
        "DEFENDER_CLIENT_SECRET",
        &microsoft_defender::http_settings(),
    );
    (bodies, post_bodies, tenant)
}

/// RFC 0021's deploy, replayed through the connector from the golden
/// deploy's cassette: every call is the one the command line made, and
/// each answer reads as microsoft-defender-1.3 says.
#[test]
fn microsoft_defender_deploy_follows_the_spec_through_every_answer() {
    use opentide_connectors::connector::{DeployRequest, Deployer, Operation};
    use opentide_connectors::microsoft_defender::{RULE_ABSENT, Sent};
    let (bodies, post_bodies, tenant) = golden_deploy();
    let connector = MicrosoftDefender::new();
    let cx = tenant.cx();
    let request = |id: &str, operation: Operation, body: &Json, create: &Json| {
        // An upper-case uuid addresses the same rule. Each uuid begins
        // with a digit, which Graph refuses as an id (#1886): the requests
        // name `opentide-<uuid>`.
        DeployRequest::new(id.to_uppercase(), operation, body.to_compact().into_bytes())
            .with_create_body(create.to_compact().into_bytes())
    };
    block_on(async {
        // GET 404, then POST with `opentide-<uuid>` as id: created.
        let created = connector
            .deploy(
                cx,
                &request(&rule("d1"), Operation::Update, &bodies[0], &post_bodies[0]),
            )
            .await
            .unwrap();
        assert_eq!(created.operation, Operation::Create);
        assert_eq!(created.remote_id.as_deref(), Some(rule_id("d1").as_str()));
        assert_eq!(created.events[0].name, "microsoft_defender_rule_created");
        assert_eq!(
            created.events[0].fields,
            [("rule_id".to_owned(), rule_id("d1"))]
        );
        // GET (changed on the tenant), PATCH 200: updated, naming what
        // differed.
        let updated = connector
            .deploy(
                cx,
                &request(&rule("d2"), Operation::Update, &bodies[1], &post_bodies[1]),
            )
            .await
            .unwrap();
        assert_eq!(updated.operation, Operation::Update);
        assert_eq!(updated.events[0].name, "microsoft_defender_rule_updated");
        assert_eq!(
            updated.events[0].fields,
            [
                ("rule_id".to_owned(), rule_id("d2")),
                (
                    "changed".to_owned(),
                    "schedule.frequency, detectionAction.alertTemplate.entityMappings".to_owned()
                )
            ]
        );
        // GET 404, POST 409 (created meanwhile), PATCH 200: updated, with
        // no stored rule read to compare.
        let raced = connector
            .upsert_with(cx, &rule_id("d3"), &bodies[2], &post_bodies[2])
            .await
            .unwrap();
        assert_eq!(raced.sent, Sent::Updated);
        assert!(raced.changed.is_empty());
        // A DISABLEMENT's GET 404: nothing written, a warning.
        let absent = connector
            .deploy(
                cx,
                &request(&rule("d4"), Operation::Disable, &bodies[3], &post_bodies[3]),
            )
            .await
            .unwrap();
        assert_eq!(absent.remote_id, None);
        assert_eq!(absent.warnings[0].code, RULE_ABSENT);
        assert!(absent.warnings[0].raised);
        // A DELETE's 404: a failure whose status says the rule is gone.
        let gone = connector
            .deploy(cx, &DeployRequest::delete(rule("d5")))
            .await
            .unwrap_err();
        assert_eq!(gone.failure.status, Some(404));
        // GET (an earlier query), then a refusal: the rule fails, with
        // Graph's message.
        let refused = connector
            .upsert_with(cx, &rule_id("d6"), &bodies[4], &post_bodies[4])
            .await
            .unwrap_err();
        assert_eq!(refused.failure.status, Some(400));
        assert_eq!(refused.failure.code, "tenant_refused");
        assert!(
            refused
                .failure
                .message
                .contains("The query is not valid for a custom detection."),
            "{refused:?}"
        );
        // GET 404, POST 409, PATCH 404: a rule 1.0.0 left under the bare
        // uuid holds the alert title (#1886).
        let held = connector
            .deploy(
                cx,
                &request(&rule("d7"), Operation::Update, &bodies[5], &post_bodies[5]),
            )
            .await
            .unwrap_err();
        assert_eq!(held.failure.code, microsoft_defender::RULE_CONFLICT);
        assert_eq!(held.failure.status, Some(409));
        assert!(held.connector.is_none());
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
}

/// The create body is `id` first, then the update body without its reset
/// values (#1891): the `POST` the golden deploy recorded for the rule
/// another run created meanwhile is the `PATCH` after it with the id,
/// `opentide-<uuid>` (#1886), and without them.
#[test]
fn microsoft_defender_creates_with_the_opentide_rule_id() {
    let cassette = support::cassette("golden/deploy-defender-continues");
    let patch = recorded_body(&cassette, &rule("d3"));
    let post = cassette
        .interactions
        .iter()
        .find(|interaction| {
            interaction.request.method == "POST"
                && interaction.request.url.ends_with("detectionRules")
                && String::from_utf8_lossy(&interaction.request.body.bytes())
                    .contains(&rule_id("d3"))
        })
        .unwrap();
    let post: Json = serde_json::from_slice(&post.request.body.bytes()).unwrap();
    let detection = |body: &Json, key: &str| {
        body.get("detectionAction")
            .is_some_and(|action| action.get(key).is_some())
    };
    for key in ["automatedActions", "organizationalScope"] {
        assert!(detection(&patch, key), "the update sends {key}");
        assert!(!detection(&post, key), "the create omits {key}");
    }
    assert_eq!(
        post,
        opentide_compile::microsoft_defender::create_body(
            &rule_id("d3"),
            &posted(&cassette, "d3").unwrap()
        )
    );
    assert_eq!(
        post.get("id").and_then(Json::as_str),
        Some("opentide-00000000-0000-4000-8047-0000000000d3")
    );
    assert_eq!(
        post.as_object().unwrap().keys().next().map(String::as_str),
        Some("id")
    );
}

/// #1886: a create Graph refuses with `409` while no rule has the id (the
/// `PATCH` after it answers `404`, as the `GET` before it did) is another rule holding the
/// display name or alert title, one an earlier opentide release or a person
/// created: `microsoft_defender_rule_conflict`, which says to delete it (or
/// rename both its name and its alert title).
#[test]
fn microsoft_defender_a_name_held_by_another_rule_is_a_conflict() {
    use opentide_connectors::connector::{DeployRequest, Deployer, Operation};
    let recorded = support::cassette("golden/deploy-defender-continues");
    let find = |method: &str, status: u16| {
        recorded
            .interactions
            .iter()
            .find(|interaction| {
                interaction.request.method == method
                    && interaction.response.status == status
                    && (interaction.request.url.ends_with(&rule_id("d3")) || method == "POST")
            })
            .unwrap()
            .clone()
    };
    // d3's GET 404 and POST 409, then a PATCH that finds no rule either.
    let read = find("GET", 404);
    let mut patch = find("PATCH", 200);
    patch.response.status = 404;
    patch.response.body = Body::Text(String::new());
    let mut post = find("POST", 409);
    post.response.headers = vec![("content-type".into(), "application/json".into())];
    post.response.body = Body::Text(
        r#"{"error":{"code":"Conflict","message":"A detection rule with this name, title, or rule ID already exists."}}"#
            .into(),
    );
    let cassette = opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        vec![recorded.interactions[0].clone(), read, post, patch],
    );
    let body = recorded_body(&recorded, &rule_id("d3"));
    let tenant = Replayed::start_with(
        cassette,
        microsoft_defender::PLATFORM,
        GOLDEN_SETUP,
        "DEFENDER_CLIENT_SECRET",
        &microsoft_defender::http_settings(),
    );
    let create = posted(&recorded, "d3").unwrap();
    let request = DeployRequest::new(
        rule("d3"),
        Operation::Update,
        body.to_compact().into_bytes(),
    )
    .with_create_body(create.to_compact().into_bytes());
    let failed = block_on(async { MicrosoftDefender::new().deploy(tenant.cx(), &request).await })
        .unwrap()
        .unwrap_err();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(failed.failure.code, microsoft_defender::RULE_CONFLICT);
    assert_eq!(failed.failure.code, "microsoft_defender_rule_conflict");
    assert_eq!(failed.failure.status, Some(409));
    let message = &failed.failure.message;
    for said in [
        "Graph refused to create detection rule opentide-00000000-0000-4000-8047-0000000000d3",
        "A detection rule with this name, title, or rule ID already exists.",
        "an earlier opentide release",
        "most likely holds its display name or alert title",
        "delete that rule in the Defender portal (or rename both its name and its alert title)",
    ] {
        assert!(message.contains(said), "{said}: {message}");
    }
}

/// The fixture rule of the spec: its update body, and the rule as Graph
/// stores it (`rule-microsoft-defender.get.api.json`).
const FIXTURE_ID: &str = "opentide-00000000-0000-4000-8003-0000000000d0";

/// The `body` of a fixture under `tests/fixtures/microsoft_defender/`.
fn golden(name: &str) -> Json {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/microsoft_defender")
        .join(name);
    let text = std::fs::read_to_string(path).unwrap();
    Json::parse(&text).unwrap().get("body").unwrap().clone()
}

/// The recorded interaction of *method* on the golden deploy's rule
/// *number* answered *status*: the shape (headers, URL form) of the
/// requests the connector sends.
fn recorded(method: &str, number: &str, status: u16) -> opentide_cassette::cassette::Interaction {
    let id = if method == "POST" {
        String::new()
    } else {
        rule_id(number)
    };
    support::cassette("golden/deploy-defender-continues")
        .interactions
        .into_iter()
        .find(|interaction| {
            interaction.request.method == method
                && interaction.request.url.ends_with(&id)
                && interaction.response.status == status
        })
        .unwrap_or_else(|| panic!("no {method} {number} answered {status}"))
}

/// One call of a deploy of the fixture rule and Graph's answer.
enum Call {
    /// `GET {base}/{id}`, answered *status* with *body* (text).
    Get(u16, String),
    /// `PATCH {base}/{id}` with *body*, answered *status* (a `404` with
    /// [`graph_not_found`]).
    Patch(Json, u16),
    /// `PATCH {base}/{id}` with *body*, answered *status* with *answer*.
    PatchAnswered(Json, u16, String),
    /// `DELETE {base}/{id}`, answered *status* with *body* (text).
    Delete(u16, String),
    /// `POST {base}` with the create of *body*, answered `201`.
    Post(Json),
}

/// A tenant answering the sign-in, then *calls* on the fixture rule.
fn fixture_tenant(calls: Vec<Call>) -> Replayed {
    Replayed::start_with(
        fixture_cassette(calls),
        microsoft_defender::PLATFORM,
        GOLDEN_SETUP,
        "DEFENDER_CLIENT_SECRET",
        &microsoft_defender::http_settings(),
    )
}

/// Graph's own not-found for the fixture rule: JSON whose `error.message`
/// names its id, and not its path (microsoft-defender 1.11).
fn graph_not_found() -> String {
    format!(
        r#"{{"error":{{"code":"NotFound","message":"Detection rule {FIXTURE_ID} was not found."}}}}"#
    )
}

/// `404` answers that are not the fixture rule's not-found
/// (microsoft-defender 1.11): ASP.NET's and a proxy's, which echo the
/// request URI or path (as JSON and as HTML), another resource's, an
/// `error` with no `message`, a JSON body naming the rule outside
/// `error.message`, and an empty body.
fn route_404s() -> Vec<String> {
    let uri =
        format!("https://graph.microsoft.com/beta/security/rules/detectionRules/{FIXTURE_ID}");
    vec![
        serde_json::json!({"error": {"code": "NotFound", "message": format!(
            "No HTTP resource was found that matches the request URI '{uri}'."
        )}})
        .to_string(),
        serde_json::json!({"Message": format!(
            "No HTTP resource was found that matches the request URI '{uri}'."
        )})
        .to_string(),
        format!(
            "<html><body><h1>Not Found</h1><p>The requested URL \
             /beta/security/rules/detectionRules/{FIXTURE_ID} was not found on this \
             server.</p></body></html>"
        ),
        format!("Rule {FIXTURE_ID} was not found"),
        r#"{"error":{"code":"NotFound","message":"Resource not found for the segment 'detectionRule'."}}"#
            .to_owned(),
        serde_json::json!({"error": {"code": "NotFound"}, "id": FIXTURE_ID}).to_string(),
        String::new(),
    ]
}

/// The cassette of [`fixture_tenant`].
fn fixture_cassette(calls: Vec<Call>) -> opentide_cassette::Cassette {
    let full = support::cassette("golden/deploy-defender-continues");
    let url = opentide_compile::microsoft_defender::rule_url(FIXTURE_ID);
    let mut interactions = vec![full.interactions[0].clone()];
    for call in calls {
        let mut interaction;
        match call {
            Call::Get(status, body) => {
                interaction = recorded("GET", "d2", 200);
                interaction.request.url.clone_from(&url);
                interaction.response.status = status;
                interaction.response.body = Body::Text(body);
            }
            Call::Patch(body, status) => {
                interaction = recorded("PATCH", "d2", 200);
                interaction.request.url.clone_from(&url);
                interaction.request.body = Body::Text(body.to_compact());
                interaction.response.status = status;
                if status == 404 {
                    interaction.response.body = Body::Text(graph_not_found());
                }
            }
            Call::PatchAnswered(body, status, answer) => {
                interaction = recorded("PATCH", "d2", 200);
                interaction.request.url.clone_from(&url);
                interaction.request.body = Body::Text(body.to_compact());
                interaction.response.status = status;
                interaction.response.body = Body::Text(answer);
            }
            Call::Delete(status, body) => {
                interaction = recorded("GET", "d2", 200);
                interaction.request.method = "DELETE".into();
                interaction.request.url.clone_from(&url);
                interaction.request.body = Body::Text(String::new());
                interaction.response.status = status;
                interaction.response.body = Body::Text(body);
            }
            Call::Post(body) => {
                interaction = recorded("POST", "d1", 201);
                let create = opentide_compile::microsoft_defender::create_body(FIXTURE_ID, &body);
                interaction.request.body = Body::Text(create.to_compact());
                interaction.response.body = Body::Text(create.to_compact());
            }
        }
        interactions.push(interaction);
    }
    opentide_cassette::Cassette::new(&full.scenario, full.recorded_from, interactions)
}

/// The deploy of the fixture rule with *body* as *operation*, against
/// *calls*: its outcome, and the methods the tenant received after the
/// sign-in.
fn deploy_fixture(
    operation: opentide_connectors::connector::Operation,
    body: &Json,
    calls: Vec<Call>,
) -> (
    Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    >,
    Vec<String>,
) {
    use opentide_connectors::connector::{DeployRequest, Deployer};
    let tenant = fixture_tenant(calls);
    let request = DeployRequest::new(
        "00000000-0000-4000-8003-0000000000d0",
        operation,
        body.to_compact().into_bytes(),
    );
    let done =
        block_on(async { MicrosoftDefender::new().deploy(tenant.cx(), &request).await }).unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let methods = tenant
        .proxy
        .requests()
        .into_iter()
        .skip(1)
        .map(|request| request.method)
        .collect();
    (done, methods)
}

/// The stored fixture rule with *edit* applied.
fn stored(edit: impl Fn(&mut serde_json::Value)) -> String {
    let mut rule: serde_json::Value =
        serde_json::from_str(&golden("rule-microsoft-defender.get.api.json").to_compact()).unwrap();
    edit(&mut rule);
    rule.to_string()
}

/// The fields of the deploy's one event.
fn event(done: &opentide_connectors::connector::DeployOutcome) -> (&str, Vec<(&str, &str)>) {
    assert_eq!(done.events.len(), 1, "{done:?}");
    let event = &done.events[0];
    (
        event.name.as_str(),
        event
            .fields
            .iter()
            .map(|(key, value)| (key.as_str(), value.as_str()))
            .collect(),
    )
}

fn update() -> Json {
    golden("rule-microsoft-defender.update.api.json")
}

/// #3404's acceptance test: the fixture rule as Graph stores it (server
/// members, the empty kinds dropped) is the update golden's body, so the
/// deploy reads it and writes nothing.
#[test]
fn microsoft_defender_a_rule_the_tenant_holds_is_unchanged_and_not_written() {
    use opentide_connectors::connector::Operation;
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![Call::Get(200, stored(|_| {}))],
    );
    let done = done.unwrap();
    assert!(done.unchanged(), "{done:?}");
    assert_eq!(
        event(&done),
        ("rule_unchanged", vec![("rule_id", FIXTURE_ID)])
    );
    assert_eq!(done.remote_id.as_deref(), Some(FIXTURE_ID));
    assert_eq!(done.operation, Operation::Update);
    assert_eq!(methods, ["GET"]);
}

/// Graph stores 24 hours as `P1D`: the `PT24H` deploy sends is the same.
/// A lookback the body does not send is the one Graph fixes, not a drift.
#[test]
fn microsoft_defender_graphs_forms_are_not_a_drift() {
    use opentide_connectors::connector::Operation;
    let mut body = update();
    let schedule = body.get_mut("schedule").unwrap().as_object_mut().unwrap();
    schedule.insert("frequency".into(), Json::str("PT24H"));
    schedule.shift_remove("lookback");
    let held = stored(|rule| {
        rule["schedule"]["frequency"] = "P1D".into();
        rule["schedule"]["period"] = "24H".into();
        rule["schedule"]["lookback"] = "P30D".into();
    });
    let (done, methods) = deploy_fixture(Operation::Update, &body, vec![Call::Get(200, held)]);
    assert!(done.unwrap().unchanged());
    assert_eq!(methods, ["GET"]);
}

/// A rule changed on the tenant is written, and the update names the paths
/// that differed, in Graph's names.
#[test]
fn microsoft_defender_a_drift_is_written_and_named() {
    use opentide_connectors::connector::Operation;
    let held = stored(|rule| {
        rule["schedule"]["frequency"] = "PT3H".into();
        rule["detectionAction"]["alertTemplate"]["entityMappings"]["hosts"][0]["nameColumn"] =
            "HostName".into();
    });
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![Call::Get(200, held), Call::Patch(update(), 200)],
    );
    let done = done.unwrap();
    assert_eq!(
        event(&done),
        (
            "microsoft_defender_rule_updated",
            vec![
                ("rule_id", FIXTURE_ID),
                (
                    "changed",
                    "schedule.frequency, detectionAction.alertTemplate.entityMappings"
                ),
            ]
        )
    );
    assert_eq!(done.remote_id.as_deref(), Some(FIXTURE_ID));
    assert_eq!(methods, ["GET", "PATCH"]);
}

/// A member the tenant holds that the body does not send, and Graph does
/// not write itself, is a difference: the rule is written.
#[test]
fn microsoft_defender_a_member_set_on_the_tenant_only_is_a_drift() {
    use opentide_connectors::connector::Operation;
    let held = stored(|rule| {
        rule["detectionAction"]["alertTemplate"]["customDetails"]["Analyst"] =
            "InitiatingProcessAccountName".into();
        rule["displayNote"] = "set in the portal".into();
    });
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![Call::Get(200, held), Call::Patch(update(), 200)],
    );
    let done = done.unwrap();
    assert_eq!(
        event(&done).1[1],
        (
            "changed",
            "detectionAction.alertTemplate.customDetails, displayNote"
        )
    );
    assert_eq!(methods, ["GET", "PATCH"]);
}

/// The update of a rule whose block dropped its recommendation: Graph's
/// update keeps what the body leaves out, so it sends `""` (RFC 0024 §11.2,
/// item 2).
fn cleared() -> Json {
    let mut body = update();
    body.get_mut("detectionAction")
        .and_then(|action| action.get_mut("alertTemplate"))
        .and_then(Json::as_object_mut)
        .unwrap()
        .insert("recommendedActions".into(), Json::str(""));
    body
}

/// The tenant still holds the recommendation the block dropped: that is a
/// difference, the write sends the explicit `""`, and the outcome names it.
#[test]
fn microsoft_defender_a_recommendation_the_block_dropped_is_cleared_on_the_tenant() {
    use opentide_connectors::connector::Operation;
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &cleared(),
        vec![Call::Get(200, stored(|_| {})), Call::Patch(cleared(), 200)],
    );
    let done = done.unwrap();
    assert_eq!(
        event(&done),
        (
            "microsoft_defender_rule_updated",
            vec![
                ("rule_id", FIXTURE_ID),
                (
                    "changed",
                    "detectionAction.alertTemplate.recommendedActions"
                ),
            ]
        )
    );
    assert_eq!(methods, ["GET", "PATCH"]);
}

/// Once cleared, the tenant answers with no recommendation (empty, or the
/// member dropped): the next run reads it and writes nothing.
#[test]
fn microsoft_defender_a_cleared_recommendation_is_not_a_drift() {
    use opentide_connectors::connector::Operation;
    for held in [
        stored(|rule| {
            rule["detectionAction"]["alertTemplate"]["recommendedActions"] = "".into();
        }),
        stored(|rule| {
            rule["detectionAction"]["alertTemplate"]
                .as_object_mut()
                .unwrap()
                .remove("recommendedActions");
        }),
        stored(|rule| {
            rule["detectionAction"]["alertTemplate"]["recommendedActions"] =
                serde_json::Value::Null;
        }),
    ] {
        let (done, methods) =
            deploy_fixture(Operation::Update, &cleared(), vec![Call::Get(200, held)]);
        assert!(done.unwrap().unchanged());
        assert_eq!(methods, ["GET"]);
    }
}

/// A stored rule the comparison cannot read (a `200` that is not JSON) is
/// written, never skipped.
#[test]
fn microsoft_defender_a_stored_rule_that_cannot_be_read_is_written() {
    use opentide_connectors::connector::Operation;
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![
            Call::Get(200, "<html>a gateway</html>".into()),
            Call::Patch(update(), 200),
        ],
    );
    assert_eq!(event(&done.unwrap()).0, "microsoft_defender_rule_updated");
    assert_eq!(methods, ["GET", "PATCH"]);
}

/// A `404` on the `GET` is the absent rule: the `POST` creates it, with no
/// `PATCH` before.
#[test]
fn microsoft_defender_a_rule_the_get_does_not_find_is_created() {
    use opentide_connectors::connector::Operation;
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![Call::Get(404, String::new()), Call::Post(update())],
    );
    let done = done.unwrap();
    assert_eq!(
        event(&done),
        (
            "microsoft_defender_rule_created",
            vec![("rule_id", FIXTURE_ID)]
        )
    );
    assert_eq!(done.operation, Operation::Create);
    assert_eq!(methods, ["GET", "POST"]);
}

/// A rule deleted between the `GET` and the `PATCH` (`404`) is created.
#[test]
fn microsoft_defender_a_rule_deleted_after_the_get_is_created() {
    use opentide_connectors::connector::Operation;
    let held = stored(|rule| rule["displayName"] = "Renamed".into());
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![
            Call::Get(200, held),
            Call::Patch(update(), 404),
            Call::Post(update()),
        ],
    );
    let done = done.unwrap();
    assert_eq!(event(&done).0, "microsoft_defender_rule_created");
    assert_eq!(done.operation, Operation::Create);
    assert_eq!(methods, ["GET", "PATCH", "POST"]);
}

/// A `GET` answered other than `200` or `404` fails the rule and writes
/// nothing: a transient `503` after the retry policy's three resends, a
/// `500` at once (not transient), a `403`.
#[test]
fn microsoft_defender_a_failed_read_fails_the_rule_and_writes_nothing() {
    use opentide_connectors::connector::Operation;
    let refusal = r#"{"error":{"code":"x","message":"Graph is down."}}"#.to_owned();
    for (status, sends) in [(503, 4), (500, 1), (403, 1)] {
        let calls = (0..sends)
            .map(|_| Call::Get(status, refusal.clone()))
            .collect();
        let (done, methods) = deploy_fixture(Operation::Update, &update(), calls);
        let failed = done.unwrap_err();
        assert_eq!(failed.failure.status, Some(status));
        assert_eq!(failed.failure.code, "tenant_refused");
        assert!(
            failed.failure.message.starts_with(&format!(
                "Graph refused to read detection rule {FIXTURE_ID}"
            )),
            "{failed:?}"
        );
        assert_eq!(methods, vec!["GET"; sends], "{status}");
    }
    // A throttled read that then answers is retried, and read.
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![
            Call::Get(429, String::new()),
            Call::Get(200, stored(|_| {})),
        ],
    );
    assert!(done.unwrap().unchanged());
    assert_eq!(methods, ["GET", "GET"]);
}

/// A DISABLEMENT reads first: a rule the tenant lacks is absent and nothing
/// is written; one it holds disabled is unchanged; one it holds enabled is
/// disabled, the update naming `status`.
#[test]
fn microsoft_defender_a_disablement_reads_before_it_writes() {
    use opentide_connectors::connector::Operation;
    use opentide_connectors::microsoft_defender::RULE_ABSENT;
    let disabled = golden("rule-microsoft-defender.disable.api.json");
    let (done, methods) = deploy_fixture(
        Operation::Disable,
        &disabled,
        vec![Call::Get(404, graph_not_found())],
    );
    let done = done.unwrap();
    assert_eq!(event(&done).0, RULE_ABSENT);
    assert_eq!(done.warnings[0].code, RULE_ABSENT);
    assert_eq!(done.remote_id, None);
    assert_eq!(methods, ["GET"]);

    let held = stored(|rule| {
        rule["status"] = "disabled".into();
        rule["isEnabled"] = false.into();
    });
    let (done, methods) = deploy_fixture(Operation::Disable, &disabled, vec![Call::Get(200, held)]);
    let done = done.unwrap();
    assert!(done.unchanged(), "{done:?}");
    assert!(done.warnings.is_empty());
    assert_eq!(done.operation, Operation::Disable);
    assert_eq!(methods, ["GET"]);

    let (done, methods) = deploy_fixture(
        Operation::Disable,
        &disabled,
        vec![
            Call::Get(200, stored(|_| {})),
            Call::Patch(disabled.clone(), 200),
        ],
    );
    let done = done.unwrap();
    assert_eq!(
        event(&done),
        (
            "microsoft_defender_rule_updated",
            vec![("rule_id", FIXTURE_ID), ("changed", "status")]
        )
    );
    assert_eq!(done.operation, Operation::Disable);
    assert_eq!(methods, ["GET", "PATCH"]);

    // Deleted between the read and the write: absent, nothing created.
    let (done, methods) = deploy_fixture(
        Operation::Disable,
        &disabled,
        vec![
            Call::Get(200, stored(|_| {})),
            Call::Patch(disabled.clone(), 404),
        ],
    );
    assert_eq!(event(&done.unwrap()).0, RULE_ABSENT);
    assert_eq!(methods, ["GET", "PATCH"]);
}

/// A DISABLEMENT's `404` that is not the rule's not-found, to the read or
/// to the `PATCH`, fails the rule with `microsoft_defender_route_not_found`
/// and writes nothing: a rule that may still run is never skipped as absent
/// (microsoft-defender 1.11).
#[test]
fn microsoft_defender_a_disablement_behind_a_route_404_fails() {
    use opentide_connectors::connector::Operation;
    use opentide_connectors::microsoft_defender::ROUTE_NOT_FOUND;
    let disabled = golden("rule-microsoft-defender.disable.api.json");
    for body in route_404s() {
        let (done, methods) = deploy_fixture(
            Operation::Disable,
            &disabled,
            vec![Call::Get(404, body.clone())],
        );
        let failed = done.unwrap_err();
        assert_eq!(failed.failure.code, ROUTE_NOT_FOUND, "{body}");
        assert_eq!(failed.failure.status, Some(404));
        assert!(
            failed.failure.message.starts_with(&format!(
                "Graph refused to read detection rule {FIXTURE_ID}"
            )),
            "{failed:?}"
        );
        assert_eq!(methods, ["GET"]);

        let (done, methods) = deploy_fixture(
            Operation::Disable,
            &disabled,
            vec![
                Call::Get(200, stored(|_| {})),
                Call::PatchAnswered(disabled.clone(), 404, body.clone()),
            ],
        );
        let failed = done.unwrap_err();
        assert_eq!(failed.failure.code, ROUTE_NOT_FOUND, "{body}");
        assert!(
            failed.failure.message.starts_with(&format!(
                "Graph refused to disable detection rule {FIXTURE_ID}"
            )),
            "{failed:?}"
        );
        assert_eq!(methods, ["GET", "PATCH"]);
    }
}

/// An upsert's `404` to the read goes on to the create whatever its body:
/// only a DISABLEMENT and a DELETION read the rule's not-found.
#[test]
fn microsoft_defender_an_upserts_route_404_still_creates() {
    use opentide_connectors::connector::Operation;
    let (done, methods) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![
            Call::Get(404, route_404s()[0].clone()),
            Call::Post(update()),
        ],
    );
    assert!(done.is_ok(), "{done:?}");
    assert_eq!(methods, ["GET", "POST"]);
}

/// A DELETION's `DELETE`: a `204` deletes; the rule's not-found is a `404`
/// failure that is not the route's (the deploy reports it skipped); any
/// other `404` is `microsoft_defender_route_not_found` (microsoft-defender
/// 1.11).
#[test]
fn microsoft_defender_a_deletion_reads_only_its_own_not_found_as_gone() {
    use opentide_connectors::connector::Operation;
    use opentide_connectors::microsoft_defender::ROUTE_NOT_FOUND;
    let (done, methods) = deploy_fixture(
        Operation::Delete,
        &update(),
        vec![Call::Delete(204, String::new())],
    );
    assert!(done.is_ok(), "{done:?}");
    assert_eq!(methods, ["DELETE"]);
    for said in [
        graph_not_found(),
        format!(
            r#"{{"error":{{"message":"RULE {} DOES NOT EXIST"}}}}"#,
            FIXTURE_ID.to_uppercase()
        ),
    ] {
        let (done, _) = deploy_fixture(
            Operation::Delete,
            &update(),
            vec![Call::Delete(404, said.clone())],
        );
        let failed = done.unwrap_err();
        assert_eq!(failed.failure.status, Some(404), "{said}");
        assert_ne!(failed.failure.code, ROUTE_NOT_FOUND, "{said}");
    }
    for body in route_404s() {
        let (done, methods) = deploy_fixture(
            Operation::Delete,
            &update(),
            vec![Call::Delete(404, body.clone())],
        );
        let failed = done.unwrap_err();
        assert_eq!(failed.failure.code, ROUTE_NOT_FOUND, "{body}");
        assert_eq!(failed.failure.status, Some(404));
        assert_eq!(methods, ["DELETE"]);
    }
}

/// `retire-staging`'s delete of the fixture rule against *calls*.
fn retire_fixture(
    calls: Vec<Call>,
) -> Result<opentide_connectors::connector::Retired, opentide_connectors::connector::DeployError> {
    use opentide_connectors::connector::{Deployer, StagedDelete};
    let tenant = fixture_tenant(calls);
    let request = StagedDelete::new(FIXTURE_ID, "00000000-0000-4000-8003-0000000000d0");
    let done = block_on(async {
        MicrosoftDefender::new()
            .retire_staged(tenant.cx(), &request)
            .await
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    done
}

/// A retire's `DELETE`: a `204` is deleted, the rule's not-found is gone,
/// and any other `404` fails the copy with
/// `microsoft_defender_route_not_found` (microsoft-defender 1.11).
#[test]
fn microsoft_defender_a_retire_reads_only_its_own_not_found_as_gone() {
    use opentide_connectors::connector::Retired;
    use opentide_connectors::microsoft_defender::ROUTE_NOT_FOUND;
    assert!(matches!(
        retire_fixture(vec![Call::Delete(204, String::new())]),
        Ok(Retired::Deleted)
    ));
    assert!(matches!(
        retire_fixture(vec![Call::Delete(404, graph_not_found())]),
        Ok(Retired::Gone)
    ));
    for body in route_404s() {
        let failed = retire_fixture(vec![Call::Delete(404, body.clone())]).unwrap_err();
        assert_eq!(failed.failure.code, ROUTE_NOT_FOUND, "{body}");
        assert_eq!(failed.failure.status, Some(404));
    }
}

/// What a dry run with credentials learns of the fixture rule with *body*
/// (#3437, microsoft-defender-1.5, Dry run), against *calls* on a tenant
/// whose retries wait a millisecond: the preview, and the methods the
/// tenant received after the sign-in, which are only `GET`s.
fn preview_fixture(
    body: &Json,
    disabling: bool,
    calls: Vec<Call>,
) -> (
    Result<microsoft_defender::Deployed, opentide_connectors::connector::DeployError>,
    Vec<String>,
) {
    use opentide_connectors::connector::Deployer;
    let cassette = fixture_cassette(calls);
    let mut settings = microsoft_defender::http_settings();
    settings.retry.base_delay = std::time::Duration::from_millis(1);
    let tenant = Replayed::start_with(
        cassette,
        microsoft_defender::PLATFORM,
        GOLDEN_SETUP,
        "DEFENDER_CLIENT_SECRET",
        &settings,
    );
    let connector = MicrosoftDefender::new();
    let done = block_on(async {
        connector.open(tenant.cx()).await.unwrap();
        connector
            .preview(tenant.cx(), FIXTURE_ID, body, disabling)
            .await
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let methods = tenant
        .proxy
        .requests()
        .into_iter()
        .skip(1)
        .map(|request| request.method)
        .collect();
    (done, methods)
}

/// The dry run's three outcomes of an active rule, and a DISABLEMENT's
/// `absent` and `disable`, each from one `GET` and nothing written: the
/// comparison is the deploy's.
#[test]
fn microsoft_defender_a_dry_run_reads_and_never_writes() {
    use microsoft_defender::{Deployed, Sent};
    let just = |sent: Sent, changed: &[&str]| Deployed {
        sent,
        changed: changed.iter().map(|path| (*path).to_owned()).collect(),
    };
    // 404: a real run creates it, whatever the body; a DISABLEMENT finds
    // nothing to disable on the rule's not-found, and fails on another 404.
    let (done, methods) = preview_fixture(&update(), false, vec![Call::Get(404, String::new())]);
    assert_eq!(done.unwrap(), just(Sent::Created, &[]));
    assert_eq!(methods, ["GET"]);
    let (done, _) = preview_fixture(&update(), true, vec![Call::Get(404, graph_not_found())]);
    assert_eq!(done.unwrap(), just(Sent::Absent, &[]));
    let (done, _) = preview_fixture(&update(), true, vec![Call::Get(404, String::new())]);
    assert_eq!(
        done.unwrap_err().failure.code,
        microsoft_defender::ROUTE_NOT_FOUND
    );
    // Held as the body has it, in Graph's own form: unchanged.
    let (done, methods) = preview_fixture(&update(), false, vec![Call::Get(200, stored(|_| {}))]);
    assert_eq!(done.unwrap(), just(Sent::Unchanged, &[]));
    assert_eq!(methods, ["GET"]);
    // Changed on the tenant: an update naming the paths, and no PATCH.
    let held = stored(|rule| {
        rule["schedule"]["frequency"] = "PT3H".into();
        rule["detectionAction"]["alertTemplate"]["entityMappings"]["hosts"][0]["nameColumn"] =
            "HostName".into();
    });
    let (done, methods) = preview_fixture(&update(), false, vec![Call::Get(200, held)]);
    assert_eq!(
        done.unwrap(),
        just(
            Sent::Updated,
            &[
                "schedule.frequency",
                "detectionAction.alertTemplate.entityMappings"
            ]
        )
    );
    assert_eq!(methods, ["GET"]);
    // A DISABLEMENT of an enabled rule: the status would change.
    let mut disabled = update();
    disabled
        .as_object_mut()
        .unwrap()
        .insert("status".into(), Json::str("disabled"));
    let (done, methods) = preview_fixture(&disabled, true, vec![Call::Get(200, stored(|_| {}))]);
    assert_eq!(done.unwrap(), just(Sent::Updated, &["status"]));
    assert_eq!(methods, ["GET"]);
}

/// A `GET` Graph refuses (403) is the read's failure, `tenant_refused` with
/// Graph's status and message, and nothing is written.
#[test]
fn microsoft_defender_a_refused_read_fails_and_writes_nothing() {
    let refusal = r#"{"error":{"code":"Forbidden","message":"Insufficient privileges to complete the operation."}}"#;
    let (done, methods) = preview_fixture(&update(), false, vec![Call::Get(403, refusal.into())]);
    let failed = done.unwrap_err();
    assert_eq!(failed.failure.code, "tenant_refused");
    assert_eq!(failed.failure.status, Some(403));
    assert!(
        failed.failure.message.starts_with(&format!(
            "Graph refused to read detection rule {FIXTURE_ID} on tenant "
        )),
        "{failed:?}"
    );
    assert!(
        failed
            .failure
            .message
            .ends_with("HTTP 403 (Insufficient privileges to complete the operation.)"),
        "{failed:?}"
    );
    assert_eq!(methods, ["GET"]);
}

/// The dry run's `GET` is idempotent: a gateway's `503` is sent again, and
/// the read after it decides.
#[test]
fn microsoft_defender_a_dry_run_read_is_retried() {
    let (done, methods) = preview_fixture(
        &update(),
        false,
        vec![
            Call::Get(503, String::new()),
            Call::Get(503, String::new()),
            Call::Get(200, stored(|_| {})),
        ],
    );
    assert_eq!(done.unwrap().sent, microsoft_defender::Sent::Unchanged);
    assert_eq!(methods, ["GET", "GET", "GET"]);
}

/// `opentide drift`'s read of the fixture rule through *calls*: its audit, and
/// the methods the tenant received after the sign-in.
fn audit_fixture(
    expect: opentide_connectors::connector::Expect,
    disabled: bool,
    body: &Json,
    calls: Vec<Call>,
) -> (
    Result<opentide_connectors::connector::Audit, opentide_connectors::connector::AuditError>,
    Vec<String>,
) {
    use opentide_connectors::Platform;
    use opentide_connectors::connector::AuditRequest;
    let tenant = fixture_tenant(calls);
    let request = AuditRequest {
        uuid: None,
        rule_id: "00000000-0000-4000-8003-0000000000D0".into(),
        expect,
        disabled,
        body: body.clone(),
        compiled: None,
    };
    let connector = MicrosoftDefender::new();
    let audit = block_on(async {
        connector
            .auditor()
            .unwrap()
            .audit(tenant.cx(), &request)
            .await
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let methods = tenant
        .proxy
        .requests()
        .into_iter()
        .skip(1)
        .map(|request| request.method)
        .collect();
    (audit, methods)
}

/// The read is the `GET` of the deploy (the rule's `opentide-<uuid>` id, from
/// an upper-case uuid too), alone: the rule is in sync when the deploy would
/// write nothing, and a held `autoDisabled` is a difference at `status` for a
/// rule expected enabled, the very check the deploy calls.
#[test]
fn microsoft_defender_drift_reads_the_rule_and_the_deploys_check_decides() {
    use opentide_connectors::connector::{AuditState, Expect, Operation};
    let (audit, methods) = audit_fixture(
        Expect::Present,
        false,
        &update(),
        vec![Call::Get(200, stored(|_| {}))],
    );
    let audit = audit.unwrap();
    assert_eq!(audit.state, AuditState::InSync);
    assert_eq!(methods, ["GET"]);

    let auto = |rule: &mut serde_json::Value| rule["status"] = "autoDisabled".into();
    let (audit, methods) = audit_fixture(
        Expect::Present,
        false,
        &update(),
        vec![Call::Get(200, stored(auto))],
    );
    let audit = audit.unwrap();
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(
        audit
            .differences
            .iter()
            .map(|difference| difference.path.as_str())
            .collect::<Vec<_>>(),
        ["status"]
    );
    assert_eq!(methods, ["GET"]);
    // The deploy sees the same rule as changed at the same member, and
    // writes.
    let (done, _) = deploy_fixture(
        Operation::Update,
        &update(),
        vec![Call::Get(200, stored(auto)), Call::Patch(update(), 200)],
    );
    assert_eq!(
        event(&done.unwrap()).1,
        vec![("rule_id", FIXTURE_ID), ("changed", "status")]
    );
}

/// A rule expected disabled that Defender disabled itself is disabled: the
/// deploy leaves it, and drift agrees.
#[test]
fn microsoft_defender_an_auto_disabled_rule_expected_disabled_is_in_sync() {
    use opentide_connectors::connector::{AuditState, Expect, Operation};
    let mut body = update();
    body.as_object_mut()
        .unwrap()
        .insert("status".into(), Json::str("disabled"));
    let held = stored(|rule| rule["status"] = "autoDisabled".into());
    let (audit, _) = audit_fixture(
        Expect::Present,
        true,
        &body,
        vec![Call::Get(200, held.clone())],
    );
    assert_eq!(audit.unwrap().state, AuditState::InSync);
    let (done, methods) = deploy_fixture(Operation::Disable, &body, vec![Call::Get(200, held)]);
    assert!(done.unwrap().unchanged());
    assert_eq!(methods, ["GET"]);
}

/// A `404` that names the rule is the rule missing; a DISABLEMENT's absent
/// rule is in sync (nothing is created), a DELETION's is as it should be.
#[test]
fn microsoft_defender_a_404_naming_the_rule_is_a_missing_rule() {
    use opentide_connectors::connector::{AuditState, Expect};
    let said = format!(
        r#"{{"error":{{"code":"NotFound","message":"Detection rule {FIXTURE_ID} was not found."}}}}"#
    );
    let get = || vec![Call::Get(404, said.clone())];
    let (audit, methods) = audit_fixture(Expect::Present, false, &update(), get());
    let audit = audit.unwrap();
    assert_eq!(audit.state, AuditState::Missing);
    assert!(audit.differences.is_empty());
    assert_eq!(methods, ["GET"]);
    let (audit, _) = audit_fixture(Expect::Present, true, &update(), get());
    assert_eq!(audit.unwrap().state, AuditState::InSync);
    let (audit, _) = audit_fixture(Expect::Absent, false, &update(), get());
    assert_eq!(audit.unwrap().state, AuditState::InSync);
    // The rule is there, expected gone.
    let (audit, _) = audit_fixture(
        Expect::Absent,
        false,
        &update(),
        vec![Call::Get(200, stored(|_| {}))],
    );
    assert_eq!(audit.unwrap().state, AuditState::Lingering);
}

/// A `404` that does not name the rule is the route's (every rule of the
/// tenant would read alike), a refused credential is the tenant's, and an
/// answer that cannot be read is the rule's: none says `missing`.
#[test]
fn microsoft_defender_a_404_of_the_route_or_a_refusal_is_not_a_missing_rule() {
    use opentide_connectors::connector::{AuditFailure, Expect};
    let other = r#"{"error":{"code":"NotFound","message":"Resource not found for the segment 'detectionRule'."}}"#;
    let routes = route_404s();
    let (asp_net, proxy) = (routes[0].clone(), routes[2].clone());
    for (status, body, class, stops, reason) in [
        (
            404,
            other,
            AuditFailure::Route,
            true,
            "tenant route not found (HTTP 404)",
        ),
        (
            404,
            "",
            AuditFailure::Route,
            true,
            "tenant route not found (HTTP 404)",
        ),
        (
            404,
            &asp_net,
            AuditFailure::Route,
            true,
            "tenant route not found (HTTP 404)",
        ),
        (
            404,
            &proxy,
            AuditFailure::Route,
            true,
            "tenant route not found (HTTP 404)",
        ),
        (
            403,
            r#"{"error":{"code":"Forbidden","message":"no"}}"#,
            AuditFailure::Authentication,
            true,
            "credentials refused (HTTP 403)",
        ),
        (
            500,
            r#"{"error":{"code":"x","message":"down"}}"#,
            AuditFailure::Unavailable,
            false,
            "tenant unavailable (HTTP 500)",
        ),
        (
            200,
            "<html>a gateway</html>",
            AuditFailure::Unreadable,
            false,
            "answer not readable",
        ),
    ] {
        let (audit, methods) = audit_fixture(
            Expect::Present,
            false,
            &update(),
            vec![Call::Get(status, body.into())],
        );
        let error = audit.unwrap_err();
        assert_eq!(error.class, class, "{status}");
        assert_eq!(error.reason(), reason, "{status}");
        assert_eq!(error.stops_the_tenant(), stops, "{status}");
        assert_eq!(methods, ["GET"], "{status}");
    }
}
