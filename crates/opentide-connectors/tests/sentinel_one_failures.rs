//! What SentinelOne's deploy and query calls report when the console refuses
//! or half-answers them (`_http_errors`): the error kind, the console's own
//! words, and never the API token. The console is a wiremock server.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::connector::{
    DeployError, DeployRequest, DeployScope, Deployer, Operation, QueryRequest, TenantContext,
    TimeWindow,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sentinel_one::{
    self, QUERY_PATH, QueryValidation, RULES_PATH, SentinelOne, SentinelOneError,
};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Tenant};
use serde_json::json;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

/// *work* on the process's runtime.
fn wait<F: Future>(work: F) -> F::Output {
    block_on(work).unwrap()
}

const TOKEN: &str = "s1-token-never-in-a-message";

/// Runs `body` with a tenant whose console is `api`.
fn with_tenant<T>(api: &MockServer, body: impl FnOnce(TenantContext<'_>) -> T) -> T {
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\napi_token = \"$S1_TOKEN\"\naccount_id = 4242\nsite_id = 0\n",
        api.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("S1_TOKEN", TOKEN)]);
    let settings = sentinel_one::http_settings();
    let tenant = Tenant::from_setup(
        sentinel_one::PLATFORM,
        "s1",
        &setup,
        &env,
        Mode::Required,
        &settings,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &settings, &env, None).unwrap();
    let cancel = CancellationToken::new();
    body(TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    })
}

/// A server that answers every `verb` to `route` with `reply`.
fn server(verb: &str, route: &str, reply: ResponseTemplate) -> MockServer {
    wait(async {
        let api = MockServer::start().await;
        Mock::given(method(verb))
            .and(path(route))
            .respond_with(reply)
            .mount(&api)
            .await;
        api
    })
}

fn deploy(
    api: &MockServer,
    operation: Operation,
    rule_id: &str,
    body: &[u8],
) -> Result<Option<String>, DeployError> {
    let request = DeployRequest::new(rule_id.to_owned(), operation, body.to_vec());
    with_tenant(api, |cx| wait(SentinelOne::default().deploy(cx, &request)))
        .map(|outcome| outcome.remote_id)
}

/// The console's refusal: its message, which names no secret, after its
/// code, scope and status are checked.
fn reason(error: &DeployError, code: &str, scope: DeployScope, status: Option<u16>) -> String {
    assert_eq!(error.failure.code, code, "{error:?}");
    assert_eq!(error.scope, scope, "{error:?}");
    assert_eq!(error.failure.status, status, "{error:?}");
    assert_eq!(error.failure.field("platform"), Some("sentinel_one"));
    assert!(!format!("{error} {error:?}").contains(TOKEN));
    error.failure.message.clone()
}

#[test]
fn the_deployer_reports_each_refusal_in_the_consoles_words() {
    let rule = br#"{"data": {"name": "r"}}"#;
    for (status, body, expected, code, scope, kept) in [
        (
            400,
            json!({"errors": ["bad"]}),
            "SentinelOne refused the rule (HTTP 400)",
            "sentinel_one_rule_invalid",
            DeployScope::Rule,
            Some(400),
        ),
        (
            401,
            json!({"errors": ["token"]}),
            "SentinelOne refused the API token (HTTP 401)",
            "sentinel_one_unauthorized",
            DeployScope::Tenant,
            Some(401),
        ),
        (
            500,
            json!({"errors": [{"code": 5}]}),
            "Unforeseen error with code [500]: {\"errors\":[{\"code\":5}]}",
            "sentinel_one_request_failed",
            DeployScope::Rule,
            Some(500),
        ),
        (
            200,
            json!({"data": {}}),
            "SentinelOne answered without the rule's id",
            "tenant_answer_invalid",
            DeployScope::Rule,
            None,
        ),
    ] {
        let api = server(
            "POST",
            RULES_PATH,
            ResponseTemplate::new(status).set_body_json(body),
        );
        let error = deploy(&api, Operation::Create, "", rule).unwrap_err();
        let reason = reason(&error, code, scope, kept);
        assert!(reason.starts_with(expected), "{status}: {reason}");
    }
    // A rule that is gone, on a request that names no rule UUID (the SDK's,
    // which the adoption seam does not look up), says how to clear its
    // deployment state.
    let api = server(
        "PUT",
        &format!("{RULES_PATH}/77"),
        ResponseTemplate::new(404),
    );
    let error = deploy(&api, Operation::Update, "77", rule).unwrap_err();
    let gone = reason(
        &error,
        "sentinel_one_rule_not_found",
        DeployScope::Rule,
        Some(404),
    );
    assert!(gone.contains("remove its sentinel_one entry"));
}

#[test]
fn the_deployer_creates_replaces_and_deletes_by_the_recorded_id() {
    let created = ResponseTemplate::new(200).set_body_json(json!({"data": {"id": " 9001 "}}));
    let api = server("POST", RULES_PATH, created);
    assert_eq!(
        deploy(&api, Operation::Create, "", b"{}")
            .unwrap()
            .as_deref(),
        Some("9001")
    );
    let replaced = ResponseTemplate::new(200).set_body_json(json!({"data": {"id": 9001}}));
    let api = server("PUT", &format!("{RULES_PATH}/9001"), replaced);
    assert_eq!(
        deploy(&api, Operation::Disable, "9001", b"{}")
            .unwrap()
            .as_deref(),
        Some("9001")
    );
    let api = server("DELETE", RULES_PATH, ResponseTemplate::new(200));
    wait(
        Mock::given(method("GET"))
            .and(path(RULES_PATH))
            .respond_with(listed(json!([])))
            .mount(&api),
    );
    assert_eq!(deploy(&api, Operation::Delete, "9001", b"").unwrap(), None);
    let sent = wait(api.received_requests()).unwrap();
    let [delete, read] = sent.as_slice() else {
        panic!("{sent:?}")
    };
    let filter: serde_json::Value = serde_json::from_slice(&delete.body).unwrap();
    assert_eq!(filter["filter"]["ids"], json!([9001]), "{filter}");
    assert_eq!(read.url.query(), Some("ids=9001"));
    // Nothing is sent for an id that is not a number or a body that is not JSON.
    let api = server("DELETE", RULES_PATH, ResponseTemplate::new(200));
    let error = deploy(&api, Operation::Delete, "ru-1", b"").unwrap_err();
    assert_eq!(
        reason(&error, "deployment_id_invalid", DeployScope::Rule, None),
        "deployment id \"ru-1\" is not a number"
    );
    let error = deploy(&api, Operation::Create, "", b"{not json")
        .unwrap_err()
        .into_connector();
    let ConnectorError::Setup { message, .. } = &error else {
        panic!("{error:?}")
    };
    assert!(
        message.starts_with("the compiled rule is not JSON"),
        "{message}"
    );
    assert!(wait(api.received_requests()).unwrap().is_empty());
}

/// What the console answers a filter that names an id it does not hold
/// (the vendor's notes on its Custom Detection Rule API, #3849).
fn not_found_400() -> ResponseTemplate {
    ResponseTemplate::new(400).set_body_json(json!({"errors": [{
        "code": 4_000_010,
        "title": "Validation Error",
        "detail": "Could not find rule with id: 9001",
    }]}))
}

/// The read of rule 9001 answered `200` with *data*, as drift reads it.
fn listed(data: serde_json::Value) -> ResponseTemplate {
    ResponseTemplate::new(200)
        .set_body_json(json!({"data": data, "pagination": {"totalItems": 0, "nextCursor": null}}))
}

/// A request as (method, query).
type Sent = Vec<(String, Option<String>)>;

/// The delete of rule 9001 through the deployer, its `DELETE`s answered
/// *deletes* and the reads of the rule *reads*, each answer once and in
/// order: the outcome, and the requests sent.
fn delete_answered_in_turn(
    deletes: Vec<ResponseTemplate>,
    reads: Vec<ResponseTemplate>,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    Sent,
) {
    let api = wait(async {
        let api = MockServer::start().await;
        for (verb, answers) in [("DELETE", deletes), ("GET", reads)] {
            for answer in answers {
                Mock::given(method(verb))
                    .and(path(RULES_PATH))
                    .respond_with(answer)
                    .up_to_n_times(1)
                    .mount(&api)
                    .await;
            }
        }
        api
    });
    let request = DeployRequest::new("9001".to_owned(), Operation::Delete, Vec::new());
    let done = with_tenant(&api, |cx| wait(SentinelOne::default().deploy(cx, &request)));
    let sent = wait(api.received_requests())
        .unwrap()
        .iter()
        .map(|request| {
            (
                request.method.to_string(),
                request.url.query().map(str::to_owned),
            )
        })
        .collect();
    (done, sent)
}

/// The delete of rule 9001 through the deployer, its `DELETE` answered
/// *delete* and the read of the rule *read*: the outcome, and the requests
/// sent.
fn delete_answered(
    delete: ResponseTemplate,
    read: ResponseTemplate,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    Sent,
) {
    delete_answered_in_turn(vec![delete], vec![read])
}

/// The requests of a delete that read the rule after each of its *passes*
/// `DELETE`s.
fn deleted_then_read(passes: usize) -> Sent {
    let pass = [
        ("DELETE".to_owned(), None),
        ("GET".to_owned(), Some("ids=9001".to_owned())),
    ];
    std::iter::repeat_n(pass, passes).flatten().collect()
}

/// The console's `200` to a `DELETE` that matched one rule.
fn affected_1() -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(json!({"data": {"affected": 1}}))
}

/// A REMOVED rule the console no longer holds (#3849): its `DELETE` answers
/// `400` "Could not find rule with id" (or `404`, or `200` with `affected`
/// `0`), which do not tell it from a route's, so the rule is read as drift
/// reads it; a `200` that does not list it confirms it gone: the deploy is
/// [`RULE_GONE`](opentide_connectors::connector::RULE_GONE), not a delete.
#[test]
fn a_delete_of_a_rule_the_read_confirms_gone_is_gone() {
    for delete in [
        not_found_400(),
        ResponseTemplate::new(404).set_body_json(json!({"errors": [{"code": 4_040_000}]})),
        ResponseTemplate::new(200).set_body_json(json!({"data": {"affected": 0}})),
    ] {
        let (done, sent) = delete_answered(delete, listed(json!([])));
        let done = done.unwrap();
        assert!(done.gone());
        let events: Vec<_> = done
            .events
            .iter()
            .map(|event| (event.name.as_str(), event.fields.clone()))
            .collect();
        assert_eq!(
            events,
            [("rule_gone", vec![("rule_id".to_owned(), "9001".to_owned())])]
        );
        assert_eq!(done.remote_id, None);
        assert_eq!(sent, deleted_then_read(1));
    }
    // A rule of another id listed is not this one.
    let (done, _) = delete_answered(not_found_400(), listed(json!([{"id": "90010"}])));
    assert!(done.unwrap().gone());
}

/// A `DELETE` that matched the rule (`affected` of `1` or more, or an
/// answer that does not say) is read back too, since the console counts a
/// rule it only disabled (#3849); a read that does not list the rule makes
/// it deleted, not gone. Any other refusal fails the rule with its code,
/// and reads nothing.
#[test]
fn a_delete_the_console_took_is_read_back_and_one_it_refused_is_not() {
    for body in [
        json!({"data": {"affected": 1}}),
        json!({"data": {"affected": 2}}),
        json!({"data": {"affected": "0"}}),
        json!({"data": {}}),
        json!([]),
    ] {
        let (done, sent) = delete_answered(
            ResponseTemplate::new(200).set_body_json(body.clone()),
            listed(json!([])),
        );
        let done = done.unwrap();
        assert!(!done.gone(), "{body}");
        assert!(done.events.is_empty(), "{body}");
        assert_eq!(done.remote_id, None);
        assert_eq!(sent, deleted_then_read(1), "{body}");
    }
    for (status, code, scope) in [
        (401, "sentinel_one_unauthorized", DeployScope::Tenant),
        (403, "sentinel_one_request_failed", DeployScope::Rule),
        (500, "sentinel_one_request_failed", DeployScope::Rule),
    ] {
        let (done, sent) = delete_answered(
            ResponseTemplate::new(status).set_body_json(json!({"errors": [{"code": status}]})),
            listed(json!([])),
        );
        reason(&done.unwrap_err(), code, scope, Some(status));
        assert_eq!(sent, [("DELETE".to_owned(), None)], "{status}");
    }
}

/// A rule the console still lists after a `200` `DELETE` (one it only
/// disabled, #3849) is deleted again and read again: once a read omits it,
/// it is deleted, whatever the later `DELETE` answered (`200`, or `400`
/// "Could not find rule with id", or `affected` `0`, since the earlier pass
/// matched it).
#[test]
fn a_rule_the_console_still_lists_after_a_delete_is_deleted_again() {
    let disabled = || listed(json!([{"id": "9001", "status": "Disabled"}]));
    for second in [
        affected_1(),
        not_found_400(),
        ResponseTemplate::new(200).set_body_json(json!({"data": {"affected": 0}})),
    ] {
        let (done, sent) = delete_answered_in_turn(
            vec![affected_1(), second],
            vec![disabled(), listed(json!([]))],
        );
        let done = done.unwrap();
        assert!(!done.gone());
        assert!(done.events.is_empty());
        assert_eq!(sent, deleted_then_read(2));
    }
    // Listed after the first and the second pass, gone after the third.
    let (done, sent) = delete_answered_in_turn(
        vec![affected_1(), affected_1(), affected_1()],
        vec![disabled(), disabled(), listed(json!([]))],
    );
    assert!(!done.unwrap().gone());
    assert_eq!(sent, deleted_then_read(3));
}

/// A rule the console still lists after three `200` `DELETE`s fails, and
/// keeps its id (#3849); so does one whose read after a `200` does not show
/// it gone, and one whose second `DELETE` the console refuses (that
/// refusal's code, nothing more read). A later pass's `400` while the read
/// still lists the rule fails with that `400` and what the read showed.
#[test]
fn a_delete_the_console_does_not_finish_fails() {
    let active = || listed(json!([{"id": "9001", "status": "Active"}]));
    let (done, sent) = delete_answered_in_turn(
        vec![affected_1(), affected_1(), affected_1(), affected_1()],
        vec![active(), active(), active(), listed(json!([]))],
    );
    let error = done.unwrap_err();
    assert_eq!(
        reason(
            &error,
            "sentinel_one_request_failed",
            DeployScope::Rule,
            Some(200)
        ),
        "Unforeseen error with code [200]: the delete answered {\"data\":{\"affected\":1}}; \
         the console still lists the rule (Active) after 3 deletes"
    );
    assert_eq!(sent, deleted_then_read(3));

    for (read, shown) in [
        (
            ResponseTemplate::new(500),
            "reading the rule back answered HTTP 500, which does not show it gone",
        ),
        (
            ResponseTemplate::new(404).set_body_json(json!({"errors": [{"detail": "9001"}]})),
            "reading the rule back answered HTTP 404, which does not show it gone",
        ),
        (
            ResponseTemplate::new(200).set_body_string("<html>gateway</html>"),
            "reading the rule back answered HTTP 200 without a readable list of rules",
        ),
    ] {
        let (done, sent) = delete_answered(affected_1(), read);
        let error = done.unwrap_err();
        assert_eq!(
            reason(
                &error,
                "sentinel_one_request_failed",
                DeployScope::Rule,
                Some(200)
            ),
            format!(
                "Unforeseen error with code [200]: the delete answered \
                 {{\"data\":{{\"affected\":1}}}}; {shown}"
            )
        );
        assert_eq!(sent, deleted_then_read(1), "{shown}");
    }

    let (done, sent) = delete_answered_in_turn(
        vec![
            affected_1(),
            ResponseTemplate::new(500).set_body_json(json!({"errors": [{"code": 5}]})),
        ],
        vec![active(), listed(json!([]))],
    );
    reason(
        &done.unwrap_err(),
        "sentinel_one_request_failed",
        DeployScope::Rule,
        Some(500),
    );
    let mut expected = deleted_then_read(1);
    expected.push(("DELETE".to_owned(), None));
    assert_eq!(sent, expected);

    let (done, sent) = delete_answered_in_turn(
        vec![affected_1(), not_found_400()],
        vec![active(), active()],
    );
    let error = done.unwrap_err();
    reason(
        &error,
        "sentinel_one_rule_invalid",
        DeployScope::Rule,
        Some(400),
    );
    assert!(
        error
            .failure
            .field("detail")
            .unwrap()
            .ends_with("; the console still lists the rule (Active)"),
        "{error:?}"
    );
    assert_eq!(sent, deleted_then_read(2));
}

/// A read that does not confirm the rule gone fails the rule with the
/// `DELETE`'s answer and what the read showed (#3849): the rule still
/// listed, a read answered otherwise than 2xx, a 2xx that is not the
/// console's envelope or has a further page.
#[test]
fn a_delete_the_read_does_not_confirm_gone_fails() {
    let not_2xx = |status| {
        format!("reading the rule back answered HTTP {status}, which does not show it gone")
    };
    let unreadable = "reading the rule back answered HTTP 200 without a readable list of rules";
    for (read, shown) in [
        (
            listed(json!([{"id": "9001", "name": "held"}])),
            "the console still lists the rule".to_owned(),
        ),
        (
            listed(json!([{"id": "9001", "status": "Active"}])),
            "the console still lists the rule (Active)".to_owned(),
        ),
        (
            ResponseTemplate::new(404).set_body_json(json!({"errors": [{"detail": "9001"}]})),
            not_2xx(404),
        ),
        (ResponseTemplate::new(500), not_2xx(500)),
        (
            ResponseTemplate::new(200)
                .set_body_json(json!({"data": [], "pagination": {"nextCursor": "abc"}})),
            unreadable.to_owned(),
        ),
        // An error in any form, not only a list of them.
        (
            ResponseTemplate::new(200)
                .set_body_json(json!({"data": [], "errors": {"detail": "denied"}})),
            unreadable.to_owned(),
        ),
        (
            ResponseTemplate::new(200).set_body_string("<html>gateway</html>"),
            unreadable.to_owned(),
        ),
    ] {
        let (done, sent) = delete_answered(not_found_400(), read);
        let error = done.unwrap_err();
        reason(
            &error,
            "sentinel_one_rule_invalid",
            DeployScope::Rule,
            Some(400),
        );
        assert_eq!(
            error.failure.field("detail"),
            Some(
                format!(
                    "{{\"errors\":[{{\"code\":4000010,\"detail\":\"Could not find rule with id: \
                     9001\",\"title\":\"Validation Error\"}}]}}; {shown}"
                )
                .as_str()
            )
        );
        assert_eq!(sent, deleted_then_read(1), "{shown}");
    }
    // A `404` keeps its own code; a `200` that matched no rule fails as
    // unforeseen, with the console's answer.
    let (done, _) = delete_answered(
        ResponseTemplate::new(404).set_body_string("no route"),
        ResponseTemplate::new(404),
    );
    let error = done.unwrap_err();
    reason(
        &error,
        "sentinel_one_rule_not_found",
        DeployScope::Rule,
        Some(404),
    );
    assert_eq!(
        error.failure.field("detail"),
        Some(format!("no route; {}", not_2xx(404)).as_str())
    );
    let (done, _) = delete_answered(
        ResponseTemplate::new(200).set_body_json(json!({"data": {"affected": 0}})),
        listed(json!([{"id": 9001}])),
    );
    let error = done.unwrap_err();
    let message = reason(
        &error,
        "sentinel_one_request_failed",
        DeployScope::Rule,
        Some(200),
    );
    assert_eq!(
        message,
        "Unforeseen error with code [200]: the delete matched no rule: \
         {\"data\":{\"affected\":0}}; the console still lists the rule"
    );
}

#[test]
fn a_query_check_the_console_cannot_run_is_refused_or_unforeseen() {
    let now = jiff::Timestamp::from_second(1_800_000_000).unwrap();
    let refused = ResponseTemplate::new(400)
        .set_body_json(json!({"errors": [{"detail": "unknown field src.x"}]}));
    let api = server("POST", QUERY_PATH, refused);
    let outcome = with_tenant(&api, |cx| {
        wait(SentinelOne::default().validate_query(cx, "src.x = 1", now))
    });
    assert_eq!(
        outcome.unwrap(),
        QueryValidation::Refused("unknown field src.x".into())
    );

    let api = server(
        "POST",
        QUERY_PATH,
        ResponseTemplate::new(500).set_body_string("down"),
    );
    let outcome = with_tenant(&api, |cx| {
        wait(SentinelOne::default().validate_query(cx, "src.x = 1", now))
    });
    let Err(SentinelOneError::Unforeseen { status, context }) = outcome else {
        panic!("{outcome:?}")
    };
    assert_eq!((status, context.as_str()), (500, "down"));

    // A 200 that is no PowerQuery answer did not run the query.
    for body in ["{}", r#"{"message":"slow down"}"#] {
        let api = server(
            "POST",
            QUERY_PATH,
            ResponseTemplate::new(200).set_body_string(body),
        );
        let outcome = with_tenant(&api, |cx| {
            wait(SentinelOne::default().validate_query(cx, "src.x = 1", now))
        });
        assert!(
            matches!(
                outcome,
                Err(SentinelOneError::Unforeseen { status: 200, .. })
            ),
            "{body}: {outcome:?}"
        );
    }
}

#[test]
fn a_powerquery_answered_without_json_or_without_an_id_is_refused() {
    let window = TimeWindow::check(jiff::Timestamp::from_second(1_800_000_000).unwrap());
    let request = QueryRequest::new("src.x = 1", "powerquery", window);
    for (reply, expected) in [
        (
            ResponseTemplate::new(200).set_body_string("<html><title>Gateway</title></html>"),
            "SentinelOne did not answer the PowerQuery on s1 with JSON",
        ),
        (
            ResponseTemplate::new(200).set_body_json(json!({"data": {"status": "RUNNING"}})),
            "SentinelOne returned no query id on s1",
        ),
    ] {
        let api = server("POST", QUERY_PATH, reply);
        let error =
            with_tenant(&api, |cx| wait(SentinelOne::default().run(cx, &request))).unwrap_err();
        // Not understood, so no verdict on the query (#4683).
        let ConnectorError::Inconclusive { message, .. } = &error else {
            panic!("{error:?}")
        };
        assert_eq!(message, expected);
    }
}

#[test]
fn a_2xx_json_answer_an_error_quotes_never_shows_the_token() {
    // The console echoes the request's `Authorization` in a 2xx JSON answer
    // the connector cannot use: each error quoting it shows `***`.
    let echo = |status: u16| {
        move |request: &wiremock::Request| {
            let seen = request
                .headers
                .get("authorization")
                .and_then(|value| value.to_str().ok())
                .unwrap_or_default()
                .to_owned();
            ResponseTemplate::new(status).set_body_json(json!({"data": {"seen": seen}}))
        }
    };
    let api = wait(async {
        let api = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path(RULES_PATH))
            .respond_with(echo(200))
            .mount(&api)
            .await;
        Mock::given(method("POST"))
            .and(path(QUERY_PATH))
            .respond_with(echo(201))
            .mount(&api)
            .await;
        api
    });
    let created = deploy(&api, Operation::Create, "r1", br#"{"data": {}}"#).unwrap_err();
    let shown = format!("{created} {created:?} {}", created.failure.message);
    assert!(shown.contains("ApiToken ***"), "{shown}");
    assert!(!shown.contains(TOKEN), "{shown}");
    let now = jiff::Timestamp::from_second(1_800_000_000).unwrap();
    let checked = with_tenant(&api, |cx| {
        wait(SentinelOne::default().validate_query(cx, "src.x = 1", now))
    });
    let Err(SentinelOneError::Unforeseen { status, context }) = checked else {
        panic!("{checked:?}")
    };
    assert_eq!(status, 201);
    assert!(context.contains("ApiToken ***"), "{context}");
    assert!(!context.contains(TOKEN), "{context}");
}

/// A PowerQuery answered 401 is the API token's refusal, not the query's:
/// `validate query --live` fails the tenant on it (#1658, E8). Any other
/// refusal stays the query's.
#[test]
fn a_powerquery_answered_401_is_the_tokens_refusal() {
    let window = TimeWindow::check(jiff::Timestamp::from_second(1_800_000_000).unwrap());
    let request = QueryRequest::new("src.x = 1", "powerquery", window);
    let reply = ResponseTemplate::new(401)
        .set_body_json(json!({"errors": [{"title": "Authentication Failed"}]}));
    let api = server("POST", QUERY_PATH, reply);
    let error = with_tenant(&api, |cx| wait(SentinelOne::default().run(cx, &request))).unwrap_err();
    let ConnectorError::Authentication { message, .. } = &error else {
        panic!("{error:?}")
    };
    assert_eq!(
        message,
        "SentinelOne refused the API token on s1 (HTTP 401): Authentication Failed"
    );
    let reply = ResponseTemplate::new(400)
        .set_body_json(json!({"errors": [{"detail": "unknown field src.x"}]}));
    let api = server("POST", QUERY_PATH, reply);
    let error = with_tenant(&api, |cx| wait(SentinelOne::default().run(cx, &request))).unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
}

/// A setting the block stopped sending (the compiler leaves it out of the
/// body) is cleared by the `PUT` replacing the rule (assumed of the
/// console): the update is that one request, of the compiled body, with
/// nothing read from the rule and merged into it.
#[test]
fn an_update_is_one_put_of_the_compiled_body() {
    let body = br#"{"data":{"name":"r"},"filter":{"siteIds":[1]}}"#;
    let replaced = ResponseTemplate::new(200).set_body_json(json!({"data": {"id": 9001}}));
    let api = server("PUT", &format!("{RULES_PATH}/9001"), replaced);
    deploy(&api, Operation::Update, "9001", body).unwrap();
    let sent = wait(api.received_requests()).unwrap();
    let [put] = sent.as_slice() else {
        panic!("{sent:?}")
    };
    assert_eq!(put.method.as_str(), "PUT");
    assert_eq!(put.body, body);
}
