//! `opentide drift`'s SentinelOne read-back over a stand-in console (wiremock).
//!
//! Every answer here is **synthetic**, written from the shapes `sentinel_one.rs`
//! already reads (`data`, `errors`) and the rule members its deploy writes.
//! None is a recorded SentinelOne answer
//! (`tests/fixtures/drift/sentinel_one/README.md`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_compile::Json;
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, Expect, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sentinel_one::{self, RULES_PATH, SentinelOne};
use opentide_connectors::{Environment, HttpClient, Tenant};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

/// Near 1.9e18: above 2^53, so a float would round it.
const RULE: &str = "1900000000000000001";

fn fixture(name: &str) -> Json {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift/sentinel_one")
        .join(name);
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

fn request(name: &str, expect: Expect, disabled: bool) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: RULE.into(),
        expect,
        disabled,
        body: fixture(name),
        compiled: None,
    }
}

/// Audits `request` against a console that answers every `GET` of the rules
/// with `reply`; the requests the console saw follow.
fn audit(
    request: &AuditRequest,
    reply: ResponseTemplate,
) -> (Result<Audit, AuditError>, Vec<(String, String)>) {
    block_on(async {
        let api = MockServer::start().await;
        Mock::given(method("GET"))
            .and(path(RULES_PATH))
            .respond_with(reply)
            .mount(&api)
            .await;
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}\"\napi_token = \"$S1_TOKEN\"\naccount_id = 4242\nsite_id = 0\n",
            api.uri()
        ))
        .unwrap();
        let env = Environment::from_pairs([("S1_TOKEN", "s1-token-only")]);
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
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let audited = Auditor::audit(&SentinelOne::default(), cx, request).await;
        let seen = api
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|seen| {
                (
                    seen.method.to_string(),
                    seen.url.query().unwrap_or_default().to_owned(),
                )
            })
            .collect();
        (audited, seen)
    })
    .unwrap()
}

fn ok(body: &str) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_raw(body.as_bytes().to_vec(), "application/json")
}

/// The held fixture as the console lists it: `{"data":[rule],"pagination":..}`.
fn listing(name: &str) -> String {
    let held = fixture(&format!("held/{name}.json"));
    format!(
        r#"{{"data":[{}],"pagination":{{"totalItems":1,"nextCursor":null}}}}"#,
        serde_json::to_string(&held).unwrap()
    )
}

#[test]
fn a_held_rule_is_compared_and_only_read() {
    let compiled = request("compiled.json", Expect::Present, false);
    let (audited, seen) = audit(&compiled, ok(&listing("as_console_answers")));
    assert_eq!(audited.unwrap().state, AuditState::InSync);
    // One read of the rule by its id, as text: no write method anywhere.
    assert_eq!(seen, vec![("GET".to_owned(), format!("ids={RULE}"))]);

    let (audited, _) = audit(&compiled, ok(&listing("query_edited_by_hand")));
    let audited = audited.unwrap();
    assert_eq!(audited.state, AuditState::Drifted);
    assert_eq!(audited.differences[0].path, "s1ql");
}

#[test]
fn the_id_is_read_as_text_and_never_a_float() {
    let compiled = request("compiled.json", Expect::Present, false);
    // The same rule with its id as a JSON number: found and in sync.
    let (audited, _) = audit(&compiled, ok(&listing("ids_as_numbers")));
    assert_eq!(audited.unwrap().state, AuditState::InSync);
    // A neighbour 1 away (equal as a float) is another rule: missing, not found.
    let neighbour = listing("as_console_answers").replace(RULE, "1900000000000000002");
    let (audited, _) = audit(&compiled, ok(&neighbour));
    assert_eq!(audited.unwrap().state, AuditState::Missing);
}

#[test]
fn an_empty_list_is_missing_unless_expected_disabled() {
    for (name, disabled, state) in [
        ("compiled.json", false, AuditState::Missing),
        ("compiled/disable.json", true, AuditState::InSync),
    ] {
        let (audited, _) = audit(
            &request(name, Expect::Present, disabled),
            ok(r#"{"data":[],"pagination":{"totalItems":0,"nextCursor":null}}"#),
        );
        assert_eq!(audited.unwrap().state, state, "{name}");
    }
    // A rule that should be gone, and is: in sync; one still there: lingering.
    let gone = AuditRequest {
        uuid: None,
        rule_id: RULE.into(),
        expect: Expect::Absent,
        disabled: false,
        body: Json::Null,
        compiled: None,
    };
    let (audited, _) = audit(&gone, ok(r#"{"data":[]}"#));
    assert_eq!(audited.unwrap().state, AuditState::InSync);
    let (audited, _) = audit(&gone, ok(&listing("as_console_answers")));
    assert_eq!(audited.unwrap().state, AuditState::Lingering);
}

#[test]
fn a_404_naming_the_rule_is_missing_and_any_other_404_is_the_tenants_route() {
    let compiled = request("compiled.json", Expect::Present, false);
    let named = format!(
        r#"{{"errors":[{{"code":4040001,"detail":"rule {RULE} was not found","title":"Resource not found"}}]}}"#
    );
    let (audited, _) = audit(
        &compiled,
        ResponseTemplate::new(404).set_body_raw(named.into_bytes(), "application/json"),
    );
    assert_eq!(audited.unwrap().state, AuditState::Missing);
    for answer in [
        r#"{"errors":[{"detail":"no such route","title":"Resource not found"}]}"#,
        r#"{"errors":[{"detail":"rule 19000000000000000012 was not found"}]}"#,
        "not json",
        "",
    ] {
        let error = audit(
            &compiled,
            ResponseTemplate::new(404).set_body_string(answer),
        )
        .0
        .unwrap_err();
        assert_eq!(error.class, AuditFailure::Route, "{answer}");
        assert!(error.stops_the_tenant());
    }
}

#[test]
fn refusals_and_unreadable_answers_are_their_class_never_a_pass() {
    let compiled = request("compiled.json", Expect::Present, false);
    for (status, class, stops) in [
        (401, AuditFailure::Authentication, true),
        (403, AuditFailure::Authentication, true),
        (400, AuditFailure::Refused, false),
        (200, AuditFailure::Unreadable, false),
    ] {
        let error = audit(
            &compiled,
            ResponseTemplate::new(status).set_body_string("<html>vendor text</html>"),
        )
        .0
        .unwrap_err();
        assert_eq!(error.class, class, "{status}");
        assert_eq!(error.stops_the_tenant(), stops, "{status}");
        assert!(!error.reason().contains("vendor"), "{}", error.reason());
    }
}

#[test]
fn an_id_deployment_state_cannot_have_written_is_refused_before_any_request() {
    let mut bad = request("compiled.json", Expect::Present, false);
    bad.rule_id = "1,2".into();
    let (audited, seen) = audit(&bad, ok(r#"{"data":[]}"#));
    assert_eq!(audited.unwrap_err().class, AuditFailure::Refused);
    assert!(seen.is_empty(), "{seen:?}");
}
