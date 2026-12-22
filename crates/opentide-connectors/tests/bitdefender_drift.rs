//! `opentide drift`'s Bitdefender read-back over a stand-in GravityZone: a
//! wiremock server that answers JSON-RPC `getCustomRulesList`. Every answer is
//! **synthetic**, written from the members `bitdefender.rs` already reads
//! (`result.items`, `pagesCount`); none is a recorded GravityZone answer
//! (`tests/fixtures/drift/bitdefender/README.md`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};

use opentide_compile::Json;
use opentide_connectors::bitdefender::{self, Bitdefender};
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, Expect, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Environment, HttpClient, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

/// A marker request: the platform is told a new run begins.
const NEW_RUN: &str = "NEW-RUN";
const RULE: &str = "6372b7a3897aaa77ee021642";

fn fixture(name: &str) -> Json {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift/bitdefender")
        .join(name);
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

/// The held fixture as the list answers it for `id`.
fn held_for(id: &str) -> Value {
    let mut held = serde_json::to_value(fixture("held/as_gravityzone_answers.json")).unwrap();
    held["id"] = id.into();
    held
}

fn request(id: &str, body: Json, expect: Expect, disabled: bool) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: id.into(),
        expect,
        disabled,
        body,
        compiled: None,
    }
}

/// What the stand-in answers to the request `body`.
type Answer = Box<dyn Fn(&Value) -> ResponseTemplate + Send + Sync>;

#[derive(Clone)]
struct Fake {
    answer: Arc<Answer>,
    seen: Arc<Mutex<Vec<Value>>>,
}

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let body: Value = serde_json::from_slice(&request.body).unwrap();
        self.seen.lock().unwrap().push(body.clone());
        (self.answer)(&body)
    }
}

/// A listing page: `items` of the `page` of `pages`.
fn page(items: &[Value], pages: u64) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(json!({
        "jsonrpc": "2.0",
        "id": "x",
        "result": {"page": 1, "pagesCount": pages, "perPage": 100, "total": items.len(), "items": items}
    }))
}

fn rpc_error(code: i64, message: &str) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(json!({
        "jsonrpc": "2.0", "id": "x", "error": {"code": code, "message": message}
    }))
}

/// A stand-in tenant answering with `answer`: audits every request in
/// `requests` on one tenant (one run), and returns each verdict with the
/// JSON-RPC bodies the console received.
fn audit_all(
    requests: &[AuditRequest],
    answer: impl Fn(&Value) -> ResponseTemplate + Send + Sync + 'static,
) -> (Vec<Result<Audit, AuditError>>, Vec<Value>) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(MockServer::start());
    let fake = Fake {
        answer: Arc::new(Box::new(answer)),
        seen: Arc::default(),
    };
    runtime.block_on(
        Mock::given(wiremock::matchers::method("POST"))
            .respond_with(fake.clone())
            .mount(&server),
    );
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "ssl = false\nurl = \"{}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n",
        server.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("NO_PROXY", "*"), ("GRAVITYZONE_API_KEY", "key")]);
    let tenant = Tenant::from_setup(
        "bitdefender",
        "gravityzone-eu",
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
    let platform = Bitdefender::default();
    let audited = requests
        .iter()
        .map(|request| {
            // A request whose rule id is "NEW-RUN" only starts a run.
            if request.rule_id == NEW_RUN {
                platform.begin_run();
                return Ok(Audit::without_held(AuditState::InSync, Vec::new()));
            }
            block_on(async { Auditor::audit(&platform, cx, request).await }).unwrap()
        })
        .collect();
    let seen = fake.seen.lock().unwrap().clone();
    (audited, seen)
}

fn present(id: &str) -> AuditRequest {
    request(id, fixture("compiled.json"), Expect::Present, false)
}

fn disabled(id: &str) -> AuditRequest {
    request(id, fixture("compiled/disable.json"), Expect::Present, true)
}

#[test]
fn a_run_of_many_rules_lists_the_tenant_once_and_only_reads() {
    let mut other = held_for("aaaaaaaaaaaaaaaaaaaaaaaa");
    other["name"] = "another".into();
    let items = vec![held_for(RULE), other];
    let requests: Vec<AuditRequest> = (0..7).map(|_| present(RULE)).collect();
    let (audited, seen) = audit_all(&requests, move |_| page(&items, 1));
    assert!(
        audited
            .iter()
            .all(|audit| audit.as_ref().unwrap().state == AuditState::InSync)
    );
    assert_eq!(seen.len(), 1, "one listing for seven rules: {seen:?}");
    assert_eq!(seen[0]["method"], "getCustomRulesList");
    // `type: 1`, or the list is the exclusions.
    assert_eq!(seen[0]["params"]["type"], 1);
}

#[test]
fn a_rule_is_found_on_a_later_page_and_every_page_is_read_once_per_run() {
    let mut first = held_for("aaaaaaaaaaaaaaaaaaaaaaaa");
    first["name"] = "another".into();
    let items = [vec![first], vec![held_for(RULE)]];
    let requests = [present(RULE), present("aaaaaaaaaaaaaaaaaaaaaaaa")];
    let (audited, seen) = audit_all(&requests, move |body| {
        let at = usize::try_from(body["params"]["page"].as_u64().unwrap()).unwrap();
        page(&items[at - 1], 2)
    });
    // The second rule's held body differs from the fixture's name only.
    assert_eq!(audited[0].as_ref().unwrap().state, AuditState::InSync);
    assert_eq!(seen.len(), 2, "{seen:?}");
    assert_eq!(seen[0]["params"]["page"], 1);
    assert_eq!(seen[1]["params"]["page"], 2);
}

#[test]
fn an_id_absent_from_a_complete_listing_is_missing() {
    let items = vec![held_for("aaaaaaaaaaaaaaaaaaaaaaaa")];
    let (audited, _) = audit_all(&[present(RULE)], move |_| page(&items, 1));
    assert_eq!(audited[0].as_ref().unwrap().state, AuditState::Missing);
    // An empty, complete listing too.
    let (audited, _) = audit_all(&[present(RULE)], |_| page(&[], 1));
    assert_eq!(audited[0].as_ref().unwrap().state, AuditState::Missing);
}

#[test]
fn a_rule_expected_disabled_is_in_sync_held_disabled_or_absent() {
    let mut held = held_for(RULE);
    held["settings"]["status"] = 0.into();
    let (audited, _) = audit_all(&[disabled(RULE)], move |_| page(&[held.clone()], 1));
    assert_eq!(audited[0].as_ref().unwrap().state, AuditState::InSync);
    let (audited, _) = audit_all(&[disabled(RULE)], |_| page(&[], 1));
    assert_eq!(audited[0].as_ref().unwrap().state, AuditState::InSync);
    // Held and still active: drifted at the status.
    let (audited, _) = audit_all(&[disabled(RULE)], |_| page(&[held_for(RULE)], 1));
    let audited = audited[0].as_ref().unwrap();
    assert_eq!(audited.state, AuditState::Drifted);
    assert_eq!(audited.differences[0].path, "settings.status");
}

#[test]
fn a_rule_expected_gone_is_lingering_when_held_and_in_sync_when_absent() {
    let gone = request(RULE, Json::Null, Expect::Absent, false);
    let (audited, _) = audit_all(std::slice::from_ref(&gone), |_| page(&[held_for(RULE)], 1));
    assert_eq!(audited[0].as_ref().unwrap().state, AuditState::Lingering);
    let (audited, _) = audit_all(&[gone], |_| page(&[], 1));
    assert_eq!(audited[0].as_ref().unwrap().state, AuditState::InSync);
}

#[test]
fn a_listing_that_fails_part_way_is_never_missing() {
    // Page 2 of 2 is refused: neither rule is missing, though the first
    // page held neither of them; and the failure is kept, not retried.
    let requests = [present(RULE), present(RULE)];
    let (audited, seen) = audit_all(&requests, |body| {
        if body["params"]["page"] == 1 {
            page(&[], 2)
        } else {
            rpc_error(-32000, "server error")
        }
    });
    for audit in &audited {
        let error = audit.as_ref().unwrap_err();
        assert_eq!(error.class, AuditFailure::Refused);
        assert!(!error.stops_the_tenant());
    }
    assert_eq!(
        seen.len(),
        2,
        "the failed listing is not read again: {seen:?}"
    );
}

#[test]
fn answers_that_are_no_listing_are_unreadable_never_missing() {
    for result in [
        json!(null),
        json!({}),
        json!({"items": []}),
        json!({"items": [], "pagesCount": "1"}),
        json!({"items": [], "pagesCount": -1}),
        json!({"items": ["x"], "pagesCount": 1}),
        json!({"items": [{"name": "no id"}], "pagesCount": 1}),
        json!({"items": [held_for(RULE), held_for(RULE)], "pagesCount": 1}),
        // A total that is not a count (no total at all leaves completeness
        // to `pagesCount`).
        json!({"items": [], "pagesCount": 1, "total": -1}),
        json!({"items": [], "pagesCount": 1, "total": "0"}),
        json!({"items": [], "pagesCount": 1, "total": 1.5}),
    ] {
        let template = result.clone();
        let (audited, _) = audit_all(&[present(RULE)], move |_| {
            ResponseTemplate::new(200)
                .set_body_json(json!({"jsonrpc": "2.0", "id": "x", "result": template}))
        });
        let error = audited[0].as_ref().unwrap_err();
        assert_eq!(error.class, AuditFailure::Unreadable, "{result}");
    }
}

#[test]
fn a_refused_key_or_a_console_without_the_incidents_api_stops_the_tenant() {
    for (answer, class) in [
        (ResponseTemplate::new(401), AuditFailure::Authentication),
        (ResponseTemplate::new(403), AuditFailure::Authentication),
        (
            rpc_error(-32001, "not allowed"),
            AuditFailure::Authentication,
        ),
        (rpc_error(-32601, "no method"), AuditFailure::Route),
    ] {
        let (audited, _) = audit_all(&[present(RULE)], move |_| answer.clone());
        let error = audited[0].as_ref().unwrap_err();
        assert_eq!(error.class, class);
        assert!(error.stops_the_tenant());
        // The reason is the class, never the vendor's text.
        assert!(!error.reason().contains("allowed"), "{}", error.reason());
    }
}

#[test]
fn a_run_lists_once_and_a_second_run_after_begin_run_lists_again() {
    let items = vec![held_for(RULE)];
    let marker = request(NEW_RUN, Json::Null, Expect::Absent, false);
    let requests = [
        marker.clone(),
        present(RULE),
        present(RULE),
        present(RULE),
        marker,
        present(RULE),
        present(RULE),
    ];
    let (audited, seen) = audit_all(&requests, move |_| page(&items, 1));
    assert!(audited.iter().all(Result::is_ok));
    assert_eq!(seen.len(), 2, "two runs, one listing each: {seen:?}");
    // Without `begin_run` between them, the same rules list once.
    let items = vec![held_for(RULE)];
    let (_, seen) = audit_all(&[present(RULE), present(RULE)], move |_| page(&items, 1));
    assert_eq!(seen.len(), 1);
}
