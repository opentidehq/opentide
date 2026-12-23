//! `opentide drift`'s Sysdig read-back over a replayed stand-in tenant.
//!
//! The tenant is the recorded stand-in's address (`tests/cassettes/sysdig/deploy.json`); every
//! answer here is **synthetic**, written from the shapes `sysdig.rs` already reads (a rule
//! object, a list of policies with `ruleNames`, an error with a `message`). None is a recorded
//! Sysdig answer (`tests/fixtures/drift/sysdig/README.md`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use opentide_cassette::{Body, Cassette, Interaction};
use opentide_compile::Json;
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, Expect, KindAuditor,
    KindFinding, KindRequest, TenantContext,
};
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{self, Sysdig};
use opentide_workspace::state::sysdig::Recorded;
use tokio_util::sync::CancellationToken;

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");
const SETUP: &str = r#"
ssl = true
url = "https://sysdig-tenant.invalid/"
api_token = "$SYSDIG_SECURE_API_TOKEN"
"#;
const RULE: &str = "4242";
const NAME: &str = "Netcat Spawned";

fn fixture(name: &str) -> Json {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift/sysdig")
        .join(name);
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

/// The rule as the tenant answers it.
fn held() -> String {
    serde_json::to_string(fixture("held/as_sysdig_answers.json").get("rule").unwrap()).unwrap()
}

fn request(disabled: bool, expect: Expect) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: RULE.into(),
        expect,
        disabled,
        body: fixture("compiled.json"),
        compiled: None,
    }
}

/// One interaction answering `status` and `body` to the request `method url`.
fn answering(url: &str, status: u16, body: &str) -> Interaction {
    let full = cassette_support::cassette("sysdig/deploy");
    let mut one: Interaction = full.interactions[0].clone();
    one.request.method = "GET".into();
    one.request.url = format!("https://sysdig-tenant.invalid{url}");
    one.request.body = Body::Text(String::new());
    one.response.status = status;
    one.response.body = Body::Text(body.to_owned());
    one
}

/// Audits `request` against a tenant that answers each of `answers` in order;
/// the requests the tenant received follow.
fn audit(
    request: &AuditRequest,
    recorded: Option<&Recorded>,
    answers: &[(&str, u16, &str)],
) -> (Result<Audit, AuditError>, Vec<String>) {
    let full = cassette_support::cassette("sysdig/deploy");
    let interactions = answers
        .iter()
        .map(|(url, status, body)| answering(url, *status, body))
        .collect();
    let cassette = Cassette::new(&full.scenario, full.recorded_from, interactions);
    let replay = cassette_support::replay_cassette(cassette, &[TOKEN]);
    let (tenant, http) = cassette_support::tenant(
        &replay,
        "sysdig",
        "sysdig-eu3",
        SETUP,
        &sysdig::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = Sysdig::default();
    let audited =
        block_on(async { Auditor::audit_recorded(&platform, cx, request, recorded).await })
            .unwrap();
    let seen = replay
        .proxy
        .requests()
        .iter()
        .map(|seen| format!("{} {}", seen.method, seen.url))
        .collect();
    (audited, seen)
}

const RULE_URL: &str = "/api/secure/rules/4242";

#[test]
fn a_held_rule_is_compared_and_only_read() {
    let body = held();
    let (audited, seen) = audit(
        &request(false, Expect::Present),
        None,
        &[(RULE_URL, 200, &body)],
    );
    assert_eq!(audited.unwrap().state, AuditState::InSync);
    // One read of the rule: no write method, no policy listing for a rule to run.
    assert_eq!(seen.len(), 1, "{seen:?}");
    assert!(
        seen[0].starts_with("GET ") && seen[0].ends_with(RULE_URL),
        "{seen:?}"
    );

    let edited = body.replace("spawned_process and proc.name = nc", "spawned_process");
    let (audited, _) = audit(
        &request(false, Expect::Present),
        None,
        &[(RULE_URL, 200, &edited)],
    );
    let audited = audited.unwrap();
    assert_eq!(audited.state, AuditState::Drifted);
    assert_eq!(audited.differences[0].path, "details.condition.condition");
}

#[test]
fn a_rule_to_disable_is_read_against_the_one_policy_listing() {
    let recorded = Recorded::new(NAME, [101_i64, 102]);
    let listing = |names: &str| {
        format!(
            r#"[{{"id":101,"name":"a","type":"falco","ruleNames":{names}}},{{"id":102,"name":"b","type":"falco","ruleNames":[]}}]"#
        )
    };
    let body = held();
    let (left, seen) = audit(
        &request(true, Expect::Present),
        Some(&recorded),
        &[
            (RULE_URL, 200, &body),
            ("/api/v2/policies", 200, &listing(r#"["Netcat Spawned"]"#)),
        ],
    );
    let left = left.unwrap();
    assert_eq!(left.state, AuditState::Drifted);
    assert_eq!(left.differences[0].path, "policies");
    // The rule, then one listing: never a read per policy.
    assert_eq!(seen.len(), 2, "{seen:?}");
    assert!(seen.iter().all(|call| call.starts_with("GET ")), "{seen:?}");

    let (gone, _) = audit(
        &request(true, Expect::Present),
        Some(&recorded),
        &[
            (RULE_URL, 200, &body),
            ("/api/v2/policies", 200, &listing("[]")),
        ],
    );
    assert_eq!(gone.unwrap().state, AuditState::InSync);

    // No record of the policies: a rule to disable cannot be judged.
    let (unknown, _) = audit(
        &request(true, Expect::Present),
        None,
        &[(RULE_URL, 200, &body)],
    );
    assert_eq!(unknown.unwrap_err().class, AuditFailure::Unreadable);
    // A recorded policy listed without `ruleNames` cannot be read either.
    let (bare, _) = audit(
        &request(true, Expect::Present),
        Some(&recorded),
        &[
            (RULE_URL, 200, &body),
            (
                "/api/v2/policies",
                200,
                r#"[{"id":101,"name":"a","type":"falco"}]"#,
            ),
        ],
    );
    assert_eq!(bare.unwrap_err().class, AuditFailure::Unreadable);
}

#[test]
fn a_404_naming_the_rule_is_missing_and_any_other_404_is_the_tenants_route() {
    let active = request(false, Expect::Present);
    let (named, _) = audit(
        &active,
        None,
        &[(RULE_URL, 404, r#"{"message":"Rule 4242 not found"}"#)],
    );
    assert_eq!(named.unwrap().state, AuditState::Missing);
    // Another id that merely contains the digits is not the rule.
    for answer in [
        r#"{"message":"Rule 14242 not found"}"#,
        r#"{"message":"no such route"}"#,
        "not json",
        "",
    ] {
        let error = audit(&active, None, &[(RULE_URL, 404, answer)])
            .0
            .unwrap_err();
        assert_eq!(error.class, AuditFailure::Route, "{answer}");
        assert!(error.stops_the_tenant());
    }
}

#[test]
fn refusals_and_unreadable_answers_are_their_class_never_a_pass() {
    let active = request(false, Expect::Present);
    for (status, class, stops) in [
        (401, AuditFailure::Authentication, true),
        (403, AuditFailure::Authentication, true),
        (500, AuditFailure::Unavailable, false),
        (400, AuditFailure::Refused, false),
        (200, AuditFailure::Unreadable, false),
    ] {
        let error = audit(
            &active,
            None,
            &[(RULE_URL, status, "<html>vendor text</html>")],
        )
        .0
        .unwrap_err();
        assert_eq!(error.class, class, "{status}");
        assert_eq!(error.stops_the_tenant(), stops, "{status}");
        assert_eq!(error.status, Some(status), "{status}");
        assert!(!error.reason().contains("vendor"), "{}", error.reason());
    }
    // A body that is JSON but no rule object.
    let error = audit(&active, None, &[(RULE_URL, 200, "[1]")])
        .0
        .unwrap_err();
    assert_eq!(error.class, AuditFailure::Unreadable);
}

#[test]
fn a_tuning_to_disable_is_expected_absent() {
    let mut disabled = request(true, Expect::Present);
    disabled.body = fixture("compiled/tuning.json");
    let body = held();
    let (found, _) = audit(&disabled, None, &[(RULE_URL, 200, &body)]);
    assert_eq!(found.unwrap().state, AuditState::Lingering);
    let (gone, _) = audit(
        &disabled,
        None,
        &[(RULE_URL, 404, r#"{"message":"Rule 4242 not found"}"#)],
    );
    assert_eq!(gone.unwrap().state, AuditState::InSync);
}

/// [`audit`] for a kind other than a rule: the tenant's setup lists the
/// policies 101 and 102, and answers each of `answers` in order.
fn audit_kind(
    request: &KindRequest,
    answers: &[(&str, u16, &str)],
) -> (Result<Vec<KindFinding>, AuditError>, Vec<String>) {
    let full = cassette_support::cassette("sysdig/deploy");
    let interactions = answers
        .iter()
        .map(|(url, status, body)| answering(url, *status, body))
        .collect();
    let cassette = Cassette::new(&full.scenario, full.recorded_from, interactions);
    let replay = cassette_support::replay_cassette(cassette, &[TOKEN]);
    let setup = format!(
        "{SETUP}policies = [{{ id = 101, name = \"runtime\" }}, {{ id = 102, name = \"second\" }}]\n"
    );
    let (tenant, http) = cassette_support::tenant(
        &replay,
        "sysdig",
        "sysdig-eu3",
        &setup,
        &sysdig::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = Sysdig::default();
    let audited =
        block_on(async { KindAuditor::audit_kind(&platform, cx, request).await }).unwrap();
    let seen = replay
        .proxy
        .requests()
        .iter()
        .map(|seen| format!("{} {}", seen.method, seen.url))
        .collect();
    (audited, seen)
}

const MACRO_URL: &str = "/api/secure/falco/macros/7302";

#[test]
fn a_falco_definition_is_read_by_its_recorded_id_and_only_read() {
    use opentide_connectors::sysdig::{Content, kinds};
    use opentide_workspace::sysdig_falco::Kind;
    let wanted = Content::Condition("spawned_process and container".into());
    let request = |wanted: Option<&Content>| {
        kinds::falco_request(
            Kind::Macro,
            "spawned_hook",
            false,
            Some("7302".into()),
            wanted,
        )
    };
    let held = r#"{"id":7302,"name":"spawned_hook","append":false,"version":3,"condition":{"condition":"spawned_process and container"}}"#;
    let (found, seen) = audit_kind(&request(Some(&wanted)), &[(MACRO_URL, 200, held)]);
    let found = found.unwrap();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].audit.state, AuditState::InSync);
    // The report names the entry by `{kind, name, append}`.
    assert_eq!(
        found[0].key,
        Json::object([
            ("kind", Json::str("macro")),
            ("name", Json::str("spawned_hook")),
            ("append", Json::Bool(false)),
        ])
    );
    assert_eq!(seen.len(), 1, "{seen:?}");
    assert!(
        seen[0].starts_with("GET ") && seen[0].ends_with(MACRO_URL),
        "{seen:?}"
    );
    // Edited by hand.
    let edited = held.replace("spawned_process and container", "spawned_process");
    let (found, _) = audit_kind(&request(Some(&wanted)), &[(MACRO_URL, 200, &edited)]);
    assert_eq!(found.unwrap()[0].audit.state, AuditState::Drifted);
    // A `404` naming the id is missing; one that does not is the route's.
    let (gone, _) = audit_kind(
        &request(Some(&wanted)),
        &[(MACRO_URL, 404, r#"{"message":"Macro 7302 not found"}"#)],
    );
    assert_eq!(gone.unwrap()[0].audit.state, AuditState::Missing);
    let error = audit_kind(&request(Some(&wanted)), &[(MACRO_URL, 404, "{}")])
        .0
        .unwrap_err();
    assert_eq!(error.class, AuditFailure::Route);
    // An append the file no longer holds is lingering while the tenant has it.
    let (lingering, _) = audit_kind(&request(None), &[(MACRO_URL, 200, held)]);
    assert_eq!(lingering.unwrap()[0].audit.state, AuditState::Lingering);
    // No recorded id, nothing to read by.
    let none = kinds::falco_request(Kind::Macro, "spawned_hook", false, None, Some(&wanted));
    assert_eq!(
        audit_kind(&none, &[]).0.unwrap_err().class,
        AuditFailure::Unreadable
    );
}

#[test]
fn memberships_read_each_policy_by_id_once_and_note_one_joined_by_hand() {
    use opentide_connectors::sysdig::kinds;
    let listing = r#"[{"id":101,"name":"runtime","type":"falco","ruleNames":["Netcat Spawned"]},{"id":102,"name":"second","type":"falco","ruleNames":[]},{"id":103,"name":"hand","type":"falco","ruleNames":["Netcat Spawned"]}]"#;
    let policy = |id: i64, names: &str| {
        format!(r#"{{"id":{id},"name":"p","type":"falco","ruleNames":{names}}}"#)
    };
    // The block names no policy: the tenant's policies of its source's type
    // (101 and 102, from the setup) are the desired ones.
    let request =
        kinds::membership_request("u-1", "Netcat Spawned", "syscall", None, &[101], false);
    let (found, seen) = audit_kind(
        &request,
        &[
            ("/api/v2/policies", 200, listing),
            (
                "/api/v2/policies/101",
                200,
                &policy(101, r#"["Netcat Spawned"]"#),
            ),
            ("/api/v2/policies/102", 200, &policy(102, "[]")),
        ],
    );
    let found = found.unwrap();
    let states: Vec<(String, &str, usize)> = found
        .iter()
        .map(|finding| {
            (
                finding.key.get("policy_id").unwrap().to_text(),
                finding.audit.state.name(),
                finding.notes.len(),
            )
        })
        .collect();
    // 101 holds it; 102 is desired and lacks it; 103 was joined by hand.
    assert_eq!(
        states,
        [
            ("101".to_owned(), "in_sync", 0),
            ("102".to_owned(), "drifted", 0),
            ("103".to_owned(), "in_sync", 1),
        ]
    );
    // The listing, then each policy by id: only reads.
    assert_eq!(seen.len(), 3, "{seen:?}");
    assert!(seen.iter().all(|call| call.starts_with("GET ")), "{seen:?}");
}

#[test]
fn a_policy_name_is_read_by_id_and_compared_with_its_label() {
    use opentide_connectors::sysdig::kinds;
    let request = kinds::policy_name_request(101, "runtime");
    let (found, seen) = audit_kind(
        &request,
        &[(
            "/api/v2/policies/101",
            200,
            r#"{"id":101,"name":"runtime"}"#,
        )],
    );
    let found = found.unwrap();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].audit.state, AuditState::InSync);
    // The report names the policy by its id, as text.
    assert_eq!(
        found[0].key,
        Json::object([("policy_id", Json::str("101"))])
    );
    assert_eq!(found[0].remote_id.as_deref(), Some("101"));
    assert_eq!(seen.len(), 1, "{seen:?}");
    let (renamed, _) = audit_kind(
        &request,
        &[("/api/v2/policies/101", 200, r#"{"id":101,"name":"other"}"#)],
    );
    assert_eq!(renamed.unwrap()[0].audit.state, AuditState::Drifted);
    let (gone, _) = audit_kind(
        &request,
        &[(
            "/api/v2/policies/101",
            404,
            r#"{"message":"Policy 101 not found"}"#,
        )],
    );
    assert_eq!(gone.unwrap()[0].audit.state, AuditState::Missing);
    let (refused, _) = audit_kind(&request, &[("/api/v2/policies/101", 403, "no")]);
    let error = refused.unwrap_err();
    assert_eq!(error.class, AuditFailure::Authentication);
    assert!(error.stops_the_tenant());
}
