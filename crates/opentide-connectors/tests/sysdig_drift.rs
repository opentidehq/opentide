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
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, Expect, TenantContext,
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
