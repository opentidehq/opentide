//! `opentide drift`'s CrowdStrike read-back over a replayed stand-in tenant.
//!
//! The sign-in is the recorded cassette's (`tests/cassettes/crowdstrike/deploy.json`,
//! itself recorded against a stand-in, not a tenant); every `GET` answer here is
//! **synthetic**, written from the shapes `crowdstrike.rs` already reads
//! (`resources`, `errors`, `meta`). None is a recorded Falcon answer
//! (`tests/fixtures/drift/crowdstrike/README.md`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use opentide_cassette::{Body, Cassette, Interaction};
use opentide_compile::Json;
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, Expect, TenantContext,
};
use opentide_connectors::crowdstrike::{self, Crowdstrike};
use opentide_connectors::runtime::block_on;
use tokio_util::sync::CancellationToken;

const SECRET: (&str, &str) = ("CROWDSTRIKE_CLIENT_SECRET", "cs-test-secret-only");

const SETUP: &str = r#"
ssl = true
api = "EU-1"
client_id = "opentide-client"
client_secret = "$CROWDSTRIKE_CLIENT_SECRET"
customer_id = "0123456789ABCDEF-12"
"#;

const RULE: &str = "cs-rule-1";

fn fixture(name: &str) -> Json {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift/crowdstrike")
        .join(name);
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

/// The held fixture, as the tenant answers it for `id`.
fn held_for(id: &str) -> serde_json::Value {
    let mut held = serde_json::to_value(fixture("held/as_falcon_answers.json")).unwrap();
    held["id"] = id.into();
    held
}

fn request(body: Json, expect: Expect, disabled: bool) -> AuditRequest {
    AuditRequest {
        uuid: None,
        rule_id: RULE.into(),
        expect,
        disabled,
        body,
        compiled: None,
    }
}

/// The sign-in, then a `GET ?ids=` answered with `status` and `body`.
fn tenant_answering(status: u16, body: &str) -> Cassette {
    let full = cassette_support::cassette("crowdstrike/deploy");
    let sign_in = full.interactions[0].clone();
    let mut read: Interaction = full.interactions[1].clone();
    read.request.method = "GET".into();
    read.request.url =
        format!("https://api.eu-1.crowdstrike.com/correlation-rules/entities/rules/v1?ids={RULE}");
    read.request.body = Body::Text(String::new());
    read.response.status = status;
    read.response.body = Body::Text(body.to_owned());
    Cassette::new(&full.scenario, full.recorded_from, vec![sign_in, read])
}

/// Audits `request` against a tenant that answers the read so; the methods
/// the tenant received follow.
fn audit(
    request: &AuditRequest,
    status: u16,
    body: &str,
) -> (Result<Audit, AuditError>, Vec<String>) {
    let replay = cassette_support::replay_cassette(tenant_answering(status, body), &[SECRET]);
    let (tenant, http) = cassette_support::tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = Crowdstrike::new();
    let audited = block_on(async { Auditor::audit(&platform, cx, request).await }).unwrap();
    let methods = replay
        .proxy
        .requests()
        .iter()
        .map(|seen| format!("{} {}", seen.method, seen.url))
        .collect();
    (audited, methods)
}

fn answer_with(held: &serde_json::Value) -> String {
    format!(r#"{{"meta":{{}},"resources":[{held}],"errors":[]}}"#)
}

#[test]
fn a_held_rule_is_compared_and_only_read() {
    let held = held_for(RULE);
    let (audited, seen) = audit(
        &request(fixture("compiled.json"), Expect::Present, false),
        200,
        &answer_with(&held),
    );
    assert_eq!(audited.unwrap().state, AuditState::InSync);
    // The sign-in, then one read of the rule: no write method anywhere.
    assert_eq!(seen.len(), 2, "{seen:?}");
    assert!(seen[0].starts_with("POST ") && seen[0].contains("/oauth2/token"));
    assert!(
        seen[1].starts_with("GET ") && seen[1].ends_with(&format!("?ids={RULE}")),
        "{seen:?}"
    );

    let mut edited = held.clone();
    edited["search"]["filter"] = "x".into();
    let (audited, _) = audit(
        &request(fixture("compiled.json"), Expect::Present, false),
        200,
        &answer_with(&edited),
    );
    let audited = audited.unwrap();
    assert_eq!(audited.state, AuditState::Drifted);
    assert_eq!(audited.differences[0].path, "search.filter");
}

#[test]
fn an_id_the_answer_omits_is_missing_unless_expected_disabled() {
    for (disabled, fixture_name, state) in [
        (false, "compiled.json", AuditState::Missing),
        (true, "compiled/disable.json", AuditState::InSync),
    ] {
        let (audited, _) = audit(
            &request(fixture(fixture_name), Expect::Present, disabled),
            200,
            r#"{"meta":{},"resources":[],"errors":[]}"#,
        );
        assert_eq!(audited.unwrap().state, state, "{disabled}");
    }
    // Another rule's item is not this rule's.
    let other = held_for("cs-rule-2");
    let (audited, _) = audit(
        &request(fixture("compiled.json"), Expect::Present, false),
        200,
        &answer_with(&other),
    );
    assert_eq!(audited.unwrap().state, AuditState::Missing);
}

#[test]
fn a_404_naming_the_rule_is_missing_and_any_other_404_is_the_tenants_route() {
    let body = request(fixture("compiled.json"), Expect::Present, false);
    let (named, _) = audit(
        &body,
        404,
        &format!(r#"{{"errors":[{{"code":404,"message":"rule {RULE} not found"}}]}}"#),
    );
    assert_eq!(named.unwrap().state, AuditState::Missing);
    for answer in [
        r#"{"errors":[{"code":404,"message":"no such route"}]}"#,
        "not json",
        "",
    ] {
        let error = audit(&body, 404, answer).0.unwrap_err();
        assert_eq!(error.class, AuditFailure::Route, "{answer}");
        assert!(error.stops_the_tenant());
    }
}

#[test]
fn refusals_and_unreadable_answers_are_their_class_never_a_pass() {
    let body = request(fixture("compiled.json"), Expect::Present, false);
    for (status, class, stops) in [
        (401, AuditFailure::Authentication, true),
        (403, AuditFailure::Authentication, true),
        (500, AuditFailure::Unavailable, false),
        (400, AuditFailure::Refused, false),
        (200, AuditFailure::Unreadable, false),
    ] {
        let error = audit(&body, status, "<html>vendor text</html>")
            .0
            .unwrap_err();
        assert_eq!(error.class, class, "{status}");
        assert_eq!(error.stops_the_tenant(), stops, "{status}");
        // The reason is the class and the status, never the vendor's text.
        assert!(!error.reason().contains("vendor"), "{}", error.reason());
    }
}
