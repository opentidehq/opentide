//! The parameters an enabled action inherits from `alert_actions.conf`
//! (`GET alerts/alert_actions/<name>`), read once per tenant per run: an
//! omitted parameter of an enabled action is restored to what the tenant
//! answers for it, and where the tenant does not answer it stays the
//! tenant's. The answers are recorded on Splunk Enterprise 10.6.1.1
//! (`fixtures/splunk/`); the email action's stanza holds an organisation's
//! own subject and priority.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::path::Path;
use std::time::Duration;

use opentide_cassette::Cassette;
use opentide_cassette::cassette::{Body, Interaction, Request, Response};
use opentide_compile::json::{Json, Object};
use opentide_connectors::connector::{Audit, AuditRequest, AuditState, Auditor, Expect};
use opentide_connectors::runtime::block_on;
use opentide_connectors::splunk::{self, Splunk};
use support::Replayed;

const SETUP: &str = r#"
ssl = true
url = "splunk.invalid"
port = 8089
app = "search"
token = "$SPLUNK_TOKEN"
"#;

const NAMESPACE: &str = "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches";
const NAME: &str = "Sweep Rule - Rule";

const ALERT_ACTION: &str =
    "https://splunk.invalid:8089/servicesNS/nobody/search/alerts/alert_actions/email";

fn fixture_text(name: &str) -> String {
    std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/splunk")
            .join(format!("{name}.atom.xml")),
    )
    .unwrap()
}

fn authorized() -> Vec<(String, String)> {
    vec![("authorization".into(), "Splunk REDACTED".into())]
}

fn get(url: &str, status: u16, answer: &str) -> Interaction {
    Interaction {
        request: Request {
            method: "GET".into(),
            url: url.into(),
            headers: authorized(),
            body: Body::Text(String::new()),
        },
        response: Response {
            status,
            headers: vec![("content-type".into(), "text/xml".into())],
            body: Body::Text(answer.into()),
        },
    }
}

fn saved() -> Interaction {
    get(
        &format!("{NAMESPACE}/Sweep+Rule+-+Rule"),
        200,
        &fixture_text("email_on_own_subject_saved_search"),
    )
}

fn stanza() -> Interaction {
    get(ALERT_ACTION, 200, &fixture_text("alert_action_email"))
}

fn update(form: &str) -> Interaction {
    Interaction {
        request: Request {
            method: "POST".into(),
            url: format!("{NAMESPACE}/Sweep%20Rule%20-%20Rule"),
            headers: vec![
                ("authorization".into(), "Splunk REDACTED".into()),
                (
                    "content-type".into(),
                    "application/x-www-form-urlencoded".into(),
                ),
            ],
            body: Body::Text(form.into()),
        },
        response: Response {
            status: 200,
            headers: vec![("content-type".into(), "text/xml".into())],
            body: Body::Text(fixture_text("email_on_own_subject_saved_search")),
        },
    }
}

fn tenant(interactions: Vec<Interaction>) -> Replayed {
    Replayed::start_with(
        Cassette::new("splunk/action-defaults", vec!["test".into()], interactions),
        splunk::PLATFORM,
        SETUP,
        "SPLUNK_TOKEN",
        &splunk::http_settings(Duration::from_secs(120)),
    )
}

/// What a deploy sends for a rule with email on and no `subject`.
fn email_on() -> Object {
    [
        ("search", "index=main | head 1"),
        ("alert.severity", "2"),
        ("actions", "email"),
        ("action.email", "1"),
    ]
    .into_iter()
    .map(|(key, value)| (key.to_owned(), Json::Str(value.into())))
    .collect()
}

fn apply(connector: &Splunk, tenant: &Replayed) -> Option<bool> {
    let done = block_on(async {
        connector
            .apply_saved_search(tenant.cx(), NAME, &email_on(), false)
            .await
    })
    .unwrap();
    done.unwrap()
}

/// The saved search holds its own subject (set by hand); the tenant's email
/// action is configured with another: the deploy reads the action's stanza
/// once, and restores the configured subject.
#[test]
fn an_omitted_parameter_is_restored_to_the_configured_default() {
    let tenant = tenant(vec![
        saved(),
        stanza(),
        update(
            "search=index%3Dmain+%7C+head+1&alert.severity=2&action.email=1\
             &action.email.subject=ACME+default%3A+%24name%24",
        ),
        update("search=index%3Dmain+%7C+head+1&actions=email"),
    ]);
    let done = apply(&Splunk::new(), &tenant);
    assert_eq!(done, Some(true));
    assert_eq!(tenant.verify(), Vec::new());
}

/// The tenant does not answer for the action: the parameter stays the
/// tenant's, so the saved search is unchanged and nothing is written.
#[test]
fn where_the_tenant_does_not_answer_the_parameter_stays_the_tenants() {
    let not_found = r#"<response><messages><msg type="ERROR">Could not find object id=email</msg></messages></response>"#;
    let tenant = tenant(vec![saved(), get(ALERT_ACTION, 404, not_found)]);
    let done = apply(&Splunk::new(), &tenant);
    assert_eq!(done, Some(false));
    assert_eq!(tenant.verify(), Vec::new());
}

/// The stanza is read once per tenant per run: a second deploy of a rule
/// with the action on reads the saved search again, not the stanza.
#[test]
fn the_stanza_is_read_once_per_run() {
    let not_found = r#"<response><messages><msg type="ERROR">Could not find object id=email</msg></messages></response>"#;
    let tenant = tenant(vec![saved(), get(ALERT_ACTION, 404, not_found), saved()]);
    let connector = Splunk::new();
    assert_eq!(apply(&connector, &tenant), Some(false));
    assert_eq!(apply(&connector, &tenant), Some(false));
    assert_eq!(tenant.verify(), Vec::new());
}

/// What `opentide drift` audits for the rule of [`email_on`]: the dry run's
/// writes (the name, then the settings), expected on the tenant.
fn audited(tenant: &Replayed) -> Audit {
    let write = |members: Object| {
        Json::Object(
            [("body".to_owned(), Json::Object(members))]
                .into_iter()
                .collect(),
        )
    };
    let named: Object = [("name".to_owned(), Json::Str(NAME.into()))]
        .into_iter()
        .collect();
    let request = AuditRequest {
        uuid: None,
        rule_id: "id".into(),
        expect: Expect::Present,
        disabled: false,
        body: Json::Array(vec![write(named), write(email_on())]),
        compiled: None,
    };
    block_on(async { Splunk::new().audit(tenant.cx(), &request).await })
        .unwrap()
        .unwrap()
}

/// The audit reads the action's stanza as the deploy does: the saved search's
/// own subject is not the one a deploy would leave, so the rule has drifted
/// there, where the deploy writes it.
#[test]
fn the_audit_compares_an_omitted_parameter_with_the_configured_default() {
    let tenant = tenant(vec![saved(), stanza()]);
    let audit = audited(&tenant);
    assert_eq!(audit.state, AuditState::Drifted);
    let paths: Vec<&str> = audit
        .differences
        .iter()
        .map(|difference| difference.path.as_str())
        .collect();
    // One key, its dots escaped.
    assert_eq!(paths, [r"action\.email\.subject"]);
    assert_eq!(tenant.verify(), Vec::new());
}

/// Where the tenant does not answer for the action, the saved search's own
/// subject stands: in sync.
#[test]
fn the_audit_keeps_the_tenants_parameter_where_the_action_has_no_answer() {
    let not_found = r#"<response><messages><msg type="ERROR">Could not find object id=email</msg></messages></response>"#;
    let tenant = tenant(vec![saved(), get(ALERT_ACTION, 404, not_found)]);
    let audit = audited(&tenant);
    assert_eq!(audit.state, AuditState::InSync);
    assert!(audit.differences.is_empty());
    assert_eq!(tenant.verify(), Vec::new());
}
