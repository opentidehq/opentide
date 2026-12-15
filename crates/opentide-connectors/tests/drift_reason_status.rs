//! A failed drift read-back is an error class and the HTTP status the tenant
//! answered (`credentials refused (HTTP 403)`, `tenant unavailable (HTTP
//! 503)`), never the vendor's text (specifications `specs/drift.md`,
//! *Output*): one table per platform, the statuses 401, 403, 404 (a route
//! that is not the rule's), 429 and 5xx.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::time::Duration;

use opentide_cassette::Cassette;
use opentide_cassette::cassette::{Body, Interaction, Request, Response};
use opentide_compile::Json;
use opentide_connectors::Platform;
use opentide_connectors::connector::{AuditRequest, Auditor, Expect};
use opentide_connectors::runtime::block_on;
use opentide_connectors::splunk::{self, Splunk};
use support::Replayed;

const SPLUNK_SETUP: &str = r#"
ssl = true
url = "splunk.invalid"
port = 8089
app = "search"
token = "$SPLUNK_TOKEN"
"#;

fn answer(status: u16, body: &str) -> Interaction {
    Interaction {
        request: Request {
            method: "GET".into(),
            url: "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/Rule".into(),
            headers: vec![("authorization".into(), "Splunk REDACTED".into())],
            body: Body::Text(String::new()),
        },
        response: Response {
            status,
            headers: vec![("content-type".into(), "application/json".into())],
            // The vendor's own words, which a report must never carry.
            body: Body::Text(
                r#"{"messages":[{"type":"ERROR","text":"secret-vendor-text"}]}"#.into(),
            ),
        },
    }
}

/// The write a dry run shows for a saved search named `Rule`.
fn splunk_request() -> AuditRequest {
    let writes: Json = serde_json::from_str(
        r#"[{"body": {"name": "Rule", "search": "index=main"}}, {"body": {"search": "index=main"}}]"#,
    )
    .unwrap();
    AuditRequest {
        rule_id: "00000000-0000-4000-8000-000000000001".into(),
        expect: Expect::Present,
        disabled: false,
        body: writes,
        compiled: None,
    }
}

fn splunk_reason(status: u16) -> String {
    let tenant = Replayed::start_with(
        Cassette::new(
            "splunk/reason-status",
            vec!["test".into()],
            vec![answer(status, "")],
        ),
        splunk::PLATFORM,
        SPLUNK_SETUP,
        "SPLUNK_TOKEN",
        &splunk::http_settings(Duration::from_secs(120)),
    );
    let connector = Splunk::new();
    let error = block_on(async {
        connector
            .auditor()
            .unwrap()
            .audit(tenant.cx(), &splunk_request())
            .await
    })
    .unwrap()
    .unwrap_err();
    assert_eq!(tenant.verify(), Vec::new());
    error.reason()
}

/// Splunk's saved-search read: `401` and `403` are the credentials, `429`
/// and 5xx an unavailable tenant, any other refusal the read's, each with the
/// status, and none with the tenant's words. A `404` is no failure (the saved
/// search is missing), so it is not in the table.
#[test]
fn a_failed_splunk_read_is_its_class_and_status() {
    for (status, reason) in [
        (401, "credentials refused (HTTP 401)"),
        (403, "credentials refused (HTTP 403)"),
        (429, "tenant unavailable (HTTP 429)"),
        (500, "tenant unavailable (HTTP 500)"),
        (503, "tenant unavailable (HTTP 503)"),
        (400, "refused (HTTP 400)"),
    ] {
        let reason_text = splunk_reason(status);
        assert_eq!(reason_text, reason, "HTTP {status}");
        assert!(!reason_text.contains("secret-vendor-text"));
    }
}
