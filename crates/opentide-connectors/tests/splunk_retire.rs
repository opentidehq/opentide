//! Splunk's staging retire (`Deployer::retire_staged`, splunk 1.7) over a
//! replayed tenant: what the answer to the `DELETE` of a marked copy means.
//! Every answer is synthetic.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::time::Duration;

use opentide_cassette::Cassette;
use opentide_cassette::cassette::{Body, Interaction, Request, Response};
use opentide_connectors::connector::{DeployError, DeployScope, Deployer, Retired, StagedDelete};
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

const COPY: &str =
    "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/Staged+rule";
const UUID: &str = "00000000-0000-4000-8003-000000000017";

fn interaction(method: &str, url: String, status: u16, answer: String) -> Interaction {
    Interaction {
        request: Request {
            method: method.into(),
            url,
            headers: vec![("authorization".into(), "Splunk REDACTED".into())],
            body: Body::Text(String::new()),
        },
        response: Response {
            status,
            headers: vec![("content-type".into(), "application/json".into())],
            body: Body::Text(answer),
        },
    }
}

/// The marked copy "Staged rule" retired, its `DELETE` answered *status* and
/// *answer*.
fn retire(status: u16, answer: &str) -> Result<Retired, DeployError> {
    let held = format!(
        r#"{{"entry":[{{"name":"Staged rule","content":{{"description":"opentide rule {UUID}"}}}}]}}"#
    );
    let tenant = Replayed::start_with(
        Cassette::new(
            "splunk/retire",
            vec!["test".into()],
            vec![
                interaction("GET", format!("{COPY}?output_mode=json"), 200, held),
                interaction("DELETE", COPY.to_owned(), status, answer.to_owned()),
            ],
        ),
        splunk::PLATFORM,
        SETUP,
        "SPLUNK_TOKEN",
        &splunk::http_settings(Duration::from_secs(30)),
    );
    let request = StagedDelete::new("Staged rule", UUID);
    let outcome =
        block_on(async { Splunk::default().retire_staged(tenant.cx(), &request).await }).unwrap();
    assert_eq!(tenant.verify(), Vec::new(), "HTTP {status}");
    outcome
}

/// A copy is deleted on a `200` alone (splunk 1.7, step 3), and gone on
/// Splunk's own not-found. Any other answer, another `2xx` included, fails the
/// copy, which the caller keeps for the next run; a `401` stops the tenant.
#[test]
fn splunk_counts_a_copy_deleted_only_on_a_200() {
    assert_eq!(retire(200, "{}").unwrap(), Retired::Deleted);
    let missing =
        r#"{"messages":[{"type":"ERROR","text":"Could not find object id=Staged rule"}]}"#;
    assert_eq!(retire(404, missing).unwrap(), Retired::Gone);
    for (status, scope) in [
        (201, DeployScope::Rule),
        (202, DeployScope::Rule),
        (204, DeployScope::Rule),
        (403, DeployScope::Rule),
        (404, DeployScope::Rule),
        (500, DeployScope::Rule),
        (401, DeployScope::Tenant),
    ] {
        let error = retire(status, "").unwrap_err();
        assert_eq!(error.scope, scope, "{status}: {error:?}");
        assert!(
            error.failure.message.contains(&format!("HTTP {status}"))
                && error.failure.message.contains("is left for the next run"),
            "{status}: {}",
            error.failure.message
        );
    }
}
