//! A Sigma rule's tenant check (#4608) against the answers the specification lists
//! (`tests/fixtures/harfanglab/live-check.json`, copied from opentidehq/specifications): the
//! verdict of each, and that the only write a check ever sends is a dry run to the Sigma
//! endpoint. No tenant's accepted dry run is recorded yet: the accepted answers are the create's.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::VecDeque;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_compile::harfanglab::live_check::SigmaCheck;
use opentide_connectors::connector::{Platform, QueryRequest, TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode;
use opentide_connectors::harfanglab::live_check::SigmaChecks;
use opentide_connectors::harfanglab::{self, HarfangLab};
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::{ConnectorError, Environment, HttpClient, Tenant};
use serde_json::Value;
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate, matchers};

const CASES: &str = include_str!("../../../tests/fixtures/harfanglab/live-check.json");
const SIGMA: &str = "/api/data/threat_intelligence/SigmaRule/";
const TOKEN: &str = "hl-test-token-only";
const DOCUMENT: &str = "title: T\nid: 00000000-0000-4000-8003-000000000431\n\
    logsource:\n  product: windows\ndetection:\n  a:\n    B: c\n  condition: a\n";

/// Longer than the client waits: an answer that never comes.
const NEVER: Duration = Duration::from_secs(30);

/// Answers each request with the next of its answers, whatever it asks; `null` never comes.
struct Script(Arc<Mutex<VecDeque<Value>>>);

impl Respond for Script {
    fn respond(&self, _: &Request) -> ResponseTemplate {
        let Some(answer) = self.0.lock().unwrap().pop_front() else {
            return ResponseTemplate::new(599).set_body_string("a request the script has not");
        };
        let Some(status) = answer["status"].as_u64() else {
            return ResponseTemplate::new(200).set_delay(NEVER);
        };
        let template = ResponseTemplate::new(u16::try_from(status).unwrap());
        match &answer["body"] {
            Value::String(page) => template.set_body_string(page.clone()),
            body => template.set_body_json(body),
        }
    }
}

/// Runs *call* on a tenant that gives *answers* in turn: what it gives, and each request sent.
fn on_tenant<T>(
    answers: Vec<Value>,
    call: impl AsyncFnOnce(TenantContext<'_>) -> T,
) -> (T, Vec<Request>) {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    runtime.block_on(async {
        let server = MockServer::start().await;
        Mock::given(matchers::any())
            .respond_with(Script(Arc::new(Mutex::new(answers.into()))))
            .mount(&server)
            .await;
        let env = Environment::default().with("HARFANGLAB_API_TOKEN", TOKEN);
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsigma_source_id = \"src-1\"\n",
            server.uri()
        ))
        .unwrap();
        let settings = opentide_connectors::HttpSettings {
            timeout: Duration::from_millis(500),
            retry: RetryPolicy::none(),
            ..harfanglab::http_defaults()
        };
        let tenant =
            Tenant::from_setup("harfanglab", "hl", &setup, &env, Mode::Required, &settings)
                .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let cancel = CancellationToken::new();
        let given = call(TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        })
        .await;
        (given, server.received_requests().await.unwrap())
    })
}

fn rule() -> SigmaCheck {
    SigmaCheck::of_document(DOCUMENT, "src-1").unwrap()
}

/// Every request is a read of the check id or a dry run's `POST` to the Sigma endpoint.
fn only_dry_runs(requests: &[Request], id: &str, case: &str) {
    for request in requests {
        let path = request.url.path();
        match request.method.as_str() {
            "GET" => assert_eq!(path, format!("{SIGMA}{id}/"), "{case}"),
            "POST" => {
                assert_eq!(path, SIGMA, "{case}");
                let body: Value = request.body_json().unwrap();
                assert_eq!(body["dry_run"], true, "{case}");
                assert_eq!(body["enabled"], false, "{case}");
                assert_eq!(body["id"], id, "{case}");
            }
            other => panic!("{case}: a check sent {other} {path}"),
        }
    }
}

/// The verdict of the specification that *found* is.
fn verdict(
    found: &Result<opentide_connectors::connector::LiveCheck, ConnectorError>,
) -> &'static str {
    match found {
        Ok(_) => "accepted",
        Err(ConnectorError::Refused { .. }) => "refused",
        Err(ConnectorError::Authentication { .. }) => "tenant_refused",
        Err(ConnectorError::Setup { .. }) => "stored",
        // No answer, or one that says nothing: exit 2.
        Err(_) => "unverified",
    }
}

#[test]
fn every_answer_of_the_specification_has_its_verdict() {
    let document: Value = serde_json::from_str(CASES).unwrap();
    let id = document["check_id"].as_str().unwrap();
    let cases = document["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 24);
    let mut wrong = Vec::new();
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let mut answers = case["answers"].as_array().unwrap().clone();
        let scripted = answers.len();
        // A second rule, which the tenant accepts and does not store.
        answers.extend(cases[0]["answers"].as_array().unwrap().clone());
        let ((first, second), requests) = on_tenant(answers, async |cx| {
            let mut checks = SigmaChecks::new(cx);
            let first = checks.check(&rule()).await;
            // The CLI sends nothing more to a tenant that refused the token.
            let second = match &first {
                Err(ConnectorError::Authentication { .. }) => None,
                _ => Some(checks.check(&rule()).await),
            };
            (first, second)
        });
        only_dry_runs(&requests, id, name);
        let found = verdict(&first);
        if found != case["verdict"].as_str().unwrap() {
            wrong.push(format!("{name}: {found}, {first:?}"));
        }
        if let Some(reason) = case["reason"].as_str() {
            let said = first.as_ref().unwrap_err().text();
            assert!(said.contains(reason), "{name}: {said}");
        }
        // Once a tenant is known to honour the dry run a check is its POST alone; before, it is
        // read, sent and read again; and a tenant that may have stored one gets nothing.
        let more = match (
            case["sends_more"].as_bool().unwrap(),
            case["honours_dry_run"].as_bool().unwrap(),
        ) {
            (false, _) => 0,
            (true, true) => 1,
            (true, false) => 3,
        };
        if requests.len() != scripted + more {
            wrong.push(format!(
                "{name}: {} requests, not {scripted} and {more}: {second:?}",
                requests.len()
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_stored_check_names_the_tenant_and_the_rule_to_delete() {
    let document: Value = serde_json::from_str(CASES).unwrap();
    let ignored = document["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|case| case["name"] == "the tenant ignores dry_run")
        .unwrap();
    let (found, _) = on_tenant(ignored["answers"].as_array().unwrap().clone(), async |cx| {
        SigmaChecks::new(cx).check(&rule()).await
    });
    let said = found.unwrap_err().text();
    let id = document["check_id"].as_str().unwrap();
    assert!(said.contains("tenant hl ignored the dry run"), "{said}");
    assert!(said.contains(&format!("Delete the rule {id}")), "{said}");
}

/// A refusal that quotes the token back never shows it.
#[test]
fn a_refusal_masks_the_token() {
    let free = serde_json::json!({"status": 404, "body": {"detail": "No SigmaRule matches the given query."}});
    let answers = vec![
        free.clone(),
        serde_json::json!({"status": 400, "body": {"content": format!("bad {TOKEN}")}}),
        free,
    ];
    let (found, _) = on_tenant(answers, async |cx| {
        SigmaChecks::new(cx).check(&rule()).await
    });
    assert_eq!(verdict(&found), "refused");
    let error = found.unwrap_err();
    assert!(!format!("{error:?} {}", error.text()).contains(TOKEN));
}

/// Through the SDK's `validate_query`, only a whole Sigma document is sent; a YARA rule is
/// refused before any request, as the tenant would store it.
#[test]
fn the_validator_sends_a_sigma_document_and_never_a_yara_rule() {
    let platform = HarfangLab::default();
    let validator = platform.live_validator().unwrap();
    let window = || TimeWindow::check(jiff::Timestamp::now());
    for text in [
        "rule a { condition: true }",
        "processes",
        "",
        "- title: T",
        "title: T\nlogsource: {}\n",
    ] {
        let request = QueryRequest::new(text, "yara", window());
        let (found, requests) = on_tenant(Vec::new(), async |cx| {
            validator.validate(cx, &request).await
        });
        assert_eq!(verdict(&found), "refused", "{text}: {found:?}");
        assert!(requests.is_empty(), "{text}");
    }
    let document: Value = serde_json::from_str(CASES).unwrap();
    let request = QueryRequest::new(DOCUMENT, "sigma", window());
    let answers = document["cases"][0]["answers"].as_array().unwrap().clone();
    let (found, requests) = on_tenant(answers, async |cx| validator.validate(cx, &request).await);
    assert!(found.is_ok(), "{found:?}");
    assert_eq!(requests.len(), 3);
    only_dry_runs(&requests, document["check_id"].as_str().unwrap(), "sdk");
}
