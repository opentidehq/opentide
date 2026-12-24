//! `opentide validate query --platform harfanglab --live` against a stand-in tenant (#4608):
//! each Sigma rule is checked by a dry run of its create, and no YARA rule is ever sent. The
//! answers are the specification's (`tests/fixtures/harfanglab/live-check.json`); the connector's
//! `tests/harfanglab_live_check.rs` holds every one of them.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::{Cli, Ran};

use serde_json::{Value, json};
use wiremock::matchers::{any, method, path};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const SIGMA: &str = "/api/data/threat_intelligence/SigmaRule/";
const FIRST: &str = "00000000-0000-4000-8005-0000000000b1";
const SECOND: &str = "00000000-0000-4000-8005-0000000000b2";
const YARA: &str = "00000000-0000-4000-8005-0000000000b3";

const SIGMA_BLOCK: &str = "    sigma:\n      logsource:\n        category: process_creation\n        \
    product: windows\n      selections:\n        - name: s\n          field: Image\n          \
    value: x.exe\n      condition: s\n";
const YARA_BLOCK: &str = "    yara:\n      signature: |\n        rule a { condition: true }\n";

/// A rule's file: its uuid, its name and its HarfangLab block.
type RuleFile = (&'static str, &'static str, &'static str);

const ONE: RuleFile = (FIRST, "First Sigma", SIGMA_BLOCK);
const TWO: RuleFile = (SECOND, "Second Sigma", SIGMA_BLOCK);
const FILE: RuleFile = (YARA, "A YARA file", YARA_BLOCK);

/// A tenant that answers a `POST` to the Sigma endpoint with *post*, and says it holds no rule,
/// or, with *stores*, that it holds each it is asked for once it was sent one.
async fn tenant(post: ResponseTemplate, stores: bool) -> MockServer {
    let server = MockServer::start().await;
    let missing = json!({"detail": "No SigmaRule matches the given query."});
    let free =
        Mock::given(method("GET")).respond_with(ResponseTemplate::new(404).set_body_json(missing));
    if stores {
        free.up_to_n_times(1).mount(&server).await;
        Mock::given(method("GET"))
            .respond_with(|request: &Request| {
                let id = request.url.path().trim_end_matches('/').rsplit('/').next();
                ResponseTemplate::new(200).set_body_json(json!({"id": id}))
            })
            .mount(&server)
            .await;
    } else {
        free.mount(&server).await;
    }
    Mock::given(method("POST"))
        .and(path(SIGMA))
        .respond_with(post)
        .mount(&server)
        .await;
    Mock::given(any())
        .respond_with(ResponseTemplate::new(500))
        .with_priority(255)
        .mount(&server)
        .await;
    server
}

fn accepted() -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(json!({"status": [{"status": true, "code": null}]}))
}

/// A live check of *rules* on the tenant *post* and *stores* make: the run, and each request.
fn check(rules: &[RuleFile], post: ResponseTemplate, stores: bool) -> (Ran, Vec<Request>) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(tenant(post, stores));
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path().join("ws");
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(ws.join("objects/rules")).unwrap();
    std::fs::write(
        platforms.join("harfanglab.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\ndescription = \"d\"\n\
             [tenants.setup]\nurl = \"{}/\"\nsigma_source_id = \"src-1\"\n\
             yara_source_id = \"src-2\"\napi_token = \"$HL_TOKEN\"\n",
            server.uri()
        ),
    )
    .unwrap();
    for (at, (uuid, name, block)) in rules.iter().enumerate() {
        std::fs::write(
            ws.join(format!("objects/rules/r{at}.yaml")),
            format!(
                "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
                 created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d\n\
                 response:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    \
                 status: PRODUCTION\n{block}"
            ),
        )
        .unwrap();
    }
    let ran = Cli::at(&ws).env("HL_TOKEN", "hl-test-token").home().run(&[
        "--json",
        "validate",
        "query",
        "--platform",
        "harfanglab",
        "--live",
        "--wide",
    ]);
    let requests = runtime.block_on(server.received_requests()).unwrap();
    // Whatever the run: reads and dry runs of a disabled rule, on the Sigma endpoint alone, and
    // never under the rule's own id.
    for request in &requests {
        let at = request.url.path();
        assert!(at.starts_with(SIGMA), "{at}");
        if request.method.as_str() == "GET" {
            continue;
        }
        assert_eq!((request.method.as_str(), at), ("POST", SIGMA));
        let body: Value = request.body_json().unwrap();
        assert_eq!(body["dry_run"], true);
        assert_eq!(body["enabled"], false);
        assert_eq!(body["global_state"], "disabled");
        for uuid in [FIRST, SECOND, YARA] {
            assert!(!body.to_string().contains(uuid), "{body}");
        }
    }
    (ran, requests)
}

fn methods(requests: &[Request]) -> Vec<&str> {
    requests.iter().map(|r| r.method.as_str()).collect()
}

#[test]
fn accepted_rules_pass_and_the_tenant_is_read_back_once() {
    let (ran, requests) = check(&[ONE, TWO], accepted(), false);
    let document = ran.json();
    assert_eq!(ran.code, 0, "{document}");
    assert_eq!(document["supported"], true, "{document}");
    assert_eq!(document["status"], "passed", "{document}");
    assert_eq!(document["queries_validated"], 2, "{document}");
    assert_eq!(methods(&requests), ["GET", "POST", "GET", "POST"]);
}

#[test]
fn a_refused_rule_fails_with_the_compilers_message() {
    let refused =
        ResponseTemplate::new(400).set_body_json(json!({"content": "Invalid field 'NoSuch'"}));
    let (ran, _) = check(&[ONE], refused, false);
    let document = ran.json();
    assert_eq!(ran.code, 1, "{document}");
    assert_eq!(document["status"], "failed", "{document}");
    assert!(ran.stdout.contains("Invalid field 'NoSuch'"), "{document}");
    assert!(ran.stdout.contains(FIRST), "{document}");
}

#[test]
fn an_answer_that_says_nothing_neither_passes_nor_rejects() {
    let (ran, _) = check(&[ONE], ResponseTemplate::new(500), false);
    let document = ran.json();
    assert_eq!(ran.code, 2, "{document}");
    assert_eq!(document["status"], "failed", "{document}");
}

#[test]
fn a_tenant_that_stores_the_check_ends_the_run() {
    let (ran, requests) = check(&[ONE, TWO], accepted(), true);
    let document = ran.json();
    assert_ne!(ran.code, 0, "{document}");
    assert_eq!(document["status"], "failed", "{document}");
    assert!(ran.stdout.contains("ignored the dry run"), "{document}");
    // The second rule is not sent, and the first is left for the user to delete.
    assert_eq!(methods(&requests), ["GET", "POST", "GET"]);
}

#[test]
fn a_refused_token_judges_no_rule() {
    let (ran, requests) = check(&[ONE, TWO], ResponseTemplate::new(403), false);
    let document = ran.json();
    assert_ne!(ran.code, 0, "{document}");
    assert_eq!(document["status"], "failed", "{document}");
    assert_eq!(methods(&requests), ["GET", "POST"]);
}

#[test]
fn a_yara_rule_is_left_out_and_said() {
    let (ran, requests) = check(&[ONE, FILE], accepted(), false);
    let document = ran.json();
    assert_eq!(ran.code, 0, "{document}");
    assert_eq!(document["rules_not_checked"], 1, "{document}");
    assert!(ran.stdout.contains("1 YARA rule not checked"), "{document}");
    assert_eq!(methods(&requests), ["GET", "POST", "GET"]);
}

#[test]
fn a_run_of_yara_rules_alone_is_skipped_and_sends_nothing() {
    let (ran, requests) = check(&[FILE], accepted(), false);
    let document = ran.json();
    assert_eq!(ran.code, 0, "{document}");
    assert_eq!(document["status"], "skipped", "{document}");
    assert_eq!(document["supported"], false, "{document}");
    assert_eq!(document["rules_not_checked"], 1, "{document}");
    assert!(requests.is_empty());
}
