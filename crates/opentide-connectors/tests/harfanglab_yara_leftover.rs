//! A YARA file a Sigma rule left on the tenant (harfanglab-1.0 1.23, #4369), over a stand-in
//! tenant: after a Sigma write, the run's complete YARA listing names the files that carry the
//! rule's marker. Every answer is **synthetic**.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};

use opentide_connectors::connector::{
    DeployError, DeployOutcome, DeployRequest, Deployer, Operation, TenantContext, TenantState,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::harfanglab::{self, HarfangLab, RULE_LEFTOVER, yara};
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Environment, HttpClient, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

/// The Sigma rule's uuid: the marker a YARA file it left carries.
const SIGMA: &str = "00000000-0000-4000-8003-000000000017";
/// A YARA rule of the run, whose create makes the listing.
const YARA: &str = "00000000-0000-4000-8003-000000000061";
const LIST: &str = "/api/data/threat_intelligence/YaraFile/";
const SOURCE: &str = "yara_source_id = \"yara-src\"\n";

type Answer = Box<dyn Fn(&str, &str, &str) -> (u16, String) + Send + Sync>;

/// The requests received, as `METHOD path?query`.
type Seen = Arc<Mutex<Vec<String>>>;

struct Fake {
    answer: Answer,
    seen: Seen,
}

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let method = request.method.to_string();
        let path = request.url.path().to_owned();
        let query = request.url.query().unwrap_or_default().to_owned();
        let line = if query.is_empty() {
            format!("{method} {path}")
        } else {
            format!("{method} {path}?{query}")
        };
        self.seen.lock().unwrap().push(line);
        let (status, body) = (self.answer)(&method, &path, &query);
        ResponseTemplate::new(status).set_body_string(body)
    }
}

/// A stand-in tenant and one run's state for it.
struct Stand {
    _runtime: tokio::runtime::Runtime,
    _server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    seen: Seen,
    state: TenantState,
}

impl Stand {
    fn new(
        sources: &str,
        answer: impl Fn(&str, &str, &str) -> (u16, String) + Send + Sync + 'static,
    ) -> Self {
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let server = runtime.block_on(MockServer::start());
        let seen = Seen::default();
        runtime.block_on(
            Mock::given(wiremock::matchers::any())
                .respond_with(Fake {
                    answer: Box::new(answer),
                    seen: Arc::clone(&seen),
                })
                .mount(&server),
        );
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n{sources}",
            server.uri()
        ))
        .unwrap();
        let env =
            Environment::from_pairs([("NO_PROXY", "*"), ("HARFANGLAB_API_TOKEN", "test-only")]);
        let tenant = Tenant::from_setup(
            "harfanglab",
            "hl",
            &setup,
            &env,
            Mode::Required,
            &harfanglab::http_defaults(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Self {
            _runtime: runtime,
            _server: server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            seen,
            state: yara::tenant_state(),
        }
    }

    fn deploy(&self, request: DeployRequest) -> Result<DeployOutcome, DeployError> {
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        };
        let request = request.with_state(self.state.clone());
        block_on(async { HarfangLab::default().deploy(cx, &request).await }).unwrap()
    }

    /// The requests received since the last call.
    fn seen(&self) -> Vec<String> {
        std::mem::take(&mut self.seen.lock().unwrap())
    }
}

fn body(kind: &str, uuid: &str) -> Vec<u8> {
    format!(r#"{{"kind": "{kind}", "rule": {{"id": "{uuid}"}}}}"#).into_bytes()
}

/// The YARA rule of the run, with no recorded id: its create lists the tenant's files.
fn yara_create() -> DeployRequest {
    DeployRequest::new(YARA, Operation::Create, body("YARA", YARA)).adopting()
}

fn sigma(operation: Operation) -> DeployRequest {
    let body = if operation == Operation::Delete {
        br#"{"kind": "Sigma"}"#.to_vec()
    } else {
        body("Sigma", SIGMA)
    };
    DeployRequest::new(SIGMA, operation, body)
}

/// A YARA file in *source* that carries *uuid*'s marker.
fn file(id: &str, source: Option<&str>, uuid: &str) -> Value {
    json!({
        "id": id,
        "source_id": source,
        "content": format!("rule r {{ meta: id = \"{uuid}\" condition: true }}"),
    })
}

/// A tenant whose one page lists *files* (answered *status*), and that takes every write.
fn holding(
    status: u16,
    files: Vec<Value>,
) -> impl Fn(&str, &str, &str) -> (u16, String) + Send + Sync {
    move |method, _, _| match method {
        "GET" => (
            status,
            json!({"count": files.len(), "next": null, "results": files}).to_string(),
        ),
        "DELETE" => (204, String::new()),
        _ => (200, json!({"id": "made"}).to_string()),
    }
}

fn notes(done: &DeployOutcome) -> Vec<(&str, Option<&str>)> {
    done.events
        .iter()
        .map(|event| {
            let file = event
                .fields
                .iter()
                .find(|(key, _)| key == "yara_file")
                .map(|(_, value)| value.as_str());
            (event.name.as_str(), file)
        })
        .collect()
}

fn warnings(done: &DeployOutcome) -> Vec<(&str, &str)> {
    done.warnings
        .iter()
        .map(|w| (w.code.as_str(), w.message.as_str()))
        .collect()
}

/// The tenant's own file is the warning, naming its id; another source's, or none, an event.
#[test]
fn a_sigma_write_reports_the_yara_files_of_its_uuid() {
    let stand = Stand::new(
        SOURCE,
        holding(
            200,
            vec![
                file("own", Some("yara-src"), SIGMA),
                file("theirs", Some("other-src"), SIGMA),
                file("loose", None, SIGMA),
                file(
                    "unrelated",
                    Some("yara-src"),
                    "00000000-0000-4000-8003-000000000099",
                ),
            ],
        ),
    );
    stand.deploy(yara_create()).unwrap();
    assert!(
        yara::listed(&stand.state, "hl").is_some(),
        "the YARA rule listed"
    );
    stand.seen();
    let done = stand.deploy(sigma(Operation::Update)).unwrap();
    let found = warnings(&done);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, RULE_LEFTOVER);
    assert!(found[0].1.contains("YARA file own"), "{}", found[0].1);
    assert!(found[0].1.contains(SIGMA), "{}", found[0].1);
    assert!(found[0].1.contains("never deletes"), "{}", found[0].1);
    assert_eq!(
        notes(&done),
        [
            (RULE_LEFTOVER, Some("theirs")),
            (RULE_LEFTOVER, Some("loose"))
        ]
    );
    // The check reads what the run kept: the Sigma write is the one request.
    assert_eq!(
        stand.seen(),
        [format!(
            "PUT /api/data/threat_intelligence/SigmaRule/{SIGMA}/"
        )]
    );
}

/// With no YARA rule in the run, nothing is listed and nothing is reported.
#[test]
fn a_sigma_write_with_no_listing_lists_nothing() {
    let stand = Stand::new(
        SOURCE,
        holding(200, vec![file("own", Some("yara-src"), SIGMA)]),
    );
    let done = stand.deploy(sigma(Operation::Create)).unwrap();
    assert!(done.warnings.is_empty() && done.events.is_empty());
    assert!(
        !stand
            .seen()
            .iter()
            .any(|line| line.starts_with(&format!("GET {LIST}")))
    );
}

/// A listing that is not complete names nothing.
#[test]
fn an_incomplete_listing_reports_nothing() {
    let stand = Stand::new(
        SOURCE,
        holding(500, vec![file("own", Some("yara-src"), SIGMA)]),
    );
    let failed = stand.deploy(yara_create()).unwrap_err();
    assert_eq!(failed.failure.code, "harfanglab_rule_lookup_failed");
    let done = stand.deploy(sigma(Operation::Update)).unwrap();
    assert!(done.warnings.is_empty() && done.events.is_empty());
}

/// A Sigma write the tenant refuses fails the rule, and nothing is reported or read after it.
#[test]
fn a_failed_sigma_write_reports_nothing() {
    let stand = Stand::new(SOURCE, |method, path, _| match method {
        "GET" => (
            200,
            json!({"count": 1, "next": null, "results": [file("own", Some("yara-src"), SIGMA)]})
                .to_string(),
        ),
        "PUT" if path.contains("/SigmaRule/") => (400, r#"{"detail": "refused"}"#.to_owned()),
        _ => (200, json!({"id": "made"}).to_string()),
    });
    stand.deploy(yara_create()).unwrap();
    assert!(
        yara::listed(&stand.state, "hl").is_some(),
        "the YARA rule listed"
    );
    stand.seen();
    let refused = stand.deploy(sigma(Operation::Update)).unwrap_err();
    assert_eq!(refused.connector.unwrap().status(), Some(400));
    assert!(
        !stand.seen().iter().any(|line| line.starts_with("GET ")),
        "nothing is read after a failed write"
    );
}

/// #4894: a delete of the Sigma rule names the YARA file a change of kind left too.
#[test]
fn a_sigma_delete_names_the_yara_file_left() {
    let stand = Stand::new(
        SOURCE,
        holding(200, vec![file("own", Some("yara-src"), SIGMA)]),
    );
    stand.deploy(yara_create()).unwrap();
    let done = stand.deploy(sigma(Operation::Delete)).unwrap();
    let warned: Vec<&str> = done.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(warned, [RULE_LEFTOVER]);
    let message = &done.warnings[0].message;
    assert!(message.contains("the rule is retired"), "{message}");
    assert!(message.contains("YARA file own"), "{message}");
}
