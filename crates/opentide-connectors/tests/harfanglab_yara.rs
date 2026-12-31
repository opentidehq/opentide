//! HarfangLab YARA files over a stand-in tenant (harfanglab-1.0 1.18, "YARA files"): adoption
//! by marker, the tenant's own ids, and the `404` that is not proof a file is gone. Every answer
//! is **synthetic**: the list's Django REST Framework form is not verified on a tenant. The form
//! of a create's answer is the one a HarfangLab 6.3.25 tenant gave (#4604), its values made up.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};

use opentide_connectors::connector::{
    DeployError, DeployOutcome, DeployRequest, DeployWarning, Deployer, Operation, TenantContext,
    TenantState,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::harfanglab::{self, HarfangLab, yara};
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Environment, HttpClient, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const UUID: &str = "00000000-0000-4000-8003-000000000061";
const LIST: &str = "/api/data/threat_intelligence/YaraFile/";

type Answer = Box<dyn Fn(&str, &str, &str) -> (u16, String) + Send + Sync>;

/// The requests received, as `METHOD path?query`.
type Seen = Arc<Mutex<Vec<String>>>;

struct Fake {
    answer: Answer,
    /// What the read of the Sigma rule of a YARA rule's uuid answers.
    sigma_rule: (u16, String),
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
        let (status, body) = if method == "GET" && path.contains("/SigmaRule/") {
            self.sigma_rule.clone()
        } else {
            (self.answer)(&method, &path, &query)
        };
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
    /// A tenant that holds no Sigma rule beside a YARA file.
    fn new(
        sources: &str,
        answer: impl Fn(&str, &str, &str) -> (u16, String) + Send + Sync + 'static,
    ) -> Self {
        Self::beside((404, NOT_FOUND.to_owned()), sources, answer)
    }

    /// A tenant that answers the read of the Sigma rule of a YARA rule's uuid *sigma_rule*.
    fn beside(
        sigma_rule: (u16, String),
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
                    sigma_rule,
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

    /// The requests received since the last call, but for the read of a Sigma rule that
    /// follows a YARA write (harfanglab-1.0 1.20).
    fn seen(&self) -> Vec<String> {
        let mut seen = self.all_seen();
        seen.retain(|line| !line.contains("/SigmaRule/"));
        seen
    }

    /// Every request received since the last call.
    fn all_seen(&self) -> Vec<String> {
        std::mem::take(&mut self.seen.lock().unwrap())
    }
}

const SOURCE: &str = "yara_source_id = \"yara-src\"\n";

fn body(kind: &str) -> Vec<u8> {
    format!(r#"{{"kind": "{kind}", "rule": {{"id": "{UUID}"}}}}"#).into_bytes()
}

/// A rule with no recorded id.
fn unrecorded(operation: Operation) -> DeployRequest {
    DeployRequest::new(UUID, operation, body("YARA")).adopting()
}

/// A rule whose recorded id is `id`.
fn recorded(id: &str, operation: Operation) -> DeployRequest {
    DeployRequest::new(id, operation, body("YARA")).marked(UUID.to_owned(), Vec::new())
}

fn file(id: &str, source: &str, marked: bool) -> Value {
    let uuid = if marked { UUID } else { "another" };
    json!({
        "id": id,
        "source_id": source,
        "content": format!("rule r {{ meta: id = \"{uuid}\" condition: true }}"),
    })
}

fn page(files: &[Value]) -> (u16, String) {
    (
        200,
        json!({"count": files.len(), "next": null, "results": files}).to_string(),
    )
}

fn stored(id: &str) -> (u16, String) {
    (200, json!({"id": id}).to_string())
}

const NOT_FOUND: &str = r#"{"detail": "Not found."}"#;

/// A tenant listing `files`, that takes every write, a create as file `made`.
fn holding(files: Vec<Value>) -> impl Fn(&str, &str, &str) -> (u16, String) + Send + Sync {
    move |method, _, _| match method {
        "GET" => page(&files),
        "POST" => stored("made"),
        "DELETE" => (204, String::new()),
        _ => stored("put"),
    }
}

/// A tenant listing `files`, where nothing is at any id.
fn lost(files: Vec<Value>) -> impl Fn(&str, &str, &str) -> (u16, String) + Send + Sync {
    move |method, _, _| match method {
        "GET" => page(&files),
        "POST" => stored("made"),
        _ => (404, NOT_FOUND.to_owned()),
    }
}

fn get() -> String {
    format!("GET {LIST}")
}

fn at(method: &str, id: &str) -> String {
    format!("{method} {LIST}{id}/")
}

fn events(done: &DeployOutcome) -> Vec<&str> {
    done.events
        .iter()
        .map(|event| event.name.as_str())
        .collect()
}

fn code(error: &DeployError) -> &str {
    error.failure.code
}

#[test]
fn a_create_records_the_id_the_answer_gives_and_lists_once_a_run() {
    let stand = Stand::new(SOURCE, holding(Vec::new()));
    assert!(
        yara::listed(&stand.state, "hl").is_none(),
        "nothing listed yet"
    );
    for _ in 0..2 {
        let done = stand.deploy(unrecorded(Operation::Create)).unwrap();
        assert_eq!(done.remote_id.as_deref(), Some("made"));
        assert_eq!(done.remote_id.as_deref(), Some("made"));
        assert_eq!(done.operation, Operation::Create);
    }
    assert_eq!(
        stand.seen(),
        [get(), format!("POST {LIST}"), format!("POST {LIST}")]
    );
    // The file made is in the listing once, with no marker: its content has none.
    let listed = yara::listed(&stand.state, "hl").unwrap();
    let [made] = listed.as_slice() else {
        panic!("{listed:?}")
    };
    assert_eq!(made.id.as_deref(), Some("made"));
    assert_eq!(made.source_id.as_deref(), Some("yara-src"));
    assert!(made.markers.is_empty());
}

/// The run's listing follows what the run writes (#4305): a file it made is found by its
/// marker, never made twice, and one it deleted is not found again.
#[test]
fn a_file_the_run_wrote_is_found_by_its_marker_until_the_run_deletes_it() {
    let stand = Stand::new(SOURCE, holding(Vec::new()));
    let content = format!("rule r {{ meta: id = \"{UUID}\" condition: true }}");
    let body = json!({"kind": "YARA", "rule": {"id": UUID, "content": content}});
    let send = |operation| {
        let request = DeployRequest::new(UUID, operation, body.to_string().into_bytes());
        stand.deploy(request.adopting())
    };
    let made = send(Operation::Create).unwrap();
    assert_eq!(made.remote_id.as_deref(), Some("made"));
    let again = send(Operation::Create).unwrap();
    assert_eq!(events(&again), [yara::RULE_ADOPTED]);
    send(Operation::Delete).unwrap();
    let missing = send(Operation::Delete).unwrap_err();
    assert_eq!(code(&missing), "external_id_missing");
    assert_eq!(
        stand.seen(),
        [
            get(),
            format!("POST {LIST}"),
            at("PUT", "made"),
            at("DELETE", "made"),
        ]
    );
}

/// The answer a HarfangLab 6.3.25 tenant gives a create (#4604): the id is in the `status` entry,
/// and there is none at the top level, which is read only in an answer with no `status`.
#[test]
fn a_create_records_the_id_of_the_status_entry() {
    for (answer, id) in [
        (
            json!({"status": [{
                "status": true, "id": "yara-src-rule", "content": "rule r {}", "code": null,
                "filename": "rule", "is_overwritten": false,
            }]}),
            Some("yara-src-rule"),
        ),
        (json!({"status": [{"status": true, "id": 17}]}), None),
        (json!({"status": [{"status": true, "id": " "}]}), None),
        (json!({"status": [{"status": true}], "id": "top"}), None),
        (
            json!({"status": [{"status": true, "id": "entry"}], "id": "top"}),
            Some("entry"),
        ),
        (json!({"id": "echoed"}), Some("echoed")),
    ] {
        let text = answer.to_string();
        let stand = Stand::new(SOURCE, move |method, _, _| match method {
            "GET" => page(&[]),
            _ => (200, text.clone()),
        });
        let done = stand.deploy(unrecorded(Operation::Create)).unwrap();
        assert_eq!(done.remote_id.as_deref(), id, "{answer}");
    }
}

/// A refusal is HTTP 400 (#4227, row 1): `{"content": "<compiler message>"}` for a rule that
/// does not compile, `{"<member>": [messages]}` for a member refused. The rule fails with the
/// tenant's message as the vendor's detail, and nothing is recorded.
#[test]
fn a_refusal_fails_the_rule_with_the_tenant_s_message() {
    for refusal in [
        json!({"content": "line 3: syntax error, unexpected identifier"}),
        json!({"source_id": ["Invalid pk \"nope\" - object does not exist."]}),
    ] {
        let body = refusal.to_string();
        let answer = body.clone();
        let stand = Stand::new(SOURCE, move |method, _, _| match method {
            "GET" => page(&[]),
            _ => (400, answer.clone()),
        });
        let error = stand.deploy(unrecorded(Operation::Create)).unwrap_err();
        assert_eq!(code(&error), "tenant_refused", "{body}");
        assert!(
            error.failure.message.contains("(HTTP 400)"),
            "{:?}",
            error.failure
        );
        assert!(
            error
                .failure
                .fields
                .iter()
                .any(|(key, value)| key == "detail" && *value == body),
            "{:?}",
            error.failure
        );
        assert!(error.partial.is_none(), "{body}");
    }
}

/// A blank record is what the sender fails as a create that gave no id.
#[test]
fn a_create_answered_without_an_id_records_no_id() {
    let stand = Stand::new(SOURCE, |method, _, _| match method {
        "GET" => page(&[]),
        _ => (201, r#"{"status": [{"status": true}]}"#.to_owned()),
    });
    let done = stand.deploy(unrecorded(Operation::Create)).unwrap();
    assert_eq!(done.remote_id, None);
}

#[test]
fn a_create_the_tenant_does_not_say_it_stored_fails() {
    let stand = Stand::new(SOURCE, |method, _, _| match method {
        "GET" => page(&[]),
        _ => (200, "{}".to_owned()),
    });
    let error = stand.deploy(unrecorded(Operation::Create)).unwrap_err();
    assert_eq!(code(&error), "tenant_refused");
}

/// One file of the tenant's source carries the marker: it is updated, its id recorded. A file
/// of another source, or with no source or another marker, is not a candidate.
#[test]
fn the_one_file_of_the_source_with_the_marker_is_adopted() {
    let mut unsourced = file("5", "yara-src", true);
    unsourced["source_id"] = Value::Null;
    let mut empty = file("6", "yara-src", true);
    empty["content"] = Value::Null;
    let stand = Stand::new(
        SOURCE,
        holding(vec![
            file("2", "sigma-src", true),
            unsourced,
            empty,
            file("3", "yara-src", false),
            file("4", "yara-src", true),
        ]),
    );
    let done = stand.deploy(unrecorded(Operation::Create)).unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("4"));
    assert_eq!(events(&done), [yara::RULE_ADOPTED]);
    assert_eq!(stand.seen(), [get(), at("PUT", "4")]);
}

#[test]
fn a_file_in_another_source_is_not_adopted() {
    let stand = Stand::new(SOURCE, holding(vec![file("2", "other-src", true)]));
    let done = stand.deploy(unrecorded(Operation::Create)).unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("made"));
    assert_eq!(stand.seen(), [get(), format!("POST {LIST}")]);
}

#[test]
fn the_deprecated_source_id_is_the_yara_source_when_no_other_is_set() {
    let stand = Stand::new(
        "yara_source_id = \" \"\nsource_id = \"old-src\"\n",
        holding(vec![file("2", "old-src", true)]),
    );
    let done = stand.deploy(unrecorded(Operation::Create)).unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("2"));
}

#[test]
fn several_files_with_the_marker_fail_and_nothing_is_written() {
    let stand = Stand::new(
        SOURCE,
        holding(vec![
            file("1", "yara-src", true),
            file("2", "yara-src", true),
        ]),
    );
    let error = stand.deploy(unrecorded(Operation::Create)).unwrap_err();
    assert_eq!(code(&error), yara::RULE_DUPLICATED);
    assert!(
        error.failure.message.contains("1, 2"),
        "{}",
        error.failure.message
    );
    assert_eq!(stand.seen(), [get()]);
}

/// The listing's pages are followed on the tenant's endpoint, with no filter parameter.
#[test]
fn every_page_is_read() {
    let stand = Stand::new(SOURCE, |method, _, query| match (method, query) {
        ("GET", "") => (
            200,
            json!({
                "count": 2,
                "next": "http://elsewhere.invalid/x/?page=2",
                "results": [file("1", "yara-src", false)],
            })
            .to_string(),
        ),
        ("GET", "page=2") => (
            200,
            json!({"count": 2, "next": null, "results": [file("2", "yara-src", true)]}).to_string(),
        ),
        _ => stored("put"),
    });
    let done = stand.deploy(unrecorded(Operation::Create)).unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("2"));
    assert_eq!(
        stand.seen(),
        [get(), format!("GET {LIST}?page=2"), at("PUT", "2")]
    );
}

/// A listing that is not complete writes nothing, and is read once for the run.
#[test]
fn an_incomplete_listing_fails_every_lookup() {
    let without = |member: &str| {
        let mut item = file("1", "yara-src", true);
        item.as_object_mut().unwrap().remove(member);
        page(&[item])
    };
    let answers = [
        ("no id", without("id")),
        ("no content", without("content")),
        ("no source_id", without("source_id")),
        (
            "count short",
            (
                200,
                json!({"count": 3, "next": null, "results": [file("1", "yara-src", true)]})
                    .to_string(),
            ),
        ),
        ("bad status", (500, "boom".to_owned())),
        ("not JSON", (200, "<html>".to_owned())),
        ("no results", (200, "{\"next\": null}".to_owned())),
        ("no next", (200, "{\"results\": []}".to_owned())),
    ];
    for (name, answer) in answers {
        let stand = Stand::new(SOURCE, move |_, _, _| answer.clone());
        for _ in 0..2 {
            let error = stand.deploy(unrecorded(Operation::Create)).unwrap_err();
            assert_eq!(code(&error), yara::RULE_LOOKUP_FAILED, "{name}");
        }
        assert_eq!(stand.seen(), [get()], "{name}");
        assert!(yara::listed(&stand.state, "hl").is_none(), "{name}");
    }
}

/// A file deleted between two pages moves the ones after it up by one, and a
/// file read twice counts once: neither stands in for a file never read, here
/// the one with our marker.
#[test]
fn a_file_that_slipped_between_two_pages_is_not_read_as_none() {
    for second in [
        json!({"count": 3, "next": null, "results": [file("4", "yara-src", false)]}),
        json!({"count": 4, "next": null, "results": [
            file("2", "yara-src", false), file("4", "yara-src", false),
        ]}),
    ] {
        let stand = Stand::new(SOURCE, move |method, _, query| match (method, query) {
            ("GET", "") => (
                200,
                json!({"count": 4, "next": "?page=2", "results": [
                    file("1", "yara-src", false), file("2", "yara-src", false),
                ]})
                .to_string(),
            ),
            ("GET", "page=2") => (200, second.to_string()),
            _ => stored("put"),
        });
        let error = stand.deploy(unrecorded(Operation::Create)).unwrap_err();
        assert_eq!(code(&error), yara::RULE_LOOKUP_FAILED);
        assert_eq!(stand.seen(), [get(), format!("GET {LIST}?page=2")]);
    }
}

#[test]
fn a_listing_stops_at_its_page_cap() {
    let stand = Stand::new(SOURCE, |_, _, _| {
        (200, json!({"next": "?page=2", "results": []}).to_string())
    });
    let error = stand.deploy(unrecorded(Operation::Create)).unwrap_err();
    assert_eq!(code(&error), yara::RULE_LOOKUP_FAILED);
    assert_eq!(stand.seen().len(), yara::PAGE_CAP);
}

/// The Sigma rule a change of kind left is at the rule's UUID, not at the file's id.
#[test]
fn the_read_after_a_write_asks_for_the_sigma_rule_of_the_uuid() {
    let stand = Stand::new(SOURCE, holding(Vec::new()));
    stand.deploy(recorded("7", Operation::Update)).unwrap();
    assert_eq!(
        stand.all_seen(),
        [
            at("PUT", "7"),
            format!("GET /api/data/threat_intelligence/SigmaRule/{UUID}/"),
        ]
    );
}

#[test]
fn a_recorded_file_is_addressed_by_its_id_without_a_listing() {
    let stand = Stand::new(SOURCE, holding(Vec::new()));
    for (operation, sent) in [
        (Operation::Update, at("PUT", "7")),
        (Operation::Disable, at("PUT", "7")),
        (Operation::Delete, at("DELETE", "7")),
    ] {
        let done = stand.deploy(recorded("7", operation)).unwrap();
        assert_eq!(done.operation, operation);
        assert_eq!(stand.seen(), [sent]);
    }
}

/// A `404` at the recorded id of a file the tenant lists in any source: no write, the id kept.
#[test]
fn a_404_of_a_listed_file_fails_and_keeps_the_binding() {
    for operation in [Operation::Update, Operation::Disable, Operation::Delete] {
        let stand = Stand::new(SOURCE, lost(vec![file("7", "sigma-src", false)]));
        let error = stand.deploy(recorded("7", operation)).unwrap_err();
        assert_eq!(code(&error), yara::RULE_LOOKUP_FAILED);
        let message = &error.failure.message;
        assert!(message.contains("YARA file 7"), "{message}");
        assert!(message.contains("source sigma-src"), "{message}");
        assert!(error.partial.is_none(), "nothing to forget");
        assert_eq!(stand.seen().len(), 2);
    }
}

#[test]
fn a_404_with_an_incomplete_listing_proves_nothing() {
    let stand = Stand::new(SOURCE, |method, _, _| match method {
        "GET" => (500, "boom".to_owned()),
        _ => (404, NOT_FOUND.to_owned()),
    });
    let error = stand.deploy(recorded("7", Operation::Update)).unwrap_err();
    assert_eq!(code(&error), yara::RULE_LOOKUP_FAILED);
}

#[test]
fn a_tenant_with_no_yara_source_proves_nothing_gone() {
    let stand = Stand::new("sigma_source_id = \"sigma-src\"\n", lost(Vec::new()));
    let error = stand.deploy(recorded("7", Operation::Update)).unwrap_err();
    assert_eq!(code(&error), yara::RULE_LOOKUP_FAILED);
    assert_eq!(stand.seen(), [at("PUT", "7")]);
}

#[test]
fn a_tenant_with_no_yara_source_sends_no_delete() {
    let stand = Stand::new("sigma_source_id = \"sigma-src\"\n", holding(Vec::new()));
    for request in [
        recorded("7", Operation::Delete),
        unrecorded(Operation::Delete),
    ] {
        let error = stand.deploy(request).unwrap_err();
        assert_eq!(code(&error), yara::RULE_LOOKUP_FAILED);
    }
    assert_eq!(stand.seen(), Vec::<String>::new());
}

/// Row 3b: a recorded file listed in no source is gone. A deploy writes to the one candidate,
/// or creates.
#[test]
fn a_404_of_an_unlisted_file_is_written_to_the_candidate_or_created() {
    let stand = Stand::new(SOURCE, lost(Vec::new()));
    let done = stand.deploy(recorded("7", Operation::Update)).unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("made"));
    assert_eq!(
        stand.seen(),
        [at("PUT", "7"), get(), format!("POST {LIST}")]
    );

    let files = vec![file("8", "yara-src", true)];
    let stand = Stand::new(SOURCE, move |method, path, _| match method {
        "GET" => page(&files),
        _ if path.ends_with("/7/") => (404, NOT_FOUND.to_owned()),
        _ => stored("8"),
    });
    let done = stand.deploy(recorded("7", Operation::Update)).unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("8"));
    assert_eq!(stand.seen(), [at("PUT", "7"), get(), at("PUT", "8")]);
}

#[test]
fn a_disable_with_no_candidate_writes_nothing_and_warns() {
    let stand = Stand::new(SOURCE, lost(Vec::new()));
    for (request, sent) in [
        (unrecorded(Operation::Disable), vec![get()]),
        (recorded("7", Operation::Disable), vec![at("PUT", "7")]),
    ] {
        let error = stand.deploy(request).unwrap_err();
        assert_eq!(code(&error), "external_id_missing");
        assert_eq!(stand.seen(), sent);
    }
}

/// #5506: a disable that found no file names the Sigma rule a change of kind left, and still
/// forgets the binding of a recorded file that is gone.
#[test]
fn a_disable_with_no_candidate_names_the_sigma_rule_left() {
    let setup = format!("{SOURCE}sigma_source_id = \"sigma-src\"\n");
    let left = json!({"id": UUID, "source_id": "sigma-src"}).to_string();
    let stand = Stand::beside((200, left), &setup, lost(Vec::new()));
    for request in [
        unrecorded(Operation::Disable),
        recorded("7", Operation::Disable),
    ] {
        let forgets = request.rule_id == "7";
        let error = stand.deploy(request).unwrap_err();
        assert_eq!(code(&error), "external_id_missing");
        let done = error.partial.unwrap();
        assert_eq!(done.operation, Operation::Disable);
        assert_eq!(done.remote_id, None);
        // The sender forgets the binding by this warning (`StateChange::of_partial`).
        let missing = |warning: &DeployWarning| warning.code == "external_id_missing";
        assert_eq!(done.warnings.iter().any(missing), forgets);
        let warned = done.warnings.last().unwrap();
        assert_eq!(warned.code, "harfanglab_rule_leftover");
        assert!(warned.message.contains("the rule is disabled"));
    }
}

#[test]
fn a_delete_of_a_file_listed_nowhere_counts_as_deleted() {
    let stand = Stand::new(SOURCE, lost(Vec::new()));
    let done = stand.deploy(recorded("7", Operation::Delete)).unwrap();
    assert!(done.gone());
    assert_eq!(done.operation, Operation::Delete);
    assert_eq!(stand.seen(), [at("DELETE", "7"), get()]);
}

/// A Sigma rule is put by its uuid whatever the request says of adoption: nothing is listed.
#[test]
fn a_sigma_rule_never_adopts() {
    let stand = Stand::new(SOURCE, holding(vec![file("4", "yara-src", true)]));
    let stand_sigma = Stand::new("sigma_source_id = \"s\"\n", holding(Vec::new()));
    for (stand, operation) in [
        (&stand, Operation::Update),
        (&stand_sigma, Operation::Delete),
    ] {
        let request = DeployRequest::new(UUID, operation, body("Sigma")).adopting();
        let done = stand.deploy(request).unwrap();
        assert_eq!(done.remote_id, None);
        let method = if operation == Operation::Delete {
            "DELETE"
        } else {
            "PUT"
        };
        assert_eq!(
            stand.all_seen(),
            [format!(
                "{method} /api/data/threat_intelligence/SigmaRule/{UUID}/"
            )]
        );
    }
}

/// A signature is sent as its author wrote it, so it may hold another rule's marker too: that
/// rule, deployed after it in the run, makes a file of its own, never writes over this one's.
#[test]
fn a_file_the_run_made_is_not_adopted_by_another_rule_its_text_names() {
    let other = "00000000-0000-4000-8005-0000000000fe";
    let stand = Stand::new(SOURCE, holding(Vec::new()));
    let content = format!(
        "rule a {{ meta: id = \"{UUID}\" condition: true }}\n\
         rule b {{ meta: id = \"{other}\" condition: true }}"
    );
    let body = json!({"kind": "YARA", "rule": {"id": UUID, "content": content}});
    for uuid in [UUID, other] {
        let body = body.to_string().into_bytes();
        let request = DeployRequest::new(uuid, Operation::Create, body).adopting();
        assert!(events(&stand.deploy(request).unwrap()).is_empty());
    }
    assert_eq!(
        stand.seen(),
        [get(), format!("POST {LIST}"), format!("POST {LIST}")]
    );
}

/// A `404` that is not the tenant's own "no such file" is the route's: the
/// file may be there, so nothing is made again or said to be deleted.
#[test]
fn a_404_that_is_not_the_tenants_own_is_no_missing_file() {
    for operation in [Operation::Update, Operation::Delete] {
        let stand = Stand::new(SOURCE, |method, _, _| match method {
            "GET" => page(&[]),
            "POST" => stored("made"),
            _ => (404, "<html>no such page</html>".to_owned()),
        });
        let cx = TenantContext {
            tenant: &stand.tenant,
            http: &stand.http,
            cancel: &stand.cancel,
        };
        let request = recorded("x", operation).with_state(stand.state.clone());
        let outcome = block_on(async { HarfangLab::default().deploy(cx, &request).await }).unwrap();
        assert!(outcome.is_err(), "{operation:?}: {outcome:?}");
        assert!(
            !stand.all_seen().iter().any(|line| line.starts_with("POST")),
            "{operation:?}"
        );
    }
}

/// A listing that writes its ids as numbers is read as their text, and is
/// handed on whole.
#[test]
fn a_listed_file_with_numbers_for_ids_is_read() {
    let stand = Stand::new(SOURCE, |_, _, _| {
        page(&[json!({"id": 7, "source_id": 9, "content": null})])
    });
    let cx = TenantContext {
        tenant: &stand.tenant,
        http: &stand.http,
        cancel: &stand.cancel,
    };
    let files = block_on(async { yara::list_files(harfanglab::Client::new(cx)).await })
        .unwrap()
        .unwrap();
    let ids: Vec<(Option<&str>, Option<&str>)> = files
        .iter()
        .map(|file| (file.id.as_deref(), file.source_id.as_deref()))
        .collect();
    assert_eq!(ids, [(Some("7"), Some("9"))]);
}

/// Whether the tenant names a source for YARA files.
#[test]
fn a_tenant_names_a_yara_source_only_where_one_is_set() {
    for (sources, named) in [(SOURCE, true), ("", false)] {
        let stand = Stand::new(sources, |_, _, _| page(&[]));
        let cx = TenantContext {
            tenant: &stand.tenant,
            http: &stand.http,
            cancel: &stand.cancel,
        };
        assert_eq!(harfanglab::names_yara_source(cx), named, "{sources:?}");
    }
}
