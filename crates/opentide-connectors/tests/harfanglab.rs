//! HarfangLab against the cassettes the Python client recorded
//! (`tests/cassettes/harfanglab/`): the deployer and the telemetry runner
//! send the Python client's requests, in order (a JSON body as the same data), and read
//! the answers as it does (the outcomes `client.py` printed when it
//! recorded).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use std::time::Duration;

use cassette_support::{json, replay_cassette, rows, tenant, window};
use opentide_compile::Json;
use opentide_connectors::ConnectorError;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    DEFAULT_LIMIT, DEFAULT_QUERY_TIMEOUT, DeployError, DeployRequest, DeployScope, Operation,
    QueryRequest, TenantContext,
};
use opentide_connectors::harfanglab::{self, HarfangLab};
use opentide_connectors::runtime::block_on;
use tokio_util::sync::CancellationToken;

const TOKEN: (&str, &str) = ("HARFANGLAB_API_TOKEN", "hl-test-token-only");
const RULE_ID: &str = "00000000-0000-4000-8003-000000000007";

const SIGMA_CONTENT: &str = "title: 'Mimikatz: sekurlsa — Ünïcode'\n\
id: 00000000-0000-4000-8003-000000000007\n\
status: experimental\n\
logsource:\n    category: process_creation\n    product: windows\n\
detection:\n    selection:\n        CommandLine|contains:\n            - sekurlsa\n    condition: selection\n\
level: high\n";

const YARA_CONTENT: &str = "import \"pe\"\n\nrule harfanglab_yara_loader {\n    meta:\n        \
id = \"00000000-0000-4000-8003-000000000008\"\n    strings:\n        $a = \"loader\"\n    \
condition:\n        $a\n}";

/// One tenant's setup: no kind, as every tenant takes Sigma and YARA.
fn setup() -> String {
    "ssl = true\nurl = \"https://hl-tenant.invalid/\"\n\
     api_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n"
        .to_owned()
}

/// A deploy request's body: the rule's `kind` and, unless empty, the
/// compiled `rule` (`opentide_compile::harfanglab::request_body`).
fn envelope(kind: &str, rule: &[u8]) -> Vec<u8> {
    if rule.is_empty() {
        format!("{{\"kind\": \"{kind}\"}}").into_bytes()
    } else {
        let rule = std::str::from_utf8(rule).unwrap();
        format!("{{\"kind\": \"{kind}\", \"rule\": {rule}}}").into_bytes()
    }
}

fn object(pairs: Vec<(&str, Json)>) -> Json {
    Json::Object(pairs.into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
}

/// The Sigma rule `client.py` sends (`SigmaRule`, `overwrite` true).
fn sigma(name: &str, enabled: bool) -> Vec<u8> {
    serde_json::to_vec(&object(vec![
        ("name", name.into()),
        ("content", SIGMA_CONTENT.into()),
        ("source_id", "src-0001".into()),
        ("enabled", Json::Bool(enabled)),
        (
            "global_state",
            if enabled { "block" } else { "disabled" }.into(),
        ),
        ("hl_status", "testing".into()),
        ("block_on_agent", Json::Bool(enabled)),
        ("quarantine_on_agent", Json::Bool(false)),
        ("rule_confidence_override", "strong".into()),
        ("rule_level_override", "high".into()),
        ("overwrite", Json::Bool(true)),
    ]))
    .unwrap()
}

/// The YARA file the deploy sends (`YaraRule`, its `id` the rule's uuid, `overwrite` true).
fn yara(name: &str) -> Vec<u8> {
    serde_json::to_vec(&object(vec![
        ("id", RULE_ID.into()),
        ("name", name.into()),
        ("content", YARA_CONTENT.into()),
        ("source_id", "src-0001".into()),
        ("global_state", "alert".into()),
        ("hl_status", "stable".into()),
        ("rule_confidence_override", "moderate".into()),
        ("rule_level_override", "critical".into()),
        ("overwrite", Json::Bool(true)),
    ]))
    .unwrap()
}

/// The Python client's recording with the read a deploy now makes before each `PUT`: a `GET` of the
/// same address the tenant answers `404`, after which the recorded `PUT` and what follows are sent
/// as recorded. (The recording was made by a client that sends no read; it is not edited on disk.)
fn with_reads(mut cassette: opentide_cassette::Cassette) -> opentide_cassette::Cassette {
    let mut interactions = Vec::new();
    for recorded in std::mem::take(&mut cassette.interactions) {
        if recorded.request.method == "PUT" {
            let mut read = recorded.clone();
            "GET".clone_into(&mut read.request.method);
            read.request.body = opentide_cassette::cassette::Body::Text(String::new());
            read.response.status = 404;
            read.response.body =
                opentide_cassette::cassette::Body::Text(r#"{"detail": "Not found."}"#.to_owned());
            interactions.push(read);
        }
        interactions.push(recorded);
    }
    cassette.interactions = interactions;
    cassette
}

fn registry() -> Registry {
    let mut registry = Registry::new();
    registry.register(Box::new(HarfangLab)).unwrap();
    registry
}

fn refusal(error: &ConnectorError) -> (String, Option<String>) {
    match error {
        ConnectorError::Refused {
            message, detail, ..
        } => (message.clone(), detail.clone()),
        other => panic!("not a refusal: {other}"),
    }
}

/// A refused deploy's message and detail: the tenant refused the rule, so
/// it is the rule's failure, with the code `tenant_refused`.
fn deploy_refusal(error: &DeployError) -> (String, Option<String>) {
    assert_eq!(error.scope, DeployScope::Rule, "{error}");
    assert_eq!(error.failure.code, "tenant_refused");
    match error.connector.as_deref() {
        Some(connector) => refusal(connector),
        None => panic!("not a connector's refusal: {error}"),
    }
}

#[test]
fn harfanglab_deploy_sends_the_documented_requests() {
    let replay = replay_cassette(
        with_reads(cassette_support::cassette("harfanglab/deploy")),
        &[TOKEN],
    );
    let registry = registry();
    let platform = registry.get("harfanglab").unwrap();
    assert!(platform.live_validator().is_none(), "no live validation");
    let deployer = platform.deployer().unwrap();
    let cancel = CancellationToken::new();
    let run = |kind: &str, operation, rule_id: &str, body: Vec<u8>| {
        let (tenant, http) = tenant(
            &replay,
            "harfanglab",
            "hl",
            &setup(),
            &harfanglab::http_defaults(),
        );
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        // One tenant, both kinds: the request's kind picks the endpoint.
        let request = DeployRequest::new(rule_id.to_owned(), operation, envelope(kind, &body));
        block_on(async { deployer.deploy(cx, &request).await })
            .unwrap()
            .map(|outcome| outcome.remote_id)
    };
    let name = "Mimikatz: sekurlsa";
    // Not on the tenant: PUT is a 404, then POST creates it.
    assert_eq!(
        run("Sigma", Operation::Create, RULE_ID, sigma(name, true)).unwrap(),
        None
    );
    run("Sigma", Operation::Update, "sigma-1", sigma(name, true)).unwrap();
    run("Sigma", Operation::Disable, "sigma-1", sigma(name, false)).unwrap();
    run("Sigma", Operation::Delete, "sigma-1", Vec::new()).unwrap();
    let rejected = run(
        "Sigma",
        Operation::Update,
        RULE_ID,
        sigma("Rejected rule", true),
    )
    .unwrap_err();
    let (message, detail) = deploy_refusal(&rejected);
    assert_eq!(
        message,
        "Could not create or update the Sigma rule on HarfangLab tenant hl (HTTP 400)"
    );
    assert!(detail.unwrap().contains("detection.condition is missing"));
    let forbidden = run(
        "Sigma",
        Operation::Update,
        RULE_ID,
        sigma("Forbidden rule", true),
    )
    .unwrap_err();
    assert!(
        deploy_refusal(&forbidden)
            .0
            .contains("(HTTP 403): check the API token's permissions")
    );
    let missing = run("Sigma", Operation::Delete, "sigma-missing", Vec::new()).unwrap_err();
    assert_eq!(
        deploy_refusal(&missing).0,
        "Could not delete rule sigma-missing on HarfangLab tenant hl (HTTP 404)"
    );
    // The same tenant takes YARA files by the rule's UUID, as it takes Sigma
    // rules: put (a 404: posted with the UUID as its id), put again, then
    // deleted by that UUID from the YaraFile endpoint.
    run(
        "YARA",
        Operation::Create,
        RULE_ID,
        yara("HarfangLab YARA Loader"),
    )
    .unwrap();
    run(
        "YARA",
        Operation::Update,
        RULE_ID,
        yara("HarfangLab YARA Loader"),
    )
    .unwrap();
    run("YARA", Operation::Delete, RULE_ID, Vec::new()).unwrap();
    let rejected = run("YARA", Operation::Update, RULE_ID, yara("Rejected YARA")).unwrap_err();
    assert_eq!(
        deploy_refusal(&rejected).0,
        "Could not create or update the YARA file on HarfangLab tenant hl (HTTP 400)"
    );
    run("YARA", Operation::Delete, "yara-missing", Vec::new()).unwrap_err();
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// A request whose body does not name the rule's kind fails that rule, with
/// its own code, before any call: the kind is the rule's, never the
/// tenant's.
#[test]
fn harfanglab_refuses_a_request_without_its_kind() {
    let replay = replay_cassette(cassette_support::cassette("harfanglab/deploy"), &[TOKEN]);
    let registry = registry();
    let deployer = registry.get("harfanglab").unwrap().deployer().unwrap();
    let cancel = CancellationToken::new();
    let (tenant, http) = tenant(
        &replay,
        "harfanglab",
        "hl",
        &setup(),
        &harfanglab::http_defaults(),
    );
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    for (operation, body, reason) in [
        (Operation::Create, sigma("Bare", true), "no kind"),
        (Operation::Create, b"not json".to_vec(), "not JSON"),
        (
            Operation::Delete,
            Vec::new(),
            "a HarfangLab delete names its kind too: {\"kind\": \"Sigma\" or \"YARA\"}",
        ),
        (
            Operation::Create,
            br#"{"kind": "sigma"}"#.to_vec(),
            "kind is not \"Sigma\" or \"YARA\"",
        ),
        (
            Operation::Update,
            br#"{"kind": "YARA"}"#.to_vec(),
            "no rule",
        ),
    ] {
        let request = DeployRequest::new(RULE_ID.to_owned(), operation, body);
        let error = block_on(async { deployer.deploy(cx, &request).await })
            .unwrap()
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{reason}");
        assert_eq!(error.failure.code, harfanglab::REQUEST_INVALID, "{reason}");
        assert!(
            error.failure.message.ends_with(reason),
            "{}",
            error.failure.message
        );
    }
}

fn query(text: &str, limit: usize, timeout: Duration) -> QueryRequest {
    QueryRequest {
        text: text.to_owned(),
        language: "telemetry".to_owned(),
        window: window(),
        limit,
        index: Vec::new(),
        data_view: None,
        timeout,
    }
}

/// `harfanglab/query` as the connector sends it: the Python client sent a
/// search its gateway answered with a 502 once; the connector retries a
/// `GET` three times, so the gateway answers the three copies alike.
fn query_cassette() -> opentide_cassette::Cassette {
    let mut cassette = cassette_support::cassette("harfanglab/query");
    let gateway = cassette
        .interactions
        .iter()
        .position(|recorded| recorded.request.method == "GET" && recorded.response.status == 502)
        .unwrap();
    let retried = cassette.interactions[gateway].clone();
    cassette
        .interactions
        .splice(gateway..gateway, std::iter::repeat_n(retried, 3));
    cassette
}

/// What a search of the run answers.
type Run<'a> = &'a dyn Fn(
    QueryRequest,
) -> Result<opentide_connectors::connector::QueryOutcome, ConnectorError>;

fn telemetry_searches_read_their_rows(run: Run<'_>) {
    // Quoted words and a Windows path, encoded as `requests` encodes them.
    let first = run(query(
        r#"Processes process_name=cmd.exe 'commandline__icontains=a b' image_name="C:\Windows\System32\cmd.exe" parent_name=*~x@y"#,
        1,
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap();
    let columns: Vec<&str> = first.columns.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(
        columns,
        [
            "process_name",
            "agent.hostname",
            "agent.agentid",
            "@event_create_date"
        ]
    );
    assert_eq!(
        rows(&first.rows),
        json(
            r#"[{"process_name": "cmd.exe", "agent.hostname": "ws-01", "agent.agentid": "a1",
                 "@event_create_date": "2026-10-26T09:00:00.000Z"}]"#
        )
    );
    assert!(first.truncated, "count says 5 matched");
    assert_eq!(first.language.as_deref(), Some("telemetry"));
    let second = run(query(
        "dns requested_name=example.org",
        10,
        Duration::from_secs(30),
    ))
    .unwrap();
    assert_eq!(second.rows.len(), 2);
    assert_eq!(second.columns.len(), 5);
    assert!(!second.truncated);
}

fn telemetry_searches_that_fail_are_refused(run: Run<'_>) {
    let broken = run(query(
        "processes process_name=broken.exe",
        DEFAULT_LIMIT,
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap_err();
    assert_eq!(
        refusal(&broken),
        (
            "HarfangLab refused the telemetry search on hl (HTTP 400)".to_owned(),
            Some(r#"{"detail": "Unknown field: process_nam"}"#.to_owned())
        )
    );
    let gateway = run(query(
        "processes process_name=gateway.exe",
        DEFAULT_LIMIT,
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap_err();
    let (message, detail) = refusal(&gateway);
    assert_eq!(
        message,
        "HarfangLab refused the telemetry search on hl (HTTP 502)"
    );
    assert!(
        detail.unwrap().starts_with(
            "HTTP 502 with an HTML page titled \"502 Bad Gateway\": HTTP 502 Bad Gateway is what a gateway"
        )
    );
    let unknown = run(query(
        "registry key=x",
        DEFAULT_LIMIT,
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap_err();
    assert_eq!(
        refusal(&unknown),
        (
            "a HarfangLab query starts with a telemetry source".to_owned(),
            Some(
                "one of: processes, binary, network, eventlog, dns, windows_authentications, \
                 linux_authentications, macos_authentications; then field=value filters"
                    .to_owned()
            )
        )
    );
    let unclosed = run(query(
        "processes 'unclosed",
        DEFAULT_LIMIT,
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap_err();
    assert_eq!(
        refusal(&unclosed),
        (
            "cannot read the telemetry query: No closing quotation".to_owned(),
            None
        )
    );
}

#[test]
fn harfanglab_telemetry_search_sends_the_documented_requests() {
    let replay = replay_cassette(query_cassette(), &[TOKEN]);
    let (tenant, http) = tenant(
        &replay,
        "harfanglab",
        "hl",
        &setup(),
        &harfanglab::http_defaults(),
    );
    let registry = registry();
    let runner = registry.get("harfanglab").unwrap().query_runner().unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let run = |request: QueryRequest| block_on(async { runner.run(cx, &request).await }).unwrap();

    telemetry_searches_read_their_rows(&run);
    telemetry_searches_that_fail_are_refused(&run);
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// #2662: a rule id is one segment of the path it is asked for by: `a/b?c#d`
/// asked for `<endpoint>a/b`, with a query, another endpoint of the tenant.
#[test]
fn a_rule_id_is_one_segment_of_the_path_it_is_asked_for_by() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("{}"))
            .mount(&server),
    );
    let env = opentide_connectors::Environment::from_pairs([TOKEN]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
        server.uri()
    ))
    .unwrap();
    let tenant = opentide_connectors::Tenant::from_setup(
        "harfanglab",
        "hl",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &harfanglab::http_defaults(),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let client = harfanglab::Client::new(TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    });
    block_on(async {
        client.put_sigma_rule("a/b?c#d", b"{}").await.unwrap();
        client
            .delete_rule(harfanglab::Kind::Yara, "a/b?c#d")
            .await
            .unwrap();
    })
    .unwrap();
    let received = runtime.block_on(server.received_requests()).unwrap();
    assert_eq!(received.len(), 2, "{received:?}");
    for request in &received {
        assert!(
            request.url.path().ends_with("/a%2Fb%3Fc%23d/"),
            "{}",
            request.url
        );
        assert_eq!(request.url.query(), None);
    }
}

/// #3574: a YARA file is put, created and deleted under one id, the rule's
/// uuid. It was posted with no id, so the tenant held it under an id of its
/// own and the delete by uuid never found it.
#[test]
fn a_yara_file_is_created_updated_and_deleted_under_the_rules_uuid() {
    use wiremock::matchers::{method, path};
    const ENDPOINT: &str = "/api/data/threat_intelligence/YaraFile/";
    let body =
        || serde_json::from_slice::<serde_json::Value>(&yara("HarfangLab YARA Loader")).unwrap();
    let at = format!("{ENDPOINT}{RULE_ID}/");
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    let env = opentide_connectors::Environment::from_pairs([TOKEN]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
        server.uri()
    ))
    .unwrap();
    let tenant = opentide_connectors::Tenant::from_setup(
        "harfanglab",
        "hl",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &harfanglab::http_defaults(),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let registry = registry();
    let deployer = registry.get("harfanglab").unwrap().deployer().unwrap();
    let send = |operation, rule: Vec<u8>| {
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let request = DeployRequest::new(RULE_ID.to_owned(), operation, envelope("YARA", &rule));
        block_on(async { deployer.deploy(cx, &request).await })
            .unwrap()
            .unwrap()
    };
    // What the tenant received since the last call, in order: method, path, body.
    let received = || -> Vec<(String, String, serde_json::Value)> {
        let requests = runtime.block_on(server.received_requests()).unwrap();
        runtime.block_on(server.reset());
        requests
            .iter()
            .map(|request| {
                (
                    request.method.to_string(),
                    request.url.path().to_owned(),
                    serde_json::from_slice(&request.body).unwrap_or(serde_json::Value::Null),
                )
            })
            .collect()
    };
    let answer = |verb: &str, at: &str, status: u16| {
        runtime.block_on(
            wiremock::Mock::given(method(verb))
                .and(path(at))
                .respond_with(wiremock::ResponseTemplate::new(status).set_body_string("{}"))
                .mount(&server),
        );
    };
    // The tenant does not hold the file: the put is a 404 and the create
    // posts the body, whose `id` is the uuid.
    answer("GET", &at, 404);
    answer("PUT", &at, 404);
    answer("POST", ENDPOINT, 201);
    send(Operation::Create, yara("HarfangLab YARA Loader"));
    assert_eq!(
        received(),
        [
            ("GET".to_owned(), at.clone(), serde_json::Value::Null),
            ("PUT".to_owned(), at.clone(), body()),
            ("POST".to_owned(), ENDPOINT.to_owned(), body()),
        ]
    );
    // The tenant holds it, as another rule (`{}`): one put, no post.
    runtime.block_on(server.reset());
    answer("GET", &at, 200);
    answer("PUT", &at, 200);
    send(Operation::Update, yara("HarfangLab YARA Loader"));
    assert_eq!(
        received(),
        [
            ("GET".to_owned(), at.clone(), serde_json::Value::Null),
            ("PUT".to_owned(), at.clone(), body())
        ]
    );
    // The delete asks for the address the put did.
    answer("DELETE", &at, 204);
    send(Operation::Delete, Vec::new());
    assert_eq!(
        received(),
        [("DELETE".to_owned(), at.clone(), serde_json::Value::Null)]
    );
    assert_eq!(body()["id"], RULE_ID);
}

/// A mock HarfangLab tenant: the server, and what a deploy to it needs.
struct Mock {
    runtime: tokio::runtime::Runtime,
    server: wiremock::MockServer,
    tenant: opentide_connectors::Tenant,
    http: opentide_connectors::HttpClient,
    /// How many of the server's requests `received` has already reported.
    seen: std::cell::Cell<usize>,
}

fn mock() -> Mock {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    let env = opentide_connectors::Environment::from_pairs([TOKEN]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
        server.uri()
    ))
    .unwrap();
    let tenant = opentide_connectors::Tenant::from_setup(
        "harfanglab",
        "hl",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &harfanglab::http_defaults(),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    Mock {
        runtime,
        server,
        tenant,
        http,
        seen: std::cell::Cell::new(0),
    }
}

impl Mock {
    /// Forgets the answers and the requests so far.
    fn reset(&self) {
        self.runtime.block_on(self.server.reset());
        self.seen.set(0);
    }

    /// The tenant answers `verb` at `at` with `status` and `body`.
    fn answer(&self, verb: &str, at: &str, status: u16, body: &str) {
        self.runtime.block_on(
            wiremock::Mock::given(wiremock::matchers::method(verb))
                .and(wiremock::matchers::path(at))
                .respond_with(wiremock::ResponseTemplate::new(status).set_body_string(body))
                .mount(&self.server),
        );
    }

    /// Deploys one rule of `kind` with the compiled `rule`.
    fn deploy(
        &self,
        kind: &str,
        operation: Operation,
        rule: &[u8],
    ) -> Result<opentide_connectors::connector::DeployOutcome, DeployError> {
        let registry = registry();
        let deployer = registry.get("harfanglab").unwrap().deployer().unwrap();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &cancel,
        };
        let request = DeployRequest::new(RULE_ID.to_owned(), operation, envelope(kind, rule));
        block_on(async { deployer.deploy(cx, &request).await }).unwrap()
    }

    /// What the tenant received since the last call: method and path.
    fn received(&self) -> Vec<(String, String)> {
        let requests = self
            .runtime
            .block_on(self.server.received_requests())
            .unwrap();
        let fresh = requests.len() - self.seen.replace(requests.len());
        requests[requests.len() - fresh..]
            .iter()
            .map(|request| (request.method.to_string(), request.url.path().to_owned()))
            .collect()
    }
}

/// The rule as the tenant answers a read of it: what was sent, less the write's flag, and what
/// the tenant adds.
fn held(sent: &[u8]) -> String {
    let mut held: serde_json::Value = serde_json::from_slice(sent).unwrap();
    let members = held.as_object_mut().unwrap();
    members.remove("overwrite");
    members.insert("id".into(), RULE_ID.into());
    members.insert("creation_date".into(), "2026-12-01T00:00:00Z".into());
    members.insert("hits".into(), 3.into());
    held.to_string()
}

fn at_of(kind: &str) -> String {
    let endpoint = if kind == "Sigma" {
        "SigmaRule"
    } else {
        "YaraFile"
    };
    format!("/api/data/threat_intelligence/{endpoint}/{RULE_ID}/")
}

/// A rule the tenant holds as the deploy would write it is read and left alone, for a Sigma rule
/// and a YARA file; a held rule that differs in one sent member is read and written exactly once
/// (the `PUT`, no `POST`).
#[test]
fn a_rule_the_tenant_holds_as_sent_is_not_written_again() {
    let mock = mock();
    for (kind, rule) in [
        ("Sigma", sigma("Mimikatz: sekurlsa", true)),
        ("YARA", yara("HarfangLab YARA Loader")),
    ] {
        let at = at_of(kind);
        mock.answer("GET", &at, 200, &held(&rule));
        mock.answer("PUT", &at, 200, "{}");
        for operation in [Operation::Create, Operation::Update] {
            let outcome = mock.deploy(kind, operation, &rule).unwrap();
            assert!(outcome.unchanged(), "{kind} {operation:?}");
            assert_eq!(outcome.operation, operation);
            assert_eq!(
                mock.received(),
                [("GET".to_owned(), at.clone())],
                "{kind} {operation:?}"
            );
        }
        // The same rule, one setting changed on the tenant.
        let mut drifted: serde_json::Value = serde_json::from_str(&held(&rule)).unwrap();
        drifted["global_state"] = "disabled".into();
        mock.reset();
        mock.answer("GET", &at, 200, &drifted.to_string());
        mock.answer("PUT", &at, 200, "{}");
        let outcome = mock.deploy(kind, Operation::Update, &rule).unwrap();
        assert!(!outcome.unchanged(), "{kind}");
        assert_eq!(
            mock.received(),
            [
                ("GET".to_owned(), at.clone()),
                ("PUT".to_owned(), at.clone())
            ],
            "{kind}"
        );
        mock.reset();
    }
}

/// A rule the tenant does not hold (`404` on the read) takes the create path: the `PUT`, answered
/// `404`, then the `POST` to the kind's endpoint.
#[test]
fn a_rule_the_tenant_lacks_is_created_after_its_read() {
    let mock = mock();
    for (kind, endpoint, rule) in [
        ("Sigma", "SigmaRule", sigma("Mimikatz: sekurlsa", true)),
        ("YARA", "YaraFile", yara("HarfangLab YARA Loader")),
    ] {
        let at = at_of(kind);
        let posted = format!("/api/data/threat_intelligence/{endpoint}/");
        mock.answer("GET", &at, 404, r#"{"detail": "Not found."}"#);
        mock.answer("PUT", &at, 404, "{}");
        mock.answer("POST", &posted, 201, "{}");
        let outcome = mock.deploy(kind, Operation::Create, &rule).unwrap();
        assert!(!outcome.unchanged(), "{kind}");
        assert_eq!(
            mock.received(),
            [
                ("GET".to_owned(), at.clone()),
                ("PUT".to_owned(), at.clone()),
                ("POST".to_owned(), posted),
            ],
            "{kind}"
        );
        mock.reset();
    }
}

/// A read the tenant refuses (any answer but `200` and `404`) fails the rule with the refusal
/// the write's failure has, and writes nothing; a `200` that is not JSON is a difference, so the
/// rule is written.
#[test]
fn a_read_the_tenant_refuses_fails_the_rule_and_writes_nothing() {
    let mock = mock();
    let rule = sigma("Mimikatz: sekurlsa", true);
    let at = at_of("Sigma");
    mock.answer("PUT", &at, 200, "{}");
    for (status, message) in [
        (
            403,
            "HarfangLab tenant hl forbids it (HTTP 403): check the API token's permissions",
        ),
        (
            400,
            "Could not read the Sigma rule 00000000-0000-4000-8003-000000000007 on HarfangLab tenant hl (HTTP 400)",
        ),
    ] {
        mock.reset();
        mock.answer("PUT", &at, 200, "{}");
        mock.answer("GET", &at, status, "refused");
        let error = mock.deploy("Sigma", Operation::Update, &rule).unwrap_err();
        let (got, detail) = deploy_refusal(&error);
        assert_eq!(got, message, "{status}");
        assert_eq!(detail.as_deref(), Some("refused"));
        assert_eq!(
            mock.received(),
            [("GET".to_owned(), at.clone())],
            "{status}"
        );
    }
    let yara_error = {
        mock.reset();
        mock.answer("GET", &at_of("YARA"), 400, "refused");
        mock.deploy("YARA", Operation::Update, &yara("HarfangLab YARA Loader"))
            .unwrap_err()
    };
    assert!(
        deploy_refusal(&yara_error)
            .0
            .starts_with("Could not read the YARA file ")
    );
    // A body that is not JSON cannot be compared: it is written.
    mock.reset();
    mock.answer("GET", &at, 200, "<html>");
    mock.answer("PUT", &at, 200, "{}");
    let outcome = mock.deploy("Sigma", Operation::Update, &rule).unwrap();
    assert!(!outcome.unchanged());
    assert_eq!(mock.received().len(), 2);
}

/// A delete reads nothing: it is the one `DELETE`.
#[test]
fn a_delete_reads_nothing() {
    let mock = mock();
    let at = at_of("YARA");
    mock.answer("DELETE", &at, 204, "");
    let outcome = mock.deploy("YARA", Operation::Delete, &[]).unwrap();
    assert!(!outcome.unchanged());
    assert_eq!(mock.received(), [("DELETE".to_owned(), at)]);
}
