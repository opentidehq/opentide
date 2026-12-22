//! HarfangLab against the cassettes the Python client recorded
//! (`tests/cassettes/harfanglab/`): the deployer and the telemetry runner
//! send the Python client's requests, in order (a JSON body as the same data), and read
//! the answers as it does (the outcomes `client.py` printed when it
//! recorded).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use std::time::Duration;

use cassette_support::{json, replay, replay_cassette, rows, tenant, window};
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
    let replay = replay("harfanglab/deploy", &[TOKEN]);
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
            .map(|outcome| {
                // Only the YARA update finds a Sigma rule of its uuid left on the tenant.
                let warnings: Vec<_> = outcome.warnings.iter().map(|w| w.code.as_str()).collect();
                let expected: &[&str] = if kind == "YARA" && operation == Operation::Update {
                    &["harfanglab_rule_leftover"]
                } else {
                    &[]
                };
                assert_eq!(warnings, expected, "{kind} {operation:?}");
                outcome.remote_id
            })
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
    // The tenant holds no such rule (404): nothing was deleted, and it is
    // gone already (`RULE_GONE`), not a failure.
    assert_eq!(
        run("Sigma", Operation::Delete, "sigma-missing", Vec::new()).unwrap(),
        None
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
    run("YARA", Operation::Delete, "yara-missing", Vec::new()).unwrap();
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
    // The recorded answer lists no filters: none of the four is confirmed (#4216).
    assert_eq!(
        first.warnings,
        [
            "HarfangLab did not list the processes telemetry's filters on hl: process_name, \
             commandline__icontains, image_name, parent_name could not be confirmed, and \
             HarfangLab answers rows unfiltered by a filter it does not know"
        ]
    );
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
            // The rule echoed back: a write the tenant stored (#4193).
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_body_string(r#"{"id":"a/b?c#d"}"#),
            )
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
#[expect(
    clippy::too_many_lines,
    reason = "one tenant walked through every request a YARA file takes, in order"
)]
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
    let try_send_with = |operation, rule: Vec<u8>| {
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let request = DeployRequest::new(RULE_ID.to_owned(), operation, envelope("YARA", &rule));
        block_on(async { deployer.deploy(cx, &request).await }).unwrap()
    };
    let try_send = |operation| try_send_with(operation, Vec::new());
    let send = |operation, rule: Vec<u8>| try_send_with(operation, rule).unwrap();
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
                // The file echoed back: a write the tenant stored (#4193).
                .respond_with(
                    wiremock::ResponseTemplate::new(status)
                        .set_body_string(format!(r#"{{"id":"{RULE_ID}"}}"#)),
                )
                .mount(&server),
        );
    };
    // The tenant does not hold the file: the put is a 404 and the create
    // posts the body, whose `id` is the uuid.
    answer("PUT", &at, 404);
    answer("POST", ENDPOINT, 201);
    send(Operation::Create, yara("HarfangLab YARA Loader"));
    // After the write, the Sigma rule of the same uuid is read (#4224); the tenant holds none.
    let sigma_at = format!("/api/data/threat_intelligence/SigmaRule/{RULE_ID}/");
    let leftover_read = || ("GET".to_owned(), sigma_at.clone(), serde_json::Value::Null);
    assert_eq!(
        received(),
        [
            ("PUT".to_owned(), at.clone(), body()),
            ("POST".to_owned(), ENDPOINT.to_owned(), body()),
            leftover_read(),
        ]
    );
    // The tenant holds it: one put, no post.
    answer("PUT", &at, 200);
    send(Operation::Update, yara("HarfangLab YARA Loader"));
    assert_eq!(
        received(),
        [("PUT".to_owned(), at.clone(), body()), leftover_read()]
    );
    // The delete asks for the address the put did.
    answer("DELETE", &at, 204);
    let deleted = send(Operation::Delete, Vec::new());
    assert!(!deleted.gone());
    assert_eq!(
        received(),
        [("DELETE".to_owned(), at.clone(), serde_json::Value::Null)]
    );
    // The vendor's own "no such rule" (a REST framework's `{"detail": ...}`)
    // means nothing was deleted: the delete is gone already, not a failure.
    runtime.block_on(
        wiremock::Mock::given(method("DELETE"))
            .and(path(at.as_str()))
            .respond_with(
                wiremock::ResponseTemplate::new(404).set_body_string(r#"{"detail":"Not found."}"#),
            )
            .mount(&server),
    );
    let absent = send(Operation::Delete, Vec::new());
    assert!(absent.gone());
    assert!(!absent.unchanged());
    assert_eq!(
        received(),
        [("DELETE".to_owned(), at.clone(), serde_json::Value::Null)]
    );
    // Any other 404 (a page, an empty answer) is the route's, not the rule's.
    for body in ["<html>no such page</html>", "", "{}"] {
        runtime.block_on(
            wiremock::Mock::given(method("DELETE"))
                .and(path(at.as_str()))
                .respond_with(wiremock::ResponseTemplate::new(404).set_body_string(body))
                .mount(&server),
        );
        assert!(
            try_send(Operation::Delete).is_err(),
            "a route 404 ({body:?}) is an error"
        );
        received();
    }
    assert_eq!(body()["id"], RULE_ID);
}

/// A tenant's answer to a write, from `tests/fixtures/harfanglab/answers/` (README there).
fn answer_fixture(name: &str) -> String {
    std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/harfanglab/answers")
            .join(name),
    )
    .unwrap()
}

/// What a deploy of `kind`'s rule (a create when `put` is 404, else an update) gives when the
/// tenant answers the `PUT` with `put` and the `POST` with `post`, each a status and a body;
/// and the requests the tenant received, by method.
fn deploy_answered(
    kind: &str,
    put: (u16, &str),
    post: (u16, &str),
) -> (Result<(), DeployError>, Vec<String>) {
    use wiremock::matchers::method;
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    for (verb, (status, body)) in [("PUT", put), ("POST", post)] {
        runtime.block_on(
            wiremock::Mock::given(method(verb))
                .respond_with(wiremock::ResponseTemplate::new(status).set_body_string(body))
                .mount(&server),
        );
    }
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
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let rule = if kind == "Sigma" {
        sigma("Mimikatz: sekurlsa", true)
    } else {
        yara("HarfangLab YARA Loader")
    };
    let operation = if put.0 == 404 {
        Operation::Create
    } else {
        Operation::Update
    };
    let request = DeployRequest::new(RULE_ID.to_owned(), operation, envelope(kind, &rule));
    let outcome = block_on(async { deployer.deploy(cx, &request).await })
        .unwrap()
        .map(|_| ());
    let methods = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| request.method.to_string())
        .collect();
    (outcome, methods)
}

const NOT_FOUND: (u16, &str) = (404, r#"{"detail": "Not found."}"#);

/// #4193: a create the tenant answers HTTP 200 with `status[0].status: false` is the rule's
/// failure (`tenant_refused`), never "deployed", with the entry the tenant wrote as its detail;
/// so is an update answered so. It used to pass as deployed, and the run exited 0.
#[test]
fn a_write_answered_200_with_a_false_status_is_refused() {
    let refusal = answer_fixture("refused.json");
    let entry = r#"{"status":false,"error":"Invalid rule: detection.condition is missing"}"#;
    for kind in ["Sigma", "YARA"] {
        let what = if kind == "Sigma" {
            "the Sigma rule"
        } else {
            "the YARA file"
        };
        for (put, post, sent) in [
            (NOT_FOUND, (200, refusal.as_str()), vec!["PUT", "POST"]),
            ((200, refusal.as_str()), NOT_FOUND, vec!["PUT"]),
        ] {
            let (outcome, methods) = deploy_answered(kind, put, post);
            assert_eq!(methods, sent, "{kind}");
            let error = outcome.unwrap_err();
            let (message, detail) = deploy_refusal(&error);
            assert_eq!(
                message,
                format!(
                    "HarfangLab tenant hl refused {what} (HTTP 200): its answer's status[0] is false"
                ),
                "{kind}"
            );
            assert_eq!(detail.as_deref(), Some(entry), "{kind}");
        }
    }
}

/// A write whose answer says stored (`status[0].status: true`, or the rule echoed back with
/// its `id`) is deployed, by `POST` (200 or 201) and by `PUT`.
#[test]
fn a_write_the_tenant_says_it_stored_is_deployed() {
    let stored = answer_fixture("stored.json");
    let echoed = answer_fixture("echoed.json");
    for kind in ["Sigma", "YARA"] {
        for body in [stored.as_str(), echoed.as_str()] {
            for status in [200, 201] {
                let (outcome, methods) = deploy_answered(kind, NOT_FOUND, (status, body));
                assert_eq!(
                    outcome.map_err(|e| e.to_string()),
                    Ok(()),
                    "{kind} {status} {body}"
                );
                // A YARA write is followed by the read of a Sigma rule it may have left (#4224).
                let read = if kind == "YARA" { &["GET"][..] } else { &[] };
                assert_eq!(methods, [&["PUT", "POST"][..], read].concat());
            }
            let (outcome, methods) = deploy_answered(kind, (200, body), NOT_FOUND);
            assert_eq!(outcome.map_err(|e| e.to_string()), Ok(()), "{kind} {body}");
            let read = if kind == "YARA" { &["GET"][..] } else { &[] };
            assert_eq!(methods, [&["PUT"][..], read].concat());
        }
        // Stored, but not by a status a write answers with: not deployed.
        let (outcome, _) = deploy_answered(kind, NOT_FOUND, (202, stored.as_str()));
        assert_eq!(
            deploy_refusal(&outcome.unwrap_err()).0,
            format!(
                "Could not create or update {} on HarfangLab tenant hl (HTTP 202)",
                if kind == "Sigma" {
                    "the Sigma rule"
                } else {
                    "the YARA file"
                }
            )
        );
    }
}

/// A `200` or `201` whose answer says nothing of the rule (no `status` list, no `id`) is never
/// deployed: the tenant did not say it stored it, and its answer is the detail.
#[test]
fn a_write_answered_without_a_status_or_the_rule_is_not_deployed() {
    for body in [
        "{}",
        r#"{"status": []}"#,
        r#"{"name": "R"}"#,
        "<html>ok</html>",
    ] {
        for status in [200, 201] {
            let (outcome, _) = deploy_answered("Sigma", NOT_FOUND, (status, body));
            let (message, detail) = deploy_refusal(&outcome.unwrap_err());
            assert_eq!(
                message,
                format!(
                    "HarfangLab tenant hl did not say it stored the Sigma rule (HTTP {status}): \
                     its answer has no status[0] entry"
                ),
                "{body}"
            );
            assert_eq!(detail.as_deref(), Some(body), "{body}");
        }
    }
}

/// A HarfangLab tenant served by *server*, and what a telemetry query *text* answers there.
fn telemetry_at(
    server: &wiremock::MockServer,
    text: &str,
) -> Result<opentide_connectors::connector::QueryOutcome, ConnectorError> {
    let env = opentide_connectors::Environment::from_pairs([TOKEN]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n",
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
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let registry = registry();
    let runner = registry.get("harfanglab").unwrap().query_runner().unwrap();
    let request = query(text, 10, DEFAULT_QUERY_TIMEOUT);
    block_on(async { runner.run(cx, &request).await }).unwrap()
}

/// A stand-in tenant whose every telemetry search answers *body*.
fn answering(runtime: &tokio::runtime::Runtime, body: &str) -> wiremock::MockServer {
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(wiremock::matchers::method("GET"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(body))
            .mount(&server),
    );
    server
}

/// #4216: a binary record has no event date, so a binary search reads its window on
/// `first_seen` and is ordered by it; every other source keeps `@event_create_date`.
#[test]
fn a_binary_search_reads_its_window_on_first_seen() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = answering(
        &runtime,
        r#"{"count":1,"results":[{"sha256":"ab"}],"filters":["sha256","first_seen__gte",
            "first_seen__lte","ordering","limit","offset"]}"#,
    );
    let outcome = telemetry_at(&server, "binary sha256=ab").unwrap();
    assert_eq!(outcome.rows.len(), 1);
    assert_eq!(outcome.warnings, Vec::<String>::new());
    telemetry_at(&server, "processes").unwrap();
    let received = runtime.block_on(server.received_requests()).unwrap();
    let queries: Vec<(&str, Vec<(String, String)>)> = received
        .iter()
        .map(|request| {
            (
                request.url.path(),
                request.url.query_pairs().into_owned().collect(),
            )
        })
        .collect();
    let pairs = |words: &[(&str, &str)]| -> Vec<(String, String)> {
        words
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect()
    };
    assert_eq!(
        queries,
        [
            (
                "/api/data/telemetry/Binary/",
                pairs(&[
                    ("sha256", "ab"),
                    ("first_seen__gte", "2026-10-26T08:00:00.000Z"),
                    ("first_seen__lte", "2026-10-27T08:00:00.250Z"),
                    ("ordering", "-first_seen"),
                    ("limit", "11"),
                    ("offset", "0"),
                ])
            ),
            (
                "/api/data/telemetry/Processes/",
                pairs(&[
                    ("@event_create_date__gte", "2026-10-26T08:00:00.000Z"),
                    ("@event_create_date__lte", "2026-10-27T08:00:00.250Z"),
                    ("ordering", "-@event_create_date"),
                    ("limit", "11"),
                    ("offset", "0"),
                ])
            ),
        ]
    );
}

/// #4216: HarfangLab ignores a filter it does not know and answers unfiltered rows, so a filter
/// the answer's `filters` lacks is refused by name; one it lists is applied; with no list, the
/// rows come with a warning naming every filter.
#[test]
fn a_filter_the_answer_does_not_list_is_refused_by_name() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let listed = answering(
        &runtime,
        r#"{"count":1,"results":[{"process_name":"a"}],"filters":["process_name","hostname"]}"#,
    );
    let error = telemetry_at(&listed, "processes process_name=a hostnam=b typo=c").unwrap_err();
    assert_eq!(
        refusal(&error),
        (
            "HarfangLab's processes telemetry on hl does not take the filters hostnam, typo: it \
             would answer rows the filter does not select"
                .to_owned(),
            Some("the filters it takes: process_name, hostname".to_owned())
        )
    );
    let one = telemetry_at(&listed, "processes typo=c").unwrap_err();
    assert_eq!(
        refusal(&one).0,
        "HarfangLab's processes telemetry on hl does not take the filter typo: it would answer \
         rows the filter does not select"
    );
    let applied = telemetry_at(&listed, "processes process_name=a hostname=b").unwrap();
    assert_eq!(applied.rows.len(), 1);
    assert_eq!(applied.warnings, Vec::<String>::new());

    let unlisted = answering(
        &runtime,
        r#"{"count":1,"results":[{"x":1}],"filters":"all"}"#,
    );
    let warned = telemetry_at(&unlisted, "dns requested_name=x").unwrap();
    assert_eq!(warned.rows.len(), 1);
    assert_eq!(
        warned.warnings,
        [
            "HarfangLab did not list the dns telemetry's filters on hl: requested_name could not \
             be confirmed, and HarfangLab answers rows unfiltered by a filter it does not know"
        ]
    );
    // No filter given: nothing to confirm.
    assert_eq!(
        telemetry_at(&unlisted, "dns").unwrap().warnings,
        Vec::<String>::new()
    );

    // A list of base names takes each lookup on them; a lookup on another field is refused.
    let bases = answering(
        &runtime,
        r#"{"results":[{"x":1}],"filters":["commandline","agent.hostname"]}"#,
    );
    let looked_up =
        telemetry_at(&bases, "network commandline__icontains=a agent.hostname=b").unwrap();
    assert_eq!(looked_up.warnings, Vec::<String>::new());
    assert_eq!(
        refusal(&telemetry_at(&bases, "network process_name__icontains=a").unwrap_err()).0,
        "HarfangLab's network telemetry on hl does not take the filter process_name__icontains: \
         it would answer rows the filter does not select"
    );

    // A list that names a field's lookups is authoritative for them: a misspelt lookup is
    // refused, not taken through its base name and answered unfiltered.
    let lookups = answering(
        &runtime,
        r#"{"results":[{"x":1}],"filters":["commandline","commandline__icontains"]}"#,
    );
    assert_eq!(
        telemetry_at(&lookups, "network commandline__icontains=a")
            .unwrap()
            .warnings,
        Vec::<String>::new()
    );
    assert_eq!(
        refusal(&telemetry_at(&lookups, "network commandline__icontain=a").unwrap_err()).0,
        "HarfangLab's network telemetry on hl does not take the filter commandline__icontain: \
         it would answer rows the filter does not select"
    );
}

/// #4216: a field given twice, or one the command's options set, is refused before any
/// request: keeping one value dropped the other.
#[test]
fn a_repeated_or_reserved_field_is_refused_before_any_request() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = answering(&runtime, r#"{"results":[]}"#);
    for (text, message) in [
        (
            "processes process_name=a process_name=b",
            "process_name is given twice: give each field once",
        ),
        (
            "eventlog limit=5",
            "limit is set from --since, --from, --to and --limit",
        ),
        (
            "binary first_seen__lte=x",
            "first_seen__lte is set from --since, --from, --to and --limit",
        ),
    ] {
        assert_eq!(
            refusal(&telemetry_at(&server, text).unwrap_err()),
            (message.to_owned(), None),
            "{text}"
        );
    }
    assert!(
        runtime
            .block_on(server.received_requests())
            .unwrap()
            .is_empty()
    );
}

/// A filter the runner sets itself, given to [`harfanglab::Client::telemetry`] directly, is
/// refused before any request, never dropped (#4216).
#[test]
fn a_reserved_filter_given_directly_is_refused_not_dropped() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = answering(&runtime, r#"{"results":[]}"#);
    let env = opentide_connectors::Environment::from_pairs([TOKEN]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n",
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
    let request = query("binary", 10, DEFAULT_QUERY_TIMEOUT);
    for (source, field) in [
        ("binary", "first_seen__gte"),
        ("binary", "limit"),
        ("processes", "@event_create_date__lte"),
        ("processes", "ordering"),
    ] {
        let filters = vec![(field.to_owned(), "x".to_owned())];
        let error = block_on(async { client.telemetry(source, &filters, &request).await })
            .unwrap()
            .unwrap_err();
        assert_eq!(
            refusal(&error),
            (
                format!("{field} is set from --since, --from, --to and --limit"),
                None
            ),
            "{source}"
        );
    }
    assert!(
        runtime
            .block_on(server.received_requests())
            .unwrap()
            .is_empty()
    );
}

/// A deploy of `kind`'s rule by *operation* on a tenant whose setup adds *sources* to its
/// `url` and `api_token`, whose writes are stored and whose `GET SigmaRule/{uuid}/` answers
/// *held* (a status and a body); the outcome and the requests received, as method and path.
fn deploy_beside_a_sigma_rule(
    kind: &str,
    operation: Operation,
    sources: &str,
    held: (u16, &str),
) -> (
    opentide_connectors::connector::DeployOutcome,
    Vec<(String, String)>,
) {
    let (outcome, requests) =
        deploy_written_beside_a_sigma_rule(kind, operation, sources, held, 200);
    (outcome.unwrap(), requests)
}

/// [`deploy_beside_a_sigma_rule`] on a tenant that answers its writes *written* (200 stores).
fn deploy_written_beside_a_sigma_rule(
    kind: &str,
    operation: Operation,
    sources: &str,
    held: (u16, &str),
    written: u16,
) -> (
    Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    >,
    Vec<(String, String)>,
) {
    use wiremock::matchers::{method, path};
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    let stored = answer_fixture("stored.json");
    for verb in ["PUT", "POST"] {
        runtime.block_on(
            wiremock::Mock::given(method(verb))
                .respond_with(
                    wiremock::ResponseTemplate::new(written).set_body_string(stored.clone()),
                )
                .mount(&server),
        );
    }
    runtime.block_on(
        wiremock::Mock::given(method("DELETE"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server),
    );
    runtime.block_on(
        wiremock::Mock::given(method("GET"))
            .and(path(format!(
                "/api/data/threat_intelligence/SigmaRule/{RULE_ID}/"
            )))
            .respond_with(wiremock::ResponseTemplate::new(held.0).set_body_string(held.1))
            .mount(&server),
    );
    let env = opentide_connectors::Environment::from_pairs([TOKEN]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n{sources}",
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
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let rule = match (kind, operation) {
        (_, Operation::Delete) => Vec::new(),
        ("Sigma", _) => sigma("Mimikatz: sekurlsa", true),
        _ => yara("HarfangLab YARA Loader"),
    };
    let request = DeployRequest::new(RULE_ID.to_owned(), operation, envelope(kind, &rule));
    let outcome = block_on(async { deployer.deploy(cx, &request).await }).unwrap();
    let requests = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| (request.method.to_string(), request.url.path().to_owned()))
        .collect();
    (outcome, requests)
}

/// The tenant's own Sigma source, and another.
const OWN: &str = "sigma_source_id = \"sigma-src\"\nyara_source_id = \"yara-src\"\n";

/// The Sigma rule a YARA rule's uuid also names, of the source `source` (none when `None`).
fn held_sigma(source: Option<&str>) -> String {
    match source {
        Some(source) => {
            format!(r#"{{"id":"{RULE_ID}","name":"Mimikatz: sekurlsa","source_id":"{source}"}}"#)
        }
        None => format!(r#"{{"id":"{RULE_ID}","name":"Mimikatz: sekurlsa"}}"#),
    }
}

/// #4224, harfanglab-1.0 1.20: a change of kind leaves the Sigma rule live. After a YARA
/// write, the Sigma rule of the same uuid in the tenant's own Sigma source is the warning
/// `harfanglab_rule_leftover`; of another source or none, an event of that name; any other
/// answer, nothing. The rule is deployed whatever the read says, and nothing is deleted.
#[test]
fn a_sigma_rule_a_yara_rule_left_is_a_warning_and_never_deleted() {
    let codes = |outcome: &opentide_connectors::connector::DeployOutcome| {
        (
            outcome
                .warnings
                .iter()
                .map(|w| (w.code.clone(), w.raised))
                .collect::<Vec<_>>(),
            outcome
                .events
                .iter()
                .map(|e| (e.name.clone(), e.fields.clone()))
                .collect::<Vec<_>>(),
        )
    };
    let warning = vec![("harfanglab_rule_leftover".to_owned(), true)];
    let event = vec![(
        "harfanglab_rule_leftover".to_owned(),
        vec![("sigma_rule".to_owned(), RULE_ID.to_owned())],
    )];
    let own = held_sigma(Some("sigma-src"));
    let yara_source = held_sigma(Some("yara-src"));
    let foreign = held_sigma(Some("another-src"));
    let unsourced = held_sigma(None);
    for (answer, expected) in [
        ((200, own.as_str()), (warning.clone(), vec![])),
        // The tenant's YARA source is not its Sigma source.
        ((200, yara_source.as_str()), (vec![], event.clone())),
        ((200, foreign.as_str()), (vec![], event.clone())),
        ((200, unsourced.as_str()), (vec![], event.clone())),
        ((404, r#"{"detail": "Not found."}"#), (vec![], vec![])),
        ((404, "<html>Not Found</html>"), (vec![], vec![])),
        ((500, "<html>Server Error</html>"), (vec![], vec![])),
        ((200, "<html>a page</html>"), (vec![], vec![])),
        ((200, "[]"), (vec![], vec![])),
    ] {
        for operation in [Operation::Create, Operation::Update, Operation::Disable] {
            let (outcome, requests) = deploy_beside_a_sigma_rule("YARA", operation, OWN, answer);
            assert_eq!(codes(&outcome), expected, "{answer:?} {operation:?}");
            assert_eq!(
                requests.last().unwrap(),
                &(
                    "GET".to_owned(),
                    format!("/api/data/threat_intelligence/SigmaRule/{RULE_ID}/")
                ),
                "{answer:?}"
            );
            assert!(
                requests.iter().all(|(verb, _)| verb != "DELETE"),
                "never deleted: {requests:?}"
            );
        }
    }
    // The warning names the tenant and the Sigma rule.
    let (outcome, _) =
        deploy_beside_a_sigma_rule("YARA", Operation::Update, OWN, (200, own.as_str()));
    let message = &outcome.warnings[0].message;
    assert!(message.contains("tenant hl"), "{message}");
    assert!(message.contains(RULE_ID), "{message}");
    assert!(message.contains("never deletes"), "{message}");
}

/// The deprecated `source_id` stands for the Sigma source where `sigma_source_id` is not set,
/// and never where it is.
#[test]
fn the_deprecated_source_id_is_the_sigma_source_only_without_its_own_key() {
    let legacy = held_sigma(Some("legacy-src"));
    let (alone, _) = deploy_beside_a_sigma_rule(
        "YARA",
        Operation::Update,
        "source_id = \"legacy-src\"\n",
        (200, legacy.as_str()),
    );
    assert_eq!(alone.warnings.len(), 1);
    assert!(alone.events.is_empty());
    let (beside, _) = deploy_beside_a_sigma_rule(
        "YARA",
        Operation::Update,
        "source_id = \"legacy-src\"\nsigma_source_id = \"sigma-src\"\n",
        (200, legacy.as_str()),
    );
    assert!(beside.warnings.is_empty());
    assert_eq!(beside.events.len(), 1);
}

/// A blank `sigma_source_id` is unset (#4258), so `source_id` beside it is the Sigma source; a
/// tenant that names no source holds no Sigma rule of its own, so any is another source's.
#[test]
fn a_blank_sigma_source_is_unset_and_no_source_owns_nothing() {
    let legacy = held_sigma(Some("legacy-src"));
    for blank in ["\"\"", "\"  \""] {
        let (outcome, _) = deploy_beside_a_sigma_rule(
            "YARA",
            Operation::Update,
            &format!("source_id = \"legacy-src\"\nsigma_source_id = {blank}\n"),
            (200, legacy.as_str()),
        );
        assert_eq!(outcome.warnings.len(), 1, "{blank}");
        assert_eq!(outcome.warnings[0].code, "harfanglab_rule_leftover");
    }
    let (outcome, _) =
        deploy_beside_a_sigma_rule("YARA", Operation::Update, "", (200, legacy.as_str()));
    assert!(outcome.warnings.is_empty());
    assert_eq!(
        outcome
            .events
            .iter()
            .map(|event| event.name.as_str())
            .collect::<Vec<_>>(),
        ["harfanglab_rule_leftover"]
    );
}

/// The read is sent once whatever the tenant answers, though the tenant's writes are retried
/// (`http_defaults`): a 503 or a 429 is the check skipped, never a second `GET`.
#[test]
fn the_sigma_rule_is_read_once_never_retried() {
    for status in [503, 429] {
        let (outcome, requests) =
            deploy_beside_a_sigma_rule("YARA", Operation::Update, OWN, (status, "busy"));
        assert!(outcome.warnings.is_empty(), "{status}");
        assert!(outcome.events.is_empty(), "{status}");
        assert_eq!(
            requests.iter().filter(|(verb, _)| verb == "GET").count(),
            1,
            "{status}: {requests:?}"
        );
    }
}

/// A YARA write the tenant refuses fails the rule and reads nothing after it.
#[test]
fn a_failed_yara_write_reads_no_sigma_rule() {
    let own = held_sigma(Some("sigma-src"));
    let (outcome, requests) = deploy_written_beside_a_sigma_rule(
        "YARA",
        Operation::Update,
        OWN,
        (200, own.as_str()),
        400,
    );
    assert!(outcome.is_err());
    assert!(
        requests.iter().all(|(verb, _)| verb != "GET"),
        "{requests:?}"
    );
}

/// A Sigma write, and a YARA delete, read nothing: only a YARA rule that stays is checked.
#[test]
fn only_a_yara_rule_that_stays_reads_the_sigma_rule() {
    let own = held_sigma(Some("sigma-src"));
    for (kind, operation) in [
        ("Sigma", Operation::Create),
        ("Sigma", Operation::Update),
        ("Sigma", Operation::Disable),
        ("YARA", Operation::Delete),
    ] {
        let (outcome, requests) =
            deploy_beside_a_sigma_rule(kind, operation, OWN, (200, own.as_str()));
        assert!(outcome.warnings.is_empty(), "{kind} {operation:?}");
        assert!(
            outcome
                .events
                .iter()
                .all(|e| e.name != "harfanglab_rule_leftover"),
            "{kind} {operation:?}"
        );
        assert!(
            requests.iter().all(|(verb, _)| verb != "GET"),
            "{kind} {operation:?}: {requests:?}"
        );
    }
}

/// The notes drift reads beside a verdict (drift 1.18): the YARA rule `kind`, expected
/// `expect`, beside a Sigma rule of its uuid answered `held` on the tenant [`OWN`] sets up;
/// and the requests the tenant received.
fn notes_beside(
    kind: &str,
    expect: opentide_connectors::connector::Expect,
    held: (u16, &str),
) -> (Vec<&'static str>, usize) {
    use wiremock::matchers::method;
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(method("GET"))
            .and(wiremock::matchers::path(format!(
                "/api/data/threat_intelligence/SigmaRule/{RULE_ID}/"
            )))
            .respond_with(wiremock::ResponseTemplate::new(held.0).set_body_string(held.1))
            .mount(&server),
    );
    let env = opentide_connectors::Environment::from_pairs([TOKEN]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n{OWN}",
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
    let auditor = registry.get("harfanglab").unwrap().auditor().unwrap();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let rule = if kind == "Sigma" {
        sigma("Mimikatz: sekurlsa", true)
    } else {
        yara("HarfangLab YARA Loader")
    };
    let request = opentide_connectors::connector::AuditRequest {
        rule_id: RULE_ID.to_owned(),
        expect,
        disabled: false,
        body: serde_json::from_slice(&envelope(kind, &rule)).unwrap(),
        compiled: None,
    };
    let notes = block_on(async { auditor.notes(cx, &request).await }).unwrap();
    let requests = runtime.block_on(server.received_requests()).unwrap().len();
    (notes, requests)
}

/// Drift notes `harfanglab_rule_leftover` exactly where deploy warns: a YARA rule expected on
/// the tenant beside a Sigma rule of its uuid in the tenant's own Sigma source. Another
/// source, any other answer, a Sigma rule or a rule expected gone note nothing, and only a
/// YARA rule expected on the tenant reads.
#[test]
fn drift_notes_a_sigma_rule_left_where_deploy_warns() {
    use opentide_connectors::connector::Expect;
    let own = held_sigma(Some("sigma-src"));
    let foreign = held_sigma(Some("another-src"));
    assert_eq!(
        notes_beside("YARA", Expect::Present, (200, own.as_str())),
        (vec!["harfanglab_rule_leftover"], 1)
    );
    for held in [
        (200, foreign.as_str()),
        (404, r#"{"detail": "Not found."}"#),
        (500, "<html>Server Error</html>"),
    ] {
        assert_eq!(
            notes_beside("YARA", Expect::Present, held),
            (vec![], 1),
            "{held:?}"
        );
    }
    assert_eq!(
        notes_beside("YARA", Expect::Absent, (200, own.as_str())),
        (vec![], 0)
    );
    assert_eq!(
        notes_beside("Sigma", Expect::Present, (200, own.as_str())),
        (vec![], 0)
    );
}
