//! `opentide doctor --live`'s connectivity probes (#1658) of Splunk,
//! SentinelOne, CrowdStrike and HarfangLab, against stand-ins only: a
//! hand-written cassette replayed by the replaying proxy for the platforms
//! whose host is fixed (Splunk's `https://<url>:<port>`, CrowdStrike's
//! cloud), a wiremock server on the loopback for the others. A refused
//! connection is a loopback port nothing listens on. No real tenant is
//! contacted.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::time::Duration;

use opentide_cassette::cassette::{Request, Response};
use opentide_cassette::{Body, Cassette, Interaction};
use opentide_connectors::connector::{DeployError, TenantContext};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::runtime::block_on;
use opentide_connectors::{
    Environment, HttpClient, HttpSettings, Platform, Registry, Tenant, crowdstrike, harfanglab,
    sentinel_one, splunk,
};
use support::Replayed;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{header, method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

const TOKEN: &str = "stand-in-token-0123456789";

/// The probe of *platform* on the context *cx*, through the registry as
/// `opentide doctor --live` reaches it.
async fn probe(platform: &str, cx: TenantContext<'_>) -> Result<(), DeployError> {
    let registry = opentide_connectors::builtin();
    let platform: &dyn Platform = registry.get(platform).unwrap();
    platform.prober().unwrap().probe(cx).await
}

fn code(result: Result<(), DeployError>) -> &'static str {
    result.unwrap_err().failure.code
}

fn request(method: &str, url: &str, headers: &[(&str, &str)], body: &str) -> Request {
    Request {
        method: method.to_owned(),
        url: url.to_owned(),
        headers: headers
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
            .collect(),
        body: Body::Text(body.to_owned()),
    }
}

fn answer(status: u16, content_type: &str, body: &str) -> Response {
    Response {
        status,
        headers: vec![("content-type".to_owned(), content_type.to_owned())],
        body: Body::Text(body.to_owned()),
    }
}

/// A tenant of *platform* and its client, on the environment *env*.
fn tenant(
    platform: &str,
    setup: &str,
    env: &Environment,
    proxy: Option<&str>,
) -> (Tenant, HttpClient) {
    let setup: opentide_core::json::Object = toml::from_str(setup).unwrap();
    let tenant = Tenant::from_setup(
        platform,
        "lab",
        &setup,
        env,
        Resolve::Required,
        &opentide_connectors::http_settings(platform, Duration::from_secs(120)),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, env, proxy).unwrap();
    (tenant, http)
}

fn cx<'a>(
    tenant: &'a Tenant,
    http: &'a HttpClient,
    cancel: &'a CancellationToken,
) -> TenantContext<'a> {
    TenantContext {
        tenant,
        http,
        cancel,
    }
}

// ---- HarfangLab: a token, one read of the Sigma rules ----

const HARFANGLAB: &str = r#"
url = "URL"
api_token = "$HARFANGLAB_API_TOKEN"
"#;

fn harfanglab_at(url: &str) -> (Tenant, HttpClient) {
    let env = Environment::from_pairs([("HARFANGLAB_API_TOKEN", TOKEN)]);
    tenant(
        harfanglab::PLATFORM,
        &HARFANGLAB.replace("URL", url),
        &env,
        None,
    )
}

const SIGMA_RULES: &str = "/api/data/threat_intelligence/SigmaRule/";
const YARA_FILES: &str = "/api/data/threat_intelligence/YaraFile/";

/// A read of one rule at *endpoint* answering *status*, expected *times*.
async fn read(server: &MockServer, endpoint: &str, status: u16, times: u64) {
    Mock::given(method("GET"))
        .and(path(endpoint))
        .and(query_param("limit", "1"))
        .and(header("authorization", format!("Token {TOKEN}").as_str()))
        .respond_with(ResponseTemplate::new(status).set_body_string("{\"results\": []}"))
        .expect(times)
        .mount(server)
        .await;
}

async fn sigma(server: &MockServer, status: u16) {
    read(server, SIGMA_RULES, status, 1).await;
}

/// #4217: the probe reads one Sigma rule; the YARA files are the setup check's, so a token
/// that reads the Sigma rules is reached, and nothing is written.
#[tokio::test]
async fn harfanglab_answering_the_read_is_reached() {
    let server = MockServer::start().await;
    sigma(&server, 200).await;
    read(&server, YARA_FILES, 200, 0).await;
    let (tenant, http) = harfanglab_at(&server.uri());
    let cancel = CancellationToken::new();
    probe(harfanglab::PLATFORM, cx(&tenant, &http, &cancel))
        .await
        .unwrap();
    let seen = server.received_requests().await.unwrap();
    let sent: Vec<(&str, &str)> = seen
        .iter()
        .map(|request| (request.method.as_str(), request.url.path()))
        .collect();
    assert_eq!(sent, [("GET", SIGMA_RULES)]);
}

#[tokio::test]
async fn harfanglab_refusing_the_token_is_authentication_failed() {
    for status in [401, 403] {
        let server = MockServer::start().await;
        sigma(&server, status).await;
        read(&server, YARA_FILES, 200, 0).await;
        let (tenant, http) = harfanglab_at(&server.uri());
        let cancel = CancellationToken::new();
        let failed = probe(harfanglab::PLATFORM, cx(&tenant, &http, &cancel)).await;
        let failed = failed.unwrap_err();
        assert_eq!(failed.failure.code, "authentication_failed", "{status}");
        // The message names the tenant and never the token.
        assert!(failed.to_string().contains("'lab'"), "{failed}");
        assert!(
            failed.to_string().contains("reading the Sigma rules"),
            "{failed}"
        );
        assert!(!failed.to_string().contains(TOKEN), "{failed}");
    }
}

#[tokio::test]
async fn harfanglab_answering_a_server_error_is_refused() {
    let server = MockServer::start().await;
    sigma(&server, 500).await;
    let (tenant, http) = harfanglab_at(&server.uri());
    let cancel = CancellationToken::new();
    assert_eq!(
        code(probe(harfanglab::PLATFORM, cx(&tenant, &http, &cancel)).await),
        "tenant_refused"
    );
}

/// An `OPTIONS` of *endpoint* answering *status* with *body*.
async fn options(server: &MockServer, endpoint: &str, status: u16, body: &str) {
    Mock::given(method("OPTIONS"))
        .and(path(endpoint))
        .and(header("authorization", format!("Token {TOKEN}").as_str()))
        .respond_with(ResponseTemplate::new(status).set_body_string(body))
        .expect(1)
        .mount(server)
        .await;
}

/// What `doctor --live`'s setup check of the tenant at *uri* answers: the audit after a probe.
async fn audited(uri: &str) -> Result<Vec<(String, bool, String)>, String> {
    audited_with(uri, "").await
}

/// [`audited`] with the setup lines *sources* added to the tenant's (its source keys, #4217).
async fn audited_with(uri: &str, sources: &str) -> Result<Vec<(String, bool, String)>, String> {
    let env = Environment::from_pairs([("HARFANGLAB_API_TOKEN", TOKEN)]);
    let (tenant, http) = tenant(
        harfanglab::PLATFORM,
        &format!("{}{sources}\n", HARFANGLAB.replace("URL", uri)),
        &env,
        None,
    );
    let cancel = CancellationToken::new();
    let registry = opentide_connectors::builtin();
    let platform: &dyn Platform = registry.get(harfanglab::PLATFORM).unwrap();
    platform
        .prober()
        .unwrap()
        .audit(cx(&tenant, &http, &cancel), &[])
        .await
        .map(|found| {
            found
                .unwrap()
                .into_iter()
                .map(|found| (found.code.to_owned(), found.error, found.message))
                .collect()
        })
        .map_err(|failed| format!("{}: {failed}", failed.failure.code))
}

/// What `doctor --live`'s `tenant_setup` finds on the tenant at *uri*.
async fn audit_at(uri: &str) -> Vec<(String, bool, String)> {
    audited(uri).await.unwrap()
}

const WRITABLE: &str = r#"{"name":"Rule List","actions":{"POST":{"name":{}}}}"#;

fn unconfirmed(rules: &str, why: &str) -> (String, bool, String) {
    (
        "harfanglab_write_unconfirmed".to_owned(),
        false,
        format!("the API token's permission to write {rules} is not confirmed: {why}"),
    )
}

/// #4217: the token's write permission is read from each endpoint's `OPTIONS` answer, never by
/// a write: a `POST` action confirms it; a `2xx` without one, or another status than a server
/// error or `401`, is a warning named by what the tenant answered.
#[tokio::test]
async fn harfanglab_write_permission_is_read_from_the_options_answer() {
    let server = MockServer::start().await;
    read(&server, YARA_FILES, 200, 1).await;
    options(&server, SIGMA_RULES, 200, WRITABLE).await;
    options(&server, YARA_FILES, 200, WRITABLE).await;
    assert_eq!(audit_at(&server.uri()).await, Vec::new());

    let server = MockServer::start().await;
    read(&server, YARA_FILES, 200, 1).await;
    options(&server, SIGMA_RULES, 200, WRITABLE).await;
    options(&server, YARA_FILES, 200, r#"{"name":"Yara File List"}"#).await;
    assert_eq!(
        audit_at(&server.uri()).await,
        [unconfirmed(
            "YARA files",
            "the tenant's OPTIONS answer (HTTP 200) lists no POST action"
        )]
    );

    let server = MockServer::start().await;
    read(&server, YARA_FILES, 200, 1).await;
    options(&server, SIGMA_RULES, 405, "").await;
    options(&server, YARA_FILES, 403, WRITABLE).await;
    assert_eq!(
        audit_at(&server.uri()).await,
        [
            unconfirmed("Sigma rules", "OPTIONS answered HTTP 405"),
            unconfirmed("YARA files", "OPTIONS answered HTTP 403")
        ]
    );
    // Only reads were sent: the check changes nothing on the tenant.
    let seen = server.received_requests().await.unwrap();
    assert!(
        seen.iter()
            .all(|request| matches!(request.method.as_str(), "OPTIONS" | "GET")),
        "{seen:?}"
    );
}

/// #4217: a server error or a refused token on `OPTIONS` is no permission problem: the setup
/// check fails, naming what the tenant answered, and suggests no permission.
#[tokio::test]
async fn harfanglab_options_answering_a_server_error_or_401_fails_the_check() {
    for (status, code) in [(500, "tenant_refused"), (401, "authentication_failed")] {
        let server = MockServer::start().await;
        read(&server, YARA_FILES, 200, 1).await;
        Mock::given(method("OPTIONS"))
            .and(path(SIGMA_RULES))
            .respond_with(ResponseTemplate::new(status).set_body_string("{}"))
            .mount(&server)
            .await;
        let failed = audited(&server.uri()).await.unwrap_err();
        assert!(
            failed.starts_with(&format!("{code}: ")),
            "{status}: {failed}"
        );
        assert!(failed.contains(&status.to_string()), "{failed}");
        assert!(!failed.contains("POST"), "{failed}");
    }
}

/// #4217: a token that may not read the YARA files is a warning, not a failure, since a
/// workspace may deploy Sigma rules alone; its write permission on them is then not read.
/// Another error status on the read fails the check.
#[tokio::test]
async fn harfanglab_unreadable_yara_files_are_a_warning() {
    for status in [401, 403] {
        let server = MockServer::start().await;
        options(&server, SIGMA_RULES, 200, WRITABLE).await;
        read(&server, YARA_FILES, status, 1).await;
        Mock::given(method("OPTIONS"))
            .and(path(YARA_FILES))
            .respond_with(ResponseTemplate::new(200).set_body_string(WRITABLE))
            .expect(0)
            .mount(&server)
            .await;
        assert_eq!(
            audit_at(&server.uri()).await,
            [(
                "harfanglab_yara_unreadable".to_owned(),
                false,
                format!(
                    "the API token may not read YARA files (HTTP {status}): a deploy of YARA \
                     rules with it would be refused"
                )
            )]
        );
    }
    // The read is sent first: refused, the Sigma rules' warning is kept beside it.
    let server = MockServer::start().await;
    options(&server, SIGMA_RULES, 405, "").await;
    read(&server, YARA_FILES, 403, 1).await;
    let found = audit_at(&server.uri()).await;
    assert_eq!(
        found
            .iter()
            .map(|(code, _, _)| code.as_str())
            .collect::<Vec<_>>(),
        ["harfanglab_write_unconfirmed", "harfanglab_yara_unreadable"]
    );
    let seen = server.received_requests().await.unwrap();
    assert_eq!(
        seen.iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect::<Vec<_>>(),
        [
            format!("GET {YARA_FILES}"),
            format!("OPTIONS {SIGMA_RULES}")
        ]
    );
    for status in [404, 429] {
        let server = MockServer::start().await;
        // A `429` is sent again by the transport: no count is expected.
        Mock::given(method("GET"))
            .and(path(YARA_FILES))
            .respond_with(ResponseTemplate::new(status).set_body_string("{}"))
            .mount(&server)
            .await;
        let failed = audited(&server.uri()).await.unwrap_err();
        assert!(failed.starts_with("tenant_refused: "), "{status}: {failed}");
        assert!(failed.contains("reading the YARA files"), "{failed}");
    }
}

/// #4217: a `429` on `OPTIONS`, once the transport's retries are spent, is the warning, worded
/// by the status, never a failure.
#[tokio::test]
async fn harfanglab_options_answering_429_is_a_warning() {
    let server = MockServer::start().await;
    read(&server, YARA_FILES, 200, 1).await;
    // The transport sends a `429` again: no count is expected.
    Mock::given(method("OPTIONS"))
        .and(path(SIGMA_RULES))
        .respond_with(ResponseTemplate::new(429))
        .mount(&server)
        .await;
    options(&server, YARA_FILES, 200, WRITABLE).await;
    assert_eq!(
        audit_at(&server.uri()).await,
        [unconfirmed("Sigma rules", "OPTIONS answered HTTP 429")]
    );
}

const SIGMA_SOURCES: &str = "/api/data/threat_intelligence/SigmaSource/";
const YARA_SOURCES: &str = "/api/data/threat_intelligence/YaraSource/";
const NO_SOURCE: &str = r#"{"detail": "No SigmaSource matches the given query."}"#;

/// A tenant whose token may read and write both kinds: the access reads answer as allowed.
async fn allowed(server: &MockServer) {
    read(server, YARA_FILES, 200, 1).await;
    options(server, SIGMA_RULES, 200, WRITABLE).await;
    options(server, YARA_FILES, 200, WRITABLE).await;
}

/// A read of the source *id* at *endpoint*, answering *status* with *body* of *content_type*.
async fn source(
    server: &MockServer,
    endpoint: &str,
    id: &str,
    status: u16,
    content_type: &str,
    body: &str,
) {
    Mock::given(method("GET"))
        .and(path(format!("{endpoint}{id}/")))
        .and(header("authorization", format!("Token {TOKEN}").as_str()))
        .respond_with(
            ResponseTemplate::new(status)
                .insert_header("content-type", content_type)
                .set_body_string(body),
        )
        .mount(server)
        .await;
}

/// The paths of the reads of a source the server at *server* received, in order.
async fn source_reads(server: &MockServer) -> Vec<String> {
    server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .filter(|request| request.url.path().contains("Source/"))
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

const JSON: &str = "application/json";

/// #4217 (platform-harfanglab 1.33): each source the tenant setup names is read at its kind's
/// endpoint, `SigmaSource/{id}/` or `YaraSource/{id}/`; a JSON object answered `200` passes.
/// A tenant that names no source sends no read of one.
#[tokio::test]
async fn harfanglab_sources_the_setup_names_are_read_at_their_kind() {
    let server = MockServer::start().await;
    allowed(&server).await;
    source(&server, SIGMA_SOURCES, "s-1", 200, JSON, r#"{"id":"s-1"}"#).await;
    source(&server, YARA_SOURCES, "y-1", 200, JSON, r#"{"id":"y-1"}"#).await;
    let found = audited_with(
        &server.uri(),
        "sigma_source_id = \"s-1\"\nyara_source_id = \"y-1\"",
    )
    .await
    .unwrap();
    assert_eq!(found, Vec::new());
    assert_eq!(
        source_reads(&server).await,
        [
            format!("GET {SIGMA_SOURCES}s-1/"),
            format!("GET {YARA_SOURCES}y-1/")
        ]
    );

    let server = MockServer::start().await;
    allowed(&server).await;
    assert_eq!(audit_at(&server.uri()).await, Vec::new());
    assert_eq!(source_reads(&server).await, Vec::<String>::new());
}

/// #4217: a JSON `404` with a `detail` is a missing source, an error at the key that named it.
/// The tenant answers so for a source of the other kind too, so the id is read at the other
/// endpoint: found there, the finding names it and the key to set it as.
#[tokio::test]
async fn harfanglab_a_missing_source_is_an_error_naming_one_of_the_other_kind() {
    let server = MockServer::start().await;
    allowed(&server).await;
    source(&server, SIGMA_SOURCES, "s-1", 404, JSON, NO_SOURCE).await;
    source(&server, YARA_SOURCES, "s-1", 404, JSON, NO_SOURCE).await;
    source(&server, YARA_SOURCES, "y-1", 404, JSON, NO_SOURCE).await;
    source(&server, SIGMA_SOURCES, "y-1", 200, JSON, r#"{"id":"y-1"}"#).await;
    let found = audited_with(
        &server.uri(),
        "sigma_source_id = \"s-1\"\nyara_source_id = \"y-1\"",
    )
    .await
    .unwrap();
    assert_eq!(
        found,
        [
            (
                "harfanglab_source_missing".to_owned(),
                true,
                "sigma_source_id = \"s-1\" names no Sigma source on the tenant: a deploy of \
                 Sigma rules to it would be refused"
                    .to_owned()
            ),
            (
                "harfanglab_source_missing".to_owned(),
                true,
                "yara_source_id = \"y-1\" names no YARA source on the tenant: a deploy of YARA \
                 files to it would be refused; it is a Sigma source, which sigma_source_id names"
                    .to_owned()
            ),
        ]
    );
    assert_eq!(
        source_reads(&server).await,
        [
            format!("GET {SIGMA_SOURCES}s-1/"),
            format!("GET {YARA_SOURCES}s-1/"),
            format!("GET {YARA_SOURCES}y-1/"),
            format!("GET {SIGMA_SOURCES}y-1/"),
        ]
    );
}

/// #4217: an answer that neither shows the source nor says it is missing leaves it unchecked,
/// a warning naming the status, never a pass: a refusal (a read-only token's is unrecorded), a
/// `404` that is not JSON (a route the tenant does not serve), a JSON `404` with no `detail`,
/// a `200` that is no object, a server error.
#[tokio::test]
async fn harfanglab_a_source_neither_shown_nor_missing_is_unchecked() {
    for (status, content_type, body) in [
        (
            403,
            JSON,
            r#"{"detail":"You do not have permission to perform this action."}"#,
        ),
        (401, JSON, r#"{"detail":"Invalid token."}"#),
        (404, "text/html", "<html><body>Not Found</body></html>"),
        (404, JSON, "{}"),
        (200, JSON, "[]"),
        (500, "text/html", "<html>Server Error</html>"),
    ] {
        let server = MockServer::start().await;
        allowed(&server).await;
        source(&server, SIGMA_SOURCES, "s-1", status, content_type, body).await;
        let found = audited_with(&server.uri(), "sigma_source_id = \"s-1\"")
            .await
            .unwrap();
        assert_eq!(
            found,
            [(
                "harfanglab_source_unchecked".to_owned(),
                false,
                format!(
                    "the Sigma source sigma_source_id = \"s-1\" could not be checked: reading it \
                     answered HTTP {status}"
                )
            )],
            "{status} {body}"
        );
        // An unchecked source is not read at the other endpoint.
        assert_eq!(
            source_reads(&server).await,
            [format!("GET {SIGMA_SOURCES}s-1/")]
        );
    }
}

/// #4217: the deprecated `source_id` stands for a kind with no key of its own, read at that
/// kind's endpoint and named in the finding; a blank key of its own is unset. A YARA source is
/// not read when the token may not read YARA files.
#[tokio::test]
async fn harfanglab_the_deprecated_source_id_is_read_for_each_kind_without_its_own_key() {
    let server = MockServer::start().await;
    allowed(&server).await;
    source(
        &server,
        SIGMA_SOURCES,
        "both",
        200,
        JSON,
        r#"{"id":"both"}"#,
    )
    .await;
    source(&server, YARA_SOURCES, "both", 404, JSON, NO_SOURCE).await;
    let found = audited_with(
        &server.uri(),
        "sigma_source_id = \"  \"\nsource_id = \"both\"",
    )
    .await
    .unwrap();
    // A shared `source_id` that is a source of the other kind is a warning: a workspace of
    // Sigma rules alone deploys with it.
    assert_eq!(
        found,
        [(
            "harfanglab_source_missing".to_owned(),
            false,
            "source_id = \"both\" names no YARA source on the tenant: a deploy of YARA files to \
             it would be refused; it is a Sigma source, which sigma_source_id names; set \
             yara_source_id for YARA files"
                .to_owned()
        )]
    );

    // A `source_id` that is no source of either kind stays an error, for each kind.
    let server = MockServer::start().await;
    allowed(&server).await;
    source(&server, SIGMA_SOURCES, "gone", 404, JSON, NO_SOURCE).await;
    source(&server, YARA_SOURCES, "gone", 404, JSON, NO_SOURCE).await;
    let found = audited_with(&server.uri(), "source_id = \"gone\"")
        .await
        .unwrap();
    assert_eq!(
        found
            .iter()
            .map(|(code, error, _)| (code.as_str(), *error))
            .collect::<Vec<_>>(),
        [
            ("harfanglab_source_missing", true),
            ("harfanglab_source_missing", true)
        ]
    );

    let server = MockServer::start().await;
    options(&server, SIGMA_RULES, 200, WRITABLE).await;
    read(&server, YARA_FILES, 403, 1).await;
    source(&server, SIGMA_SOURCES, "s-1", 200, JSON, r#"{"id":"s-1"}"#).await;
    let found = audited_with(
        &server.uri(),
        "sigma_source_id = \"s-1\"\nyara_source_id = \"y-1\"",
    )
    .await
    .unwrap();
    assert_eq!(
        found
            .iter()
            .map(|(code, _, _)| code.as_str())
            .collect::<Vec<_>>(),
        ["harfanglab_yara_unreadable"]
    );
    assert_eq!(
        source_reads(&server).await,
        [format!("GET {SIGMA_SOURCES}s-1/")]
    );
}

#[tokio::test]
async fn harfanglab_that_does_not_answer_in_time_is_a_timeout() {
    let server = MockServer::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(200).set_delay(Duration::from_secs(30)))
        .mount(&server)
        .await;
    let env = Environment::from_pairs([("HARFANGLAB_API_TOKEN", TOKEN)]);
    let setup: opentide_core::json::Object =
        toml::from_str(&HARFANGLAB.replace("URL", &server.uri())).unwrap();
    let settings = HttpSettings {
        timeout: Duration::from_secs(1),
        ..opentide_connectors::http_settings(harfanglab::PLATFORM, Duration::from_secs(1))
    };
    let tenant = Tenant::from_setup(
        harfanglab::PLATFORM,
        "lab",
        &setup,
        &env,
        Resolve::Required,
        &settings,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    assert_eq!(
        code(probe(harfanglab::PLATFORM, cx(&tenant, &http, &cancel)).await),
        "tenant_timeout"
    );
}

#[tokio::test]
async fn a_tenant_nothing_listens_for_is_unreachable() {
    for (platform, setup) in [
        (
            harfanglab::PLATFORM,
            HARFANGLAB.replace("URL", "http://127.0.0.1:1"),
        ),
        (
            sentinel_one::PLATFORM,
            SENTINEL_ONE.replace("URL", "http://127.0.0.1:1"),
        ),
        // Splunk's address is always https://<url>:<port>.
        (splunk::PLATFORM, SPLUNK_LOOPBACK.to_owned()),
    ] {
        let env = Environment::from_pairs([
            ("HARFANGLAB_API_TOKEN", TOKEN),
            ("SENTINEL_ONE_API_TOKEN", TOKEN),
            ("SPLUNK_TOKEN", TOKEN),
        ]);
        let (tenant, http) = tenant(platform, &setup, &env, None);
        let cancel = CancellationToken::new();
        assert_eq!(
            code(probe(platform, cx(&tenant, &http, &cancel)).await),
            "tenant_unreachable",
            "{platform}"
        );
    }
}

#[tokio::test]
async fn a_credential_that_is_not_set_is_credential_unset_before_any_request() {
    let server = MockServer::start().await;
    let env = Environment::default();
    let setup: opentide_core::json::Object =
        toml::from_str(&HARFANGLAB.replace("URL", &server.uri())).unwrap();
    // `Resolve::Counting` leaves an unset variable for the connector to name.
    let tenant = Tenant::from_setup(
        harfanglab::PLATFORM,
        "lab",
        &setup,
        &env,
        Resolve::Counting,
        &HttpSettings::default(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    assert_eq!(
        code(probe(harfanglab::PLATFORM, cx(&tenant, &http, &cancel)).await),
        "credential_unset"
    );
    assert!(server.received_requests().await.unwrap().is_empty());
}

// ---- SentinelOne: an API token, one read of the STAR rules ----

const SENTINEL_ONE: &str = r#"
url = "URL"
api_token = "$SENTINEL_ONE_API_TOKEN"
account_id = "1234567890"
"#;

async fn star_rules(server: &MockServer, status: u16) {
    Mock::given(method("GET"))
        .and(path("/web/api/v2.1/cloud-detection/rules"))
        .and(query_param("limit", "1"))
        .and(query_param("accountIds", "1234567890"))
        .and(header(
            "authorization",
            format!("ApiToken {TOKEN}").as_str(),
        ))
        .respond_with(ResponseTemplate::new(status).set_body_string("{\"data\": []}"))
        .expect(1)
        .mount(server)
        .await;
}

#[tokio::test]
async fn sentinel_one_answering_the_read_is_reached() {
    let server = MockServer::start().await;
    star_rules(&server, 200).await;
    let env = Environment::from_pairs([("SENTINEL_ONE_API_TOKEN", TOKEN)]);
    let (tenant, http) = tenant(
        sentinel_one::PLATFORM,
        &SENTINEL_ONE.replace("URL", &server.uri()),
        &env,
        None,
    );
    let cancel = CancellationToken::new();
    probe(sentinel_one::PLATFORM, cx(&tenant, &http, &cancel))
        .await
        .unwrap();
    assert_eq!(server.received_requests().await.unwrap().len(), 1);
}

#[tokio::test]
async fn sentinel_one_refusing_the_token_is_authentication_failed() {
    let server = MockServer::start().await;
    star_rules(&server, 401).await;
    let env = Environment::from_pairs([("SENTINEL_ONE_API_TOKEN", TOKEN)]);
    let (tenant, http) = tenant(
        sentinel_one::PLATFORM,
        &SENTINEL_ONE.replace("URL", &server.uri()),
        &env,
        None,
    );
    let cancel = CancellationToken::new();
    let failed = probe(sentinel_one::PLATFORM, cx(&tenant, &http, &cancel)).await;
    let failed = failed.unwrap_err();
    assert_eq!(failed.failure.code, "authentication_failed");
    assert!(!failed.to_string().contains(TOKEN), "{failed}");
}

// ---- Splunk: a token, one read of server/info on https://<url>:<port> ----

const SPLUNK: &str = r#"
ssl = true
url = "splunk.invalid"
port = 8089
app = "search"
token = "$SPLUNK_TOKEN"
"#;

/// A tenant on the loopback's closed port 1: https://127.0.0.1:1.
const SPLUNK_LOOPBACK: &str = r#"
ssl = false
url = "127.0.0.1"
port = 1
token = "$SPLUNK_TOKEN"
"#;

fn splunk_replay(status: u16) -> Replayed {
    let info = request(
        "GET",
        "https://splunk.invalid:8089/services/server/info",
        &[("authorization", "Splunk REDACTED")],
        "",
    );
    let cassette = Cassette::new(
        "probe",
        vec![],
        vec![Interaction {
            request: info,
            response: answer(
                status,
                "text/xml",
                "<feed xmlns=\"http://www.w3.org/2005/Atom\"/>",
            ),
        }],
    );
    Replayed::start_with(
        cassette,
        splunk::PLATFORM,
        SPLUNK,
        "SPLUNK_TOKEN",
        &splunk::http_settings(Duration::from_secs(120)),
    )
}

#[test]
fn splunk_answering_server_info_is_reached() {
    let replayed = splunk_replay(200);
    block_on(probe(splunk::PLATFORM, replayed.cx()))
        .unwrap()
        .unwrap();
    assert!(replayed.verify().is_empty(), "{:?}", replayed.verify());
    assert_eq!(replayed.proxy.requests().len(), 1);
}

#[test]
fn splunk_refusing_the_token_is_authentication_failed() {
    let replayed = splunk_replay(401);
    let failed = block_on(probe(splunk::PLATFORM, replayed.cx())).unwrap();
    assert_eq!(code(failed), "authentication_failed");
}

// ---- CrowdStrike: the OAuth2 token first, then one read ----

const CROWDSTRIKE: &str = r#"
ssl = true
api = "EU-1"
client_id = "opentide-client"
client_secret = "$CROWDSTRIKE_CLIENT_SECRET"
"#;

const API: &str = "https://api.eu-1.crowdstrike.com";

fn token_call(status: u16) -> Interaction {
    Interaction {
        request: request(
            "POST",
            &format!("{API}/oauth2/token"),
            &[("content-type", "application/x-www-form-urlencoded")],
            "client_id=opentide-client&client_secret=REDACTED",
        ),
        response: answer(
            status,
            "application/json",
            r#"{"access_token": "REDACTED", "token_type": "REDACTED", "expires_in": 1799}"#,
        ),
    }
}

fn rules_call(status: u16) -> Interaction {
    Interaction {
        request: request(
            "GET",
            &format!("{API}/correlation-rules/queries/rules/v1?limit=1"),
            &[
                ("accept", "application/json"),
                ("authorization", "Bearer REDACTED"),
                ("content-type", "application/json"),
            ],
            "",
        ),
        response: answer(status, "application/json", r#"{"resources": []}"#),
    }
}

fn crowdstrike_replay(interactions: Vec<Interaction>) -> Replayed {
    Replayed::start_with(
        Cassette::new("probe", vec![], interactions),
        crowdstrike::PLATFORM,
        CROWDSTRIKE,
        "CROWDSTRIKE_CLIENT_SECRET",
        &crowdstrike::http_defaults(),
    )
}

fn methods(replayed: &Replayed) -> Vec<String> {
    replayed
        .proxy
        .requests()
        .into_iter()
        .map(|sent| {
            format!(
                "{} {}",
                sent.method,
                sent.url.rsplit('/').next().unwrap_or("")
            )
        })
        .collect()
}

#[test]
fn crowdstrike_signs_in_first_and_then_reads() {
    let replayed = crowdstrike_replay(vec![token_call(201), rules_call(200)]);
    block_on(probe(crowdstrike::PLATFORM, replayed.cx()))
        .unwrap()
        .unwrap();
    assert!(replayed.verify().is_empty(), "{:?}", replayed.verify());
    assert_eq!(methods(&replayed), ["POST token", "GET v1?limit=1"]);
}

#[test]
fn crowdstrike_whose_token_endpoint_refuses_the_client_is_authentication_failed() {
    let replayed = crowdstrike_replay(vec![token_call(401)]);
    let failed = block_on(probe(crowdstrike::PLATFORM, replayed.cx())).unwrap();
    assert_eq!(code(failed), "authentication_failed");
    // The read was never sent without a token.
    assert_eq!(methods(&replayed), ["POST token"]);
}

#[test]
fn crowdstrike_token_endpoint_statuses_are_told_apart() {
    // Only 400, 401 and 403 are the credentials' fault; a rate limit or a
    // failing endpoint is not (#1658, D5).
    for (status, expected) in [
        (400, "authentication_failed"),
        (403, "authentication_failed"),
        (429, "tenant_refused"),
        (500, "tenant_refused"),
        (503, "tenant_gateway"),
    ] {
        let replayed = crowdstrike_replay(vec![token_call(status)]);
        let failed = block_on(probe(crowdstrike::PLATFORM, replayed.cx()))
            .unwrap()
            .unwrap_err();
        assert_eq!(
            failed.failure.code, expected,
            "token endpoint answered {status}"
        );
        let message = &failed.failure.message;
        assert!(message.contains(&format!("HTTP {status}")), "{message}");
        if expected != "authentication_failed" {
            // Said as the tenant's or a gateway's answer, never as bad
            // credentials.
            assert!(!message.contains("authenticate"), "{message}");
        }
        // Nothing was read without a token, and the sign-in was not repeated.
        assert_eq!(methods(&replayed), ["POST token"], "{status}");
    }
}

#[test]
fn crowdstrike_refusing_the_token_on_the_read_is_authentication_failed() {
    // The 401 rule: one new sign-in and one resend, then the refusal.
    let replayed = crowdstrike_replay(vec![
        token_call(201),
        rules_call(401),
        token_call(201),
        rules_call(401),
    ]);
    let failed = block_on(probe(crowdstrike::PLATFORM, replayed.cx())).unwrap();
    assert_eq!(code(failed), "authentication_failed");
    assert_eq!(methods(&replayed).len(), 4);
}

#[test]
fn crowdstrike_behind_a_proxy_nothing_listens_for_is_unreachable() {
    let env = Environment::from_pairs([("CROWDSTRIKE_CLIENT_SECRET", TOKEN)]);
    let (tenant, http) = tenant(
        crowdstrike::PLATFORM,
        CROWDSTRIKE,
        &env,
        Some("http://127.0.0.1:1"),
    );
    let cancel = CancellationToken::new();
    let failed = block_on(probe(crowdstrike::PLATFORM, cx(&tenant, &http, &cancel))).unwrap();
    assert_eq!(code(failed), "tenant_unreachable");
}

#[test]
fn the_four_platforms_have_a_prober() {
    let registry: Registry = opentide_connectors::builtin();
    for id in ["splunk", "sentinel_one", "crowdstrike", "harfanglab"] {
        assert!(registry.get(id).unwrap().prober().is_some(), "{id}");
    }
}
