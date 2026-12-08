//! Entra ID's sign-in with an OpenID Connect token, workload identity
//! federation (`opentide_connectors::entra`, `auth = "oidc"`), against
//! stand-in identity platforms (wiremock): the token given, read from a file
//! at every sign-in, or requested from GitHub Actions' OIDC endpoint, each
//! sent as a `client_assertion` and no `client_secret`; the setup each `auth`
//! takes; what a refusal says; the tokens in no error.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode;
use opentide_connectors::entra::{self, CredentialNames};
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Tenant, microsoft_defender, sentinel,
};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{header, method, path, query_param};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const TENANT_ID: &str = "11111111-2222-4333-8444-555555555555";
/// A JWT's shape: three base64url parts.
const OIDC_TOKEN: &str = "eyJhbGciOiJSUzI1NiJ9.eyJzdWIiOiJyZXBvOm9yZy9yZXBvIn0.c2lnbmF0dXJl";
const REQUEST_TOKEN: &str = "github-request-token-0123456789";
const ASSERTION_TYPE: &str = "urn:ietf:params:oauth:client-assertion-type:jwt-bearer";
const SCOPE: &str = sentinel::ARM_SCOPE;

struct Stand {
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Stand {
    /// A Sentinel tenant whose setup is *extra* beside its ids; each
    /// `$NAME` reads *env*.
    fn sentinel(extra: &str, env: &[(&str, &str)]) -> Self {
        Self::on(
            sentinel::PLATFORM,
            &format!("azure_tenant_id = \"{TENANT_ID}\"\nazure_client_id = \"app-id\"\n{extra}"),
            env,
        )
    }

    /// A Defender tenant.
    fn defender(extra: &str, env: &[(&str, &str)]) -> Self {
        Self::on(
            microsoft_defender::PLATFORM,
            &format!("tenant_id = \"{TENANT_ID}\"\nclient_id = \"app-id\"\n{extra}"),
            env,
        )
    }

    fn on(platform: &str, setup: &str, env: &[(&str, &str)]) -> Self {
        let setup: opentide_core::json::Object = toml::from_str(setup).unwrap();
        let env = env
            .iter()
            .fold(Environment::default(), |env, (name, value)| {
                env.with(name, value)
            });
        let settings = HttpSettings::default();
        let tenant =
            Tenant::from_setup(platform, "prod", &setup, &env, Mode::Required, &settings).unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Self {
            tenant,
            http,
            cancel: CancellationToken::new(),
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    async fn sign_in(
        &self,
        authority: &str,
        names: CredentialNames,
    ) -> Result<String, ConnectorError> {
        entra::sign_in_at(self.cx(), authority, names, SCOPE)
            .await
            .map(|issued| issued.token.expose().to_owned())
    }
}

fn form(request: &Request) -> Vec<(String, String)> {
    url::form_urlencoded::parse(&request.body)
        .into_owned()
        .collect()
}

async fn entra_issues(server: &MockServer) {
    Mock::given(method("POST"))
        .and(path(format!("/{TENANT_ID}/oauth2/v2.0/token")))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "access_token": "tok", "expires_in": 3599, "token_type": "Bearer"
        })))
        .mount(server)
        .await;
}

/// The token requests the stand-in received, in order.
async fn token_forms(server: &MockServer) -> Vec<Vec<(String, String)>> {
    server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .filter(|request| request.method.as_str() == "POST")
        .map(form)
        .collect()
}

fn assertion_form(assertion: &str) -> Vec<(String, String)> {
    [
        ("grant_type", "client_credentials"),
        ("client_id", "app-id"),
        ("client_assertion_type", ASSERTION_TYPE),
        ("client_assertion", assertion),
        ("scope", SCOPE),
    ]
    .map(|(name, value)| (name.to_owned(), value.to_owned()))
    .to_vec()
}

/// What an error says and holds, every way it is printed.
fn shown(error: &ConnectorError) -> String {
    format!("{error} {error:?}")
}

#[tokio::test]
async fn a_given_token_is_sent_as_the_client_assertion_and_no_secret() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    // A variable may end in a newline.
    let value = format!("{OIDC_TOKEN}\n");
    let stand = Stand::sentinel(
        "auth = \"oidc\"\nazure_federated_token = \"$GITLAB_OIDC_TOKEN\"\n",
        &[("GITLAB_OIDC_TOKEN", &value)],
    );
    let token = stand
        .sign_in(&server.uri(), sentinel::CREDENTIALS)
        .await
        .unwrap();
    assert_eq!(token, "tok");
    assert_eq!(
        token_forms(&server).await,
        [assertion_form(OIDC_TOKEN)],
        "grant, client, assertion type, assertion, scope; no client_secret"
    );
}

#[tokio::test]
async fn defender_signs_in_the_same_way_under_its_own_names() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    let stand = Stand::defender(
        "auth = \"oidc\"\nfederated_token = \"$T\"\n",
        &[("T", OIDC_TOKEN)],
    );
    stand
        .sign_in(&server.uri(), microsoft_defender::CREDENTIALS)
        .await
        .unwrap();
    assert_eq!(token_forms(&server).await, [assertion_form(OIDC_TOKEN)]);
}

#[tokio::test]
async fn the_client_secret_is_the_default_and_its_request_is_unchanged() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    for auth in ["", "auth = \"client_secret\"\n"] {
        let stand = Stand::sentinel(
            &format!("{auth}azure_client_secret = \"$S\"\n"),
            &[("S", "the-client-secret")],
        );
        stand
            .sign_in(&server.uri(), sentinel::CREDENTIALS)
            .await
            .unwrap();
    }
    let expected: Vec<(String, String)> = [
        ("grant_type", "client_credentials"),
        ("client_id", "app-id"),
        ("client_secret", "the-client-secret"),
        ("scope", SCOPE),
    ]
    .map(|(name, value)| (name.to_owned(), value.to_owned()))
    .to_vec();
    assert_eq!(token_forms(&server).await, [expected.clone(), expected]);
}

#[tokio::test]
async fn a_token_file_is_read_again_at_every_sign_in() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("token");
    std::fs::write(&file, format!("{OIDC_TOKEN}\n")).unwrap();
    let stand = Stand::defender(
        "auth = \"oidc\"\nfederated_token_file = \"$AZURE_FEDERATED_TOKEN_FILE\"\n",
        &[("AZURE_FEDERATED_TOKEN_FILE", file.to_str().unwrap())],
    );
    stand
        .sign_in(&server.uri(), microsoft_defender::CREDENTIALS)
        .await
        .unwrap();
    // The platform renewed the projected token.
    let renewed = "eyJhbGciOiJSUzI1NiJ9.cmVuZXdlZA.c2ln";
    std::fs::write(&file, renewed).unwrap();
    stand
        .sign_in(&server.uri(), microsoft_defender::CREDENTIALS)
        .await
        .unwrap();
    assert_eq!(
        token_forms(&server).await,
        [assertion_form(OIDC_TOKEN), assertion_form(renewed)]
    );
}

#[tokio::test]
async fn a_token_file_that_cannot_be_used_says_so_without_its_content() {
    let directory = tempfile::tempdir().unwrap();
    let missing = directory.path().join("absent");
    let empty = directory.path().join("empty");
    std::fs::write(&empty, " \n").unwrap();
    let large = directory.path().join("large");
    std::fs::write(&large, "x".repeat(70 * 1024)).unwrap();
    let server = MockServer::start().await;
    entra_issues(&server).await;
    for (file, says) in [
        (&missing, "cannot be read"),
        (&empty, "it is empty"),
        (&large, "larger than 64 KiB"),
    ] {
        let stand = Stand::sentinel(
            "auth = \"oidc\"\nazure_federated_token_file = \"$F\"\n",
            &[("F", file.to_str().unwrap())],
        );
        let error = stand
            .sign_in(&server.uri(), sentinel::CREDENTIALS)
            .await
            .unwrap_err();
        assert!(matches!(error, ConnectorError::Setup { .. }), "{error:?}");
        let text = shown(&error);
        assert!(text.contains(says), "{says}: {text}");
        assert!(text.contains("azure_federated_token_file"), "{text}");
        assert!(!text.contains("xxxxxxxx"), "{text}");
    }
    assert!(server.received_requests().await.unwrap().is_empty());
}

/// GitHub's OIDC endpoint and Entra on one stand-in: the request token
/// asks, the answer is the assertion.
async fn github(server: &MockServer, status: u16, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path("/token-request"))
        .and(header("authorization", format!("Bearer {REQUEST_TOKEN}")))
        .respond_with(ResponseTemplate::new(status).set_body_json(body))
        .mount(server)
        .await;
}

#[tokio::test]
async fn a_github_actions_token_is_requested_for_the_audience_then_exchanged() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    github(
        &server,
        200,
        serde_json::json!({"count": 1, "value": OIDC_TOKEN}),
    )
    .await;
    let request_url = format!("{}/token-request?api-version=2.0", server.uri());
    let stand = Stand::sentinel(
        "auth = \"oidc\"\nazure_oidc_request_url = \"$ACTIONS_ID_TOKEN_REQUEST_URL\"\n\
         azure_oidc_request_token = \"$ACTIONS_ID_TOKEN_REQUEST_TOKEN\"\n",
        &[
            ("ACTIONS_ID_TOKEN_REQUEST_URL", &request_url),
            ("ACTIONS_ID_TOKEN_REQUEST_TOKEN", REQUEST_TOKEN),
        ],
    );
    stand
        .sign_in(&server.uri(), sentinel::CREDENTIALS)
        .await
        .unwrap();
    let received = server.received_requests().await.unwrap();
    assert_eq!(
        received
            .iter()
            .map(|r| r.method.as_str())
            .collect::<Vec<_>>(),
        ["GET", "POST"],
        "the token is requested, then exchanged"
    );
    let ask = &received[0];
    let query: Vec<(String, String)> = ask
        .url
        .query_pairs()
        .map(|(name, value)| (name.into_owned(), value.into_owned()))
        .collect();
    assert_eq!(
        query,
        [
            ("api-version".to_owned(), "2.0".to_owned()),
            (
                "audience".to_owned(),
                "api://AzureADTokenExchange".to_owned()
            ),
        ],
        "GitHub's own query is kept; the audience is the one Entra trusts by default"
    );
    assert_eq!(token_forms(&server).await, [assertion_form(OIDC_TOKEN)]);
}

#[tokio::test]
async fn the_github_audience_can_be_another() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    Mock::given(method("GET"))
        .and(path("/token-request"))
        .and(query_param("audience", "api://custom"))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"value": OIDC_TOKEN})),
        )
        .expect(1)
        .mount(&server)
        .await;
    let request_url = format!("{}/token-request", server.uri());
    let stand = Stand::defender(
        "auth = \"oidc\"\noidc_request_url = \"$U\"\noidc_request_token = \"$R\"\n\
         oidc_audience = \"api://custom\"\n",
        &[("U", &request_url), ("R", REQUEST_TOKEN)],
    );
    stand
        .sign_in(&server.uri(), microsoft_defender::CREDENTIALS)
        .await
        .unwrap();
}

#[tokio::test]
async fn a_job_without_id_token_permission_is_told_what_to_set() {
    for status in [401, 403] {
        let server = MockServer::start().await;
        entra_issues(&server).await;
        github(&server, status, serde_json::json!({"message": "denied"})).await;
        let request_url = format!("{}/token-request", server.uri());
        let stand = Stand::sentinel(
            "auth = \"oidc\"\nazure_oidc_request_url = \"$U\"\nazure_oidc_request_token = \"$R\"\n",
            &[("U", &request_url), ("R", REQUEST_TOKEN)],
        );
        let error = stand
            .sign_in(&server.uri(), sentinel::CREDENTIALS)
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Authentication { .. }),
            "{error:?}"
        );
        let text = shown(&error);
        assert!(text.contains("id-token: write"), "{text}");
        assert!(text.contains(&format!("HTTP {status}")), "{text}");
        assert!(!text.contains(REQUEST_TOKEN), "{text}");
        assert_eq!(token_forms(&server).await.len(), 0, "Entra is not asked");
    }
}

#[tokio::test]
async fn github_answering_no_token_is_an_answer_error_and_never_shows_the_request_token() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    github(
        &server,
        200,
        serde_json::json!({"count": 0, "echo": REQUEST_TOKEN}),
    )
    .await;
    let request_url = format!("{}/token-request", server.uri());
    let stand = Stand::sentinel(
        "auth = \"oidc\"\nazure_oidc_request_url = \"$U\"\nazure_oidc_request_token = \"$R\"\n",
        &[("U", &request_url), ("R", REQUEST_TOKEN)],
    );
    let error = stand
        .sign_in(&server.uri(), sentinel::CREDENTIALS)
        .await
        .unwrap_err();
    assert!(matches!(error, ConnectorError::Answer { .. }), "{error:?}");
    let text = shown(&error);
    assert!(text.contains("issued no OIDC token"), "{text}");
    assert!(!text.contains(REQUEST_TOKEN), "{text}");
}

#[tokio::test]
async fn the_request_token_is_never_sent_in_the_clear() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    // Neither a remote host nor a URL that is not one is asked.
    for url in ["http://github.example.test/token-request", "not a url"] {
        let stand = Stand::sentinel(
            "auth = \"oidc\"\nazure_oidc_request_url = \"$U\"\nazure_oidc_request_token = \"$R\"\n",
            &[("U", url), ("R", REQUEST_TOKEN)],
        );
        let error = stand
            .sign_in(&server.uri(), sentinel::CREDENTIALS)
            .await
            .unwrap_err();
        assert!(matches!(error, ConnectorError::Setup { .. }), "{error:?}");
        let text = shown(&error);
        assert!(text.contains("azure_oidc_request_url"), "{url}: {text}");
        assert!(!text.contains(REQUEST_TOKEN), "{text}");
    }
    assert!(server.received_requests().await.unwrap().is_empty());
}

#[tokio::test]
async fn entra_refusing_the_assertion_says_what_to_check_and_never_shows_it() {
    let server = MockServer::start().await;
    // An answer that echoes the form, as a proxy or a gateway may.
    Mock::given(method("POST"))
        .and(path(format!("/{TENANT_ID}/oauth2/v2.0/token")))
        .respond_with(ResponseTemplate::new(401).set_body_json(serde_json::json!({
            "error": "invalid_client",
            "error_description": format!(
                "AADSTS70025: The client has no configured federated identity credentials. \
                 Sent: client_assertion={OIDC_TOKEN}"
            ),
        })))
        .mount(&server)
        .await;
    let stand = Stand::defender(
        "auth = \"oidc\"\nfederated_token = \"$T\"\n",
        &[("T", OIDC_TOKEN)],
    );
    let error = stand
        .sign_in(&server.uri(), microsoft_defender::CREDENTIALS)
        .await
        .unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    let text = shown(&error);
    assert!(text.contains("AADSTS70025"), "{text}");
    assert!(text.contains("federated credential"), "{text}");
    assert!(text.contains("issuer, subject and audience"), "{text}");
    assert!(!text.contains(OIDC_TOKEN), "{text}");
}

#[tokio::test]
async fn each_auth_takes_its_own_keys_and_says_what_to_change() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    let env = [("V", "value-0123456789")];
    let cases: [(&str, &str); 9] = [
        // Nothing set.
        ("", "azure_client_secret is missing"),
        (
            "auth = \"client_secret\"\n",
            "azure_client_secret is missing",
        ),
        ("auth = \"oidc\"\n", "auth = \"oidc\" needs a token"),
        // The other `auth`'s keys.
        (
            "azure_client_secret = \"$V\"\nazure_federated_token = \"$V\"\n",
            "azure_federated_token is an OpenID Connect setting",
        ),
        (
            "auth = \"oidc\"\nazure_client_secret = \"$V\"\nazure_federated_token = \"$V\"\n",
            "azure_client_secret is set with auth = \"oidc\"",
        ),
        // More than one source, half of GitHub's pair, an audience alone.
        (
            "auth = \"oidc\"\nazure_federated_token = \"$V\"\nazure_federated_token_file = \"$V\"\n",
            "more than one token",
        ),
        (
            "auth = \"oidc\"\nazure_oidc_request_url = \"$V\"\n",
            "go together",
        ),
        (
            "auth = \"oidc\"\nazure_federated_token = \"$V\"\nazure_oidc_audience = \"a\"\n",
            "is the audience of GitHub's OIDC token",
        ),
        ("auth = \"saml\"\n", "use \"client_secret\" or \"oidc\""),
    ];
    for (extra, says) in cases {
        let stand = Stand::sentinel(extra, &env);
        let error = stand
            .sign_in(&server.uri(), sentinel::CREDENTIALS)
            .await
            .unwrap_err();
        assert!(
            matches!(error, ConnectorError::Setup { .. }),
            "{extra}: {error:?}"
        );
        let text = shown(&error);
        assert!(text.contains(says), "{extra}: {says}: {text}");
    }
    assert!(server.received_requests().await.unwrap().is_empty());
}

#[tokio::test]
async fn an_unset_variable_of_a_token_key_is_a_missing_credential() {
    // `$ACTIONS_ID_TOKEN_REQUEST_URL` is set only in a job with `id-token: write`.
    // JSON, read in its own order: toml 1 hands serde a table's keys sorted.
    let setup: opentide_core::json::Object = serde_json::from_str(&format!(
        "{{\"azure_tenant_id\": \"{TENANT_ID}\", \"azure_client_id\": \"app-id\", \"auth\": \"oidc\",\
         \"azure_oidc_request_url\": \"$ACTIONS_ID_TOKEN_REQUEST_URL\",\
         \"azure_oidc_request_token\": \"$ACTIONS_ID_TOKEN_REQUEST_TOKEN\"}}"
    ))
    .unwrap();
    let error = Tenant::from_setup(
        sentinel::PLATFORM,
        "prod",
        &setup,
        &Environment::default(),
        Mode::Required,
        &HttpSettings::default(),
    )
    .unwrap_err();
    assert!(
        matches!(error, ConnectorError::MissingCredential { .. }),
        "{error:?}"
    );
    assert!(shown(&error).contains("ACTIONS_ID_TOKEN_REQUEST_URL"));
}

/// An Entra refusal with *description*, for the defender tenant that gives its token.
async fn refused_with(description: &str) -> String {
    let server = MockServer::start().await;
    Mock::given(method("POST"))
        .and(path(format!("/{TENANT_ID}/oauth2/v2.0/token")))
        .respond_with(ResponseTemplate::new(401).set_body_json(serde_json::json!({
            "error": "invalid_client",
            "error_description": description,
        })))
        .mount(&server)
        .await;
    let stand = Stand::defender(
        "auth = \"oidc\"\nfederated_token = \"$T\"\n",
        &[("T", OIDC_TOKEN)],
    );
    let error = stand
        .sign_in(&server.uri(), microsoft_defender::CREDENTIALS)
        .await
        .unwrap_err();
    shown(&error)
}

#[tokio::test]
async fn the_hint_follows_the_aadsts_code_of_the_refusal() {
    // An expired token: renew it, and the credential is not at fault.
    let expired =
        refused_with("AADSTS700024: Client assertion is not within its valid time range.").await;
    assert!(
        expired.contains("outside its valid time range"),
        "{expired}"
    );
    assert!(expired.contains("renew it"), "{expired}");
    assert!(
        !expired.contains("issuer, subject and audience"),
        "{expired}"
    );
    // No federated credential matches: the credential is.
    for code in ["AADSTS70021", "AADSTS70025", "AADSTS700211", "AADSTS700212"] {
        let text = refused_with(&format!("{code}: No matching federated identity record.")).await;
        assert!(
            text.contains("issuer, subject and audience"),
            "{code}: {text}"
        );
        assert!(!text.contains("valid time range"), "{code}: {text}");
    }
    // A wrong tenant id says nothing about the credential.
    let tenant = refused_with("AADSTS90002: Tenant not found.").await;
    assert!(tenant.contains("AADSTS90002"), "{tenant}");
    assert!(!tenant.contains("federated credential"), "{tenant}");
    assert!(!tenant.contains("valid time range"), "{tenant}");
}

#[tokio::test]
async fn a_token_path_that_is_not_a_file_or_not_text_says_so() {
    let directory = tempfile::tempdir().unwrap();
    let binary = directory.path().join("binary");
    // Multi-byte text cut at the size limit must still be reported as too large.
    std::fs::write(&binary, "é".repeat(40 * 1024)).unwrap();
    let server = MockServer::start().await;
    entra_issues(&server).await;
    for (path, says) in [
        (
            directory.path().to_str().unwrap().to_owned(),
            "not a regular file",
        ),
        (binary.to_str().unwrap().to_owned(), "larger than 64 KiB"),
    ] {
        let stand = Stand::sentinel(
            "auth = \"oidc\"\nazure_federated_token_file = \"$F\"\n",
            &[("F", &path)],
        );
        let error = stand
            .sign_in(&server.uri(), sentinel::CREDENTIALS)
            .await
            .unwrap_err();
        assert!(shown(&error).contains(says), "{says}: {error:?}");
    }
    let invalid = directory.path().join("invalid");
    std::fs::write(&invalid, [0xff, 0xfe, 0xfd]).unwrap();
    let stand = Stand::sentinel(
        "auth = \"oidc\"\nazure_federated_token_file = \"$F\"\n",
        &[("F", invalid.to_str().unwrap())],
    );
    let error = stand
        .sign_in(&server.uri(), sentinel::CREDENTIALS)
        .await
        .unwrap_err();
    assert!(shown(&error).contains("it is not text"), "{error:?}");
}

#[tokio::test]
async fn an_empty_audience_is_refused_before_anything_is_sent() {
    let server = MockServer::start().await;
    entra_issues(&server).await;
    let stand = Stand::defender(
        "auth = \"oidc\"\noidc_request_url = \"$U\"\noidc_request_token = \"$R\"\n\
         oidc_audience = \" \"\n",
        &[("U", "https://github.invalid/t"), ("R", REQUEST_TOKEN)],
    );
    let error = stand
        .sign_in(&server.uri(), microsoft_defender::CREDENTIALS)
        .await
        .unwrap_err();
    assert!(
        shown(&error).contains("oidc_audience is empty"),
        "{error:?}"
    );
    assert!(server.received_requests().await.unwrap().is_empty());
}
