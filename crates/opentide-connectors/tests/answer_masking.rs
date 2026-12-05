//! What an API says back about a request's credential is masked in every cut
//! of the answer: the credential the request sent, echoed in a body, never
//! reaches an error's detail, whole or straddling the cut.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::Arc;
use std::time::Duration;

use opentide_connectors::answer::{Answer, Credentials, exchange};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode;
use opentide_connectors::datadog::{Session, check_rule};
use opentide_connectors::pace::SystemClock;
use opentide_connectors::transport::Method;
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const SECRET: &str = "tok-0123456789abcdefghij";

/// The API echoes the request's `Authorization` header after *padding*
/// characters, so that the secret straddles any cut made inside it.
async fn answer_echoing(padding: usize) -> Answer {
    let server = MockServer::start().await;
    Mock::given(method("GET"))
        .and(path("/rules"))
        .respond_with(move |request: &Request| {
            let seen = request
                .headers
                .get("authorization")
                .and_then(|value| value.to_str().ok())
                .unwrap_or_default();
            ResponseTemplate::new(500)
                .insert_header("content-type", "text/plain")
                .set_body_string(format!("{}{seen}", "x".repeat(padding)))
        })
        .mount(&server)
        .await;
    let setup = opentide_core::json::Object::new();
    let env = Environment::default();
    let tenant = Tenant::from_setup(
        "stand",
        "lab",
        &setup,
        &env,
        Mode::Required,
        &HttpSettings::default(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let builder = http
        .request(Method::GET, &format!("{}/rules", server.uri()))
        .header("Authorization", format!("Bearer {SECRET}"));
    exchange(cx, builder).await.unwrap()
}

#[tokio::test]
async fn a_credential_straddling_the_cut_is_masked_before_the_cut() {
    // "Bearer " is 7 characters: the secret begins at 493 and ends at 517,
    // across the 500th.
    let answer = answer_echoing(486).await;
    let head = answer.text_head(500);
    assert!(!head.contains("tok-"), "{head}");
    assert!(head.ends_with("Bearer ***"), "{head}");
    assert!(!answer.text().contains(SECRET));
}

#[tokio::test]
async fn the_description_of_an_answer_that_is_not_json_has_no_credential() {
    let answer = answer_echoing(0).await;
    let detail = answer.not_json_detail().unwrap();
    assert!(detail.contains("Bearer ***"), "{detail}");
    assert!(!detail.contains(SECRET), "{detail}");
}

fn form_request(body: &[u8], content_type: &str) -> opentide_connectors::transport::Request {
    let mut request = opentide_connectors::transport::Request::new(
        Method::POST,
        "https://example.test/token".parse().unwrap(),
    );
    request
        .headers_mut()
        .insert("content-type", content_type.parse().unwrap());
    request.set_body(Some(body.to_vec()));
    request
}

#[test]
fn json_reads_the_answer_as_it_came_and_every_quote_masks_it() {
    let request = form_request(
        b"client_secret=secret-of-a",
        "application/x-www-form-urlencoded",
    );
    let credentials = Credentials::of(&request);
    let issued = br#"{"access_token":"token-secret-of-a"}"#.to_vec();
    // A token endpoint's data: `json` reads the token intact.
    let answer = Answer::new(200, None, issued.clone(), Duration::ZERO, &credentials);
    assert_eq!(answer.body, issued);
    let token = answer.json().unwrap();
    assert_eq!(
        token.get("access_token").and_then(|token| token.as_str()),
        Some("token-secret-of-a")
    );
    // A 2xx JSON answer an error quotes (a wrong shape, an unexpected
    // status): masked, whatever its status.
    for status in [200, 201, 204, 400] {
        let answer = Answer::new(status, None, issued.clone(), Duration::ZERO, &credentials);
        assert_eq!(answer.text(), r#"{"access_token":"token-***"}"#, "{status}");
        assert_eq!(answer.text_head(200), answer.text(), "{status}");
    }
    let page = Answer::new(
        200,
        None,
        b"<p>secret-of-a</p>".to_vec(),
        Duration::ZERO,
        &credentials,
    );
    assert!(page.not_json_detail().unwrap().contains("<p>***</p>"));
    assert!(!format!("{credentials:?}").contains("secret-of-a"));
}

#[test]
fn a_json_request_body_credential_is_masked() {
    // Exabeam signs in with `{"client_id": ..., "client_secret": ...}`.
    let request = form_request(
        br#"{"grant_type":"client_credentials","client_id":"exa-client-1","client_secret":"exa-secret-123"}"#,
        "application/json",
    );
    let credentials = Credentials::of(&request);
    let answer = Answer::new(
        400,
        None,
        br#"{"error":"bad request client_secret=exa-secret-123 grant_type=client_credentials"}"#
            .to_vec(),
        Duration::ZERO,
        &credentials,
    );
    assert_eq!(
        answer.text(),
        r#"{"error":"bad request client_secret=*** grant_type=client_credentials"}"#
    );
}

#[test]
fn a_body_that_echoes_no_credential_is_kept_as_it_is() {
    let credentials = Credentials::default();
    let body = b"\xff not utf-8 \xfe".to_vec();
    assert_eq!(credentials.mask(body.clone()), body);
    assert_eq!(
        Answer::new(200, None, body.clone(), Duration::ZERO, &credentials).body,
        body
    );
}

// ---- #2793: every platform's credential carrier ----

/// A request to `https://tenant.example/` made by the tenant's client, with
/// the carriers *build* adds, as a connector adds them.
fn built(
    method: Method,
    build: impl FnOnce(
        opentide_connectors::transport::RequestBuilder,
    ) -> opentide_connectors::transport::RequestBuilder,
) -> opentide_connectors::transport::Request {
    let setup = opentide_core::json::Object::new();
    let env = Environment::default();
    let tenant = Tenant::from_setup(
        "stand",
        "lab",
        &setup,
        &env,
        Mode::Required,
        &HttpSettings::default(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    build(http.request(method, "https://tenant.example/api/rules"))
        .build()
        .unwrap()
}

/// What a gateway that echoes a request says: its headers, its URL and its
/// body, as text.
fn echo(request: &opentide_connectors::transport::Request) -> String {
    let mut text = format!("{} {}\n", request.method(), request.url());
    for (name, value) in request.headers() {
        text.push_str(&format!("{name}: {}\n", value.to_str().unwrap()));
    }
    text.push_str(&String::from_utf8_lossy(request.body().unwrap_or_default()));
    text
}

/// *echo* of *request* with the request's credentials masked holds none of
/// *secrets*, and still holds *kept*.
fn assert_masked(
    platform: &str,
    request: &opentide_connectors::transport::Request,
    secrets: &[&str],
    kept: &str,
) {
    let masked = Credentials::of(request).mask_text(&echo(request));
    for secret in secrets {
        assert!(
            !masked.contains(secret),
            "{platform} leaks {secret}: {masked}"
        );
    }
    assert!(masked.contains(kept), "{platform} lost {kept}: {masked}");
}

const KEY: &str = "k3y-0123456789abcdef";

#[test]
fn every_platforms_credential_carrier_is_masked_in_an_echo_of_the_request() {
    // Microsoft Sentinel and Defender: a bearer token from Entra.
    for platform in ["sentinel", "microsoft_defender"] {
        let request = built(Method::GET, |b| {
            b.secret_header("Authorization", format!("Bearer {KEY}"))
        });
        assert_masked(platform, &request, &[KEY], "Bearer ***");
    }
}

/// The sign-ins that send a credential in a form or JSON body.
#[test]
fn every_platforms_body_credential_is_masked_as_written_and_as_decoded() {
    // Entra's sign-in (Sentinel, Defender): the secret in a form, `~` and
    // all, which an echo of the body writes as `%7E`.
    let form =
        "grant_type=client_credentials&client_id=app-id&client_secret=abc8Q~0123456789.xyz&scope=s";
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/x-www-form-urlencoded")
            .body(
                url::form_urlencoded::Serializer::new(String::new())
                    .extend_pairs([
                        ("grant_type", "client_credentials"),
                        ("client_id", "app-id"),
                        ("client_secret", "abc8Q~0123456789.xyz"),
                        ("scope", "s"),
                    ])
                    .finish(),
            )
    });
    assert!(
        echo(&request).contains("%7E"),
        "the body is written encoded: {form}"
    );
    assert_masked(
        "entra form",
        &request,
        &["abc8Q", "0123456789.xyz"],
        "client_secret=***",
    );
    // Entra's federated sign-in: the client assertion.
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/x-www-form-urlencoded")
            .body("client_assertion=eyJhbGciOi%2FJIUzI1NiJ9.payload.sig&scope=s")
    });
    assert_masked(
        "entra assertion",
        &request,
        &["eyJhbGciOi", "payload.sig"],
        "scope=s",
    );
    // Entra's GitHub Actions request token.
    let request = built(Method::GET, |b| {
        b.secret_header("Authorization", format!("Bearer {KEY}"))
    });
    assert_masked("entra oidc", &request, &[KEY], "Bearer ***");
    // Splunk, SentinelOne, HarfangLab, Elastic: a scheme and a token.
    for (platform, scheme) in [
        ("splunk", "Splunk"),
        ("sentinel_one", "ApiToken"),
        ("harfanglab", "Token"),
        ("elastic", "ApiKey"),
        ("sysdig", "Bearer"),
        ("exabeam", "Bearer"),
        ("crowdstrike", "Bearer"),
        ("google_secops", "Bearer"),
    ] {
        let request = built(Method::GET, |b| {
            b.secret_header("Authorization", format!("{scheme} {KEY}"))
        });
        assert_masked(platform, &request, &[KEY], &format!("{scheme} ***"));
    }
    // Carbon Black Cloud: `X-Auth-Token: <secret>/<id>`, whole.
    let request = built(Method::GET, |b| {
        b.secret_header("X-Auth-Token", format!("{KEY}/ABCDEF1234"))
    });
    assert_masked(
        "carbon_black_cloud",
        &request,
        &[KEY, "ABCDEF1234"],
        "x-auth-token: ***",
    );
}

/// Carbon Black's, Bitdefender's and Graylog's header carriers.
#[test]
fn the_key_and_basic_header_carriers_are_masked() {
    // Bitdefender: `X-API-Key`, or Basic with the key as the user.
    let request = built(Method::POST, |b| b.secret_header("X-API-Key", KEY));
    assert_masked("bitdefender", &request, &[KEY], "x-api-key: ***");
    let request = built(Method::POST, |b| b.basic_auth(KEY, Some("")));
    assert_masked(
        "bitdefender basic",
        &request,
        &[KEY],
        "authorization: Basic ",
    );
    // Graylog: Basic, the token the user and `token` the password.
    let request = built(Method::GET, |b| b.basic_auth(KEY, Some("token")));
    assert_masked("graylog", &request, &[KEY], "authorization: Basic ");
}

/// More sign-ins: Exabeam's JSON body, Google SecOps' and CrowdStrike's forms.
#[test]
fn json_and_form_sign_in_bodies_are_masked() {
    // Exabeam's sign-in: the secret in a JSON body, written as JSON writes it.
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/json").body(
            br#"{"client_id":"exa-client-1","client_secret":"exa/sec\"ret-123","grant_type":"client_credentials"}"#.to_vec(),
        )
    });
    assert_masked(
        "exabeam sign-in",
        &request,
        &["exa/sec", "ret-123"],
        "exa-client-1",
    );
    // Google SecOps' sign-ins: a signed assertion, or a refresh token.
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/x-www-form-urlencoded").body(
            "grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Ajwt-bearer&assertion=eyJhbGciOi.payload-0123.sig-0123".to_owned(),
        )
    });
    assert_masked(
        "google_secops assertion",
        &request,
        &["eyJhbGciOi", "payload-0123"],
        "grant_type",
    );
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/x-www-form-urlencoded").body(
            "grant_type=refresh_token&client_id=cid&client_secret=cs%2F01234567&refresh_token=1%2F%2F0gRefresh-token".to_owned(),
        )
    });
    assert_masked(
        "google_secops refresh",
        &request,
        &["cs%2F01234567", "cs/01234567", "0gRefresh-token"],
        "grant_type=refresh_token",
    );
    // CrowdStrike's sign-in: the id and the secret in a form.
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/x-www-form-urlencoded")
            .body("client_id=cs-client-id-1&client_secret=cs~secret%2Bvalue-123")
    });
    assert_masked(
        "crowdstrike sign-in",
        &request,
        &[
            "cs~secret",
            "cs%7Esecret",
            "secret%2Bvalue-123",
            "secret+value-123",
        ],
        "client_secret=***",
    );
}

/// Datadog's two keys, in `DD-API-KEY` and `DD-APPLICATION-KEY`, are masked
/// whether the connector marks them (`secret_header`) or the header list
/// has to (`header`): the second is the backstop.
#[test]
fn datadogs_keys_are_masked_whichever_way_they_were_set() {
    const APP: &str = "app-9876543210fedcba";
    let marked = built(Method::GET, |b| {
        b.secret_header("DD-API-KEY", KEY)
            .secret_header("DD-APPLICATION-KEY", APP)
    });
    let named = built(Method::GET, |b| {
        b.header("DD-API-KEY", KEY)
            .header("DD-APPLICATION-KEY", APP)
    });
    for request in [&marked, &named] {
        assert!(request.headers().get("dd-api-key").unwrap().is_sensitive());
        assert!(
            request
                .headers()
                .get("dd-application-key")
                .unwrap()
                .is_sensitive()
        );
        assert_masked("datadog", request, &[KEY, APP], "dd-api-key: ***");
    }
    // A header the transport does not know, marked sensitive by its
    // connector, is masked all the same: a platform's own name cannot
    // bypass the masking.
    let own = built(Method::GET, |b| b.secret_header("X-Vendor-Credential", KEY));
    assert_masked("a new platform", &own, &[KEY], "x-vendor-credential: ***");
}

/// A credential in the URL's query, as decoded and as written.
#[test]
fn a_query_string_credential_is_masked() {
    let request = opentide_connectors::transport::Request::new(
        Method::GET,
        "https://tenant.example/api?access_token=ab%2Fcd-0123456789&limit=5"
            .parse()
            .unwrap(),
    );
    let masked = Credentials::of(&request)
        .mask_text("GET /api?access_token=ab%2Fcd-0123456789 ab/cd-0123456789");
    assert_eq!(masked, "GET /api?access_token=*** ***");
}

/// What a Datadog tenant (or a gateway in front of it) that echoes the
/// request's headers says back, through the real connector: a `400` JSON
/// answer and a `500` text one. Neither key is in the failure it reports.
#[tokio::test]
async fn datadog_failures_that_echo_the_request_hold_neither_key() {
    const API: &str = "dd-api-0123456789abcdef";
    const APP: &str = "dd-app-0123456789abcdef";
    for (status, json) in [(400_u16, true), (500, false)] {
        let server = MockServer::start().await;
        Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(move |request: &Request| {
                let mut echoed = String::new();
                for (name, value) in &request.headers {
                    echoed.push_str(&format!("{name}: {} ", value.to_str().unwrap_or("")));
                }
                if json {
                    ResponseTemplate::new(status)
                        .set_body_json(serde_json::json!({ "errors": [echoed] }))
                } else {
                    ResponseTemplate::new(status)
                        .insert_header("content-type", "text/plain")
                        .set_body_string(echoed)
                }
            })
            .mount(&server)
            .await;
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
             app_key = \"$DD_APP_KEY\"\napi_url = \"{}/\"\n",
            server.uri()
        ))
        .unwrap();
        let env = Environment::default()
            .with("DD_API_KEY", API)
            .with("DD_APP_KEY", APP);
        let tenant = Tenant::from_setup(
            "datadog",
            "datadog-eu",
            &setup,
            &env,
            Mode::Required,
            &opentide_connectors::datadog::http_defaults(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let session = Session::new(cx, Arc::new(SystemClock::default())).unwrap();
        let body = opentide_compile::Json::Object(opentide_compile::json::Object::new());
        let check = check_rule(&session, &body).await.unwrap();
        // The tenant did echo the keys (the stand-in saw both headers).
        let seen = server.received_requests().await.unwrap();
        assert!(seen[0].headers.contains_key("dd-api-key"), "HTTP {status}");
        let said = format!("{:?}", check.errors);
        assert!(!check.errors.is_empty(), "HTTP {status}");
        assert!(said.contains("***"), "HTTP {status}: {said}");
        for key in [API, APP] {
            assert!(!said.contains(key), "HTTP {status} leaks {key}: {said}");
        }
    }
}

/// A sensitive header that is not `Authorization` is a credential whole, and
/// so is each part of it: a cookie's pairs, a key with a space in it.
#[test]
fn a_sensitive_header_with_a_space_is_masked_whole_and_by_its_parts() {
    let cookie = built(Method::GET, |b| {
        b.secret_header("Cookie", "session=SESSIONSECRET123; other=OTHERSECRET456")
    });
    assert_masked(
        "cookie",
        &cookie,
        &["SESSIONSECRET123", "OTHERSECRET456"],
        "cookie: ",
    );
    let key = built(Method::GET, |b| {
        b.secret_header("X-Vendor-Key", "first-part-secret second-part-secret")
    });
    assert_masked(
        "spaced key",
        &key,
        &["first-part-secret", "second-part-secret"],
        "x-vendor-key: ",
    );
}

/// The forms an echo writes a credential in, whatever carried it: lower-case
/// hex, `encodeURIComponent`'s, PHP's `\/`, an HTML page's entities, JSON's
/// escapes; and the credentials of nested JSON, a URL's user and password
/// and the query names the form fields share.
#[test]
fn a_credential_is_masked_in_every_form_it_may_be_echoed_in() {
    let secret = "Ab~cdefgh/ijk<l&m";
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/x-www-form-urlencoded")
            .body(
                url::form_urlencoded::Serializer::new(String::new())
                    .append_pair("refresh_token", secret)
                    .finish(),
            )
    });
    let credentials = Credentials::of(&request);
    for echoed in [
        "Ab%7Ecdefgh%2Fijk%3Cl%26m",
        "Ab%7ecdefgh%2fijk%3cl%26m",
        "Ab~cdefgh%2Fijk%3Cl%26m",
        "Ab~cdefgh\\/ijk<l&m",
        "Ab~cdefgh/ijk\\u003cl\\u0026m",
        "Ab~cdefgh&#x2F;ijk&lt;l&amp;m",
        secret,
    ] {
        let masked = credentials.mask_text(&format!("echo {echoed} end"));
        assert_eq!(masked, "echo *** end", "{echoed}");
    }
    // Nested JSON.
    let nested = built(Method::POST, |b| {
        b.header("Content-Type", "application/json").body(
            br#"{"auth":{"client_secret":"nested-secret-123"},"list":[{"refresh_token":"listed-token-456"}]}"#
                .to_vec(),
        )
    });
    assert_masked(
        "nested json",
        &nested,
        &["nested-secret-123", "listed-token-456"],
        "auth",
    );
    // A URL's user and password, and a query name only the list has.
    let url_request = opentide_connectors::transport::Request::new(
        Method::GET,
        "https://admin:Sup3rSecretPw@x.test/api?sig=signature-0123&secret=query-secret-1"
            .parse()
            .unwrap(),
    );
    let masked = Credentials::of(&url_request).mask_text(
        "GET https://admin:Sup3rSecretPw@x.test/api?sig=signature-0123&secret=query-secret-1",
    );
    for leaked in ["admin:Sup3rSecretPw", "signature-0123", "query-secret-1"] {
        assert!(!masked.contains(leaked), "{masked}");
    }
    // A form field only the unified list names.
    let form = built(Method::POST, |b| {
        b.header("Content-Type", "application/x-www-form-urlencoded")
            .body("code=authorization-code-1&code_verifier=verifier-0123456&private_key=pk-0123456789")
    });
    assert_masked(
        "form names",
        &form,
        &["authorization-code-1", "verifier-0123456", "pk-0123456789"],
        "code=",
    );
}

/// A rule's own JSON is not a sign-in: its `code` and `key` members are the
/// rule's, and an answer that quotes them keeps them readable.
#[test]
fn a_rule_payloads_generic_members_are_not_masked() {
    let request = built(Method::POST, |b| {
        b.header("Content-Type", "application/json").body(
            br#"{"code":"high-severity","key":"detection-rule-one","client_secret":"sign-in-secret-1"}"#
                .to_vec(),
        )
    });
    let masked = Credentials::of(&request)
        .mask_text("rule invalid: high-severity detection-rule-one sign-in-secret-1");
    assert_eq!(masked, "rule invalid: high-severity detection-rule-one ***");
}

/// The length that spares a short word spares its longer forms too.
#[test]
fn a_short_credential_is_not_masked_in_its_longer_forms() {
    let request = opentide_connectors::transport::Request::new(
        Method::GET,
        "https://user:%26%26@x.test/api".parse().unwrap(),
    );
    let said = "a &amp;&amp; b %26%26";
    assert_eq!(Credentials::of(&request).mask_text(said), said);
}
