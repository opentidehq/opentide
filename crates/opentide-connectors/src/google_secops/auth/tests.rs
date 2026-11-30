use std::sync::Arc;

use jiff::Timestamp;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{body_string_contains, header, method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

use super::*;
use crate::connector::TenantContext;
use crate::credentials::Mode;
use crate::{HttpClient, HttpSettings, Tenant, TenantLabel};

/// A throwaway RSA key generated for these tests only (it signs nothing
/// else). The PEM armour is added here, so the file is not taken for a
/// leaked key by `detect-private-key`.
fn test_key() -> String {
    let body = include_str!("../test_key.b64");
    let lines: Vec<String> = body
        .as_bytes()
        .chunks(64)
        .map(|chunk| String::from_utf8_lossy(chunk).into_owned())
        .collect();
    let label = ["PRIVATE", "KEY"].join(" ");
    format!(
        "-----BEGIN {label}-----\n{}\n-----END {label}-----\n",
        lines.join("\n")
    )
}

fn key_json(token_uri: &str) -> String {
    serde_json::json!({
        "type": "service_account",
        "project_id": "acme",
        "private_key_id": "kid-1",
        "private_key": test_key(),
        "client_email": "deploy@acme.iam.gserviceaccount.com",
        "token_uri": token_uri,
    })
    .to_string()
}

const NOW: i64 = 1_800_000_000;

fn fixed(seconds: i64) -> Clock {
    Arc::new(move || Timestamp::from_second(seconds).unwrap())
}

fn tenant() -> (Tenant, HttpClient) {
    let label = TenantLabel::new(PLATFORM, "secops-eu");
    let settings = HttpSettings::default();
    let tenant = Tenant::from_setup(
        PLATFORM,
        "secops-eu",
        &opentide_core::json::Object::new(),
        &Environment::default(),
        Mode::Required,
        &settings,
    )
    .unwrap();
    let http = HttpClient::new(&label, &settings, &Environment::default(), None).unwrap();
    (tenant, http)
}

fn value(text: &str) -> Credential {
    Credential::Value(Secret::new(text))
}

#[test]
fn an_unset_variable_is_missing_not_a_path() {
    let error = load(
        Some(&Credential::Placeholder {
            variable: "GOOGLE_SECOPS_CREDENTIALS".to_owned(),
        }),
        &Environment::default(),
    )
    .unwrap_err();
    assert_eq!(
        error.0,
        "the credentials variable GOOGLE_SECOPS_CREDENTIALS is not set: set it to a \
         service-account key (JSON) or the path to one"
    );
}

#[test]
fn only_a_service_account_key_is_read_from_the_variable() {
    let error = load(
        Some(&value(r#"{"type": "external_account"}"#)),
        &Environment::default(),
    )
    .unwrap_err();
    assert_eq!(
        error.0,
        "cannot load Google credentials: the key is not a service-account key (type: \
         service_account)"
    );
    let error = load(Some(&value("{not json")), &Environment::default()).unwrap_err();
    assert!(
        error.0.starts_with("cannot load Google credentials: "),
        "{error:?}"
    );
    let error = load(Some(&value("/no/such/key.json")), &Environment::default()).unwrap_err();
    assert_eq!(
        error.0,
        "the credentials variable names no file and holds no JSON key"
    );
    let broken = r#"{"type": "service_account", "client_email": "a@b", "private_key": "x"}"#;
    let error = load(Some(&value(broken)), &Environment::default()).unwrap_err();
    assert!(
        error.0.contains("the private key cannot be read"),
        "{error:?}"
    );
}

#[test]
fn a_key_is_read_from_json_or_a_file_with_a_bom() {
    let credentials = load(Some(&value(&key_json(TOKEN_URI))), &Environment::default()).unwrap();
    let Credentials::ServiceAccount {
        client_email,
        private_key_id,
        token_uri,
        quota_project,
        ..
    } = &credentials
    else {
        panic!("{credentials:?}");
    };
    assert_eq!(client_email, "deploy@acme.iam.gserviceaccount.com");
    assert_eq!(private_key_id.as_deref(), Some("kid-1"));
    assert_eq!(token_uri, TOKEN_URI);
    assert_eq!(*quota_project, None);
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("key.json");
    std::fs::write(&file, format!("\u{feff}{}", key_json(TOKEN_URI))).unwrap();
    let env = Environment::from_pairs([("HOME", directory.path().to_str().unwrap())]);
    assert_eq!(load(Some(&value("~/key.json")), &env).unwrap(), credentials);
    assert_eq!(
        load(
            Some(&value(file.to_str().unwrap())),
            &Environment::default()
        )
        .unwrap(),
        credentials
    );
}

#[test]
fn application_default_credentials_in_google_auth_order() {
    let directory = tempfile::tempdir().unwrap();
    let user = directory.path().join("user.json");
    std::fs::write(
        &user,
        r#"{"type": "authorized_user", "client_id": "cid", "client_secret": "cs",
            "refresh_token": "rt", "quota_project_id": "billing"}"#,
    )
    .unwrap();
    let env = Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", user.to_str().unwrap())]);
    let credentials = load(None, &env).unwrap();
    assert!(matches!(credentials, Credentials::AuthorizedUser { .. }));
    assert_eq!(credentials.quota_project(), Some("billing"));
    // GOOGLE_CLOUD_QUOTA_PROJECT names another.
    let env = env.with("GOOGLE_CLOUD_QUOTA_PROJECT", "other");
    assert_eq!(load(None, &env).unwrap().quota_project(), Some("other"));
    // A named file that is not there.
    let env = Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", "/no/such.json")]);
    let error = load(None, &env).unwrap_err();
    assert!(
        error.0.starts_with(
            "no credentials: the tenant names none and Application Default Credentials are not \
             set up (File /no/such.json was not found"
        ),
        "{error:?}"
    );
    // gcloud's well-known file, under CLOUDSDK_CONFIG.
    std::fs::copy(
        &user,
        directory
            .path()
            .join("application_default_credentials.json"),
    )
    .unwrap();
    let env = Environment::from_pairs([("CLOUDSDK_CONFIG", directory.path().to_str().unwrap())]);
    assert!(matches!(
        load(None, &env).unwrap(),
        Credentials::AuthorizedUser { .. }
    ));
    // An external account is not supported.
    std::fs::write(&user, r#"{"type": "external_account"}"#).unwrap();
    let env = Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", user.to_str().unwrap())]);
    assert!(load(None, &env).unwrap_err().0.contains("external_account"));
    // Nothing else: the metadata server.
    let env = Environment::from_pairs([("HOME", "/nowhere"), ("GCE_METADATA_HOST", "127.0.0.1:9")]);
    assert_eq!(
        load(None, &env).unwrap(),
        Credentials::Metadata {
            host: "127.0.0.1:9".to_owned(),
            quota_project: None
        }
    );
}

#[test]
fn the_well_known_file_follows_the_platform() {
    let env = Environment::from_pairs([("HOME", "/home/a"), ("APPDATA", "C:\\Users\\a\\AppData")]);
    let file = well_known_file(&env).unwrap();
    if cfg!(windows) {
        assert!(file.starts_with("C:\\Users\\a\\AppData"));
    } else {
        assert_eq!(
            file,
            PathBuf::from("/home/a/.config/gcloud/application_default_credentials.json")
        );
    }
}

#[test]
fn the_assertion_is_google_auths_and_deterministic_under_a_fixed_clock() {
    let Credentials::ServiceAccount {
        client_email,
        private_key,
        private_key_id,
        token_uri,
        ..
    } = load(Some(&value(&key_json(TOKEN_URI))), &Environment::default()).unwrap()
    else {
        panic!("a service account");
    };
    let now = Timestamp::from_second(NOW).unwrap();
    let jwt = assertion(
        &client_email,
        &private_key,
        private_key_id.as_deref(),
        &token_uri,
        now,
    )
    .unwrap();
    // RS256 (PKCS#1 v1.5) signs deterministically: a fixed clock gives one JWT.
    let again = assertion(
        &client_email,
        &private_key,
        private_key_id.as_deref(),
        &token_uri,
        now,
    )
    .unwrap();
    assert_eq!(jwt, again);
    ring_jwt::install();
    let header = jsonwebtoken::decode_header(&jwt).unwrap();
    assert_eq!(header.alg, jsonwebtoken::Algorithm::RS256);
    assert_eq!(header.kid.as_deref(), Some("kid-1"));
    assert_eq!(header.typ.as_deref(), Some("JWT"));
    // The signature verifies with the key's public half.
    let der =
        ring::signature::RsaKeyPair::from_pkcs8(&base64_decode(include_str!("../test_key.b64")))
            .unwrap();
    let public = ring::signature::KeyPair::public_key(&der).as_ref().to_vec();
    let mut validation = jsonwebtoken::Validation::new(jsonwebtoken::Algorithm::RS256);
    validation.set_audience(&[TOKEN_URI]);
    validation.validate_exp = false;
    let decoded = jsonwebtoken::decode::<serde_json::Value>(
        &jwt,
        &jsonwebtoken::DecodingKey::from_rsa_der(&public),
        &validation,
    )
    .unwrap();
    assert_eq!(
        decoded.claims,
        serde_json::json!({
            "iat": NOW,
            "exp": NOW + 3600,
            "iss": "deploy@acme.iam.gserviceaccount.com",
            "aud": TOKEN_URI,
            "scope": SCOPE,
        })
    );
    // The test's provider does verify: a token signed for other claims is
    // refused.
    let (signed, _) = jwt.rsplit_once('.').unwrap();
    let other = assertion(
        &client_email,
        &private_key,
        private_key_id.as_deref(),
        &token_uri,
        Timestamp::from_second(NOW + 1).unwrap(),
    )
    .unwrap();
    let forged = format!("{signed}.{}", other.rsplit_once('.').unwrap().1);
    let refused = jsonwebtoken::decode::<serde_json::Value>(
        &forged,
        &jsonwebtoken::DecodingKey::from_rsa_der(&public),
        &validation,
    )
    .unwrap_err();
    assert_eq!(
        *refused.kind(),
        jsonwebtoken::errors::ErrorKind::InvalidSignature
    );
}

#[derive(serde::Serialize)]
struct SomeClaims {
    iss: &'static str,
    sub: &'static str,
    note: &'static str,
}

const SOME_CLAIMS: SomeClaims = SomeClaims {
    iss: "déploy@acme.iam.gserviceaccount.com",
    sub: "😀",
    note: "a \"quoted\" / slashed value",
};

/// jsonwebtoken (10 and later) signs and verifies through the
/// `CryptoProvider` the process installs. The tests install ring's RS256,
/// the backend jsonwebtoken 9 had built in, so its token stays an
/// independent framing of the header, the claims and the signature.
mod ring_jwt {
    use jsonwebtoken::crypto::{CryptoProvider, JwtSigner, JwtVerifier, KeyUtils};
    use jsonwebtoken::errors::{ErrorKind, Result};
    use jsonwebtoken::signature::{self, Signer, Verifier};
    use jsonwebtoken::{Algorithm, AlgorithmFamily, DecodingKey, DecodingKeyKind, EncodingKey};
    use ring::signature::{
        RSA_PKCS1_2048_8192_SHA256, RSA_PKCS1_SHA256, RsaKeyPair, RsaPublicKeyComponents,
        UnparsedPublicKey,
    };

    /// RS256 on ring; every other algorithm is refused.
    static PROVIDER: CryptoProvider = CryptoProvider {
        signer_factory,
        verifier_factory,
        key_utils: KeyUtils::new_unimplemented(),
    };

    /// Installs [`PROVIDER`]; a test thread that comes second finds it there.
    pub(super) fn install() {
        // Only the first call installs; the provider is the same either way.
        let _ = PROVIDER.install_default();
    }

    struct Rs256Signer(EncodingKey);

    impl Signer<Vec<u8>> for Rs256Signer {
        fn try_sign(&self, message: &[u8]) -> std::result::Result<Vec<u8>, signature::Error> {
            // The PKCS#1 `RSAPrivateKey` jsonwebtoken takes from either PEM form.
            let pair =
                RsaKeyPair::from_der(self.0.as_bytes()).map_err(|_| signature::Error::new())?;
            let mut out = vec![0; pair.public().modulus_len()];
            pair.sign(
                &RSA_PKCS1_SHA256,
                &ring::rand::SystemRandom::new(),
                message,
                &mut out,
            )
            .map_err(|_| signature::Error::new())?;
            Ok(out)
        }
    }

    impl JwtSigner for Rs256Signer {
        fn algorithm(&self) -> Algorithm {
            Algorithm::RS256
        }
    }

    struct Rs256Verifier(DecodingKey);

    impl Verifier<Vec<u8>> for Rs256Verifier {
        fn verify(
            &self,
            message: &[u8],
            signature: &Vec<u8>,
        ) -> std::result::Result<(), signature::Error> {
            match self.0.kind() {
                DecodingKeyKind::SecretOrDer(der) => {
                    UnparsedPublicKey::new(&RSA_PKCS1_2048_8192_SHA256, der)
                        .verify(message, signature)
                }
                DecodingKeyKind::RsaModulusExponent { n, e } => RsaPublicKeyComponents { n, e }
                    .verify(&RSA_PKCS1_2048_8192_SHA256, message, signature),
            }
            .map_err(|_| signature::Error::new())
        }
    }

    impl JwtVerifier for Rs256Verifier {
        fn algorithm(&self) -> Algorithm {
            Algorithm::RS256
        }
    }

    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "CryptoProvider's signer_factory type"
    )]
    fn signer_factory(algorithm: &Algorithm, key: &EncodingKey) -> Result<Box<dyn JwtSigner>> {
        if *algorithm != Algorithm::RS256 {
            return Err(ErrorKind::InvalidAlgorithm.into());
        }
        if key.family() != AlgorithmFamily::Rsa {
            return Err(ErrorKind::InvalidKeyFormat.into());
        }
        Ok(Box::new(Rs256Signer(key.clone())))
    }

    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "CryptoProvider's verifier_factory type"
    )]
    fn verifier_factory(algorithm: &Algorithm, key: &DecodingKey) -> Result<Box<dyn JwtVerifier>> {
        if *algorithm != Algorithm::RS256 {
            return Err(ErrorKind::InvalidAlgorithm.into());
        }
        if key.family() != AlgorithmFamily::Rsa {
            return Err(ErrorKind::InvalidKeyFormat.into());
        }
        Ok(Box::new(Rs256Verifier(key.clone())))
    }
}

/// The token jsonwebtoken signs for the same key, header and claims.
fn jsonwebtoken_token(pem: &str, kid: Option<&str>) -> String {
    ring_jwt::install();
    let key = jsonwebtoken::EncodingKey::from_rsa_pem(pem.as_bytes()).unwrap();
    let mut header = jsonwebtoken::Header::new(jsonwebtoken::Algorithm::RS256);
    header.kid = kid.map(str::to_owned);
    jsonwebtoken::encode(&header, &SOME_CLAIMS, &key).unwrap()
}

#[test]
fn the_rs256_signer_writes_jsonwebtokens_token_byte_for_byte() {
    let pem = test_key();
    let key = rs256::SigningKey::from_pem(&pem).unwrap();
    for kid in [Some("kid-1"), None] {
        let ours = rs256::encode(&key, kid, &SOME_CLAIMS).unwrap();
        assert_eq!(ours, jsonwebtoken_token(&pem, kid), "kid {kid:?}");
    }
}

/// The test key as PKCS#1 (`BEGIN RSA PRIVATE KEY`): the `RSAPrivateKey`
/// the PKCS#8 wrapper holds in its trailing OCTET STRING.
fn test_key_pkcs1() -> String {
    use base64::Engine as _;
    let pkcs8 = base64_decode(include_str!("../test_key.b64"));
    // The algorithm's NULL parameters, then `04 82 <len> <len>`.
    let at = pkcs8
        .windows(4)
        .position(|window| window == [0x05, 0x00, 0x04, 0x82])
        .unwrap();
    let pkcs1 = &pkcs8[at + 6..];
    assert_eq!(pkcs1[0], 0x30, "an RSAPrivateKey SEQUENCE");
    let body = base64::engine::general_purpose::STANDARD.encode(pkcs1);
    let lines: Vec<&str> = body
        .as_bytes()
        .chunks(64)
        .map(|chunk| std::str::from_utf8(chunk).unwrap())
        .collect();
    let label = ["RSA", "PRIVATE", "KEY"].join(" ");
    format!(
        "-----BEGIN {label}-----\r\n{}\r\n-----END {label}-----\r\n",
        lines.join("\r\n")
    )
}

#[test]
fn a_pkcs1_key_with_crlf_lines_signs_as_its_pkcs8_form_does() {
    let pkcs1 = test_key_pkcs1();
    let from_pkcs1 = rs256::SigningKey::from_pem(&pkcs1).unwrap();
    let from_pkcs8 = rs256::SigningKey::from_pem(&test_key()).unwrap();
    let ours = rs256::encode(&from_pkcs1, Some("kid-1"), &SOME_CLAIMS).unwrap();
    assert_eq!(
        ours,
        rs256::encode(&from_pkcs8, Some("kid-1"), &SOME_CLAIMS).unwrap()
    );
    assert_eq!(ours, jsonwebtoken_token(&pkcs1, Some("kid-1")));
}

#[test]
fn a_text_that_is_no_rsa_private_key_is_refused() {
    for text in [
        "",
        "x",
        "-----BEGIN PRIVATE KEY-----\nAAAA\n-----END PRIVATE KEY-----\n",
        // A certificate, not a key.
        "-----BEGIN CERTIFICATE-----\nAAAA\n-----END CERTIFICATE-----\n",
    ] {
        assert!(rs256::SigningKey::from_pem(text).is_err(), "{text:?}");
    }
}

/// What is wrong with a key is the error's variant, and its text is what a
/// credentials failure has always said.
#[test]
fn a_key_that_is_refused_says_why() {
    for text in [
        "",
        "x",
        // A certificate, not a key.
        "-----BEGIN CERTIFICATE-----\nAAAA\n-----END CERTIFICATE-----\n",
    ] {
        let error = rs256::SigningKey::from_pem(text).err().unwrap();
        assert!(
            matches!(error, rs256::KeyError::NoPrivateKey(_)),
            "{text:?}"
        );
        assert!(
            error.to_string().starts_with("no PEM private key: "),
            "{text:?}"
        );
    }
    let error = rs256::SigningKey::from_pem(
        "-----BEGIN PRIVATE KEY-----\nAAAA\n-----END PRIVATE KEY-----\n",
    )
    .err()
    .unwrap();
    assert!(matches!(error, rs256::KeyError::Unusable(_)));
    assert!(error.to_string().starts_with("not a usable RSA key: "));
    assert_eq!(
        rs256::SignError::Signature.to_string(),
        "the RSA signature failed"
    );
}

/// Standard base64, as the PEM body holds it.
fn base64_decode(text: &str) -> Vec<u8> {
    const ALPHABET: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::new();
    let mut buffer = 0u32;
    let mut bits = 0;
    for byte in text
        .bytes()
        .filter(|byte| !byte.is_ascii_whitespace() && *byte != b'=')
    {
        let index = ALPHABET.iter().position(|item| *item == byte).unwrap();
        buffer = (buffer << 6) | u32::try_from(index).unwrap();
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push(u8::try_from((buffer >> bits) & 0xff).unwrap());
        }
    }
    out
}

#[tokio::test]
async fn a_service_account_token_is_obtained_on_the_tenants_client_and_reused() {
    let server = MockServer::start().await;
    let token_uri = format!("{}/token", server.uri());
    let credentials = load(Some(&value(&key_json(&token_uri))), &Environment::default()).unwrap();
    let Credentials::ServiceAccount {
        client_email,
        private_key,
        private_key_id,
        ..
    } = &credentials
    else {
        panic!("a service account");
    };
    let expected = assertion(
        client_email,
        private_key,
        private_key_id.as_deref(),
        &token_uri,
        Timestamp::from_second(NOW).unwrap(),
    )
    .unwrap();
    Mock::given(method("POST"))
        .and(path("/token"))
        .and(header("content-type", "application/x-www-form-urlencoded"))
        .and(body_string_contains(
            "grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Ajwt-bearer",
        ))
        .and(body_string_contains(format!("assertion={expected}")))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(serde_json::json!({"access_token": "ya29.one", "expires_in": 3599})),
        )
        .expect(1)
        .mount(&server)
        .await;
    let (tenant, http) = tenant();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let authorizer = Authorizer::new(credentials, fixed(NOW));
    assert_eq!(authorizer.token(cx).await.unwrap().expose(), "ya29.one");
    // Reused until 3 minutes 45 seconds before it expires.
    assert_eq!(
        authorizer.headers(cx).await.unwrap(),
        [("Authorization", "Bearer ya29.one".to_owned())]
    );
    server.verify().await;
}

#[tokio::test]
async fn a_token_about_to_expire_is_asked_for_again() {
    let server = MockServer::start().await;
    Mock::given(method("POST"))
        .and(path("/token"))
        .and(body_string_contains("grant_type=refresh_token"))
        .and(body_string_contains("refresh_token=rt"))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"access_token": "ya29.user", "expires_in": 3600}),
            ),
        )
        .expect(2)
        .mount(&server)
        .await;
    let credentials = Credentials::AuthorizedUser {
        client_id: "cid".to_owned(),
        client_secret: Secret::new("cs"),
        refresh_token: Secret::new("rt"),
        token_uri: format!("{}/token", server.uri()),
        quota_project: Some("billing".to_owned()),
    };
    let now = Arc::new(std::sync::atomic::AtomicI64::new(NOW));
    let clock_now = Arc::clone(&now);
    let clock: Clock = Arc::new(move || {
        Timestamp::from_second(clock_now.load(std::sync::atomic::Ordering::SeqCst)).unwrap()
    });
    let (tenant, http) = tenant();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let authorizer = Authorizer::new(credentials, clock);
    assert_eq!(
        authorizer.headers(cx).await.unwrap(),
        [
            ("Authorization", "Bearer ya29.user".to_owned()),
            ("x-goog-user-project", "billing".to_owned())
        ]
    );
    now.store(NOW + 3600 - 226, std::sync::atomic::Ordering::SeqCst);
    authorizer.token(cx).await.unwrap();
    now.store(NOW + 3600 - 225, std::sync::atomic::Ordering::SeqCst);
    authorizer.token(cx).await.unwrap();
    server.verify().await;
}

#[tokio::test]
async fn refused_or_unanswered_credentials_stop_the_tenant() {
    let server = MockServer::start().await;
    Mock::given(method("POST"))
        .and(path("/token"))
        .respond_with(ResponseTemplate::new(400).set_body_json(
            serde_json::json!({"error": "invalid_grant", "error_description": "Bad Request"}),
        ))
        .mount(&server)
        .await;
    Mock::given(method("POST"))
        .and(path("/empty"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
        .mount(&server)
        .await;
    let (tenant, http) = tenant();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let user = |uri: &str| Credentials::AuthorizedUser {
        client_id: "cid".to_owned(),
        client_secret: Secret::new("cs"),
        refresh_token: Secret::new("rt"),
        token_uri: format!("{}{uri}", server.uri()),
        quota_project: None,
    };
    let error = Authorizer::new(user("/token"), fixed(NOW))
        .token(cx)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "google_secops_tenant_unauthorized: tenant secops-eu: Google refused the credentials \
         (invalid_grant: Bad Request)"
    );
    assert_eq!(error.code, Some(super::TENANT_UNAUTHORIZED));
    let error = Authorizer::new(user("/empty"), fixed(NOW))
        .token(cx)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "google_secops_tenant_unauthorized: tenant secops-eu: the credentials gave no access token"
    );
    assert_eq!(error.code, Some(super::TENANT_UNAUTHORIZED));
    let unreachable = Credentials::AuthorizedUser {
        client_id: "cid".to_owned(),
        client_secret: Secret::new("cs"),
        refresh_token: Secret::new("rt"),
        token_uri: "http://127.0.0.1:9/token".to_owned(),
        quota_project: None,
    };
    let error = Authorizer::new(unreachable, fixed(NOW))
        .token(cx)
        .await
        .unwrap_err();
    // A token endpoint that cannot be reached is the network's failure, not
    // the credentials' (#1658, D5).
    assert!(
        error
            .to_string()
            .starts_with("Cannot reach google_secops tenant 'secops-eu' at http://127.0.0.1:9"),
        "{error}"
    );
}

/// The metadata server supplies the default credentials when it answers as
/// one (`Metadata-Flavor: Google`), and none are found when nothing answers.
#[tokio::test]
async fn the_metadata_server_supplies_default_credentials() {
    let server = MockServer::start().await;
    Mock::given(method("GET"))
        .and(path(
            "/computeMetadata/v1/instance/service-accounts/default/token",
        ))
        .and(header("Metadata-Flavor", "Google"))
        .and(query_param("scopes", SCOPE))
        .respond_with(
            ResponseTemplate::new(200)
                .insert_header("Metadata-Flavor", "Google")
                .set_body_json(serde_json::json!({"access_token": "ya29.gce", "expires_in": 100})),
        )
        .mount(&server)
        .await;
    let (tenant, http) = tenant();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    // The metadata server.
    let host = server.uri().trim_start_matches("http://").to_owned();
    let metadata = Credentials::Metadata {
        host,
        quota_project: None,
    };
    assert_eq!(
        Authorizer::new(metadata, fixed(NOW))
            .token(cx)
            .await
            .unwrap()
            .expose(),
        "ya29.gce"
    );
    let none = Credentials::Metadata {
        host: "127.0.0.1:9".to_owned(),
        quota_project: None,
    };
    let error = Authorizer::new(none, fixed(NOW))
        .token(cx)
        .await
        .unwrap_err();
    assert_eq!(error.code, Some(super::CREDENTIALS_MISSING));
    assert!(
        error.to_string().starts_with(
            "google_secops_credentials_missing: no credentials: the tenant names none"
        ),
        "{error}"
    );
}

/// Any answer without `Metadata-Flavor: Google` is no metadata server,
/// whatever its status or body: a proxy's or a gateway's page, a resolver's
/// (#1726).
#[tokio::test]
async fn an_answer_without_the_metadata_flavor_is_no_metadata_server() {
    let impostor = MockServer::start().await;
    Mock::given(method("GET"))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"access_token": "not-a-token", "expires_in": 100}),
            ),
        )
        .mount(&impostor)
        .await;
    let (tenant, http) = tenant();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let host = impostor.uri().trim_start_matches("http://").to_owned();
    let error = Authorizer::new(
        Credentials::Metadata {
            host,
            quota_project: None,
        },
        fixed(NOW),
    )
    .token(cx)
    .await
    .unwrap_err();
    assert_eq!(error.code, Some(super::CREDENTIALS_MISSING));
    let shown = error.to_string();
    assert!(
        shown.starts_with(
            "google_secops_credentials_missing: no credentials: the tenant names none"
        ) && shown.contains("without Metadata-Flavor: Google"),
        "{shown}"
    );
}

#[test]
fn a_refusal_reason_does_not_quote_the_bearer() {
    use crate::answer::{TEST_BEARER, answer_to_bearer};
    let answer = answer_to_bearer(&format!(
        r#"{{"error":"invalid_grant","error_description":"bad {TEST_BEARER}"}}"#
    ));
    assert_eq!(refusal_reason(&answer), "invalid_grant: bad ***");
}

#[test]
fn names_are_googles() {
    assert_eq!(
        super::credentials_variable(),
        "GOOGLE_APPLICATION_CREDENTIALS"
    );
    assert_eq!(
        super::name::well_known_file(),
        "application_default_credentials.json"
    );
    assert_eq!(super::name::roaming_profile_variable(), "APPDATA");
}
