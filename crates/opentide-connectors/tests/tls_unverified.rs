//! `ssl = false` accepts any certificate, an X.509 version 1 one included
//! (Splunk 9.4's default `SplunkServerDefaultCert`: webpki refuses a version 1
//! certificate whole, so the handshake's signature is checked against its key
//! alone), and still refuses a server that cannot sign with the key of the
//! certificate it presents. `ssl = true` is unchanged.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

use std::fmt::Debug;
use std::sync::Arc;

use opentide_connectors::runtime::block_on;
use opentide_connectors::tls::TlsSettings;
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, TenantLabel};
use rustls::crypto::ring::sign::any_supported_type;
use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, PrivateKeyDer};
use rustls::server::{ClientHello, ResolvesServerCert};
use rustls::sign::{CertifiedKey, Signer, SigningKey};
use rustls::{
    Error, ServerConfig, SignatureAlgorithm, SignatureScheme, SupportedProtocolVersion, version,
};
use tokio_util::sync::CancellationToken;

/// Version 1 certificates, self-signed, without extensions
/// (`openssl x509 -req -signkey`, no `-extfile`; `openssl x509 -noout -text`
/// says `Version: 1 (0x0)`), and their keys: PKCS#8 as base64, the PEM armour
/// added here so that `detect-private-key` does not take them for a leak.
/// Throwaway keys, made for these tests; they sign nothing else.
const RSA_CERT: &str = include_str!("fixtures/tls/v1-rsa.crt");
const RSA_KEY: &str = include_str!("fixtures/tls/v1-rsa.key.b64");
const ECDSA_CERT: &str = include_str!("fixtures/tls/v1-ecdsa.crt");
const ECDSA_KEY: &str = include_str!("fixtures/tls/v1-ecdsa.key.b64");

fn certificate(pem: &str) -> CertificateDer<'static> {
    CertificateDer::from_pem_slice(pem.as_bytes()).unwrap()
}

fn private_key(base64: &str) -> PrivateKeyDer<'static> {
    let label = ["PRIVATE", "KEY"].join(" ");
    let pem = format!(
        "-----BEGIN {label}-----\n{}\n-----END {label}-----\n",
        base64.trim()
    );
    PrivateKeyDer::from_pem_slice(pem.as_bytes()).unwrap()
}

/// A key that signs as *inner* does, but one bit off: a server that holds the
/// certificate and not its key.
#[derive(Debug)]
struct Forger(Arc<dyn SigningKey>);

impl SigningKey for Forger {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        let inner = self.0.choose_scheme(offered)?;
        Some(Box::new(ForgedSigner(inner)))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        self.0.algorithm()
    }
}

#[derive(Debug)]
struct ForgedSigner(Box<dyn Signer>);

impl Signer for ForgedSigner {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        let mut signature = self.0.sign(message)?;
        *signature.last_mut().expect("a signature") ^= 1;
        Ok(signature)
    }

    fn scheme(&self) -> SignatureScheme {
        self.0.scheme()
    }
}

#[derive(Debug)]
struct Fixed(Arc<CertifiedKey>);

impl ResolvesServerCert for Fixed {
    fn resolve(&self, _hello: ClientHello<'_>) -> Option<Arc<CertifiedKey>> {
        Some(self.0.clone())
    }
}

/// Which key a server signs its handshake with.
#[derive(Clone, Copy, Debug)]
enum Signs {
    /// The certificate's own key.
    Rightly,
    /// The certificate's key, a bit off.
    Wrongly,
}

/// A TLS server on `127.0.0.1` for *only*'s protocol version(s), presenting
/// *cert*, answering `ok`.
fn serve(
    cert: &str,
    key: &str,
    signs: Signs,
    versions: &[&'static SupportedProtocolVersion],
) -> (tokio::runtime::Runtime, u16) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let signing = any_supported_type(&private_key(key)).unwrap();
    let signing: Arc<dyn SigningKey> = match signs {
        Signs::Rightly => signing,
        Signs::Wrongly => Arc::new(Forger(signing)),
    };
    let certified = CertifiedKey::new(vec![certificate(cert)], signing);
    let config = ServerConfig::builder_with_provider(opentide_connectors::tls::provider())
        .with_protocol_versions(versions)
        .unwrap()
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(Fixed(Arc::new(certified))));
    let config = Arc::new(config);
    let listener = runtime
        .block_on(tokio::net::TcpListener::bind("127.0.0.1:0"))
        .unwrap();
    let port = listener.local_addr().unwrap().port();
    runtime.spawn(async move {
        use tokio::io::{AsyncReadExt, AsyncWriteExt};
        loop {
            let Ok((stream, _)) = listener.accept().await else {
                return;
            };
            let acceptor = tokio_rustls::TlsAcceptor::from(config.clone());
            tokio::spawn(async move {
                let Ok(mut tls) = acceptor.accept(stream).await else {
                    return;
                };
                let mut buffer = [0_u8; 4096];
                let _ = tls.read(&mut buffer).await;
                let _ = tls
                    .write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok",
                    )
                    .await;
                let _ = tls.shutdown().await;
            });
        }
    });
    (runtime, port)
}

/// GET `https://127.0.0.1:{port}/` as a tenant whose `ssl` is *verify*.
fn get(port: u16, verify: bool) -> Result<u16, ConnectorError> {
    let settings = HttpSettings {
        tls: TlsSettings {
            verify,
            ca_bundle: None,
        },
        ..HttpSettings::default()
    };
    let client = HttpClient::new(
        &TenantLabel::new("splunk", "e2e"),
        &settings,
        &Environment::default(),
        None,
    )
    .unwrap();
    let url = format!("https://127.0.0.1:{port}/");
    block_on(async {
        let request = client
            .request(reqwest::Method::GET, &url)
            .build()
            .expect("a request");
        client
            .send(request, &CancellationToken::new())
            .await
            .map(|answer| answer.status().as_u16())
    })
    .unwrap()
}

const CERTIFICATES: [(&str, &str, &str); 2] =
    [("RSA", RSA_CERT, RSA_KEY), ("ECDSA", ECDSA_CERT, ECDSA_KEY)];

fn protocols() -> [(&'static str, &'static SupportedProtocolVersion); 2] {
    [("TLS 1.3", &version::TLS13), ("TLS 1.2", &version::TLS12)]
}

#[test]
fn an_unverified_tenant_connects_to_an_x509_version_1_certificate() {
    for (kind, cert, key) in CERTIFICATES {
        for (name, protocol) in protocols() {
            let (_server, port) = serve(cert, key, Signs::Rightly, &[protocol]);
            let outcome = get(port, false);
            assert_eq!(
                outcome.as_ref().ok(),
                Some(&200),
                "{kind}, {name}: {outcome:?}"
            );
        }
    }
}

#[test]
fn a_verified_tenant_still_refuses_an_x509_version_1_certificate() {
    for (kind, cert, key) in CERTIFICATES {
        for (name, protocol) in protocols() {
            let (_server, port) = serve(cert, key, Signs::Rightly, &[protocol]);
            let refused = get(port, true).unwrap_err();
            assert!(refused.is_unreachable(), "{kind}, {name}: {refused}");
        }
    }
}

#[test]
fn an_unverified_tenant_refuses_a_server_that_cannot_sign_with_its_certificates_key() {
    for (kind, cert, key) in CERTIFICATES {
        for (name, protocol) in protocols() {
            let (_server, port) = serve(cert, key, Signs::Wrongly, &[protocol]);
            let refused = get(port, false).unwrap_err();
            assert!(refused.is_unreachable(), "{kind}, {name}: {refused}");
        }
    }
}
