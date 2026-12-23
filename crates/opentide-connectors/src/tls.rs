//! TLS for one tenant: rustls on ring, verifying or not as the tenant says.
//!
//! With verification on, a tenant trusts the system's certificates
//! (rustls-native-certs), the CA bundles the environment names
//! (`SSL_CERT_FILE`, `REQUESTS_CA_BUNDLE` and `CURL_CA_BUNDLE`: a corporate
//! proxy's CA, as in the agent proxy), and its own CA bundle when its
//! settings name one. With verification off (`ssl = false`), any certificate
//! is accepted, and an exported bundle variable does not turn it back on.

#[cfg(not(target_os = "wasi"))]
use std::path::Path;
use std::path::PathBuf;
#[cfg(not(target_os = "wasi"))]
use std::sync::{Arc, OnceLock};

#[cfg(not(target_os = "wasi"))]
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
#[cfg(not(target_os = "wasi"))]
use rustls::crypto::{CryptoProvider, WebPkiSupportedAlgorithms};
#[cfg(not(target_os = "wasi"))]
use rustls::pki_types::pem::PemObject;
#[cfg(not(target_os = "wasi"))]
use rustls::pki_types::{CertificateDer, ServerName, SubjectPublicKeyInfoDer, UnixTime};
#[cfg(not(target_os = "wasi"))]
use rustls::{
    CertificateError, ClientConfig, DigitallySignedStruct, PeerMisbehaved, RootCertStore,
    SignatureScheme,
};

use crate::Environment;
#[cfg(not(target_os = "wasi"))]
use crate::transport::SetupError;

/// The variables that name a CA bundle, in the order they are read.
pub const CA_BUNDLE_VARIABLES: [&str; 3] =
    ["SSL_CERT_FILE", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE"];

/// A tenant's TLS settings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsSettings {
    /// Verify the tenant's certificate (`ssl`, true by default).
    pub verify: bool,
    /// A CA bundle (PEM) this tenant trusts besides the system's.
    pub ca_bundle: Option<PathBuf>,
}

impl Default for TlsSettings {
    fn default() -> Self {
        Self {
            verify: true,
            ca_bundle: None,
        }
    }
}

#[cfg(not(target_os = "wasi"))]
/// The crypto provider every client uses: ring.
#[expect(
    deprecated,
    reason = "rustls 0.23.48 deprecates ring's provider for its lack of post-quantum key exchange; the workspace stays on ring, without aws-lc-rs (its C build and OpenSSL licence), until a pure-Rust provider has it"
)]
pub fn provider() -> Arc<CryptoProvider> {
    static PROVIDER: OnceLock<Arc<CryptoProvider>> = OnceLock::new();
    PROVIDER
        .get_or_init(|| Arc::new(rustls::crypto::ring::default_provider()))
        .clone()
}

#[cfg(not(target_os = "wasi"))]
/// The system's root certificates, read once per process.
fn native_roots() -> &'static [CertificateDer<'static>] {
    static ROOTS: OnceLock<Vec<CertificateDer<'static>>> = OnceLock::new();
    ROOTS.get_or_init(|| rustls_native_certs::load_native_certs().certs)
}

#[cfg(not(target_os = "wasi"))]
/// The certificates of the PEM bundle at *path*.
pub fn read_bundle(path: &Path) -> Result<Vec<CertificateDer<'static>>, SetupError> {
    let unreadable = |error: rustls::pki_types::pem::Error| SetupError::CaBundleUnreadable {
        path: path.to_owned(),
        reason: error.to_string(),
    };
    let certs: Result<Vec<_>, _> = CertificateDer::pem_file_iter(path)
        .map_err(unreadable)?
        .collect();
    let certs = certs.map_err(unreadable)?;
    if certs.is_empty() {
        return Err(SetupError::CaBundleEmpty {
            path: path.to_owned(),
        });
    }
    Ok(certs)
}

/// The CA bundles *settings* and *env* name, in order, each once.
pub fn bundles(settings: &TlsSettings, env: &Environment) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = Vec::new();
    let named = CA_BUNDLE_VARIABLES
        .iter()
        .filter_map(|name| env.get(name))
        .map(PathBuf::from)
        .chain(settings.ca_bundle.clone());
    for path in named {
        if !paths.contains(&path) {
            paths.push(path);
        }
    }
    paths
}

#[cfg(not(target_os = "wasi"))]
/// The rustls configuration of one tenant.
///
/// An environment bundle that cannot be read is skipped, as a client that
/// does not need it would not notice it; the tenant's own bundle is an
/// error.
pub fn client_config(
    settings: &TlsSettings,
    env: &Environment,
) -> Result<ClientConfig, SetupError> {
    let provider = provider();
    let builder = ClientConfig::builder_with_provider(provider.clone())
        .with_safe_default_protocol_versions()
        .map_err(SetupError::Tls)?;
    if !settings.verify {
        let verifier = AcceptAny {
            algorithms: provider.signature_verification_algorithms,
        };
        return Ok(builder
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(verifier))
            .with_no_client_auth());
    }
    let mut roots = RootCertStore::empty();
    roots.add_parsable_certificates(native_roots().iter().cloned());
    for path in bundles(settings, env) {
        let own = settings.ca_bundle.as_ref() == Some(&path);
        match read_bundle(&path) {
            Ok(certs) => {
                roots.add_parsable_certificates(certs);
            }
            Err(error) if own => return Err(error),
            Err(_) => {}
        }
    }
    Ok(builder.with_root_certificates(roots).with_no_client_auth())
}

#[cfg(not(target_os = "wasi"))]
/// Accepts any certificate (`ssl = false`): no chain, name, validity or
/// revocation check, so a self-signed, expired or X.509 version 1 certificate
/// (Splunk 9.4's `SplunkServerDefaultCert` is one) is as good as any.
///
/// The handshake's signature is still checked against the certificate's public
/// key, so a peer that does not hold the key of the certificate it presents is
/// refused. The check does not defend against an attacker who presents a
/// certificate of their own: nothing here says whose certificate it is, which
/// is what the tenant turned off.
#[derive(Debug)]
struct AcceptAny {
    algorithms: WebPkiSupportedAlgorithms,
}

#[cfg(not(target_os = "wasi"))]
impl ServerCertVerifier for AcceptAny {
    fn verify_server_cert(
        &self,
        _end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        let strict = rustls::crypto::verify_tls12_signature(message, cert, dss, &self.algorithms);
        let Err(error) = strict else {
            return strict;
        };
        // webpki refuses a certificate it does not take as a whole (version 1,
        // say), whatever its key: check the signature against the key alone.
        let Some(spki) = subject_public_key_info(cert) else {
            return Err(error);
        };
        self.verify_tls12_with_key(message, spki, dss)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        let strict = rustls::crypto::verify_tls13_signature(message, cert, dss, &self.algorithms);
        let Err(error) = strict else {
            return strict;
        };
        let Some(spki) = subject_public_key_info(cert) else {
            return Err(error);
        };
        rustls::crypto::verify_tls13_signature_with_raw_key(
            message,
            &SubjectPublicKeyInfoDer::from(spki),
            dss,
            &self.algorithms,
        )
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.algorithms.supported_schemes()
    }
}

#[cfg(not(target_os = "wasi"))]
impl AcceptAny {
    /// `verify_tls12_signature` on a bare `SubjectPublicKeyInfo`: the
    /// algorithms of the scheme, each tried against the key, as webpki does
    /// with a certificate.
    fn verify_tls12_with_key(
        &self,
        message: &[u8],
        spki: &[u8],
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        let bad = || rustls::Error::InvalidCertificate(CertificateError::BadSignature);
        let candidates = self
            .algorithms
            .mapping
            .iter()
            .find(|(scheme, _)| *scheme == dss.scheme)
            .map(|(_, algorithms)| *algorithms)
            .ok_or(rustls::Error::PeerMisbehaved(
                PeerMisbehaved::SignedHandshakeWithUnadvertisedSigScheme,
            ))?;
        let (algorithm_id, key) = split_public_key_info(spki).ok_or_else(bad)?;
        let valid = candidates.iter().any(|algorithm| {
            algorithm.public_key_alg_id().as_ref() == algorithm_id
                && algorithm
                    .verify_signature(key, message, dss.signature())
                    .is_ok()
        });
        if valid {
            Ok(HandshakeSignatureValid::assertion())
        } else {
            Err(bad())
        }
    }
}

#[cfg(not(target_os = "wasi"))]
/// One DER element at the start of *input*: its tag, its content and what
/// follows it. `None` for anything but a definite length of up to four bytes
/// and a tag below 31, which no certificate field needs.
fn der_element(input: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&tag, rest) = input.split_first()?;
    if tag & 0x1f == 0x1f {
        return None;
    }
    let (&first, rest) = rest.split_first()?;
    let (length, rest) = if first < 0x80 {
        (usize::from(first), rest)
    } else {
        let count = usize::from(first & 0x7f);
        if count == 0 || count > 4 {
            return None;
        }
        let bytes = rest.get(..count)?;
        let length = bytes
            .iter()
            .fold(0_usize, |length, &byte| (length << 8) | usize::from(byte));
        (length, rest.get(count..)?)
    };
    Some((tag, rest.get(..length)?, rest.get(length..)?))
}

#[cfg(not(target_os = "wasi"))]
/// The `SubjectPublicKeyInfo` (whole element, header included) of a
/// certificate, read without webpki's checks of the certificate as a whole:
/// its version (a version 1 certificate has no field for it), extensions and
/// names are not looked at. `None` when the bytes are not a certificate's
/// shape.
fn subject_public_key_info<'a>(cert: &'a CertificateDer<'_>) -> Option<&'a [u8]> {
    const SEQUENCE: u8 = 0x30;
    const VERSION: u8 = 0xa0;
    let (tag, certificate, _) = der_element(cert.as_ref())?;
    if tag != SEQUENCE {
        return None;
    }
    let (tag, tbs, _) = der_element(certificate)?;
    if tag != SEQUENCE {
        return None;
    }
    let mut fields = tbs;
    let (tag, _, rest) = der_element(fields)?;
    if tag == VERSION {
        fields = rest;
    }
    // serialNumber, signature, issuer, validity, subject.
    for _ in 0..5 {
        fields = der_element(fields)?.2;
    }
    let (tag, _, rest) = der_element(fields)?;
    if tag != SEQUENCE {
        return None;
    }
    fields.get(..fields.len().checked_sub(rest.len())?)
}

#[cfg(not(target_os = "wasi"))]
/// A `SubjectPublicKeyInfo`'s `AlgorithmIdentifier` (its content, as
/// `SignatureVerificationAlgorithm::public_key_alg_id` gives it) and its
/// `subjectPublicKey` (the bit string's bytes).
fn split_public_key_info(spki: &[u8]) -> Option<(&[u8], &[u8])> {
    const SEQUENCE: u8 = 0x30;
    const BIT_STRING: u8 = 0x03;
    let (tag, content, _) = der_element(spki)?;
    if tag != SEQUENCE {
        return None;
    }
    let (tag, algorithm, rest) = der_element(content)?;
    if tag != SEQUENCE {
        return None;
    }
    let (tag, bits, _) = der_element(rest)?;
    match (tag, bits.split_first()) {
        (BIT_STRING, Some((0, key))) => Some((algorithm, key)),
        _ => None,
    }
}

#[cfg(all(test, not(target_os = "wasi")))]
mod tests {
    use super::*;

    #[test]
    fn a_bundle_that_does_not_read_or_holds_nothing_is_a_typed_setup_error() {
        let dir = tempfile::tempdir().unwrap();
        let missing = dir.path().join("absente-é😀.pem");
        let error = read_bundle(&missing).unwrap_err();
        let SetupError::CaBundleUnreadable { path, reason } = &error else {
            panic!("{error:?}");
        };
        assert_eq!(path, &missing);
        assert_eq!(
            error.to_string(),
            format!("cannot read the CA bundle {}: {reason}", missing.display())
        );
        let empty = dir.path().join("vide-é😀.pem");
        std::fs::write(&empty, "no certificate here\n").unwrap();
        let error = read_bundle(&empty).unwrap_err();
        assert!(
            matches!(&error, SetupError::CaBundleEmpty { path } if path == &empty),
            "{error:?}"
        );
        assert_eq!(
            error.to_string(),
            format!("the CA bundle {} holds no certificate", empty.display())
        );
    }

    #[expect(
        clippy::unwrap_used,
        reason = "a test helper: a failed set-up is a failure"
    )]
    fn fixture(pem: &str) -> CertificateDer<'static> {
        CertificateDer::from_pem_slice(pem.as_bytes()).unwrap()
    }

    #[test]
    fn the_public_key_of_a_certificate_is_read_whatever_its_version() {
        // A version 3 certificate (the test CA's, ECDSA P-384).
        let ca = opentide_cassette::tls::TestCa::new().unwrap();
        let v3 = ca.der();
        let spki = subject_public_key_info(v3).unwrap();
        let (algorithm, key) = split_public_key_info(spki).unwrap();
        // The bit string is an uncompressed point; the identifier is
        // `id-ecPublicKey` and `secp384r1`.
        assert_eq!(key.len(), 97);
        assert_eq!(key.first(), Some(&4));
        assert_eq!(algorithm.len(), 16);
        // Version 1 certificates: no version field to skip.
        let rsa = fixture(include_str!("../tests/fixtures/tls/v1-rsa.crt"));
        let (algorithm, key) =
            split_public_key_info(subject_public_key_info(&rsa).unwrap()).unwrap();
        assert_eq!(
            algorithm.len(),
            13,
            "rsaEncryption with its null parameters"
        );
        assert_eq!(key.len(), 270, "an RSAPublicKey of 2048 bits");
        let ecdsa = fixture(include_str!("../tests/fixtures/tls/v1-ecdsa.crt"));
        let (_, key) = split_public_key_info(subject_public_key_info(&ecdsa).unwrap()).unwrap();
        assert_eq!(key.len(), 65);
    }

    #[test]
    fn bytes_that_are_not_a_certificate_have_no_public_key_and_do_not_panic() {
        let cert = fixture(include_str!("../tests/fixtures/tls/v1-rsa.crt"));
        let der = cert.as_ref();
        assert!(subject_public_key_info(&cert).is_some());
        for end in 0..der.len() {
            let prefix = CertificateDer::from(der.get(..end).unwrap().to_vec());
            assert!(subject_public_key_info(&prefix).is_none(), "{end} bytes");
        }
        // Each byte flipped: something or nothing, never a panic.
        for index in 0..der.len() {
            let mut flipped = der.to_vec();
            *flipped.get_mut(index).unwrap() ^= 0xff;
            let _ = subject_public_key_info(&CertificateDer::from(flipped));
        }
        assert_eq!(der_element(&[0x30, 0x80, 0x00, 0x00]), None, "indefinite");
        // Nor is it a length of 128 when that many bytes follow.
        let mut indefinite = vec![0x30, 0x80];
        indefinite.resize(2 + 128, 0);
        assert_eq!(der_element(&indefinite), None, "indefinite, 128 bytes");
        assert_eq!(
            der_element(&[0x30, 0x85, 1, 0, 0, 0, 0]),
            None,
            "five length bytes"
        );
        assert_eq!(der_element(&[0x1f, 0x01, 0x00]), None, "a high tag number");
        // A length of five bytes is refused even when its value would fit; four are read.
        assert_eq!(
            der_element(&[0x04, 0x85, 0, 0, 0, 0, 0x01, 0xaa]),
            None,
            "five length bytes, the first four zero"
        );
        assert_eq!(
            der_element(&[0x04, 0x84, 0, 0, 0, 0x01, 0xaa]),
            Some((0x04, &[0xaa][..], &[][..])),
            "four length bytes"
        );
        assert_eq!(
            der_element(&[0x30, 0x02, 0x01]),
            None,
            "a length past the end"
        );
        assert_eq!(
            der_element(&[0x04, 0x81, 0x01, 0xaa, 0xbb]),
            Some((0x04, &[0xaa][..], &[0xbb][..])),
            "a long form length"
        );
        // A bit string with unused bits is not a key.
        assert_eq!(
            split_public_key_info(&[0x30, 0x07, 0x30, 0x00, 0x03, 0x03, 0x01, 0xaa, 0xbb]),
            None
        );
    }

    #[test]
    fn the_tenants_own_bundle_fails_the_config_and_an_environments_is_skipped() {
        let dir = tempfile::tempdir().unwrap();
        let missing = dir.path().join("absente.pem");
        let own = TlsSettings {
            verify: true,
            ca_bundle: Some(missing.clone()),
        };
        let error = client_config(&own, &Environment::default()).unwrap_err();
        assert!(
            matches!(&error, SetupError::CaBundleUnreadable { path, .. } if path == &missing),
            "{error:?}"
        );
        let env = Environment::from_pairs([("SSL_CERT_FILE", missing.display().to_string())]);
        assert!(client_config(&TlsSettings::default(), &env).is_ok());
    }
}
