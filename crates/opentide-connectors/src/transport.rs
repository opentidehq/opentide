//! The wire under every tenant's [`HttpClient`](crate::http::HttpClient): one
//! trait, [`Transport`], that sends a whole [`Request`] and returns a whole
//! [`Response`] (W2, `docs/engine/connector-transport.md`).
//!
//! Two implementations:
//!
//! - `ReqwestTransport` (every target but WASI, the default): reqwest on rustls, with the
//!   tenant's TLS, CA bundles, proxies, connect and read timeouts; HTTP/2
//!   when the tenant offers it (ALPN), else HTTP/1.1.
//!   It is the client opentide always had, moved under the trait: what it
//!   sends and how it fails are unchanged, so the cassettes and goldens are.
//! - a transport the run installs ([`install`]): `opentide serve` installs
//!   one that asks its client to make each request (`opentide/fetch`), for
//!   the WASI build, where the host gives the process no sockets and the
//!   editor's own HTTP stack makes the call.
//!
//! What stays above the trait, in `HttpClient`, for both: the retries, the
//! in-flight limit, cancellation and the mapping to
//! [`ConnectorError`](crate::ConnectorError). A transport only reports which
//! way an exchange failed ([`TransportFailure`]).

use std::fmt;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;
#[cfg(not(target_os = "wasi"))]
use std::time::Instant;

use tokio_util::sync::CancellationToken;

use crate::connector::BoxFuture;
use crate::http::HttpSettings;
use crate::proxy::ProxySettings;
use crate::{Environment, TenantLabel};

pub use http::header::{self, HeaderMap, HeaderName, HeaderValue};
pub use http::{Method, StatusCode};

/// A request, whole: method, URL, headers in the order written, its body,
/// the request's own timeout when it sets one (HarfangLab's telemetry
/// search), and whether it may be sent again after an answer when that is
/// not its method's (Sysdig's versioned `PUT`).
///
/// Its `Debug` shows the URL without its query or credentials, the header
/// names without their values, and the body's length only.
#[derive(Clone)]
pub struct Request {
    method: Method,
    url: url::Url,
    headers: HeaderMap,
    body: Option<Vec<u8>>,
    timeout: Option<Duration>,
    idempotent: Option<bool>,
    read_only: bool,
}

/// The headers that carry a credential (#1142): marked sensitive when set,
/// so no `Debug` and no HTTP/2 header table shows or keeps their value.
///
/// A backstop: a connector marks its own credential header with
/// [`RequestBuilder::secret_header`], whatever the platform calls it, and
/// [`Credentials::of`](crate::answer::Credentials::of) masks every header
/// marked so. This list catches a `header` call that names a credential
/// header and forgets to say so (#2793: Datadog's `DD-API-KEY`).
const CREDENTIAL_HEADERS: [&str; 7] = [
    "authorization",
    "proxy-authorization",
    "cookie",
    "x-auth-token",
    "x-api-key",
    "dd-api-key",
    "dd-application-key",
];

/// Whether *name* carries a credential ([`CREDENTIAL_HEADERS`]).
pub(crate) fn is_credential_header(name: &HeaderName) -> bool {
    CREDENTIAL_HEADERS.contains(&name.as_str())
}

/// *url* as `Debug` output shows it: scheme, host, port and path only. The
/// query (an API key or token passed as a parameter), the userinfo and the
/// fragment are never printed (#2847).
pub(crate) fn url_shown(url: &url::Url) -> String {
    let mut shown = url.clone();
    shown.set_query(None);
    shown.set_fragment(None);
    let _ = shown.set_username("");
    let _ = shown.set_password(None);
    shown.to_string()
}

/// *headers* as `Debug` output shows them: the names only, since a value may
/// be a session, token or cookie whatever its name (#2847).
fn header_names(headers: &HeaderMap) -> Vec<&str> {
    headers.keys().map(HeaderName::as_str).collect()
}

impl std::fmt::Debug for Request {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Request")
            .field("method", &self.method)
            .field("url", &url_shown(&self.url))
            .field("header_names", &header_names(&self.headers))
            .field("body_bytes", &self.body.as_ref().map(Vec::len))
            .field("timeout", &self.timeout)
            .field("idempotent", &self.idempotent)
            .field("read_only", &self.read_only)
            .finish()
    }
}

impl Request {
    /// A request of *method* to *url*, no header, no body.
    pub fn new(method: Method, url: url::Url) -> Self {
        Self {
            method,
            url,
            headers: HeaderMap::new(),
            body: None,
            timeout: None,
            idempotent: None,
            read_only: false,
        }
    }

    /// Its method.
    pub fn method(&self) -> &Method {
        &self.method
    }

    /// Its URL.
    pub fn url(&self) -> &url::Url {
        &self.url
    }

    /// Its headers.
    pub fn headers(&self) -> &HeaderMap {
        &self.headers
    }

    /// Its headers, to change.
    pub fn headers_mut(&mut self) -> &mut HeaderMap {
        &mut self.headers
    }

    /// Its body; `None` for a request without one.
    pub fn body(&self) -> Option<&[u8]> {
        self.body.as_deref()
    }

    /// Sets its body.
    pub fn set_body(&mut self, body: Option<Vec<u8>>) {
        self.body = body;
    }

    /// Its own timeout, when it has one.
    pub fn timeout(&self) -> Option<Duration> {
        self.timeout
    }

    /// Sets its own timeout.
    pub fn set_timeout(&mut self, timeout: Option<Duration>) {
        self.timeout = timeout;
    }

    /// Whether sending it twice leaves the tenant as sending it once, so
    /// that a transient answer may be retried: its method's
    /// ([`RetryPolicy::is_idempotent`](crate::retry::RetryPolicy::is_idempotent))
    /// unless [`set_idempotent`](Self::set_idempotent) said otherwise.
    pub fn is_idempotent(&self) -> bool {
        self.idempotent
            .unwrap_or_else(|| crate::retry::RetryPolicy::is_idempotent(&self.method))
    }

    /// Marks it idempotent or not, whatever its method: a `PUT` that
    /// carries the version it replaces (optimistic concurrency) is not, as
    /// a second copy after the tenant applied the first names a stale
    /// version.
    pub fn set_idempotent(&mut self, idempotent: bool) {
        self.idempotent = Some(idempotent);
    }

    /// Whether it changes nothing on the tenant, whatever its method: a
    /// `GET`, `HEAD` or `OPTIONS`, or a request marked so
    /// ([`set_read_only`](Self::set_read_only)).
    pub fn is_read_only(&self) -> bool {
        self.read_only || matches!(self.method, Method::GET | Method::HEAD | Method::OPTIONS)
    }

    /// Marks a request that changes nothing on the tenant although its
    /// method could (a sign-in's `POST`, a query check's): what
    /// [`HttpClient::writes_taken`](crate::HttpClient::writes_taken) does
    /// not count.
    pub fn set_read_only(&mut self, read_only: bool) {
        self.read_only = read_only;
    }

    #[cfg(not(target_os = "wasi"))]
    fn into_reqwest(self) -> reqwest::Request {
        let mut request = reqwest::Request::new(self.method, self.url);
        *request.headers_mut() = self.headers;
        *request.body_mut() = self.body.map(reqwest::Body::from);
        *request.timeout_mut() = self.timeout;
        request
    }
}

/// Why a request could not be built: its URL or a header does not parse. Its
/// text never carries the request's URL (which may hold a credential).
#[derive(Clone, Debug)]
pub struct BuildError {
    message: String,
}

impl BuildError {
    /// Its text, without the request's URL.
    #[must_use]
    pub fn describe(self) -> String {
        self.message
    }
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for BuildError {}

/// A request being written ([`crate::http::HttpClient::request`]): a URL or
/// header that does not parse is kept as the error [`build`](Self::build)
/// answers with.
#[derive(Debug)]
pub struct RequestBuilder {
    request: Result<Request, String>,
}

impl RequestBuilder {
    pub(crate) fn new(method: Method, url: &str) -> Self {
        // A `.` or `..` segment (`%2e` too) would send the request, with the
        // tenant's credentials, to another path (#2602): proved in
        // `opentide_compile::path`.
        if opentide_compile::path::has_dot_segment(url.as_bytes()) {
            return Self {
                request: Err(
                    "builder error: the URL's path has a `.` or `..` segment, which \
                               would send the request to another path"
                        .to_owned(),
                ),
            };
        }
        Self {
            request: url::Url::parse(url)
                .map_err(|error| format!("builder error: {error}"))
                // `mailto:x`, `file:///x` and `data:` name no host to ask.
                .and_then(|url| {
                    if url.has_host() {
                        Ok(Request::new(method, url))
                    } else {
                        Err("builder error: URL scheme is not allowed".to_owned())
                    }
                }),
        }
    }

    /// Adds a header (a repeated name adds a value).
    #[must_use]
    pub fn header<K, V>(self, name: K, value: V) -> Self
    where
        HeaderName: TryFrom<K>,
        <HeaderName as TryFrom<K>>::Error: Into<http::Error>,
        HeaderValue: TryFrom<V>,
        <HeaderValue as TryFrom<V>>::Error: Into<http::Error>,
    {
        self.with(|request| {
            let name = HeaderName::try_from(name)
                .map_err(|error| format!("builder error: {}", error.into()))?;
            let mut value = HeaderValue::try_from(value)
                .map_err(|error| format!("builder error: {}", error.into()))?;
            if is_credential_header(&name) {
                value.set_sensitive(true);
            }
            request.headers.append(name, value);
            Ok(())
        })
    }

    /// Adds a header whose value is a credential, whatever its name: the
    /// value is marked sensitive, so its `Debug` is hidden and
    /// [`Credentials::of`](crate::answer::Credentials::of) masks it in every
    /// quote of an answer. A connector sends each credential it holds through
    /// here, never through [`header`](Self::header) (#2793).
    #[must_use]
    pub fn secret_header<K, V>(self, name: K, value: V) -> Self
    where
        HeaderName: TryFrom<K>,
        <HeaderName as TryFrom<K>>::Error: Into<http::Error>,
        HeaderValue: TryFrom<V>,
        <HeaderValue as TryFrom<V>>::Error: Into<http::Error>,
    {
        self.with(|request| {
            let name = HeaderName::try_from(name)
                .map_err(|error| format!("builder error: {}", error.into()))?;
            let mut value = HeaderValue::try_from(value)
                .map_err(|error| format!("builder error: {}", error.into()))?;
            value.set_sensitive(true);
            request.headers.append(name, value);
            Ok(())
        })
    }

    /// Sets `Authorization: Basic` for *username* and *password* (an absent
    /// password is empty): the value is marked sensitive.
    #[must_use]
    pub fn basic_auth(self, username: &str, password: Option<&str>) -> Self {
        self.with(|request| {
            use base64::Engine as _;
            let pair = format!("{username}:{}", password.unwrap_or(""));
            let encoded = base64::engine::general_purpose::STANDARD.encode(pair);
            let mut value = HeaderValue::try_from(format!("Basic {encoded}"))
                .map_err(|error| format!("builder error: {error}"))?;
            value.set_sensitive(true);
            request.headers.insert(header::AUTHORIZATION, value);
            Ok(())
        })
    }

    /// Sets the body.
    #[must_use]
    pub fn body(self, body: impl Into<Vec<u8>>) -> Self {
        let body: Vec<u8> = body.into();
        self.with(|request| {
            request.body = Some(body);
            Ok(())
        })
    }

    /// Marks the request as one that changes nothing on the tenant
    /// ([`Request::set_read_only`]).
    #[must_use]
    pub fn read_only(self) -> Self {
        self.with(|request| {
            request.read_only = true;
            Ok(())
        })
    }

    /// Marks the request idempotent whatever its method
    /// ([`Request::set_idempotent`]): a query `POST` that only reads, so a
    /// transient answer (408, 429, 502, 503, 504) is sent again as a `GET`'s
    /// is (#3425).
    #[must_use]
    pub fn idempotent(self) -> Self {
        self.with(|request| {
            request.idempotent = Some(true);
            Ok(())
        })
    }

    /// Marks the request not idempotent whatever its method: not even a `GET` is
    /// sent again by the transport after a transient answer, because the caller's
    /// own loop, on its pacer, owns the resends (a backtest).
    #[must_use]
    pub fn not_idempotent(self) -> Self {
        self.with(|request| {
            request.idempotent = Some(false);
            Ok(())
        })
    }

    /// Sets this request's own timeout, in place of the tenant's read timeout.
    #[must_use]
    pub fn timeout(self, timeout: Duration) -> Self {
        self.with(|request| {
            request.timeout = Some(timeout);
            Ok(())
        })
    }

    /// Changes the request, unless an earlier step already failed.
    fn with(self, change: impl FnOnce(&mut Request) -> Result<(), String>) -> Self {
        Self {
            request: self.request.and_then(|mut request| {
                change(&mut request)?;
                Ok(request)
            }),
        }
    }

    /// The request.
    ///
    /// # Errors
    ///
    /// Its URL or a header does not parse.
    pub fn build(self) -> Result<Request, BuildError> {
        self.request.map_err(|message| BuildError { message })
    }
}

/// An answer: its status, headers and URL, how long it took to come, and
/// its body, read whole, or why it could not be.
///
/// Its `Debug` shows the status, the URL's scheme, host and path, the header
/// names, the timings, and the body's length or the failure's kind: never the
/// query, a header value or a byte of the body, which may be a key, a session
/// or an access token (#2847).
pub struct Response {
    status: StatusCode,
    headers: HeaderMap,
    url: url::Url,
    elapsed: Duration,
    reading: Duration,
    body: Result<Vec<u8>, TransportFailure>,
    earlier_copy_may_have_run: bool,
}

impl std::fmt::Debug for Response {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut debug = f.debug_struct("Response");
        debug
            .field("status", &self.status)
            .field("url", &url_shown(&self.url))
            .field("header_names", &header_names(&self.headers))
            .field("elapsed", &self.elapsed)
            .field("reading", &self.reading);
        match &self.body {
            Ok(body) => debug.field("body_bytes", &body.len()),
            Err(failure) => debug.field("body_failure", &failure.kind()),
        };
        debug.field("earlier_copy_may_have_run", &self.earlier_copy_may_have_run);
        debug.finish()
    }
}

impl Response {
    /// An answer as a transport received it: *elapsed* from sending the
    /// request to its headers, *reading* spent reading its body.
    pub fn new(
        status: StatusCode,
        headers: HeaderMap,
        url: url::Url,
        (elapsed, reading): (Duration, Duration),
        body: Result<Vec<u8>, TransportFailure>,
    ) -> Self {
        Self {
            status,
            headers,
            url,
            elapsed,
            reading,
            body,
            earlier_copy_may_have_run: false,
        }
    }

    /// Whether an earlier copy of this request, which
    /// [`HttpClient`](crate::HttpClient) sent again, may have run on the
    /// tenant: a gateway answered it (408, 502, 503 or 504). A `404` to a
    /// `DELETE` then may be that copy's work. `false` for the first send, and
    /// after copies that were not taken (never sent, or a `429`).
    pub fn earlier_copy_may_have_run(&self) -> bool {
        self.earlier_copy_may_have_run
    }

    /// Says an earlier copy of the request may have run.
    pub(crate) fn mark_earlier_copy(&mut self, may_have_run: bool) {
        self.earlier_copy_may_have_run = may_have_run;
    }

    /// How long reading its body took.
    pub fn reading(&self) -> Duration {
        self.reading
    }

    /// Its status.
    pub fn status(&self) -> StatusCode {
        self.status
    }

    /// Its headers.
    pub fn headers(&self) -> &HeaderMap {
        &self.headers
    }

    /// The URL that answered, after redirects.
    pub fn url(&self) -> &url::Url {
        &self.url
    }

    /// From sending the request to the answer's headers (`requests`'
    /// `elapsed`).
    pub fn elapsed(&self) -> Duration {
        self.elapsed
    }

    /// Its body, or why it could not be read.
    pub fn into_body(self) -> Result<Vec<u8>, TransportFailure> {
        self.body
    }
}

/// Which way an exchange failed, before
/// [`HttpClient`](crate::http::HttpClient) names the tenant
/// ([`ConnectorError`](crate::ConnectorError)) and decides on a retry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransportFailure {
    /// No connection: refused, DNS, the proxy, or the connect limit. Sent
    /// again when the tenant's retry policy allows.
    Connect {
        /// What failed, without the URL.
        reason: String,
    },
    /// Connected, then no answer (or no more of it) within the read limit.
    Timeout,
    /// The whole exchange ran past its deadline
    /// (`ReqwestTransport`'s [`DEADLINE_READ_TIMEOUTS`]): the answer kept
    /// coming, but did not finish in time. Reported as a timeout, with the
    /// deadline's length.
    Deadline {
        /// How long the exchange was given.
        after: Duration,
    },
    /// The tenant's certificate was refused during the TLS handshake (the
    /// tenant's TLS settings do not trust it): the request was never sent.
    /// Never sent again: it would fail the same way.
    CertificateRefused {
        /// What failed, without the URL.
        reason: String,
    },
    /// The request could not reach the tenant for another reason: a URL,
    /// header or setting the transport refuses, or a connection dropped
    /// while the request was sent (it may have been taken). Never sent
    /// again: it would fail the same way.
    Unreachable {
        /// What failed, without the URL.
        reason: String,
    },
    /// The answer could not be read, or its body is larger than
    /// [`MAX_BODY_BYTES`].
    Answer {
        /// What failed, without the URL.
        reason: String,
    },
    /// The run was cancelled.
    Cancelled,
}

impl TransportFailure {
    /// Which way it failed, without the reason's text.
    fn kind(&self) -> &'static str {
        match self {
            Self::Connect { .. } => "connect",
            Self::Timeout => "timeout",
            Self::Deadline { .. } => "deadline",
            Self::CertificateRefused { .. } => "certificate refused",
            Self::Unreachable { .. } => "unreachable",
            Self::Answer { .. } => "answer",
            Self::Cancelled => "cancelled",
        }
    }
}

/// The wire of one tenant.
pub trait Transport: Send + Sync + fmt::Debug {
    /// Sends *request* and reads its answer whole; stops with
    /// [`TransportFailure::Cancelled`] when *cancel* fires.
    fn execute<'a>(
        &'a self,
        request: Request,
        cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>>;
}

/// Why a tenant's transport cannot be made: a setting it cannot honour. Its
/// text is the tenant's setup failure ([`crate::ConnectorError::Setup`]).
#[derive(Debug, thiserror::Error)]
pub enum SetupError {
    /// The tenant's own CA bundle cannot be read (an environment's bundle
    /// that cannot is skipped).
    #[error("cannot read the CA bundle {}: {reason}", path.display())]
    CaBundleUnreadable {
        /// The bundle's path.
        path: PathBuf,
        /// Why it cannot be read.
        reason: String,
    },
    /// The tenant's own CA bundle holds no certificate.
    #[error("the CA bundle {} holds no certificate", path.display())]
    CaBundleEmpty {
        /// The bundle's path.
        path: PathBuf,
    },
    /// rustls refused the TLS configuration.
    #[cfg(not(target_os = "wasi"))]
    #[error(transparent)]
    Tls(rustls::Error),
    /// A proxy setting is not a proxy URL.
    #[error("the proxy is not a proxy URL: {reason}")]
    Proxy {
        /// Why, in words that never repeat any part of the URL
        /// ([`crate::proxy::parse`]).
        reason: crate::proxy::ProxyError,
    },
    /// The HTTP client cannot be built: the error's text without the
    /// request's URL ([`crate::error::describe`]).
    #[error("{0}")]
    Client(String),
    /// Another setting the transport cannot honour, in its own words: an
    /// installed [`TransportFactory`]'s.
    #[error("{0}")]
    Unsupported(String),
}

/// What a transport is made for: the tenant, its settings and its route.
#[derive(Debug)]
pub struct TransportSpec<'a> {
    /// The tenant.
    pub label: &'a TenantLabel,
    /// Its TLS, timeout and retries.
    pub settings: &'a HttpSettings,
    /// The read timeout when it is not `settings.timeout`: how long the tenant
    /// has to send the head of its answer once connected, and each read of its
    /// body. `None` is `settings.timeout`; the connect timeout is always
    /// `settings.timeout`.
    pub read_timeout: Option<Duration>,
    /// Its proxies.
    pub proxies: &'a ProxySettings,
    /// The run's environment (the CA bundle variables).
    pub env: &'a Environment,
}

/// Makes the transport of each tenant's client, in place of the default.
pub trait TransportFactory: Send + Sync {
    /// The transport of the tenant *spec* describes.
    ///
    /// # Errors
    ///
    /// The transport cannot be made (a setting it cannot honour): its
    /// text is the tenant's setup failure.
    fn make(&self, spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, SetupError>;
}

static INSTALLED: Mutex<Option<Arc<dyn TransportFactory>>> = Mutex::new(None);

/// Installs *factory* for every client built until the guard is dropped:
/// `opentide serve` does it for a client that answers `opentide/fetch`.
#[must_use = "the factory is uninstalled when the guard is dropped"]
pub fn install(factory: Arc<dyn TransportFactory>) -> Installed {
    let previous = INSTALLED
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .replace(factory);
    Installed { previous }
}

/// Uninstalls the factory [`install`] installed when dropped, putting back
/// the one before it.
pub struct Installed {
    previous: Option<Arc<dyn TransportFactory>>,
}

impl fmt::Debug for Installed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Installed").finish_non_exhaustive()
    }
}

impl Drop for Installed {
    fn drop(&mut self) {
        *INSTALLED.lock().unwrap_or_else(PoisonError::into_inner) = self.previous.take();
    }
}

/// Why a tenant's transport could not be made.
#[derive(Debug)]
pub(crate) enum MakeError {
    /// A setting the transport cannot honour.
    Setup(SetupError),
    /// The WASI build with no transport installed: no network at all.
    #[cfg_attr(
        not(target_os = "wasi"),
        expect(
            dead_code,
            reason = "only the WASI build's default transport has no network"
        )
    )]
    NetworkUnavailable,
}

/// The transport of the tenant *spec* describes: the installed factory's,
/// else the build's default.
pub(crate) fn make(spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, MakeError> {
    let installed = INSTALLED
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .clone();
    if let Some(factory) = installed {
        return factory.make(spec).map_err(MakeError::Setup);
    }
    default(spec)
}

#[cfg(not(target_os = "wasi"))]
fn default(spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, MakeError> {
    Ok(Arc::new(
        ReqwestTransport::new(spec).map_err(MakeError::Setup)?,
    ))
}

#[cfg(target_os = "wasi")]
fn default(_spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, MakeError> {
    // The host gives the process no sockets: only `opentide serve`, with a
    // client that answers `opentide/fetch`, reaches a tenant.
    Err(MakeError::NetworkUnavailable)
}

/// Whether *error* is a TLS handshake that failed on the certificate: the
/// tenant's certificate is not trusted, has expired or names another host,
/// or none was presented. Sending again would fail the same way. rustls's
/// error reaches reqwest's chain inside `io::Error`s (hyper-util wraps
/// tokio-rustls's), whose `source` skips what they wrap, so an `io::Error`
/// is opened with `get_ref` instead.
#[cfg(not(target_os = "wasi"))]
fn certificate_refused(error: &(dyn std::error::Error + 'static)) -> bool {
    let mut current = Some(error);
    while let Some(error) = current {
        if matches!(
            error.downcast_ref::<rustls::Error>(),
            Some(
                rustls::Error::InvalidCertificate(_)
                    | rustls::Error::NoCertificatesPresented
                    | rustls::Error::InvalidCertRevocationList(_)
            )
        ) {
            return true;
        }
        current = match error.downcast_ref::<std::io::Error>() {
            Some(io) => io
                .get_ref()
                .map(|inner| inner as &(dyn std::error::Error + 'static)),
            None => error.source(),
        };
    }
    false
}

/// Whether the peer closed the connection after the request was written
/// and before it answered: hyper's incomplete message, in the text
/// `connection closed before message completed`. A proxy that closes an
/// idle keep-alive connection as the client reuses it (tinyproxy does) is
/// the usual cause.
#[cfg(not(target_os = "wasi"))]
fn closed_before_the_answer(error: &(dyn std::error::Error + 'static)) -> bool {
    let mut current = Some(error);
    while let Some(error) = current {
        if error
            .downcast_ref::<hyper::Error>()
            .is_some_and(hyper::Error::is_incomplete_message)
        {
            return true;
        }
        current = error.source();
    }
    false
}

#[cfg(all(test, not(target_os = "wasi")))]
mod certificate_tests {
    use super::certificate_refused;
    use std::io;

    /// hyper-util's chain: an `io::Error` around tokio-rustls's
    /// `io::Error` around rustls's error.
    #[test]
    fn a_certificate_error_is_found_inside_nested_io_errors() {
        let rustls = rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer);
        let nested = io::Error::other(io::Error::new(io::ErrorKind::InvalidData, rustls));
        assert!(certificate_refused(&nested));
        let other = io::Error::other(io::Error::new(
            io::ErrorKind::InvalidData,
            rustls::Error::DecryptError,
        ));
        assert!(!certificate_refused(&other));
        assert!(!certificate_refused(&io::Error::from(
            io::ErrorKind::ConnectionRefused
        )));
    }
}

/// The largest answer body a request reads: 64 MiB. No platform answers
/// one page that large; a body past it (a misrouted download, a gateway that
/// never stops) fails the request with [`TransportFailure::Answer`] instead
/// of filling the memory (#1936). A `Content-Length` past it fails before
/// the body is read.
///
/// `ReqwestTransport` holds to it, and so does the transport `opentide
/// serve` installs for the WASI build (`opentide/fetch`), on the body the
/// client answers with (#1999).
pub const MAX_BODY_BYTES: usize = 64 * 1024 * 1024;

/// Why a body of *size* bytes is not read: larger than *max_body*, written
/// in MiB when it is a whole number of them. Every transport that holds to
/// [`MAX_BODY_BYTES`] says it in these words.
pub fn body_too_large(size: impl fmt::Display, max_body: usize) -> TransportFailure {
    const MIB: usize = 1024 * 1024;
    let max = if max_body >= MIB && max_body.is_multiple_of(MIB) {
        format!("{} MiB", max_body / MIB)
    } else {
        format!("{max_body} bytes")
    };
    TransportFailure::Answer {
        reason: format!("the answer's body ({size} bytes) is larger than {max}"),
    }
}

/// How many read timeouts one exchange may take in all, after its connect
/// timeout: its deadline is the connect timeout plus this many read
/// timeouts (the request's own timeout when it is longer), 10 minutes with
/// the default 2-minute timeout. Each read must still bring data within one
/// read timeout; the deadline stops an answer that trickles in forever
/// (#1936), with [`TransportFailure::Deadline`].
pub const DEADLINE_READ_TIMEOUTS: u32 = 4;

// The deadlines' arithmetic: total for every timeout, proved (#2663).
pub use crate::deadline::{deadline_after, deadline_from};

/// The native transport: reqwest on rustls.
#[cfg(not(target_os = "wasi"))]
#[derive(Debug)]
pub struct ReqwestTransport {
    client: reqwest::Client,
    /// The connect limit, the first part of each exchange's deadline.
    connect_timeout: Duration,
    /// Each read of the answer's body must bring data within it.
    read_timeout: Duration,
    /// The largest body read ([`MAX_BODY_BYTES`]).
    max_body: usize,
}

/// How many redirects one request follows, as reqwest's default.
#[cfg(not(target_os = "wasi"))]
const MAX_REDIRECTS: usize = 10;

/// Whether a redirect from *from* to *to* is followed: on the same origin,
/// or from `http` to `https` on the same host (the credentials already went
/// out in clear on the first request). Any other hop leaves the tenant:
/// reqwest strips `Authorization` there, but not a platform's own header
/// (Carbon Black's `X-Auth-Token`, Bitdefender's `X-API-Key`), which would
/// reach that host (#1142).
pub fn follows_redirect(from: &url::Url, to: &url::Url) -> bool {
    if from.origin() == to.origin() {
        return true;
    }
    from.scheme() == "http"
        && to.scheme() == "https"
        && from.host() == to.host()
        && from.port().is_none()
        && to.port().is_none()
}

/// [`follows_redirect`]'s hops, at most [`MAX_REDIRECTS`]; a redirect it
/// stops at is the answer, a 3xx the connectors take as a failure.
#[cfg(not(target_os = "wasi"))]
fn redirect_policy() -> reqwest::redirect::Policy {
    reqwest::redirect::Policy::custom(|attempt| {
        if attempt.previous().len() > MAX_REDIRECTS {
            return attempt.error("too many redirects");
        }
        let follows = attempt
            .previous()
            .last()
            .is_none_or(|from| follows_redirect(from, attempt.url()));
        if follows {
            attempt.follow()
        } else {
            attempt.stop()
        }
    })
}

#[cfg(not(target_os = "wasi"))]
impl ReqwestTransport {
    /// The client of the tenant *spec* describes.
    ///
    /// # Errors
    ///
    /// A CA bundle that does not read, or a proxy that does not parse.
    pub fn new(spec: &TransportSpec<'_>) -> Result<Self, SetupError> {
        let settings = spec.settings;
        let mut tls = crate::tls::client_config(&settings.tls, spec.env)?;
        // A preconfigured TLS backend offers only the protocols it names:
        // HTTP/2 when the tenant (or its gateway) speaks it, else HTTP/1.1.
        tls.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];
        let connect_timeout = settings.timeout;
        let read_timeout = spec.read_timeout.unwrap_or(settings.timeout);
        let mut builder = reqwest::Client::builder()
            .tls_backend_preconfigured(tls)
            .connect_timeout(connect_timeout)
            // reqwest starts its read timer with the request, the connection
            // included: the answer's head gets `timeout` once the connect
            // timeout has run, so a tenant that cannot be reached is reported
            // as one (a connect failure), never as a slow answer. The body's
            // reads are held to `timeout` each below.
            .read_timeout(crate::deadline::sum(connect_timeout, read_timeout))
            .redirect(redirect_policy())
            .no_proxy();
        for proxy in spec.proxies.proxies()? {
            builder = builder.proxy(proxy);
        }
        let client = builder
            .build()
            .map_err(|error| SetupError::Client(crate::error::describe(error)))?;
        Ok(Self {
            client,
            connect_timeout,
            read_timeout,
            max_body: MAX_BODY_BYTES,
        })
    }

    /// How long an exchange of *request* may take in all
    /// ([`DEADLINE_READ_TIMEOUTS`]).
    fn deadline(&self, request: &Request) -> Duration {
        let read = request
            .timeout()
            .map_or(self.read_timeout, |own| own.max(self.read_timeout));
        crate::deadline::sum(
            self.connect_timeout,
            crate::deadline::times(read, DEADLINE_READ_TIMEOUTS),
        )
    }

    /// Which way *error* failed, as `HttpClient` used to read reqwest's.
    fn failure(error: reqwest::Error) -> TransportFailure {
        if error.is_timeout() && !error.is_connect() {
            return TransportFailure::Timeout;
        }
        let connect = error.is_connect();
        let unreachable = connect || error.is_request() || error.is_timeout();
        let refused = certificate_refused(&error);
        let reason = crate::error::describe(error);
        if connect && !refused {
            TransportFailure::Connect { reason }
        } else if refused {
            TransportFailure::CertificateRefused { reason }
        } else if unreachable {
            TransportFailure::Unreachable { reason }
        } else {
            TransportFailure::Answer { reason }
        }
    }

    /// The body of *response*: each read within `read_timeout`, all of it
    /// by *deadline* (*limit* after the exchange started), at most
    /// `max_body` bytes.
    async fn body(
        &self,
        mut response: reqwest::Response,
        deadline: tokio::time::Instant,
        limit: Duration,
    ) -> Result<Vec<u8>, TransportFailure> {
        if let Some(length) = response.content_length()
            && usize::try_from(length).map_or(true, |length| length > self.max_body)
        {
            return Err(body_too_large(length, self.max_body));
        }
        let mut body = Vec::new();
        loop {
            let read = tokio::time::timeout(self.read_timeout, response.chunk());
            match tokio::time::timeout_at(deadline, read).await {
                Ok(Ok(Ok(Some(chunk)))) => {
                    let size = body.len().saturating_add(chunk.len());
                    if size > self.max_body {
                        return Err(body_too_large(format!("at least {size}"), self.max_body));
                    }
                    body.extend_from_slice(&chunk);
                }
                Ok(Ok(Ok(None))) => return Ok(body),
                Ok(Ok(Err(failure))) => return Err(Self::failure(failure)),
                Ok(Err(_)) => return Err(TransportFailure::Timeout),
                Err(_) => return Err(TransportFailure::Deadline { after: limit }),
            }
        }
    }
}

#[cfg(not(target_os = "wasi"))]
impl Transport for ReqwestTransport {
    fn execute<'a>(
        &'a self,
        request: Request,
        cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        Box::pin(async move {
            let started = Instant::now();
            let limit = self.deadline(&request);
            let deadline = deadline_after(limit);
            let exchange = async {
                let again = request
                    .is_idempotent()
                    .then(|| request.clone().into_reqwest());
                let mut sent =
                    tokio::time::timeout_at(deadline, self.client.execute(request.into_reqwest()))
                        .await
                        .map_err(|_| TransportFailure::Deadline { after: limit })?;
                // A peer that closes a connection the client kept for reuse
                // answers the next request on it with a close: hyper reports
                // an incomplete message, after the request was written. A
                // request that is safe to send twice goes once more, on a
                // connection of its own (#4025).
                if let (Err(error), Some(again)) = (&sent, again)
                    && closed_before_the_answer(error)
                {
                    tracing::debug!("connection closed before message completed; sending again");
                    sent = tokio::time::timeout_at(deadline, self.client.execute(again))
                        .await
                        .map_err(|_| TransportFailure::Deadline { after: limit })?;
                }
                let response = sent.map_err(Self::failure)?;
                let elapsed = started.elapsed();
                let status = response.status();
                let headers = response.headers().clone();
                let url = response.url().clone();
                let body = self.body(response, deadline, limit).await;
                let reading = started.elapsed().saturating_sub(elapsed);
                Ok(Response::new(
                    status,
                    headers,
                    url,
                    (elapsed, reading),
                    body,
                ))
            };
            // `biased`: a cancelled run is interrupted, never answered by
            // whichever branch tokio happens to poll first (#1034).
            tokio::select! {
                biased;
                () = cancel.cancelled() => Err(TransportFailure::Cancelled),
                outcome = exchange => outcome,
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A query `POST` marked idempotent is retried as a `GET` is; one not
    /// marked keeps its method's rule, and the mark changes nothing else.
    #[test]
    fn a_post_marked_idempotent_is_idempotent() {
        let url = "https://tenant.invalid/v1/query";
        let plain = RequestBuilder::new(Method::POST, url).build().unwrap();
        assert!(!plain.is_idempotent());
        let marked = RequestBuilder::new(Method::POST, url)
            .idempotent()
            .build()
            .unwrap();
        assert!(marked.is_idempotent());
        assert!(!marked.is_read_only());
        assert_eq!(marked.method(), &Method::POST);
        // A builder that already failed stays failed.
        assert!(
            RequestBuilder::new(Method::POST, "mailto:x")
                .idempotent()
                .build()
                .is_err()
        );
    }

    /// The model of `opentide_compile::path`'s proof against the `url`
    /// crate: a segment appended to a path is one more segment of it; an
    /// empty text, `.` and `..` are no segment, and the dots the transport
    /// refuses.
    #[test]
    fn a_segment_is_one_more_segment_of_the_url_the_request_goes_to() {
        use opentide_compile::path::seg;
        const PIECES: [&str; 22] = [
            "a", "Z", "0", ".", "..", "/", "\\", "?", "#", "%", "%2e", "%2E", " ", "\"", "<", "{",
            "`", "é", "日", "😀", "\u{7f}", "\n",
        ];
        let mut seed: u64 = 0x2662;
        let mut next = move |bound: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from(seed >> 33).unwrap() % bound
        };
        let mut texts: Vec<String> = PIECES.iter().map(|piece| (*piece).to_owned()).collect();
        for _ in 0..20_000 {
            texts.push((0..next(8)).map(|_| PIECES[next(PIECES.len())]).collect());
        }
        for text in texts {
            let Ok(written) = seg(&text).map(|segment| segment.to_string()) else {
                // No segment carries them; written as their dots, the
                // transport refuses them.
                assert!(matches!(text.as_str(), "" | "." | ".."), "{text:?}");
                for dots in ["%2E", "%2E%2E"] {
                    let url = format!("https://tenant.invalid/api/v1/{dots}");
                    assert!(RequestBuilder::new(Method::GET, &url).build().is_err());
                }
                continue;
            };
            let url = format!("https://tenant.invalid/api/v1/{written}");
            let built = RequestBuilder::new(Method::GET, &url).build();
            let parsed = url::Url::parse(&url).unwrap();
            let segments: Vec<&str> = parsed.path_segments().unwrap().collect();
            assert_eq!(segments, ["api", "v1", written.as_str()], "{text:?}");
            assert!(
                parsed.query().is_none() && parsed.fragment().is_none(),
                "{text:?}"
            );
            assert!(built.is_ok(), "{text:?}");
        }
    }

    /// A server on a free local port that answers each connection with
    /// what *answer* writes on the open socket, after reading the request.
    #[cfg(not(target_os = "wasi"))]
    fn serve(answer: impl Fn(&mut std::net::TcpStream) + Send + 'static) -> String {
        use std::io::Read as _;
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else {
                    return;
                };
                let mut buffer = [0_u8; 4096];
                let _ = stream.read(&mut buffer);
                answer(&mut stream);
            }
        });
        format!("http://{address}/")
    }

    /// GET *url* through a [`ReqwestTransport`] whose timeouts are *timeout*
    /// and whose largest body is *max_body*.
    #[cfg(not(target_os = "wasi"))]
    fn fetch(url: &str, timeout: Duration, max_body: usize) -> Result<Response, TransportFailure> {
        fetch_timed(url, timeout, max_body).0
    }

    /// [`fetch`], and how long the exchange took: from the request to the
    /// end of its body, not the client's construction (on macOS, loading the
    /// system's roots takes most of a second).
    #[cfg(not(target_os = "wasi"))]
    fn fetch_timed(
        url: &str,
        timeout: Duration,
        max_body: usize,
    ) -> (Result<Response, TransportFailure>, Duration) {
        let settings = crate::HttpSettings {
            timeout,
            ..crate::HttpSettings::default()
        };
        let spec = TransportSpec {
            label: &TenantLabel::new("splunk", "lab"),
            settings: &settings,
            read_timeout: None,
            proxies: &ProxySettings::default(),
            env: &Environment::default(),
        };
        let mut transport = ReqwestTransport::new(&spec).unwrap();
        transport.max_body = max_body;
        let request = Request::new(Method::GET, url::Url::parse(url).unwrap());
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let started = Instant::now();
        // `execute` reads the body too: `into_body` only hands it over.
        let outcome = runtime.block_on(transport.execute(request, &CancellationToken::new()));
        (outcome, started.elapsed())
    }

    #[cfg(not(target_os = "wasi"))]
    fn too_large(outcome: Result<Response, TransportFailure>) -> String {
        match outcome.map(Response::into_body) {
            Ok(Err(TransportFailure::Answer { reason })) => reason,
            other => panic!("not refused as too large: {other:?}"),
        }
    }

    /// A body up to the cap is read; a `Content-Length` past it is refused
    /// before the body, and a body streamed past it is refused once it
    /// passes (#1936).
    #[cfg(not(target_os = "wasi"))]
    #[test]
    fn a_body_past_the_cap_is_refused() {
        use std::io::Write as _;
        let exact = serve(|stream| {
            let mut answer = b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n".to_vec();
            answer.extend_from_slice("é😀abcd".as_bytes());
            let _ = stream.write_all(&answer);
        });
        let body = fetch(&exact, Duration::from_secs(5), 10)
            .unwrap()
            .into_body();
        assert_eq!(body.unwrap(), "é😀abcd".as_bytes());
        let declared = serve(|stream| {
            let _ = stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 11\r\n\r\n0123456789a");
        });
        assert_eq!(
            too_large(fetch(&declared, Duration::from_secs(5), 10)),
            "the answer's body (11 bytes) is larger than 10 bytes"
        );
        // Chunked, without a length, and never ending: refused at the cap.
        let streamed = serve(|stream| {
            let _ = stream.write_all(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n");
            while stream.write_all(b"4\r\nabcd\r\n").is_ok() {
                let _ = stream.flush();
                std::thread::sleep(Duration::from_millis(5));
            }
        });
        let reason = too_large(fetch(&streamed, Duration::from_secs(5), 10));
        assert!(
            reason.starts_with("the answer's body (at least "),
            "{reason}"
        );
        assert!(
            reason.ends_with(" bytes) is larger than 10 bytes"),
            "{reason}"
        );
        // The real cap reads in MiB.
        assert_eq!(
            body_too_large(67_108_865, MAX_BODY_BYTES),
            TransportFailure::Answer {
                reason: "the answer's body (67108865 bytes) is larger than 64 MiB".into()
            }
        );
    }

    /// An answer that sends a byte long before each read timeout runs out, and
    /// never ends, stops at the exchange's deadline: the connect timeout
    /// plus [`DEADLINE_READ_TIMEOUTS`] read timeouts (#1936).
    ///
    /// The read timeout is fifty times the gap between two bytes, so a runner
    /// that stalls the sending thread (or this one) for tens of milliseconds
    /// cannot make one read time out before the deadline: the nightly's macOS
    /// run saw a 200 ms timeout fire at a 50 ms gap, `Timeout` for `Deadline`.
    #[cfg(not(target_os = "wasi"))]
    #[test]
    fn an_answer_that_trickles_forever_stops_at_the_deadline() {
        use std::io::Write as _;
        const READ_TIMEOUT: Duration = Duration::from_millis(500);
        let trickle = serve(|stream| {
            let _ = stream.write_all(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n");
            while stream.write_all(b"1\r\na\r\n").is_ok() {
                let _ = stream.flush();
                std::thread::sleep(Duration::from_millis(10));
            }
        });
        let (outcome, took) = fetch_timed(&trickle, READ_TIMEOUT, MAX_BODY_BYTES);
        let body = outcome.map(Response::into_body);
        let deadline = READ_TIMEOUT * (1 + DEADLINE_READ_TIMEOUTS);
        assert_eq!(
            body,
            Ok(Err(TransportFailure::Deadline { after: deadline })),
        );
        // 500 ms + 4 × 500 ms = 2.5 s, not the minute of trickling.
        assert!(
            took >= deadline.saturating_sub(Duration::from_millis(100)),
            "{took:?}"
        );
        assert!(took < Duration::from_secs(20), "{took:?}");
    }

    /// An answer that stalls after its head times out on one read, long
    /// before the deadline.
    #[cfg(not(target_os = "wasi"))]
    #[test]
    fn an_answer_that_stalls_times_out_on_one_read() {
        use std::io::Write as _;
        let stall = serve(|stream| {
            let _ = stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nab");
            let _ = stream.flush();
            std::thread::sleep(Duration::from_secs(5));
        });
        let (outcome, took) = fetch_timed(&stall, Duration::from_millis(200), MAX_BODY_BYTES);
        let body = outcome.map(Response::into_body);
        assert!(
            matches!(body, Ok(Err(TransportFailure::Timeout))),
            "{body:?}"
        );
        assert!(took < Duration::from_millis(900), "{took:?}");
    }

    /// The deadline is the connect timeout plus four read timeouts, of the
    /// request's own timeout when it is the longer.
    #[cfg(not(target_os = "wasi"))]
    #[test]
    fn the_deadline_follows_the_timeouts() {
        let spec = TransportSpec {
            label: &TenantLabel::new("splunk", "lab"),
            settings: &crate::HttpSettings::default(),
            read_timeout: None,
            proxies: &ProxySettings::default(),
            env: &Environment::default(),
        };
        let transport = ReqwestTransport::new(&spec).unwrap();
        let url = url::Url::parse("https://splunk.invalid/").unwrap();
        let mut request = Request::new(Method::GET, url);
        assert_eq!(transport.deadline(&request), Duration::from_secs(600));
        request.set_timeout(Some(Duration::from_secs(300)));
        assert_eq!(transport.deadline(&request), Duration::from_mins(2 + 20));
        request.set_timeout(Some(Duration::from_secs(1)));
        assert_eq!(transport.deadline(&request), Duration::from_secs(600));
    }

    /// A read timeout of its own (a backtest's `Limits.request_timeout`) is the
    /// read side only: the connect timeout stays the tenant's `timeout`, so an
    /// unreachable tenant fails as fast as it does for a deploy, and a tenant
    /// with none set (every other caller) is read for as long as before.
    #[cfg(not(target_os = "wasi"))]
    #[test]
    fn a_read_timeout_of_its_own_leaves_the_connect_timeout_alone() {
        let label = TenantLabel::new("sentinel", "lab");
        let transport = |read_timeout: Option<Duration>| {
            ReqwestTransport::new(&TransportSpec {
                label: &label,
                settings: &crate::HttpSettings::default(),
                read_timeout,
                proxies: &ProxySettings::default(),
                env: &Environment::default(),
            })
            .unwrap()
        };
        let same = transport(None);
        assert_eq!(same.connect_timeout, Duration::from_secs(120));
        assert_eq!(same.read_timeout, Duration::from_secs(120));

        let long = transport(Some(Duration::from_secs(630)));
        assert_eq!(long.connect_timeout, Duration::from_secs(120));
        assert_eq!(long.read_timeout, Duration::from_secs(630));
        // the deadline is the connect timeout and four reads, of the raised one
        let url = url::Url::parse("https://sentinel.invalid/").unwrap();
        let request = Request::new(Method::GET, url);
        // 120 s of connect and four reads of 630 s: 2,640 s
        assert_eq!(long.deadline(&request), Duration::from_mins(44));
    }

    /// #1142: a request's credentials are sensitive, and its `Debug` shows
    /// none of them: not the headers, the URL's query or user, or the body.
    #[test]
    fn a_requests_credentials_are_sensitive_and_never_shown() {
        let mut builder = RequestBuilder::new(
            Method::POST,
            "https://user:pass@tenant.example/api?key=query-secret",
        )
        .header("Authorization", "Bearer bearer-secret")
        .header("X-Auth-Token", "token-secret")
        .header("X-API-Key", "key-secret")
        .header("Accept", "application/json")
        .body(b"client_secret=body-secret".to_vec());
        builder = builder.basic_auth("u", Some("basic-secret"));
        let request = builder.build().unwrap();
        for name in ["x-auth-token", "x-api-key", "authorization"] {
            assert!(
                request.headers().get(name).unwrap().is_sensitive(),
                "{name}"
            );
        }
        assert!(!request.headers().get("accept").unwrap().is_sensitive());
        let shown = format!("{request:?}");
        for secret in [
            "bearer-secret",
            "token-secret",
            "key-secret",
            "query-secret",
            "pass",
            "body-secret",
            "basic",
        ] {
            assert!(!shown.contains(secret), "{secret} in {shown}");
        }
        assert!(
            shown.contains("accept") && shown.contains("https://tenant.example/api"),
            "{shown}"
        );
        // Header values are never shown, whatever the header (#2847).
        assert!(!shown.contains("application/json"), "{shown}");
    }

    /// A URL or header that does not parse is refused in words, with no URL
    /// in them, whichever step failed first.
    #[test]
    fn a_request_that_does_not_parse_says_why() {
        let build = |url: &str| RequestBuilder::new(Method::GET, url);
        let reasons = [
            (build("not a url"), "relative URL without a base"),
            (build("mailto:x@example.test"), "URL scheme is not allowed"),
            (build("file:///etc/hosts"), "URL scheme is not allowed"),
            (build("data:text/plain,x"), "URL scheme is not allowed"),
            (
                build("https://u:p@a.example/").header("bad name", "v"),
                "invalid HTTP header name",
            ),
            (
                build("https://a.example/").header("x", "a\nb"),
                "failed to parse header value",
            ),
        ];
        for (builder, reason) in reasons {
            let error = builder.timeout(Duration::from_secs(1)).build().unwrap_err();
            assert_eq!(error.to_string(), format!("builder error: {reason}"));
            assert_eq!(error.describe(), format!("builder error: {reason}"));
        }
    }

    /// #2602: a `.` or `..` segment written into a path (a Splunk saved
    /// search named `..`, an Elastic `--index ..`, a Kibana space `soc/..`,
    /// `\` separating as `/` does) would reach another path once parsed: the
    /// request is refused, whatever spelling of the dot, and nothing else is.
    #[test]
    fn a_dot_segment_in_the_path_is_refused() {
        let base = "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches";
        for url in [
            format!("{base}/.."),
            format!("{base}/."),
            format!("{base}/../x"),
            format!("{base}/%2e%2E"),
            format!("{base}/.%2e/x"),
            format!("{base}/a\\..\\..\\x"),
            "https://kibana.invalid/s/soc/../api/detection_engine/rules".to_owned(),
            "https://es.invalid:9200/../_search".to_owned(),
        ] {
            // Parsed, it would have gone elsewhere: the reason the check exists.
            let written = url.split_once(".invalid").unwrap().1;
            let written = written.trim_start_matches(|c: char| c == ':' || c.is_ascii_digit());
            assert_ne!(url::Url::parse(&url).unwrap().path(), written, "{url}");
            let error = RequestBuilder::new(Method::GET, &url).build().unwrap_err();
            assert_eq!(
                error.to_string(),
                "builder error: the URL's path has a `.` or `..` segment, which would send \
                 the request to another path",
                "{url}"
            );
        }
        for url in [
            format!("{base}/..."),
            format!("{base}/a..b"),
            format!("{base}/a.b"),
            format!("{base}/a%5C..%5Cx"),
            format!("{base}/%252e%252e"),
            format!("{base}?search=../x#.."),
            "https://es.invalid:9200/logs-*,.alerts-*/_search".to_owned(),
            "https://es.invalid".to_owned(),
        ] {
            assert!(
                RequestBuilder::new(Method::GET, &url).build().is_ok(),
                "{url}"
            );
        }
    }

    #[test]
    fn a_request_is_built_as_written() {
        let request = RequestBuilder::new(Method::POST, "https://a.example/p?q=1")
            .header("x-a", "1")
            .header("x-a", "2")
            .basic_auth("user", None)
            .body("body")
            .timeout(Duration::from_secs(3))
            .build()
            .unwrap();
        assert_eq!(request.url().as_str(), "https://a.example/p?q=1");
        assert_eq!(request.headers().get_all("x-a").iter().count(), 2);
        let auth = request.headers().get(header::AUTHORIZATION).unwrap();
        assert_eq!(auth, "Basic dXNlcjo=");
        assert!(auth.is_sensitive());
    }

    /// A transport that answers every request with 204 and names the tenant
    /// it was made for.
    #[derive(Debug)]
    struct Stub(String);

    impl Transport for Stub {
        fn execute<'a>(
            &'a self,
            request: Request,
            _cancel: &'a CancellationToken,
        ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
            Box::pin(async move {
                let mut headers = HeaderMap::new();
                headers.insert(
                    "x-tenant",
                    HeaderValue::from_str(&self.0).map_err(|_| TransportFailure::Timeout)?,
                );
                Ok(Response::new(
                    StatusCode::NO_CONTENT,
                    headers,
                    request.url().clone(),
                    (Duration::ZERO, Duration::ZERO),
                    Ok(Vec::new()),
                ))
            })
        }
    }

    struct Stubs;

    impl TransportFactory for Stubs {
        fn make(&self, spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, SetupError> {
            if spec.label.tenant == "refused" {
                return Err(SetupError::Unsupported(
                    "a setting the stub cannot honour".to_owned(),
                ));
            }
            Ok(Arc::new(Stub(spec.label.tenant.clone())))
        }
    }

    #[test]
    fn an_installed_factory_makes_every_clients_transport_until_its_guard_drops() {
        use crate::{ConnectorError, HttpClient, HttpSettings};
        let client = |tenant: &str| {
            HttpClient::new(
                &TenantLabel::new("splunk", tenant),
                &HttpSettings::default(),
                &Environment::default(),
                None,
            )
        };
        let installed = install(Arc::new(Stubs));
        let lab = client("lab").map_err(|error| error.to_string());
        let Ok(lab) = lab else {
            panic!("{lab:?}");
        };
        let request = lab
            .request(Method::GET, "https://splunk.invalid:8089/q")
            .build();
        let Ok(request) = request else {
            panic!("{request:?}");
        };
        let answer = crate::runtime::block_on(lab.send(request, &CancellationToken::new()));
        let Ok(Ok(answer)) = answer else {
            panic!("{answer:?}");
        };
        assert_eq!(answer.status(), StatusCode::NO_CONTENT);
        assert_eq!(
            answer
                .headers()
                .get("x-tenant")
                .and_then(|value| value.to_str().ok()),
            Some("lab")
        );
        assert!(matches!(
            client("refused"),
            Err(ConnectorError::Setup { message, .. }) if message == "a setting the stub cannot honour"
        ));
        drop(installed);
        // The build's own transport again.
        assert!(client("refused").is_ok());
    }

    #[test]
    fn a_build_without_a_network_names_its_failure_code() {
        let error = crate::ConnectorError::NetworkUnavailable {
            platform: "splunk".into(),
            tenant: "lab".into(),
        };
        assert_eq!(error.failure_code(), crate::error::NETWORK_UNAVAILABLE);
        assert_eq!(
            error.to_string(),
            "this command needs the network, which the WASI build of opentide does not have; \
             run the opentide CLI"
        );
    }
}
