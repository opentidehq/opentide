//! Signing in to Microsoft Entra ID (Azure AD) with an app registration's
//! credential: the OAuth 2.0 client-credentials grant of the Microsoft
//! identity platform's v2.0 token endpoint, the one sign-in Sentinel and
//! Microsoft Defender use.
//!
//! One form `POST` to `https://login.microsoftonline.com/<tenant id>/oauth2/v2.0/token`
//! with `grant_type=client_credentials`, `client_id`, the credential and
//! `scope=<resource>/.default`, through the tenant's own HTTP client (its
//! proxy and CA bundle). Nothing interactive, no OpenID discovery, no
//! library telemetry. The token is kept by the platform's
//! [`TokenCache`](crate::token::TokenCache) per tenant and scope, so a token
//! for one resource is never sent to another.
//!
//! The tenant's `auth` chooses the credential, and both are supported
//! equally ([`Source`]):
//!
//! - **`auth = "client_secret"`** (the default, so a setup without `auth`
//!   is unchanged): the app registration's client secret
//!   (`client_secret=...`).
//! - **`auth = "oidc"`**: an OpenID Connect token, a *federated credential*
//!   (workload identity federation): a JWT an identity provider the app
//!   registration trusts issued, sent as `client_assertion` with
//!   `client_assertion_type=urn:ietf:params:oauth:client-assertion-type:jwt-bearer`
//!   and no secret. The token is given as it is (`federation.token`), read
//!   from a file at every sign-in (`federation.token_file`: Kubernetes'
//!   projected service-account token, `AZURE_FEDERATED_TOKEN_FILE`), or
//!   requested at every sign-in from GitHub Actions' OIDC endpoint
//!   (`federation.request_url` and `federation.request_token`, the job's
//!   `ACTIONS_ID_TOKEN_REQUEST_URL` and `ACTIONS_ID_TOKEN_REQUEST_TOKEN`, with
//!   the audience `api://AzureADTokenExchange` unless `federation.audience`
//!   names another). Nothing here signs: the identity provider does, so no
//!   key and no JWT library is involved.
//!
//! The `POST` is idempotent for the retry policy: a `429` or a gateway's
//! `502`/`503`/`504` is sent again as any idempotent call is, `Retry-After`
//! honoured. A refusal (`400` or `401` with an OAuth 2.0 `error` code: a
//! wrong tenant id, a wrong or expired secret, an assertion Entra does not
//! trust, Entra's `AADSTS…` codes) is [`ConnectorError::Authentication`]
//! naming the platform and the tenant, with Entra's `error_description`. Any
//! other answer without a token (a rate limit or an outage the retries did
//! not outlast, a proxy's page) is [`ConnectorError::Gateway`] or
//! [`ConnectorError::Answer`] naming Entra ID and the HTTP status. The
//! secret, the assertion and GitHub's request token are never part of an
//! error or a log.

use std::io::Read as _;

use opentide_compile::json::Json;

use crate::Secret;
use crate::answer::{Answer, gateway_answer};
use crate::connector::TenantContext;
use crate::error::ConnectorError;
use crate::token::{Issued, lifetime};

/// The Microsoft identity platform.
pub const LOGIN_ENDPOINT: &str = "https://login.microsoftonline.com";

/// The audience of the OIDC token requested from GitHub Actions, the one
/// Entra's federated credentials of GitHub trust by default.
pub const DEFAULT_AUDIENCE: &str = "api://AzureADTokenExchange";

/// `client_assertion_type` of a JWT bearer assertion (RFC 7523).
const ASSERTION_TYPE: &str = "urn:ietf:params:oauth:client-assertion-type:jwt-bearer";

/// The most a token file may hold: a JWT is a few KiB, so a file past this
/// is not one.
const MAX_TOKEN_FILE: u64 = 64 * 1024;

/// The names a platform's tenant setup gives its app registration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CredentialNames {
    /// The key that chooses the credential: `client_secret` (the default)
    /// or `oidc`.
    pub auth: &'static str,
    /// The directory (tenant) id.
    pub tenant_id: &'static str,
    /// The application (client) id.
    pub client_id: &'static str,
    /// The client secret's key (`azure_client_secret` for Sentinel), set with
    /// `auth = "client_secret"` only.
    pub client_secret: &'static str,
    /// The keys of the federated credentials.
    pub federation: FederationNames,
}

/// The names a platform's tenant setup gives a federated credential
/// (OpenID Connect), set with `auth = "oidc"` only; a tenant sets exactly one
/// of the sources.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FederationNames {
    /// The OIDC token itself (a JWT), usually from a variable.
    pub token: &'static str,
    /// A file that holds the OIDC token, read at every sign-in.
    pub token_file: &'static str,
    /// GitHub Actions' `ACTIONS_ID_TOKEN_REQUEST_URL`.
    pub request_url: &'static str,
    /// GitHub Actions' `ACTIONS_ID_TOKEN_REQUEST_TOKEN`.
    pub request_token: &'static str,
    /// The audience asked of GitHub ([`DEFAULT_AUDIENCE`] when left out).
    pub audience: &'static str,
}

/// What a tenant proves who it is with, from its setup.
#[derive(Clone, Copy, Debug)]
pub enum Source<'a> {
    /// The app registration's client secret.
    ClientSecret(&'a Secret),
    /// An OIDC token, given.
    Token(&'a Secret),
    /// A file that holds an OIDC token.
    File(&'a Secret),
    /// GitHub Actions' OIDC endpoint.
    GitHub {
        /// The endpoint (`ACTIONS_ID_TOKEN_REQUEST_URL`).
        url: &'a Secret,
        /// The bearer token that asks it (`ACTIONS_ID_TOKEN_REQUEST_TOKEN`).
        token: &'a Secret,
        /// The audience asked for.
        audience: &'a str,
    },
}

impl Source<'_> {
    /// Whether the credential is an OIDC token an identity provider issued.
    pub const fn is_federated(&self) -> bool {
        !matches!(self, Self::ClientSecret(_))
    }

    /// The source as a log field.
    const fn name(&self) -> &'static str {
        match self {
            Self::ClientSecret(_) => "client_secret",
            Self::Token(_) => "federated_token",
            Self::File(_) => "federated_token_file",
            Self::GitHub { .. } => "github_actions_oidc",
        }
    }
}

/// The credential *cx*'s tenant chose with `auth`, read with *names*.
///
/// # Errors
///
/// A key that is set to an unset `$NAME`, an `auth` that is neither word, a
/// key of the other `auth` (a secret with `oidc`, a token with
/// `client_secret`), no credential or more than one of the `oidc` sources,
/// GitHub's URL without its token (or the token without the URL).
pub fn source(cx: TenantContext<'_>, names: CredentialNames) -> Result<Source<'_>, ConnectorError> {
    let label = &cx.tenant.label;
    let setup = |message: String| ConnectorError::Setup {
        platform: label.platform.clone(),
        tenant: label.tenant.clone(),
        message,
    };
    let federation = names.federation;
    let oidc = match cx.tenant.optional_secret(names.auth)?.map(Secret::expose) {
        None | Some("client_secret") => false,
        Some("oidc") => true,
        Some(other) => {
            return Err(setup(format!(
                "{} is {other:?}: use \"client_secret\" or \"oidc\"",
                names.auth
            )));
        }
    };
    let federated = [
        federation.token,
        federation.token_file,
        federation.request_url,
        federation.request_token,
        federation.audience,
    ];
    if !oidc {
        if let Some(key) = federated
            .into_iter()
            .find(|key| cx.tenant.setup.contains_key(*key))
        {
            return Err(setup(format!(
                "{key} is an OpenID Connect setting: set {} = \"oidc\" to use it, or remove it",
                names.auth
            )));
        }
        if !cx.tenant.setup.contains_key(names.client_secret) {
            return Err(setup(format!(
                "{} is missing: set it, or set {} = \"oidc\" to sign in with an OpenID \
                 Connect token",
                names.client_secret, names.auth
            )));
        }
        return cx
            .tenant
            .secret(names.client_secret)
            .map(Source::ClientSecret);
    }
    oidc_source(cx, names)
}

/// The OpenID Connect token source a tenant with `auth = "oidc"` set: exactly
/// one of the token, the token file, or GitHub's URL with its request token.
fn oidc_source<'a>(
    cx: TenantContext<'a>,
    names: CredentialNames,
) -> Result<Source<'a>, ConnectorError> {
    let setup = |message: String| setup_error(cx, message);
    let federation = names.federation;
    if cx.tenant.setup.contains_key(names.client_secret) {
        return Err(setup(format!(
            "{} is set with {} = \"oidc\": remove it, or use \"client_secret\"",
            names.client_secret, names.auth
        )));
    }
    let token = cx.tenant.optional_secret(federation.token)?;
    let file = cx.tenant.optional_secret(federation.token_file)?;
    let url = cx.tenant.optional_secret(federation.request_url)?;
    let request_token = cx.tenant.optional_secret(federation.request_token)?;
    let audience = cx.tenant.optional_secret(federation.audience)?;
    if audience.is_some_and(|audience| audience.expose().trim().is_empty()) {
        return Err(setup(format!("{} is empty", federation.audience)));
    }
    let github = match (url, request_token) {
        (Some(url), Some(token)) => Some(Source::GitHub {
            url,
            token,
            audience: audience.map_or(DEFAULT_AUDIENCE, Secret::expose),
        }),
        (None, None) => None,
        _ => {
            return Err(setup(format!(
                "{} and {} go together: set both or neither",
                federation.request_url, federation.request_token
            )));
        }
    };
    if audience.is_some() && github.is_none() {
        return Err(setup(format!(
            "{} is the audience of GitHub's OIDC token: set it with {} and {}",
            federation.audience, federation.request_url, federation.request_token
        )));
    }
    let set: Vec<(&str, Source<'a>)> = [
        token.map(|token| (federation.token, Source::Token(token))),
        file.map(|file| (federation.token_file, Source::File(file))),
        github.map(|github| (federation.request_url, github)),
    ]
    .into_iter()
    .flatten()
    .collect();
    match set.as_slice() {
        [(_, source)] => Ok(*source),
        [] => Err(setup(format!(
            "{} = \"oidc\" needs a token: set {}, {}, or {} with {}",
            names.auth,
            federation.token,
            federation.token_file,
            federation.request_url,
            federation.request_token
        ))),
        many => Err(setup(format!(
            "{} = \"oidc\" sets more than one token ({}): keep one",
            names.auth,
            many.iter()
                .map(|(key, _)| *key)
                .collect::<Vec<_>>()
                .join(", ")
        ))),
    }
}

/// A token for *scope* (`<resource>/.default`) from Entra ID, with the
/// credentials *names* reads from the tenant's setup.
///
/// # Errors
///
/// A credential that is not set, the transport's error,
/// [`ConnectorError::Authentication`] when Entra ID refuses the
/// credentials, or [`ConnectorError::Gateway`] / [`ConnectorError::Answer`]
/// when it answers anything else without a token.
pub async fn sign_in(
    cx: TenantContext<'_>,
    names: CredentialNames,
    scope: &str,
) -> Result<Issued, ConnectorError> {
    sign_in_at(cx, LOGIN_ENDPOINT, names, scope).await
}

/// [`sign_in`] at the identity platform *authority* (a stand-in in tests).
///
/// # Errors
///
/// As [`sign_in`].
pub async fn sign_in_at(
    cx: TenantContext<'_>,
    authority: &str,
    names: CredentialNames,
    scope: &str,
) -> Result<Issued, ConnectorError> {
    let label = &cx.tenant.label;
    let tenant_id = cx.tenant.secret(names.tenant_id)?;
    let client_id = cx.tenant.secret(names.client_id)?;
    let source = source(cx, names)?;
    let failed = |message: String| ConnectorError::Authentication {
        platform: label.platform.clone(),
        tenant: label.tenant.clone(),
        message,
        detail: None,
    };
    let mut url = url::Url::parse(authority)
        .map_err(|error| failed(format!("{authority} is not a URL: {error}")))?;
    url.path_segments_mut()
        .map_err(|()| failed(format!("{authority} cannot hold a path")))?
        .pop_if_empty()
        .extend([tenant_id.expose(), "oauth2", "v2.0", "token"]);
    // The proof: the secret, or the assertion (read, or requested, now: a
    // renewed token is picked up, and the access token it buys is cached).
    let proof = match source {
        Source::ClientSecret(secret) => secret.clone(),
        Source::Token(token) => given_token(cx, names.federation.token, token)?,
        Source::File(path) => token_from_file(cx, names.federation.token_file, path)?,
        Source::GitHub {
            url,
            token,
            audience,
        } => github_token(cx, names.federation, url, token, audience).await?,
    };
    let form = token_form(
        client_id.expose(),
        source.is_federated(),
        proof.expose(),
        scope,
    );
    let mut request = cx
        .http
        .request(crate::transport::Method::POST, url.as_str())
        .header("Content-Type", "application/x-www-form-urlencoded")
        .body(form)
        // A sign-in writes no rule (`HttpClient::writes_taken`).
        .read_only()
        .build()
        .map_err(|error| ConnectorError::Setup {
            platform: label.platform.clone(),
            tenant: label.tenant.clone(),
            message: error.describe(),
        })?;
    // Issuing a token changes nothing: a 429 or a gateway's 5xx is retried
    // as an idempotent call is, `Retry-After` honoured.
    request.set_idempotent(true);
    tracing::debug!(
        platform = %label.platform,
        tenant = %label.tenant,
        scope,
        credential = source.name(),
        "signing in to Entra ID"
    );
    let answer = Answer::fetch(cx.http, request, cx.cancel).await?;
    let body = answer.json();
    let token = body
        .as_ref()
        .and_then(|body| body.get("access_token"))
        .and_then(Json::as_str)
        .filter(|token| !token.is_empty());
    if let Some(token) = token
        && answer.status == 200
    {
        return Ok(Issued {
            token: Secret::new(token),
            lifetime: lifetime(body.as_ref().and_then(|body| body.get("expires_in"))),
        });
    }
    Err(token_refusal(cx, &source, &proof, &url, answer))
}

/// The error for an answer that issued no token: the credentials' refusal, or
/// the identity platform's own state.
fn token_refusal(
    cx: TenantContext<'_>,
    source: &Source<'_>,
    proof: &Secret,
    url: &url::Url,
    answer: Answer,
) -> ConnectorError {
    let label = &cx.tenant.label;
    let failed = |message: String| ConnectorError::Authentication {
        platform: label.platform.clone(),
        tenant: label.tenant.clone(),
        message,
        detail: None,
    };
    // Entra never echoes the secret. Should an answer do (a proxy or server
    // echoing the form it was sent), in any form it may take there, it is
    // masked in the whole body before any of it is read, so an excerpt can
    // never hold part of it either. The assertion is masked the same way.
    let forms = secret_forms(proof.expose());
    let mask = |text: String| {
        forms
            .iter()
            .fold(text, |text, form| text.replace(form.as_str(), "***"))
    };
    let answer = Answer {
        body: mask(answer.text()).into_bytes(),
        ..answer
    };
    let body = answer.json();
    let field = |name: &str| {
        body.as_ref()
            .and_then(|body| body.get(name))
            .filter(|value| !value.is_null())
            .map(Json::to_text)
            .filter(|text| !text.trim().is_empty())
    };
    // A refusal of the credentials: OAuth 2.0's error answer (RFC 6749
    // §5.2), `400` or `401` with an `error` code (AADSTS… in its
    // description).
    if matches!(answer.status, 400 | 401)
        && let Some(error) = field("error")
    {
        let reason = field("error_description").unwrap_or(error);
        let hint = if source.is_federated() {
            federated_hint(&reason)
        } else {
            ""
        };
        return failed(mask(format!(
            "Entra ID issued no token for tenant {}: {reason}{hint}",
            label.tenant
        )));
    }
    // Anything else (a rate limit or an outage still there after the
    // retries, a proxy's page) is the identity platform's state, not the
    // credentials'.
    let said = answer
        .not_json_detail()
        .or_else(|| field("error_description"))
        .or_else(|| field("error"))
        .unwrap_or_else(|| "no access token".to_owned());
    let said = mask(said);
    let status = answer.status;
    if let Some(hint) = gateway_answer(status, Some(answer.elapsed)) {
        return ConnectorError::Gateway {
            platform: label.platform.clone(),
            tenant: label.tenant.clone(),
            message: format!(
                "Entra ID answered HTTP {status} when tenant {} signed in ({said}): {hint}",
                label.tenant
            ),
            status,
        };
    }
    ConnectorError::Answer {
        platform: label.platform.clone(),
        tenant: label.tenant.clone(),
        address: crate::error::origin(url),
        reason: format!("Entra ID answered HTTP {status} and issued no token: {said}"),
    }
}

/// What to check when Entra refuses an OIDC token, from the `AADSTS` code in
/// its *description*: the token's lifetime for `700024`, the app
/// registration's federated credential for the codes that say none matches,
/// nothing for any other code (a wrong tenant or client id is not the
/// federated credential's fault).
fn federated_hint(description: &str) -> &'static str {
    let digits: String = description
        .split_once("AADSTS")
        .map(|(_, rest)| rest.chars().take_while(char::is_ascii_digit).collect())
        .unwrap_or_default();
    match digits.as_str() {
        "700024" => {
            " The OIDC token is outside its valid time range: it expired, or this machine's \
             clock is off. A federated token given in a variable is read once, so renew it in \
             the job that runs opentide; a token file and GitHub Actions' request are read \
             again at every sign-in."
        }
        "70021" | "70025" | "700211" | "700212" => {
            " Check the app registration's federated credential: its issuer, subject and \
             audience must match the OIDC token's."
        }
        _ => "",
    }
}

/// The token request's body: `client_credentials` for *client_id* and
/// *scope*, proved by *proof*, an assertion when *federated* and the client
/// secret otherwise.
fn token_form(client_id: &str, federated: bool, proof: &str, scope: &str) -> String {
    let mut form = url::form_urlencoded::Serializer::new(String::new());
    form.append_pair("grant_type", "client_credentials")
        .append_pair("client_id", client_id);
    if federated {
        form.append_pair("client_assertion_type", ASSERTION_TYPE)
            .append_pair("client_assertion", proof);
    } else {
        form.append_pair("client_secret", proof);
    }
    form.append_pair("scope", scope).finish()
}

/// A setup error of *cx*'s tenant.
fn setup_error(cx: TenantContext<'_>, message: String) -> ConnectorError {
    ConnectorError::Setup {
        platform: cx.tenant.label.platform.clone(),
        tenant: cx.tenant.label.tenant.clone(),
        message,
    }
}

/// The OIDC token a setup value holds: the value without the whitespace a
/// variable or a file may add around it.
fn given_token(cx: TenantContext<'_>, key: &str, token: &Secret) -> Result<Secret, ConnectorError> {
    let token = token.expose().trim();
    if token.is_empty() {
        return Err(setup_error(cx, format!("{key} is empty")));
    }
    Ok(Secret::new(token))
}

/// The OIDC token the file *path* holds, read now.
fn token_from_file(
    cx: TenantContext<'_>,
    key: &str,
    path: &Secret,
) -> Result<Secret, ConnectorError> {
    let path = path.expose();
    let unreadable = |reason: String| {
        setup_error(
            cx,
            format!("{key}: the OpenID Connect token file {path:?} cannot be read: {reason}"),
        )
    };
    // A pipe or a device would block here with no timeout: only a file is read.
    let metadata = std::fs::metadata(path).map_err(|error| unreadable(error.to_string()))?;
    if !metadata.is_file() {
        return Err(unreadable("it is not a regular file".to_owned()));
    }
    let file = std::fs::File::open(path).map_err(|error| unreadable(error.to_string()))?;
    let mut bytes = Vec::new();
    file.take(MAX_TOKEN_FILE + 1)
        .read_to_end(&mut bytes)
        .map_err(|error| unreadable(error.to_string()))?;
    if bytes.len() as u64 > MAX_TOKEN_FILE {
        return Err(unreadable(format!(
            "it is larger than {} KiB, no token",
            MAX_TOKEN_FILE / 1024
        )));
    }
    let text = String::from_utf8(bytes).map_err(|_| unreadable("it is not text".to_owned()))?;
    if text.trim().is_empty() {
        return Err(unreadable("it is empty".to_owned()));
    }
    Ok(Secret::new(text.trim()))
}

/// An OIDC token from GitHub Actions: `GET <url>&audience=<audience>` with
/// the job's request token, answered `{"value": "<jwt>"}`. GitHub issues the
/// token only to a job with `permissions: id-token: write`.
async fn github_token(
    cx: TenantContext<'_>,
    names: FederationNames,
    request_url: &Secret,
    request_token: &Secret,
    audience: &str,
) -> Result<Secret, ConnectorError> {
    let label = &cx.tenant.label;
    let mut url = url::Url::parse(request_url.expose())
        .map_err(|error| setup_error(cx, format!("{} is not a URL: {error}", names.request_url)))?;
    // The request token goes to this URL: never in the clear, a stand-in on
    // this machine apart.
    let local = match url.host() {
        Some(url::Host::Domain(name)) => name.eq_ignore_ascii_case("localhost"),
        Some(url::Host::Ipv4(address)) => address.is_loopback(),
        Some(url::Host::Ipv6(address)) => address.is_loopback(),
        None => false,
    };
    if url.scheme() != "https" && !(url.scheme() == "http" && local) {
        return Err(setup_error(
            cx,
            format!(
                "{} must be an https URL: the request token is sent to it",
                names.request_url
            ),
        ));
    }
    url.query_pairs_mut().append_pair("audience", audience);
    let request = cx
        .http
        .request(crate::transport::Method::GET, url.as_str())
        .secret_header(
            "Authorization",
            format!("Bearer {}", request_token.expose()),
        )
        .header("Accept", "application/json; api-version=2.0")
        .build()
        .map_err(|error| setup_error(cx, error.describe()))?;
    tracing::debug!(
        platform = %label.platform,
        tenant = %label.tenant,
        "requesting an OIDC token from GitHub Actions"
    );
    let answer = Answer::fetch(cx.http, request, cx.cancel).await?;
    let found = answer
        .json()
        .as_ref()
        .and_then(|body| body.get("value"))
        .and_then(Json::as_str)
        .filter(|token| !token.is_empty())
        .map(Secret::new);
    if let Some(token) = found
        && answer.status == 200
    {
        return Ok(token);
    }
    let status = answer.status;
    if matches!(status, 401 | 403) {
        return Err(ConnectorError::authentication(
            &label.platform,
            &label.tenant,
            format!(
                "GitHub Actions refused to issue an OIDC token for tenant {} (HTTP {status}): \
                 the job needs `permissions: id-token: write`, and {} and {} must be the \
                 job's ACTIONS_ID_TOKEN_REQUEST_URL and ACTIONS_ID_TOKEN_REQUEST_TOKEN",
                label.tenant, names.request_url, names.request_token
            ),
        ));
    }
    let said = answer
        .not_json_detail()
        .unwrap_or_else(|| "no token".to_owned());
    if let Some(hint) = gateway_answer(status, Some(answer.elapsed)) {
        return Err(ConnectorError::Gateway {
            platform: label.platform.clone(),
            tenant: label.tenant.clone(),
            message: format!(
                "GitHub Actions answered HTTP {status} when tenant {} asked for an OIDC token \
                 ({said}): {hint}",
                label.tenant
            ),
            status,
        });
    }
    Err(ConnectorError::Answer {
        platform: label.platform.clone(),
        tenant: label.tenant.clone(),
        address: crate::error::origin(&url),
        reason: format!("GitHub Actions answered HTTP {status} and issued no OIDC token: {said}"),
    })
}

/// The forms *secret* may be echoed in: as it is; form-encoded, a space as
/// `+` or `%20`; percent-encoded as a URI component or byte by byte; each
/// escape's hex in either case; and as a JSON string's content. Longest
/// first, so a longer form is masked whole; none when the secret is empty.
fn secret_forms(secret: &str) -> Vec<String> {
    use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, utf8_percent_encode};
    /// RFC 3986's unreserved characters left as they are.
    const UNRESERVED: &AsciiSet = &NON_ALPHANUMERIC
        .remove(b'-')
        .remove(b'.')
        .remove(b'_')
        .remove(b'~');
    /// JavaScript's `encodeURIComponent`.
    const COMPONENT: &AsciiSet = &UNRESERVED
        .remove(b'!')
        .remove(b'*')
        .remove(b'\'')
        .remove(b'(')
        .remove(b')');
    if secret.is_empty() {
        return Vec::new();
    }
    let encoded = [
        url::form_urlencoded::byte_serialize(secret.as_bytes()).collect(),
        utf8_percent_encode(secret, NON_ALPHANUMERIC).to_string(),
        utf8_percent_encode(secret, UNRESERVED).to_string(),
        utf8_percent_encode(secret, COMPONENT).to_string(),
    ];
    // A `+` the secret holds is `%2B` in each: a `+` there is a space.
    let mut forms: Vec<String> = encoded
        .iter()
        .flat_map(|text| [text.replace('+', "%20"), text.replace("%20", "+")])
        .flat_map(|text| [lower_hex(&text), text])
        .collect();
    forms.push(secret.to_owned());
    if let Ok(quoted) = serde_json::to_string(secret)
        && let Some(inner) = quoted.strip_prefix('"').and_then(|q| q.strip_suffix('"'))
    {
        forms.push(inner.to_owned());
    }
    forms.sort_by_key(|form| std::cmp::Reverse(form.len()));
    forms.dedup();
    forms
}

/// *text* with the hex digits of each `%XX` escape in lower case.
fn lower_hex(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut after = 0;
    for c in text.chars() {
        if c == '%' {
            after = 2;
            out.push(c);
        } else if after > 0 {
            after -= 1;
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_secret_is_masked_in_every_form_it_may_be_echoed_in() {
        let secret = "aB3~Q8_x.y+z/w=v&u%t s~9";
        let forms = secret_forms(secret);
        for echoed in [
            secret,
            "aB3%7EQ8_x.y%2Bz%2Fw%3Dv%26u%25t+s%7E9",
            "aB3%7EQ8_x.y%2Bz%2Fw%3Dv%26u%25t%20s%7E9",
            "aB3~Q8_x.y%2Bz%2Fw%3Dv%26u%25t+s~9",
            "aB3~Q8_x.y%2Bz%2Fw%3Dv%26u%25t%20s~9",
            "aB3~Q8_x.y%2bz%2fw%3dv%26u%25t+s~9",
            "aB3%7EQ8%5Fx%2Ey%2Bz%2Fw%3Dv%26u%25t%20s%7E9",
        ] {
            assert!(
                forms.iter().any(|form| form == echoed),
                "{echoed}: {forms:?}"
            );
        }
        assert!(secret_forms("").is_empty());
        // Longest first: the `+` form is masked before a shorter one could
        // leave part of it.
        assert!(forms.windows(2).all(|pair| pair[0].len() >= pair[1].len()));
    }
}
