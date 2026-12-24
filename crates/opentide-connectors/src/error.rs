//! What can go wrong between opentide and a tenant, and the failure code each
//! is reported with.
//!
//! The messages name the platform, the tenant and the tenant's address
//! (scheme, host and port: never a path, a query or credentials). A
//! credential never reaches a message: the request's URL is dropped from every reqwest error
//! before its text is read ([`describe`]).

#[cfg(not(target_os = "wasi"))]
use std::error::Error as _;

/// The `failure.code` of a command that failed for a reason not more
/// specific (docs/cli/exit-codes.md): every tenant failure.
pub const COMMAND_FAILED: &str = "command_failed";
/// The `failure.code` of a run stopped by Ctrl-C or a client's cancellation.
pub const INTERRUPTED: &str = "interrupted";
/// The `failure.code` of a tenant the WASI build of opentide cannot reach:
/// it has no network of its own (`opentide serve`'s client can make the
/// requests instead, `opentide/fetch`).
pub const NETWORK_UNAVAILABLE: &str = "network_unavailable";

/// A failure to reach, or to be answered by, one tenant.
///
/// # Two levels of failure
///
/// A client call that reaches a tenant returns `Result<Result<T, E>,
/// ConnectorError>`, and the two levels are on purpose. The outer
/// `ConnectorError` is the tenant failing: unreachable, a timeout,
/// credentials it refuses, a cancelled run. Every other call to that tenant
/// would fail the same way, so the caller `?`s it and the tenant's remaining
/// rules stop. The inner `E` (`ApiError`, `ArmError`, `SdkError`,
/// `TransportFailure`) is the platform answering this one request with a
/// refusal: the caller turns it into that rule's failure and the tenant's
/// other rules go on. A single flat error would have each caller tell the
/// two apart again, so the nesting is kept (#1950).
#[derive(Debug, thiserror::Error)]
pub enum ConnectorError {
    /// The connection, DNS, TLS or the proxy failed before the tenant took
    /// the request.
    #[error("Cannot reach {platform} tenant '{tenant}' at {address}: {reason}")]
    Unreachable {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// `scheme://host[:port]` of the request.
        address: String,
        /// What failed, without the URL.
        reason: String,
    },
    /// The tenant took the request and sent no complete answer in time: no
    /// answer, or no more of it, within the read timeout (one query outlived
    /// the timeout, the tenant is not down), or an answer that kept coming
    /// past the request's overall deadline.
    #[error("{platform} tenant '{tenant}' at {address} sent no complete answer within {seconds}s")]
    Timeout {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// `scheme://host[:port]` of the request.
        address: String,
        /// The limit that ran out, in seconds: the read timeout, or the
        /// request's overall deadline (the connect timeout plus four read
        /// timeouts) when the answer kept coming.
        seconds: u64,
    },
    /// The request was answered, but the answer could not be read.
    #[error("{platform} tenant '{tenant}' at {address}: {reason}")]
    Answer {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// `scheme://host[:port]` of the request.
        address: String,
        /// What failed.
        reason: String,
        /// The HTTP status of the answer that could not be read, `None`
        /// where the failure is not an answer's (a body that could not be
        /// received).
        status: Option<u16>,
    },
    /// A tenant's settings that cannot be used: an `ssl` that is not true or
    /// false, a CA bundle that cannot be read, a proxy URL that is not one.
    #[error("{platform} tenant '{tenant}' setup: {message}")]
    Setup {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// What is wrong.
        message: String,
    },
    /// A credential's environment variable is unset.
    #[error(
        "{platform} tenant '{tenant}' setup: {key} names the environment variable {variable}, which is unset"
    )]
    MissingCredential {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// The setup key.
        key: String,
        /// The variable's name (never a value).
        variable: String,
    },
    /// The tenant's work stopped on a bug (a panic) before it returned: the
    /// tenant failed, the other tenants of the run go on.
    #[error("{platform} tenant '{tenant}': the connector stopped unexpectedly: {message}")]
    Crashed {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// The panic's message, when it has one.
        message: String,
    },
    /// The tenant answered and refused: a query it cannot run, a rule it
    /// will not take. A credential it does not accept is
    /// [`ConnectorError::Authentication`], not this. The
    /// message names the tenant; *detail* is the tenant's own words.
    #[error("{message}")]
    Refused {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// What was refused.
        message: String,
        /// The tenant's reason, when it gave one.
        detail: Option<String>,
        /// The HTTP status the tenant answered, `None` where nothing was
        /// answered (a refusal found before any request went out).
        status: Option<u16>,
    },
    /// The tenant refused the credentials: every call to the tenant fails
    /// alike. The
    /// message is the client's (`Cannot authenticate with the tenant
    /// configuration`); *detail* is what it logged.
    #[error("{message}")]
    Authentication {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// What the client says.
        message: String,
        /// What the tenant answered, when it is worth logging.
        detail: Option<String>,
        /// The HTTP status the tenant answered, `None` where it answered
        /// none (a credential file that cannot be read, a token that is not
        /// there).
        status: Option<u16>,
    },
    /// The tenant refused a request for what the credential may do (HTTP
    /// `403`: the credential is known, a privilege is missing). Unlike
    /// [`ConnectorError::Authentication`] (`401`, a credential the tenant does
    /// not accept) a backtest falls back from a plan that needs the privilege
    /// to one that does not.
    #[error("{message}")]
    Forbidden {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// What the client says, in fixed words.
        message: String,
        /// What the tenant answered, when it is worth logging.
        detail: Option<String>,
    },
    /// The backtester itself has no way to measure this rule on this tenant
    /// (a language it cannot replay): nothing the tenant did, and nothing a
    /// request answered for it.
    #[error("{message}")]
    Unsupported {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// Why, in fixed words.
        message: String,
    },
    /// An asynchronous search outlived its timeout and was stopped
    /// (a query that timed out, not a tenant that is down).
    #[error("{message}")]
    QueryTimedOut {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// What timed out.
        message: String,
        /// What to do about it.
        detail: Option<String>,
        /// The timeout the search outlived.
        timeout: std::time::Duration,
    },
    /// A gateway or proxy in front of the tenant answered for it (HTTP 502,
    /// 503 or 504, or a page that is not the API's after a slow request:
    /// a gateway timeout): one query timed out there, the tenant is not down.
    #[error("{message}")]
    Gateway {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// What answered, and what to do about it.
        message: String,
        /// The status the gateway answered.
        status: u16,
    },
    /// The tenant answered a query with a status that says nothing about the
    /// query ([`is_inconclusive`]): a server error (5xx), or a 408 or 429 still
    /// there after the retries; or with a `200` that is not its answer. Neither
    /// a refusal of the query nor proof that it runs: `validate query --live`
    /// reports it unverified (#3425).
    #[error("{message}")]
    Inconclusive {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
        /// What answered, with the status and the platform's error code.
        message: String,
        /// The status it answered.
        status: u16,
        /// The platform's own message, when it gave one.
        detail: Option<String>,
    },
    /// The run was cancelled (Ctrl-C, `$/cancelRequest`).
    #[error("interrupted")]
    Cancelled,
    /// This build has no network of its own (the WASI build, whose host gives
    /// it no sockets), and no transport was installed to reach the tenant.
    #[error(
        "this command needs the network, which the WASI build of opentide does not have; run \
         the opentide CLI"
    )]
    NetworkUnavailable {
        /// The platform's identifier.
        platform: String,
        /// The tenant's name.
        tenant: String,
    },
}

impl ConnectorError {
    /// A refusal by the tenant *tenant* of *platform* (a [`ConnectorError::Refused`]),
    /// answered with the HTTP *status* (`None` where no answer came).
    pub fn refused(
        platform: &str,
        tenant: &str,
        status: Option<u16>,
        message: impl Into<String>,
        detail: Option<String>,
    ) -> Self {
        Self::Refused {
            platform: platform.to_owned(),
            tenant: tenant.to_owned(),
            message: message.into(),
            detail,
            status,
        }
    }

    /// An answer of *status* to a query of the tenant *tenant* of *platform*
    /// that says nothing about the query (a [`ConnectorError::Inconclusive`]).
    pub fn inconclusive(
        platform: &str,
        tenant: &str,
        status: u16,
        message: impl Into<String>,
        detail: Option<String>,
    ) -> Self {
        Self::Inconclusive {
            platform: platform.to_owned(),
            tenant: tenant.to_owned(),
            message: message.into(),
            status,
            detail,
        }
    }

    /// The tenant *tenant* of *platform* refused the credentials, answering
    /// with the HTTP *status* (`None` where no answer came).
    pub fn authentication(
        platform: &str,
        tenant: &str,
        status: Option<u16>,
        message: impl Into<String>,
    ) -> Self {
        Self::Authentication {
            platform: platform.to_owned(),
            tenant: tenant.to_owned(),
            message: message.into(),
            detail: None,
            status,
        }
    }

    /// A privilege the credential lacks (HTTP `403`).
    pub fn forbidden(platform: &str, tenant: &str, message: impl Into<String>) -> Self {
        Self::Forbidden {
            platform: platform.to_owned(),
            tenant: tenant.to_owned(),
            message: message.into(),
            detail: None,
        }
    }

    /// A rule the backtester has no way to measure here.
    pub fn unsupported(platform: &str, tenant: &str, message: impl Into<String>) -> Self {
        Self::Unsupported {
            platform: platform.to_owned(),
            tenant: tenant.to_owned(),
            message: message.into(),
        }
    }

    /// A refusal and the vendor's own message as one line; any other failure as it displays.
    pub fn text(&self) -> String {
        match self {
            Self::Refused {
                message,
                detail: Some(detail),
                ..
            }
            | Self::QueryTimedOut {
                message,
                detail: Some(detail),
                ..
            }
            | Self::Inconclusive {
                message,
                detail: Some(detail),
                ..
            } if !detail.is_empty() => format!("{message}: {detail}"),
            other => other.to_string(),
        }
    }

    /// The HTTP status of the answer this failure holds, when it holds one:
    /// the [`ConnectorError::Authentication`], [`ConnectorError::Refused`] and
    /// [`ConnectorError::Answer`] the tenant answered, a gateway's and an
    /// inconclusive answer, and a [`ConnectorError::Forbidden`] (always `403`).
    pub fn status(&self) -> Option<u16> {
        match self {
            Self::Authentication { status, .. }
            | Self::Refused { status, .. }
            | Self::Answer { status, .. } => *status,
            Self::Gateway { status, .. } | Self::Inconclusive { status, .. } => Some(*status),
            Self::Forbidden { .. } => Some(403),
            _ => None,
        }
    }

    /// The `failure.code` a command reports this failure with.
    pub fn failure_code(&self) -> &'static str {
        match self {
            Self::Cancelled => INTERRUPTED,
            Self::NetworkUnavailable { .. } => NETWORK_UNAVAILABLE,
            _ => COMMAND_FAILED,
        }
    }

    /// Whether the tenant refused the credential: a [`ConnectorError::Authentication`]
    /// (`401`, or a sign-in the tenant refused), or a [`ConnectorError::Forbidden`]
    /// (`403`, a role it refuses). A sign-in that was rate-limited or failed
    /// on the tenant's side ([`is_inconclusive`]) is not a refusal.
    pub fn refused_credential(&self) -> bool {
        match self {
            Self::Authentication { status, .. } => {
                status.is_none_or(|status| !is_inconclusive(status))
            }
            Self::Forbidden { .. } => true,
            _ => false,
        }
    }

    /// Whether the tenant could not be reached at all (connection, DNS,
    /// TLS, proxy): live validation reports the tenant unreachable then,
    /// where a [`ConnectorError::Timeout`] fails one query only.
    pub fn is_unreachable(&self) -> bool {
        matches!(self, Self::Unreachable { .. })
    }
}

/// Whether an answer of *status* to a query says nothing about the query: a
/// server error (500 to 599), a request timeout (408) or a rate limit (429),
/// the last two still there after the retries ([`crate::retry`]). Any other
/// 4xx is about the request itself (#3425).
pub fn is_inconclusive(status: u16) -> bool {
    (500..=599).contains(&status) || status == 408 || status == 429
}

/// Whether an answer of *status* to a live check or a query refuses the
/// credential opentide sent, or its role, and so says nothing about the query
/// (#4777): a `401` (after the new token, where a platform asks for one) and a
/// `403`. Every live check and query runner reads the two through this, except
/// where the platform's `403` can be about one source the query reads (a
/// table, a stream): Log Analytics and Graylog answer a whole-tenant refusal
/// and a scoped one alike (docs/cli/validate.md, "A `403` from Log Analytics
/// or Graylog"), so their `403` fails that query alone, with their reason.
pub fn refuses_credential(status: u16) -> bool {
    matches!(status, 401 | 403)
}

/// `scheme://host[:port]` of *url*, without credentials, path or query.
pub fn origin(url: &url::Url) -> String {
    let host = url.host_str().unwrap_or_default();
    match url.port() {
        Some(port) => format!("{}://{host}:{port}", url.scheme()),
        None => format!("{}://{host}", url.scheme()),
    }
}

#[cfg(not(target_os = "wasi"))]
/// The text of a reqwest error and of the errors under it, without the
/// request's URL (which may carry a credential in its query or user info).
pub fn describe(error: reqwest::Error) -> String {
    let error = error.without_url();
    let mut parts: Vec<String> = Vec::new();
    let mut current: Option<&(dyn std::error::Error + 'static)> = error.source();
    let top = error.to_string();
    parts.push(top);
    while let Some(inner) = current {
        let text = inner.to_string();
        if !parts.iter().any(|part| part.contains(&text)) {
            parts.push(text);
        }
        current = inner.source();
    }
    parts.join(": ")
}

#[cfg(not(target_os = "wasi"))]
/// A reqwest error from a request to *url* on the tenant *label*, as a
/// [`ConnectorError`].
pub fn from_reqwest(
    error: reqwest::Error,
    label: &crate::TenantLabel,
    url: &url::Url,
    timeout_secs: u64,
) -> ConnectorError {
    let address = origin(url);
    if error.is_timeout() && !error.is_connect() {
        return ConnectorError::Timeout {
            platform: label.platform.clone(),
            tenant: label.tenant.clone(),
            address,
            seconds: timeout_secs,
        };
    }
    let unreachable = error.is_connect() || error.is_request() || error.is_timeout();
    let reason = describe(error);
    if unreachable {
        ConnectorError::Unreachable {
            platform: label.platform.clone(),
            tenant: label.tenant.clone(),
            address,
            reason,
        }
    } else {
        ConnectorError::Answer {
            platform: label.platform.clone(),
            tenant: label.tenant.clone(),
            address,
            reason,
            status: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each side of each bound: 408 and 429 are the only 4xx that say
    /// nothing about the query, and every 5xx is a server's.
    #[test]
    fn a_server_error_a_timeout_or_a_rate_limit_is_inconclusive() {
        for status in [408, 429, 500, 502, 503, 504, 599] {
            assert!(is_inconclusive(status), "{status}");
        }
        for status in [200, 400, 401, 403, 404, 407, 409, 428, 430, 499, 600] {
            assert!(!is_inconclusive(status), "{status}");
        }
    }

    #[test]
    fn a_401_and_a_403_alone_refuse_the_credential() {
        assert!(refuses_credential(401));
        assert!(refuses_credential(403));
        for status in [200, 400, 402, 404, 429, 500] {
            assert!(!refuses_credential(status), "{status}");
        }
    }

    #[test]
    fn a_refusal_and_a_refused_credential_hold_the_status_they_were_built_with() {
        let refused = ConnectorError::refused("splunk", "soc", Some(403), "no", None);
        assert!(matches!(
            refused,
            ConnectorError::Refused {
                status: Some(403),
                ..
            }
        ));
        assert_eq!(refused.status(), Some(403));
        let authentication = ConnectorError::authentication("splunk", "soc", Some(401), "no");
        assert!(matches!(
            authentication,
            ConnectorError::Authentication {
                status: Some(401),
                ..
            }
        ));
        assert_eq!(authentication.status(), Some(401));
        assert_eq!(
            ConnectorError::refused("splunk", "soc", None, "no", None).status(),
            None
        );
        assert_eq!(
            ConnectorError::authentication("splunk", "soc", None, "no").status(),
            None
        );
        assert_eq!(
            ConnectorError::inconclusive("splunk", "soc", 503, "busy", None).status(),
            Some(503)
        );
        assert_eq!(ConnectorError::Cancelled.status(), None);
    }

    #[test]
    fn an_inconclusive_answers_text_carries_the_platforms_message() {
        let error = ConnectorError::inconclusive(
            "sentinel",
            "lab",
            503,
            "Log Analytics answered HTTP 503 (ServiceUnavailable) on lab",
            Some("Unexpected Error".into()),
        );
        assert_eq!(
            error.text(),
            "Log Analytics answered HTTP 503 (ServiceUnavailable) on lab: Unexpected Error"
        );
        assert_eq!(
            error.to_string(),
            "Log Analytics answered HTTP 503 (ServiceUnavailable) on lab"
        );
        assert_eq!(error.failure_code(), COMMAND_FAILED);
        assert!(!error.is_unreachable());
        let ConnectorError::Inconclusive {
            platform,
            tenant,
            status,
            ..
        } = &error
        else {
            panic!("{error:?}")
        };
        assert_eq!(
            (platform.as_str(), tenant.as_str(), *status),
            ("sentinel", "lab", 503)
        );
        let bare =
            ConnectorError::inconclusive("sentinel", "lab", 500, "HTTP 500", Some(String::new()));
        assert_eq!(bare.text(), "HTTP 500");
        let none = ConnectorError::inconclusive("sentinel", "lab", 500, "HTTP 500", None);
        assert_eq!(none.text(), "HTTP 500");
    }
}
