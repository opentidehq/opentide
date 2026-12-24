//! The failure model of a run: a tenant or platform that could not deploy,
//! what a failure stops (the rule, its tenant or the run), and a connector
//! error read as a failure in words.

use super::verdict::RowStatus;
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{DeployError, DeployFailure, DeployScope};

use super::{RuleResult, bounded};
use crate::json::{Json, Object};

/// A tenant (or a whole platform, with no tenant) that could not deploy.
#[derive(Debug, Clone)]
pub(super) struct Unusable {
    pub(super) platform: String,
    pub(super) tenant: Option<String>,
    pub(super) error: String,
    /// Why the tenant could not be used, when a cause the run reports by a
    /// code of its own explains it ([`TenantCause`]): the run's
    /// `failure.code` is that cause's when every failure of the run has it
    /// ([`tenant_failure`](super::ending::tenant_failure)).
    pub(super) cause: Option<TenantCause>,
}

/// Why a tenant could not be used, in the words of `validate query --live`:
/// what the run's `failure.code` says when no rule failed and every failure
/// of the run is a tenant with the same cause.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TenantCause {
    /// The tenant refused the credential (an HTTP 401, or a role it
    /// refuses): `authentication_failed`.
    Refused,
    /// The tenant could not be reached (a refused or dropped connection,
    /// DNS, a certificate it is not trusted for, a proxy):
    /// `tenant_unreachable`. A tenant that answered too slowly is not.
    Unreachable,
}

impl TenantCause {
    /// The cause of *error*, by the connector error or the platform's own
    /// code ([`DeployError::refused_credential`], [`DeployError::is_unreachable`]).
    pub(super) fn of(error: &DeployError) -> Option<Self> {
        if error.refused_credential() {
            Some(Self::Refused)
        } else if error.is_unreachable() {
            Some(Self::Unreachable)
        } else {
            None
        }
    }

    /// The cause of a connector error ([`ConnectorError::refused_credential`],
    /// [`ConnectorError::is_unreachable`]).
    pub(super) fn of_connector(error: &ConnectorError) -> Option<Self> {
        if error.refused_credential() {
            Some(Self::Refused)
        } else if error.is_unreachable() {
            Some(Self::Unreachable)
        } else {
            None
        }
    }

    /// The run's `failure.code` when every failure has this cause.
    pub(super) fn code(self) -> &'static str {
        match self {
            Self::Refused => super::super::validate_live::AUTHENTICATION_FAILED,
            Self::Unreachable => super::super::validate_live::TENANT_UNREACHABLE,
        }
    }

    /// The key that lists every tenant when several have this cause, as
    /// `refused_tenants` does in `validate query --live`.
    pub(super) fn tenants_key(self) -> &'static str {
        match self {
            Self::Refused => "refused_tenants",
            Self::Unreachable => "unreachable_tenants",
        }
    }
}

impl Unusable {
    fn to_json(&self) -> Json {
        let mut fields = Object::from([("platform".to_owned(), Json::str(&self.platform))]);
        if let Some(tenant) = &self.tenant {
            fields.insert("tenant".into(), Json::str(tenant));
        }
        fields.insert("error".into(), Json::str(&self.error));
        Json::Object(fields)
    }
}

/// What a failure stops: one rule, the rest of its tenant, or the run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Stops {
    /// The rule fails; the run goes on with the next one.
    Rule,
    /// The tenant cannot be used (its credentials, its connection): its
    /// remaining rules are not attempted, the other tenants go on.
    Tenant,
    /// An interrupt: nothing more is sent.
    Run,
}

/// A failure, in words: the failed rule's line and the run's message say it
/// (`failure`), and what it stops.
#[derive(Debug, Clone)]
pub(super) struct Raised {
    problem: String,
    pub(super) stops: Stops,
    /// Why the tenant failed ([`Unusable::cause`]).
    pub(super) cause: Option<TenantCause>,
}

impl Raised {
    /// A failure of the rule being sent.
    pub(super) fn new(problem: impl Into<String>) -> Self {
        Self {
            problem: problem.into(),
            stops: Stops::Rule,
            cause: None,
        }
    }

    /// The same failure, with the tenant's *cause* when it has one (and the
    /// one it already had otherwise).
    pub(super) fn caused_by(self, cause: Option<TenantCause>) -> Self {
        Self {
            cause: self.cause.or(cause),
            ..self
        }
    }

    /// The same failure, stopping `stops`.
    pub(super) fn stopping(self, stops: Stops) -> Self {
        Self { stops, ..self }
    }

    /// The problem, for the run's message.
    pub(super) fn error(&self) -> String {
        self.problem.trim().to_owned()
    }

    /// The problem on one bounded line, for the rule being sent.
    pub(super) fn describe(&self) -> String {
        bounded(&self.problem)
    }
}

/// What follows the first of `count` failures in the run's error.
pub(super) fn more_failures(count: usize) -> String {
    match count.saturating_sub(1) {
        0 => String::new(),
        1 => " (and 1 more failure)".to_owned(),
        more => format!(" (and {more} more failures)"),
    }
}

/// Every failure of a run, each with its line for the run's `error`: the
/// failed rules (platform, tenant, id, name, error), then the tenants and
/// platforms that could not deploy.
pub(super) fn failures(
    results: &[RuleResult],
    unusable: &[Unusable],
    refused: &[String],
) -> Vec<(String, Json)> {
    // Rules refused before any platform was planned (`external_id_in_rule`).
    let refused = refused.iter().map(|uuid| {
        let error = "external_id_in_rule: the rule still carries vendor ids; deploy reads them \
                     only from .opentide/states/deployment/";
        (
            format!("Deployment refused rule {uuid}: {error}"),
            Json::object([("id", Json::str(uuid)), ("error", Json::str(error))]),
        )
    });
    let rules = results
        .iter()
        .filter(|result| result.status == RowStatus::Failed)
        .map(|result| {
            let error = result.error.clone().unwrap_or_default();
            let mut fields = Object::from([("platform".to_owned(), Json::str(&result.platform))]);
            if let Some(tenant) = &result.tenant {
                fields.insert("tenant".into(), Json::str(tenant));
            }
            fields.insert("id".into(), Json::str(&result.id));
            fields.insert("name".into(), Json::str(&result.name));
            fields.insert("error".into(), Json::str(&error));
            (
                format!(
                    "Deployment to {} failed on {}: {error}",
                    result.platform, result.name
                ),
                Json::Object(fields.into_iter().collect()),
            )
        });
    let tenants = unusable.iter().map(|failure| {
        let line = match &failure.tenant {
            Some(tenant) => format!(
                "Deployment to {} failed on tenant {tenant}: {}",
                failure.platform, failure.error
            ),
            None => format!(
                "Deployment to {} failed: {}",
                failure.platform, failure.error
            ),
        };
        (line, failure.to_json())
    });
    refused.chain(rules).chain(tenants).collect()
}

/// A connector error as a failure: of the rule for an answer the tenant
/// refused, of the tenant for its connection or credentials, of the run for
/// an interrupt.
pub(super) fn raised(error: &ConnectorError) -> Raised {
    let stops = match error {
        ConnectorError::Cancelled => Stops::Run,
        ConnectorError::Unreachable { .. }
        | ConnectorError::Timeout { .. }
        | ConnectorError::Setup { .. }
        | ConnectorError::MissingCredential { .. }
        | ConnectorError::Crashed { .. }
        | ConnectorError::Authentication { .. }
        | ConnectorError::Forbidden { .. }
        | ConnectorError::Gateway { .. }
        | ConnectorError::NetworkUnavailable { .. } => Stops::Tenant,
        // Exhaustive: a new kind must say what it stops, as
        // `DeployError::from` must say what it fails.
        ConnectorError::Answer { .. }
        | ConnectorError::Refused { .. }
        | ConnectorError::Unsupported { .. }
        | ConnectorError::QueryTimedOut { .. }
        | ConnectorError::Inconclusive { .. } => Stops::Rule,
    };
    described(error)
        .stopping(stops)
        .caused_by(TenantCause::of_connector(error))
}

/// A rule's failure for an unset variable of the setup: the rule only.
pub(super) fn unset_variable(error: &ConnectorError) -> Raised {
    raised(error).stopping(Stops::Rule)
}

/// A `Deployer`'s failure, raised by `raise` from its connector error: the
/// tenant stopped whenever the `Deployer` says the tenant failed, as the SDKs
/// report it (`DeployError::scope`), whatever the error's kind.
pub(super) fn scoped(failed: DeployError, raise: impl FnOnce(ConnectorError) -> Raised) -> Raised {
    let tenant = failed.scope == DeployScope::Tenant;
    let cause = TenantCause::of(&failed);
    let raised = raise(failed.into_connector()).caused_by(cause);
    if tenant && raised.stops == Stops::Rule {
        raised.stopping(Stops::Tenant)
    } else {
        raised
    }
}

/// A rule's failure on the by-uuid path, or a retirement's, raised. A failure
/// the connector made with a code of its own (Defender's
/// `microsoft_defender_rule_conflict`, Splunk's
/// `splunk_renamed_search_not_deleted`, HarfangLab's
/// `harfanglab_request_invalid`) keeps it in the row's error
/// (`code: message`), as Bitdefender's and Google SecOps' do:
/// [`DeployError::into_connector`] makes it a [`ConnectorError::Refused`],
/// which has no code (#1886, #1894). A failure that came from a connector
/// error, or the generic `tenant_refused`, reads as it did.
pub(super) fn coded_failure(failed: DeployError) -> Raised {
    let own = (failed.connector.is_none() && failed.failure.code != "tenant_refused")
        .then_some(failed.failure.code);
    scoped(failed, |error| match own {
        Some(code) => raised(&coded(code, error)),
        None => raised(&error),
    })
}

/// A failure's words with its code first (`code: message`), as the row of a
/// rule or tenant a platform's own sender reports shows it (#1909). A message
/// that already starts with the code (an Exabeam tenant error's own text)
/// is not given it twice, and nor is one that is the code alone (an
/// interrupt's `interrupted`).
pub(super) fn coded_text(failure: &DeployFailure) -> String {
    let prefix = format!("{}:", failure.code);
    if failure.message.starts_with(&prefix) || failure.message == failure.code {
        failure.message.clone()
    } else {
        format!("{} {}", prefix, failure.message)
    }
}

/// [`coded_text`] for a rule's failure the way [`coded_failure`] reads one: a
/// failure a connector error made, or the generic `tenant_refused`, has no code
/// of its own to show and reads as its message (#1909).
pub(super) fn coded_rule_text(error: &DeployError) -> String {
    if error.connector.is_none() && error.failure.code != "tenant_refused" {
        coded_text(&error.failure)
    } else {
        error.failure.message.clone()
    }
}

/// *error* with *code* before its message (`code: message`), as the row's
/// error shows a coded failure; an error of another kind is kept.
fn coded(code: &str, error: ConnectorError) -> ConnectorError {
    match error {
        ConnectorError::Refused {
            platform,
            tenant,
            detail,
            message,
            status,
        } => ConnectorError::Refused {
            platform,
            tenant,
            detail,
            message: format!("{code}: {message}"),
            status,
        },
        other => other,
    }
}

/// A connector error's words: its own message, the tenant's reason after a
/// refusal, and the tenant that refused the credentials.
fn described(error: &ConnectorError) -> Raised {
    match error {
        ConnectorError::Cancelled => Raised::new("interrupted"),
        ConnectorError::Authentication {
            platform,
            tenant,
            message,
            ..
        } => Raised::new(format!("{platform} tenant '{tenant}': {message}")),
        ConnectorError::Refused {
            message,
            detail: Some(detail),
            ..
        } if !detail.trim().is_empty() && !message.contains(detail.trim()) => {
            Raised::new(format!("{message}: {}", detail.trim()))
        }
        other => Raised::new(other.to_string()),
    }
}
