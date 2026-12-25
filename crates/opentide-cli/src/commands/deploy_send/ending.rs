//! How a run that sent ends: stopped by a platform, or once every platform
//! was sent to; the result it builds either way.

use super::super::result::{CommandResult, ExitCode, Status};
use super::verdict::{RowStatus, run_failed};
use super::{
    Raised, RuleResult, Sender, TenantCause, Unusable, bounded, failed, failures, more_failures,
    outcome_message,
};
use crate::json::{Json, Object};

/// The result of a run `system` stopped with `raised` ([`Ran::stopped`]).
pub(super) fn stopped_by(
    system: &str,
    raised: &Raised,
    ran: Ran,
    results: &[RuleResult],
    sender_failures: &[Unusable],
    refused_rules: &[String],
    seconds: f64,
) -> CommandResult {
    let error = raised.error();
    // The rule the stop came on: its error is the stop's own (a rule
    // refused before it on the same platform is not the culprit).
    let culprit = results.iter().rev().find(|result| {
        result.platform == system
            && result.status == RowStatus::Failed
            && result.error.as_deref() == Some(raised.describe().as_str())
    });
    if culprit.is_some() {
        tracing::debug!(
            system,
            detail = error.as_str(),
            "platform_deployment_failed"
        );
    } else {
        tracing::error!(
            system,
            detail = error.as_str(),
            "platform_deployment_failed"
        );
    }
    // Every failure before the stop, and the stop itself when no rule
    // carries it.
    let mut unusable = sender_failures.to_vec();
    if culprit.is_none() {
        unusable.push(Unusable {
            platform: system.to_owned(),
            tenant: None,
            error: bounded(&error),
            cause: None,
        });
    }
    let failures = failures(results, &unusable, refused_rules);
    let culprit = culprit.map(|culprit| {
        (
            outcome_message(results, seconds, true),
            format!(
                "Deployment to {system} failed on {}: {}",
                culprit.name,
                culprit.error.clone().unwrap_or_default()
            ),
        )
    });
    ran.stopped(
        format!("Deployment to {system} failed: {error}"),
        culprit,
        failures,
    )
}

/// The result of a run that sent to every platform ([`Ran::ended`]).
pub(super) fn ending(
    ran: Ran,
    results: &[RuleResult],
    sender: &Sender<'_, '_>,
    refused: bool,
    refused_rules: &[String],
    seconds: f64,
) -> CommandResult {
    let rows: Vec<RowStatus> = results.iter().map(|result| result.status).collect();
    let outcome_failed = run_failed(sender.failed, refused, sender.failures.len(), &rows);
    let any_failed = results
        .iter()
        .any(|result| result.status == RowStatus::Failed);
    let failures = failures(results, &sender.failures, refused_rules);
    // No rule failed: the first tenant or platform that could not deploy
    // says why the run failed.
    let message = if outcome_failed && !any_failed {
        failures.first().map_or_else(
            || "Deployment finished with errors".to_owned(),
            |(line, _)| format!("{line}{}", more_failures(failures.len())),
        )
    } else {
        outcome_message(results, seconds, outcome_failed)
    };
    ran.ended(&Ending {
        message,
        failed: outcome_failed,
        rule_failed: any_failed,
        tenant_failure: tenant_failure(any_failed || !refused_rules.is_empty(), &sender.failures),
        failures,
        warned: sender.warned,
    })
}

/// The tenants that failed for one cause, and the cause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct TenantFailure {
    /// What every one of them failed for.
    pub(super) cause: TenantCause,
    /// The tenants, in order.
    pub(super) tenants: Vec<String>,
}

/// The one cause of a run's failure and the tenants that had it, in order,
/// when that is the only way the run failed: no rule failed or was refused,
/// and every failure is a tenant with the same cause (it refused the
/// credential, or it could not be reached). A run that failed any other way
/// too (a setup that cannot be used, a platform, a rule), or for different
/// causes, has no one cause, and is neither `authentication_failed` nor
/// `tenant_unreachable`.
pub(super) fn tenant_failure(rule_failed: bool, unusable: &[Unusable]) -> Option<TenantFailure> {
    if rule_failed {
        return None;
    }
    let cause = unusable.first()?.cause?;
    let tenants = unusable
        .iter()
        .map(|failure| {
            failure
                .tenant
                .clone()
                .filter(|_| failure.cause == Some(cause))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(TenantFailure { cause, tenants })
}

/// What a run that sent to its platforms ends with, however it ends.
pub(super) struct Ran {
    /// `deployed`: the platforms the run deployed to.
    pub(super) deployed: Vec<String>,
    /// `plan`: each platform's rules.
    pub(super) plan: Json,
    /// `strategies`.
    pub(super) strategies: Json,
    /// `changes`: the plan's rows.
    pub(super) changes: Json,
    /// `results`: a row per rule and tenant.
    pub(super) results: Json,
    /// `summary` ([`run_summary`]).
    pub(super) summary: Object,
}

/// How a run that sent to every platform ended.
pub(super) struct Ending {
    /// `message`.
    pub(super) message: String,
    /// The run failed: a rule, a tenant or a platform, or planning.
    pub(super) failed: bool,
    /// A rule failed (`issues_found`).
    pub(super) rule_failed: bool,
    /// The one cause and the tenants that had it, when that is all that
    /// failed ([`tenant_failure`]): `authentication_failed` or
    /// `tenant_unreachable`, naming the first.
    pub(super) tenant_failure: Option<TenantFailure>,
    /// Each failure, its line and its `failures` entry ([`failures`]).
    pub(super) failures: Vec<(String, Json)>,
    /// Some rules reported deployment warnings.
    pub(super) warned: bool,
}

impl Ran {
    /// The keys every such result starts with.
    fn head(&self) -> Object {
        Object::from([
            (
                "deployed".into(),
                Json::Array(self.deployed.iter().map(Json::str).collect()),
            ),
            ("dry_run".into(), Json::Bool(false)),
            ("plan".into(), self.plan.clone()),
        ])
    }

    /// A run a platform stopped: failed, exit 1, with `message`, or, when
    /// the stop came on a rule (`culprit`: the run's outcome message and the
    /// rule's error), that message, the error and `issues_found`.
    pub(super) fn stopped(
        self,
        message: String,
        culprit: Option<(String, String)>,
        failures: Vec<(String, Json)>,
    ) -> CommandResult {
        let mut result = failed(&message);
        result.data = self.head();
        result.data.insert("strategies".into(), self.strategies);
        result.data.insert("changes".into(), self.changes);
        result.data.insert("results".into(), self.results);
        result.summary = self.summary;
        if let Some((outcome, error)) = culprit {
            result.message = Some(outcome);
            result.data.insert("error".into(), Json::Str(error));
            result.failure.code = Some(super::super::ISSUES_FOUND.to_owned());
        }
        result.data.insert(
            "failures".into(),
            Json::Array(failures.into_iter().map(|(_, failure)| failure).collect()),
        );
        result
    }

    /// A run that sent to every platform: completed, or failed (exit 1) with
    /// `issues_found` when a rule failed; the first failure is its `error`.
    pub(super) fn ended(self, ending: &Ending) -> CommandResult {
        let (status, exit) = if ending.failed {
            (Status::Failed, ExitCode::Failure)
        } else {
            (Status::Completed, ExitCode::Success)
        };
        let mut result = CommandResult {
            status,
            message: Some(ending.message.clone()),
            exit,
            summary: self.summary.clone(),
            data: self.head(),
            ..CommandResult::default()
        };
        result.data.insert("changes".into(), self.changes);
        result.data.insert("results".into(), self.results);
        if ending.failed && ending.rule_failed {
            result.failure.code = Some(super::super::ISSUES_FOUND.to_owned());
        }
        if ending.failed
            && !ending.rule_failed
            && let Some(TenantFailure { cause, tenants }) = &ending.tenant_failure
            && let Some(first) = tenants.first()
        {
            // As `validate query --live` reports a tenant that refused the
            // check or that it could not reach: the first tenant, and every
            // one when there are several.
            result.failure.code = Some(cause.code().to_owned());
            result.data.insert("tenant".into(), Json::str(first));
            if tenants.len() > 1 {
                result.data.insert(
                    cause.tenants_key().into(),
                    Json::Array(tenants.iter().map(Json::str).collect()),
                );
            }
        }
        if let Some((first, _)) = ending.failures.first() {
            // The run's error names its first failure, the one that stopped
            // the run when one did.
            let more = more_failures(ending.failures.len());
            result
                .data
                .insert("error".into(), Json::str(format!("{first}{more}")));
            result.data.insert(
                "failures".into(),
                Json::Array(
                    ending
                        .failures
                        .iter()
                        .map(|(_, failure)| failure.clone())
                        .collect(),
                ),
            );
        }
        if ending.warned {
            result
                .warnings
                .push("Some rules reported deployment warnings".to_owned());
        }
        result.data.insert("strategies".into(), self.strategies);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::{Ran, ending};
    use crate::json::{Json, Object};

    /// A run that failed with nothing to name (no failed rule, tenant or
    /// platform) still fails, and says it finished with errors.
    #[test]
    fn a_failed_run_with_nothing_to_name_says_it_finished_with_errors() {
        let dir = tempfile::tempdir().expect("a folder");
        let fs = opentide_workspace::OsFs;
        let workspace = opentide_workspace::Workspace::open(
            std::sync::Arc::new(fs),
            opentide_workspace::Options {
                roots: opentide_workspace::RootOptions {
                    repo: Some(dir.path().into()),
                    cwd: dir.path().into(),
                    ..Default::default()
                },
            },
        )
        .expect("the workspace opens");
        let owned = opentide_compile::Owned::new(
            &opentide_schema::vocab::Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .expect("the configuration reads");
        let compile = owned.context(workspace.index());
        let env = crate::env::Env::from_pairs(Vec::<(String, String)>::new());
        let registry = opentide_connectors::Registry::new();
        let sink: crate::logging::Sink = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let cx = super::super::Context {
            repo: None,
            env: &env,
            cwd: dir.path(),
            proxy: None,
            interrupted: &|| false,
            now: jiff::Timestamp::UNIX_EPOCH,
            registry: &registry,
            lines: super::super::Lines {
                sink,
                console: crate::render::outcome::Console {
                    colour: crate::render::text::Colour::None,
                    width: None,
                },
                silent: true,
                quiet: false,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        };
        let args = super::super::Args::default();
        let warned = std::sync::Mutex::new(std::collections::HashSet::new());
        let tip = super::super::derived::Tip::default();
        let definitions = crate::commands::deploy_definitions::Run::default();
        let macros = crate::commands::deploy_macros::Run::default();
        let folds = super::super::fold::Folds::default();
        let mut sender = super::super::sending::sender(
            &args,
            &cx,
            &workspace,
            &compile,
            &[],
            (&warned, &tip),
            (&definitions, &macros, &folds),
        );
        let ran = || Ran {
            deployed: Vec::new(),
            plan: Json::Object(Object::new()),
            strategies: Json::Array(Vec::new()),
            changes: Json::Array(Vec::new()),
            results: Json::Array(Vec::new()),
            summary: Object::new(),
        };
        sender.failed = true;
        let result = ending(ran(), &[], &sender, false, &[], 0.0);
        assert_eq!(
            result.message.as_deref(),
            Some("Deployment finished with errors")
        );
        assert_eq!(result.exit, crate::commands::result::ExitCode::Failure);
    }
}
