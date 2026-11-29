//! How a run that sent ends: stopped by a platform, or once every platform
//! was sent to; the result it builds either way.

use super::super::result::{CommandResult, ExitCode, Status};
use super::{
    Raised, RuleResult, Sender, Unusable, bounded, failed, failures, more_failures, outcome_message,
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
            && result.status == "failed"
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
    let outcome_failed = sender.failed || refused;
    let any_failed = results.iter().any(|result| result.status == "failed");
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
        failures,
        warned: sender.warned,
    })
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
