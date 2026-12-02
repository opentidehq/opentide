//! What a deploy of one rule came to (#2514): the one model every platform's
//! sender reads, in place of a `match` on the `Result` of
//! [`Deployer::deploy`](crate::connector::Deployer::deploy) each repeats.
//!
//! [`settle`] sorts the result into a [`RuleOutcome`]: the rule deployed (with
//! the change it makes to deployment state), the rule failed, the tenant
//! failed, or the run was interrupted. The command line renders the outcome:
//! the log lines, the result row, the exit code. Both enums are exhaustive on
//! purpose: a sender that matches one fails to build when a variant is added,
//! instead of dropping it.

use crate::connector::{DeployError, DeployOutcome, DeployScope};

/// What a deployed rule does to the id deployment state holds for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StateChange {
    /// The rule is gone from the tenant: forget its id.
    Forget,
    /// The tenant gave the rule an id the state does not hold (a create, or a
    /// rule it created again): record it.
    Record(String),
    /// The id the state holds still names the rule.
    Keep,
}

impl StateChange {
    /// The change *done* makes, when the state holds *stored* for the rule: no
    /// id after the deploy forgets it, an id other than the stored one is
    /// recorded.
    #[must_use]
    pub fn of(done: &DeployOutcome, stored: Option<&str>) -> Self {
        match done.remote_id.as_deref() {
            None => Self::Forget,
            Some(id) if Some(id) != stored => Self::Record(id.to_owned()),
            Some(_) => Self::Keep,
        }
    }
}

/// How one rule's deploy ended.
#[derive(Debug)]
pub enum RuleOutcome {
    /// The tenant took the rule: what it did, and the change to deployment
    /// state.
    Deployed {
        /// What the deploy did, with its warnings and events.
        done: DeployOutcome,
        /// The change to the id the state holds.
        state: StateChange,
    },
    /// The rule failed; the tenant's other rules can still deploy.
    RuleFailed(DeployError),
    /// The tenant cannot take any rule: its other rules are not attempted.
    TenantFailed(DeployError),
    /// The run was interrupted (Ctrl-C, a cancelled MCP call).
    Interrupted(DeployError),
}

/// Sorts a deploy's result into its [`RuleOutcome`]; *stored* is the id the
/// state held for the rule before the deploy.
#[must_use]
pub fn settle(deployed: Result<DeployOutcome, DeployError>, stored: Option<&str>) -> RuleOutcome {
    match deployed {
        Ok(done) => {
            let state = StateChange::of(&done, stored);
            RuleOutcome::Deployed { done, state }
        }
        Err(error) if error.scope == DeployScope::Rule => RuleOutcome::RuleFailed(error),
        Err(error) if error.is_interrupted() => RuleOutcome::Interrupted(error),
        Err(error) => RuleOutcome::TenantFailed(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ConnectorError;
    use crate::connector::{DeployFailure, Operation};

    fn done(id: Option<&str>, operation: Operation) -> DeployOutcome {
        DeployOutcome::new(id.map(str::to_owned), operation)
    }

    #[test]
    fn a_deploy_with_no_id_forgets_one_with_a_new_id_records_and_the_same_id_keeps() {
        assert_eq!(
            StateChange::of(&done(None, Operation::Delete), Some("a")),
            StateChange::Forget
        );
        assert_eq!(
            StateChange::of(&done(Some("b"), Operation::Create), None),
            StateChange::Record("b".into())
        );
        // A rule the tenant created again under a new id.
        assert_eq!(
            StateChange::of(&done(Some("b"), Operation::Update), Some("a")),
            StateChange::Record("b".into())
        );
        assert_eq!(
            StateChange::of(&done(Some("a"), Operation::Update), Some("a")),
            StateChange::Keep
        );
    }

    #[test]
    fn a_result_is_sorted_by_what_the_failure_stops() {
        let created = settle(Ok(done(Some("1"), Operation::Create)), None);
        assert!(matches!(
            created,
            RuleOutcome::Deployed { state: StateChange::Record(ref id), .. } if id == "1"
        ));
        let rule = settle(Err(DeployError::rule(DeployFailure::new("c", "m"))), None);
        assert!(matches!(rule, RuleOutcome::RuleFailed(_)));
        let tenant = settle(Err(DeployError::tenant(DeployFailure::new("c", "m"))), None);
        assert!(matches!(tenant, RuleOutcome::TenantFailed(_)));
    }

    #[test]
    fn a_cancelled_deploy_is_an_interrupt() {
        let cancelled = DeployError::from(ConnectorError::Cancelled);
        assert!(cancelled.is_interrupted());
        assert!(matches!(
            settle(Err(cancelled), None),
            RuleOutcome::Interrupted(_)
        ));
    }
}
