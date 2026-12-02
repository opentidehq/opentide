//! The deploy of one rule as every host drives it (#2514): the request sent
//! through the platform's [`Deployer`], its result settled into a
//! [`RuleOutcome`], and the deployment state the outcome changes written
//! through the workspace's [`WriteFs`]. The host renders the [`Driven`]
//! result (log lines, result rows, exit codes) and reads nothing else.
//!
//! [`apply_state`] is the only caller of `record_created` and
//! `record_deleted`: a platform's sender cannot write an id the outcome did
//! not settle on.
//!
//! Like [`outcome`](super::outcome) this is internal to the command line and
//! the tenant driver, with no stability promise.

use std::path::Path;

use opentide_workspace::fs::WriteFs;
use opentide_workspace::state::shard::{ExternalId, StateError};
use opentide_workspace::state::{record_created, record_deleted};

use super::outcome::{Plan, RemoteId, RuleOutcome, StateChange, settle};
use crate::connector::{DeployError, DeployOutcome, DeployRequest, Deployer, TenantContext};

/// Where a rule's deployment state is written: the rule, its platform and
/// tenant, the workspace and the filesystem it writes through.
#[derive(Clone, Copy)]
pub struct StateTarget<'a> {
    /// The filesystem a shard is written through.
    pub fs: &'a dyn WriteFs,
    /// The workspace's root.
    pub root: &'a Path,
    /// The rule's UUID.
    pub uuid: &'a str,
    /// The platform's name.
    pub platform: &'a str,
    /// The tenant's name.
    pub tenant: &'a str,
}

/// What applying a [`StateChange`] did.
#[derive(Debug)]
pub enum StateEffect {
    /// The id the tenant gave the rule was recorded (as stored).
    Recorded(String),
    /// The rule's id was removed (or it held none).
    Forgotten,
    /// The state refused the write (a shape the platform's ids do not have,
    /// a shard that cannot be used, a file that cannot be written): the
    /// rule fails with this, its code and its message.
    Refused(StateError),
    /// A create answered without a usable id: the rule cannot be updated or
    /// deleted later.
    NoId,
    /// A create answered an id that is not a number, for a platform that
    /// keeps numbers.
    NotANumber(String),
}

/// A rule's deploy, settled, with what its state change did.
#[derive(Debug)]
pub struct Driven {
    /// How the deploy ended.
    pub outcome: RuleOutcome,
    /// What its state change did, when it made one.
    pub effect: Option<StateEffect>,
}

/// Applies *change* to deployment state: the only place an id is recorded or
/// forgotten. `None` when the change leaves the state as it is.
#[must_use]
pub fn apply_state(target: &StateTarget<'_>, change: &StateChange) -> Option<StateEffect> {
    match change {
        StateChange::None | StateChange::Keep => None,
        StateChange::Forget => Some(
            match record_deleted(
                target.fs,
                target.root,
                target.uuid,
                target.platform,
                target.tenant,
            ) {
                Ok(()) => StateEffect::Forgotten,
                Err(error) => StateEffect::Refused(error),
            },
        ),
        StateChange::Record(id) => {
            let id = match id {
                RemoteId::Text(text) => ExternalId::Text(text.clone()),
                RemoteId::Int(number) => ExternalId::Int(*number),
            };
            Some(
                match record_created(
                    target.fs,
                    target.root,
                    target.uuid,
                    target.platform,
                    target.tenant,
                    &id,
                ) {
                    Ok(stored) => StateEffect::Recorded(stored),
                    Err(error) => StateEffect::Refused(error),
                },
            )
        }
        StateChange::NoId => Some(StateEffect::NoId),
        StateChange::NotANumber(id) => Some(StateEffect::NotANumber(id.clone())),
    }
}

/// Settles *deployed* under *plan* and writes the state change it makes.
#[must_use]
pub fn drive(
    deployed: Result<DeployOutcome, DeployError>,
    plan: &Plan<'_>,
    target: &StateTarget<'_>,
) -> Driven {
    let outcome = settle(deployed, plan);
    let effect = apply_state(target, outcome.state());
    Driven { outcome, effect }
}

/// Sends *request* for the rule through *deployer*, then [`drive`]s its
/// result.
pub async fn deploy_rule(
    deployer: &dyn Deployer,
    context: TenantContext<'_>,
    request: &DeployRequest,
    plan: &Plan<'_>,
    target: &StateTarget<'_>,
) -> Driven {
    drive(deployer.deploy(context, request).await, plan, target)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connector::{DeployFailure, Operation};
    use crate::deploy::outcome::{IdKind, Keeps};
    use opentide_workspace::fs::OsFs;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
    const REMOTE: &str = "65f1c0de2a3b4c5d6e7f8091";

    fn plan(stored: Option<&str>) -> Plan<'_> {
        Plan {
            stored,
            keeps: Keeps {
                id: IdKind::Text,
                gone_without_id: true,
            },
            refusal: None,
            absent_on_not_found: false,
        }
    }

    fn target<'a>(root: &'a Path, platform: &'a str) -> StateTarget<'a> {
        StateTarget {
            fs: &OsFs,
            root,
            uuid: UUID,
            platform,
            tenant: "lab",
        }
    }

    #[test]
    fn a_create_records_its_id_and_a_delete_forgets_it() {
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "graylog");
        let created = Ok(DeployOutcome::new(Some(REMOTE.into()), Operation::Create));
        let driven = drive(created, &plan(None), &target);
        assert!(matches!(&driven.effect, Some(StateEffect::Recorded(id)) if id == REMOTE));
        let shard = std::fs::read_to_string(
            opentide_workspace::state::shard::state_dir(dir.path()).join(format!("{UUID}.json")),
        )
        .unwrap();
        assert!(shard.contains(REMOTE), "{shard}");
        let deleted = Ok(DeployOutcome::new(None, Operation::Delete));
        let driven = drive(deleted, &plan(Some(REMOTE)), &target);
        assert!(matches!(driven.effect, Some(StateEffect::Forgotten)));
    }

    #[test]
    fn a_failed_rule_writes_nothing_and_a_refused_write_is_the_rules_failure() {
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "graylog");
        let failed = Err(DeployError::rule(DeployFailure::new("c", "m")));
        let driven = drive(failed, &plan(None), &target);
        assert!(driven.effect.is_none());
        // An id that is not in the platform's shape (Exabeam keeps UUIDs).
        let exabeam = super::super::driver::StateTarget {
            platform: "exabeam",
            ..target
        };
        let created = Ok(DeployOutcome::new(Some("RULE".into()), Operation::Create));
        let driven = drive(created, &plan(None), &exabeam);
        assert!(matches!(
            &driven.effect,
            Some(StateEffect::Refused(error)) if error.code == "deployment_state_write_failed"
        ));
    }

    #[test]
    fn a_create_without_an_id_is_no_state_write() {
        let dir = tempfile::tempdir().unwrap();
        let created = Ok(DeployOutcome::new(None, Operation::Create));
        let driven = drive(created, &plan(None), &target(dir.path(), "graylog"));
        assert!(matches!(driven.effect, Some(StateEffect::NoId)));
    }
}
