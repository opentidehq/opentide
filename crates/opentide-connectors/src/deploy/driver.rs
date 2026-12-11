//! The deploy of one rule as every host drives it (#2514): the request sent
//! through the platform's [`Deployer`], its result settled into a
//! [`RuleOutcome`], and the deployment state the outcome changes written
//! through the workspace's [`WriteFs`]. The host renders the [`Driven`]
//! result (log lines, result rows, exit codes) and reads nothing else.
//!
//! [`apply_state`] and [`apply_binding`] are the only callers of
//! `record_created`, `record_deleted` and `record_sysdig`: a platform's
//! sender cannot write an id the outcome did not settle on.
//!
//! Like [`outcome`](super::outcome) this is internal to the command line and
//! the tenant driver, with no stability promise.

use std::path::Path;

use opentide_workspace::fs::WriteFs;
use opentide_workspace::state::shard::{ExternalId, StateError};
use opentide_workspace::state::sysdig::SysdigBinding;
use opentide_workspace::state::{record_created, record_deleted, record_sysdig};

use super::outcome::{Keeps, Plan, RemoteId, RuleOutcome, StateChange, settle};
use crate::connector::{
    DeployError, DeployFailure, DeployOutcome, DeployRequest, Deployer, TenantContext,
};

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

/// Applies *change* with the Sysdig *binding* the deploy left (#3448): a
/// forget forgets; an id recorded, kept or left as it was is written as the
/// binding, in the object form, so the policies a failed deploy joined or
/// left are recorded too. The effect is [`StateEffect::Recorded`] only for a
/// new id; a binding that only changed its policies says nothing.
#[must_use]
pub fn apply_binding(
    target: &StateTarget<'_>,
    change: &StateChange,
    binding: &SysdigBinding,
) -> Option<StateEffect> {
    match change {
        StateChange::Forget | StateChange::NoId | StateChange::NotANumber(_) => {
            apply_state(target, change)
        }
        StateChange::Record(_) | StateChange::Keep | StateChange::None => {
            match record_sysdig(target.fs, target.root, target.uuid, target.tenant, binding) {
                Ok(stored) => matches!(change, StateChange::Record(_))
                    .then_some(StateEffect::Recorded(stored)),
                Err(error) => Some(StateEffect::Refused(error)),
            }
        }
    }
}

/// The Sysdig binding *outcome* carries: a deploy's, or a failed one's
/// partial.
fn binding_of(outcome: &RuleOutcome) -> Option<&SysdigBinding> {
    match outcome {
        RuleOutcome::Done { done, .. } => done.sysdig.as_ref(),
        RuleOutcome::RuleFailed { error, .. } | RuleOutcome::Refused { error, .. } => error
            .partial
            .as_deref()
            .and_then(|partial| partial.sysdig.as_ref()),
        RuleOutcome::Absent(_) | RuleOutcome::TenantFailed(_) | RuleOutcome::Interrupted(_) => None,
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
    let effect = match binding_of(&outcome) {
        Some(binding) => apply_binding(target, outcome.state(), binding),
        None => apply_state(target, outcome.state()),
    };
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

/// A rule's request, built, with what settling its result needs.
#[derive(Debug)]
pub struct Prepared {
    /// What the platform's [`Deployer`] receives.
    pub request: DeployRequest,
    /// The id the state held for the rule.
    pub stored: Option<String>,
    /// What the platform's state keeps ([`super::outcome::keeps`]).
    pub keeps: Keeps,
    /// The refusal the request carries (`refusing_recreate`).
    pub refusal: Option<DeployFailure>,
    /// A deletion answered `404` is [`RuleOutcome::Absent`].
    pub absent_on_not_found: bool,
    /// The rule's UUID, where its state is written.
    pub uuid: String,
    /// The platform's name.
    pub platform: String,
    /// The tenant's name.
    pub tenant: String,
}

/// What the host made of one rule before it is sent.
#[derive(Debug)]
pub enum Prepare {
    /// The host reported the rule itself (skipped, or failed to build): the
    /// tenant goes on with the next.
    Next,
    /// The host reported the rule, and the tenant's other rules are left out.
    Stop,
    /// Send the request.
    Send(Box<Prepared>),
}

/// Whether the tenant goes on after a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// The next rule.
    Continue,
    /// The tenant failed: its other rules are not attempted.
    Stop,
}

/// What a host provides to [`drive_tenant`]: the parts of a tenant's deploy
/// that are its own (how a request is compiled and its warnings logged, how
/// the wire is awaited and a press of Ctrl-C watched, how an outcome is
/// rendered), in the order the rules go.
pub trait TenantHost {
    /// A rule of the tenant, as the host plans it.
    type Rule;
    /// What stops the run (an interrupt), raised by the host.
    type Error;
    /// A rule begins: what was sent before is earlier rules'.
    fn begin(&mut self, rule: &Self::Rule);
    /// Builds the rule's request, or reports why it has none.
    ///
    /// # Errors
    ///
    /// The run stops.
    fn prepare(&mut self, rule: &Self::Rule) -> Result<Prepare, Self::Error>;
    /// Sends *request* and waits for the answer.
    fn send(&mut self, request: &DeployRequest) -> Result<DeployOutcome, DeployError>;
    /// Renders how the rule ended; says whether the tenant goes on.
    ///
    /// # Errors
    ///
    /// The run stops.
    fn ended(&mut self, rule: &Self::Rule, driven: Driven) -> Result<Flow, Self::Error>;
}

/// A tenant's rules, in order: each begun, prepared, sent, settled, its
/// state written through *fs*, and rendered by the host, until one fails the
/// tenant or the host stops the run.
///
/// # Errors
///
/// What the host raised to stop the run.
pub fn drive_tenant<H: TenantHost>(
    rules: impl IntoIterator<Item = H::Rule>,
    host: &mut H,
    fs: &dyn WriteFs,
    root: &Path,
) -> Result<(), H::Error> {
    for rule in rules {
        host.begin(&rule);
        let prepared = match host.prepare(&rule)? {
            Prepare::Next => continue,
            Prepare::Stop => break,
            Prepare::Send(prepared) => prepared,
        };
        let ended = host.send(&prepared.request);
        let plan = Plan {
            stored: prepared.stored.as_deref(),
            keeps: prepared.keeps,
            refusal: prepared.refusal.as_ref(),
            absent_on_not_found: prepared.absent_on_not_found,
        };
        let target = StateTarget {
            fs,
            root,
            uuid: &prepared.uuid,
            platform: &prepared.platform,
            tenant: &prepared.tenant,
        };
        let driven = drive(ended, &plan, &target);
        if host.ended(&rule, driven)? == Flow::Stop {
            break;
        }
    }
    Ok(())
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

    /// A host that scripts what each rule does and records the order of the
    /// calls.
    struct Script {
        calls: Vec<String>,
        root: std::path::PathBuf,
        answers: Vec<Result<DeployOutcome, DeployError>>,
        stop_on: Option<usize>,
    }

    impl TenantHost for Script {
        type Rule = usize;
        type Error = String;
        fn begin(&mut self, rule: &usize) {
            self.calls.push(format!("begin {rule}"));
        }
        fn prepare(&mut self, rule: &usize) -> Result<Prepare, String> {
            self.calls.push(format!("prepare {rule}"));
            match rule {
                0 => Ok(Prepare::Next),
                9 => Err("interrupted".into()),
                _ => Ok(Prepare::Send(Box::new(Prepared {
                    request: DeployRequest::delete(REMOTE.to_owned()),
                    stored: Some(REMOTE.to_owned()),
                    keeps: Keeps {
                        id: IdKind::Text,
                        gone_without_id: true,
                    },
                    refusal: None,
                    absent_on_not_found: false,
                    uuid: UUID.to_owned(),
                    platform: "graylog".to_owned(),
                    tenant: "lab".to_owned(),
                }))),
            }
        }
        fn send(&mut self, _: &DeployRequest) -> Result<DeployOutcome, DeployError> {
            self.calls.push("send".into());
            self.answers.remove(0)
        }
        fn ended(&mut self, rule: &usize, driven: Driven) -> Result<Flow, String> {
            self.calls.push(format!(
                "ended {rule} {}",
                matches!(driven.effect, Some(StateEffect::Forgotten))
            ));
            Ok(if self.stop_on == Some(*rule) {
                Flow::Stop
            } else {
                Flow::Continue
            })
        }
    }

    fn script(stop_on: Option<usize>) -> Script {
        let root = tempfile::tempdir().unwrap().keep();
        Script {
            calls: Vec::new(),
            root,
            answers: vec![
                Ok(DeployOutcome::new(None, Operation::Delete)),
                Ok(DeployOutcome::new(None, Operation::Delete)),
            ],
            stop_on,
        }
    }

    #[test]
    fn a_tenant_runs_each_rule_in_order_and_a_stop_leaves_the_rest_out() {
        let mut host = script(Some(1));
        let root = host.root.clone();
        drive_tenant([0, 1, 2], &mut host, &OsFs, &root).unwrap();
        assert_eq!(
            host.calls,
            [
                "begin 0",
                "prepare 0",
                "begin 1",
                "prepare 1",
                "send",
                "ended 1 true",
            ]
        );
    }

    #[test]
    fn a_host_that_raises_stops_the_run() {
        let mut host = script(None);
        let root = host.root.clone();
        let raised = drive_tenant([1, 9, 2], &mut host, &OsFs, &root).unwrap_err();
        assert_eq!(raised, "interrupted");
        assert!(!host.calls.iter().any(|call| call == "begin 2"));
    }

    #[test]
    fn a_create_without_an_id_is_no_state_write() {
        let dir = tempfile::tempdir().unwrap();
        let created = Ok(DeployOutcome::new(None, Operation::Create));
        let driven = drive(created, &plan(None), &target(dir.path(), "graylog"));
        assert!(matches!(driven.effect, Some(StateEffect::NoId)));
    }
}
