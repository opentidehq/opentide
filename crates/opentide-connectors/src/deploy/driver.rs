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
use opentide_workspace::state::inflight::Change;
use opentide_workspace::state::shard::{ExternalId, StateError};
use opentide_workspace::state::sysdig::{OffTenant, SysdigBinding};
use opentide_workspace::state::{
    inflight_created, inflight_forgotten, inflight_joined, inflight_released, inflight_sysdig,
    inflight_sysdig_used, inflight_used, record_created, record_deleted, record_sysdig,
    settle_joined,
};

use super::outcome::{Keeps, Plan, RemoteId, RuleOutcome, StateChange, settle};
use super::window::{Fill, Going, Render, Tenant, Work, drive_windows, requests};
use crate::connector::{
    DeployError, DeployFailure, DeployOutcome, DeployRequest, Deployer, TenantContext,
};
use crate::error::ConnectorError;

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
    /// The pull or merge request this run deploys for, when its bindings go
    /// to the inflight id record (deployment-state 1.23, "Where a binding is
    /// recorded"): a create, an adoption and a delete write the record, never
    /// the shard. `None`: the shard, as before.
    pub change: Option<&'a Change>,
    /// The tenants of the same backend whose inflight id record entries a run
    /// that persists state counted as its own
    /// ([`DeployRequest::policies_known`]).
    pub beside: &'a [String],
    /// The Sysdig rule that production's binding still `replaces`
    /// ([`DeployRequest::shard_replaces`]): a pull request's run that took
    /// production's rule back then left its own on the tenant.
    pub pending: Option<&'a str>,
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

impl Driven {
    /// Whether the rule's deployment state is not what its deploy made it: a
    /// write refused, or an id the state cannot keep.
    #[must_use]
    pub const fn unwritten(&self) -> bool {
        match &self.effect {
            Some(StateEffect::Refused(_) | StateEffect::NoId | StateEffect::NotANumber(_)) => true,
            None | Some(StateEffect::Recorded(_) | StateEffect::Forgotten) => false,
        }
    }
}

/// Applies *change* to deployment state: the only place an id is recorded or
/// forgotten. `None` when the change leaves the state as it is.
#[must_use]
pub fn apply_state(target: &StateTarget<'_>, change: &StateChange) -> Option<StateEffect> {
    if let Some(pull) = target.change {
        return apply_inflight(target, change, pull);
    }
    match change {
        // Only a pull or merge request run releases a binding: the shard,
        // which the run took the rule back to, stays as it is.
        StateChange::None | StateChange::Keep | StateChange::Release => None,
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

/// [`apply_state`] for a pull or merge request run: the inflight id record
/// binds the id the tenant gave (a create, an adoption), lists *pull* on a
/// binding the run used, and forgets one it deleted. The shard is never
/// written.
fn apply_inflight(
    target: &StateTarget<'_>,
    change: &StateChange,
    pull: &Change,
) -> Option<StateEffect> {
    match change {
        StateChange::None => None,
        StateChange::Keep => match inflight_used(
            target.fs,
            target.root,
            target.uuid,
            target.platform,
            target.tenant,
            pull,
        ) {
            Ok(_) => None,
            Err(error) => Some(StateEffect::Refused(error)),
        },
        StateChange::Release => match inflight_released(
            target.fs,
            target.root,
            target.uuid,
            (target.platform, target.tenant),
            target.pending,
            pull,
        ) {
            Ok(_) => None,
            Err(error) => Some(StateEffect::Refused(error)),
        },
        StateChange::Forget => Some(
            match inflight_forgotten(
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
                match inflight_created(
                    target.fs,
                    target.root,
                    target.uuid,
                    target.platform,
                    target.tenant,
                    &id,
                    pull,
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
/// left are recorded too. *ended* are the rules it deleted or found gone, for
/// a run that writes the inflight id record. The effect is [`StateEffect::Recorded`] only for a
/// new id; a binding that only changed its policies says nothing.
#[must_use]
pub fn apply_binding(
    target: &StateTarget<'_>,
    change: &StateChange,
    binding: &SysdigBinding,
    ended: &OffTenant,
) -> Option<StateEffect> {
    match change {
        StateChange::Forget
        | StateChange::NoId
        | StateChange::NotANumber(_)
        | StateChange::Release => apply_state(target, change),
        StateChange::Record(_) | StateChange::Keep | StateChange::None => {
            let created = matches!(change, StateChange::Record(_));
            let (fs, root, uuid, tenant) = (target.fs, target.root, target.uuid, target.tenant);
            let written = match target.change {
                // A new rule goes to the record whatever the shard binds; a
                // run that used the shard's binding leaves it alone, but for an
                // older binding that lists its change.
                Some(pull) if created => {
                    inflight_sysdig(fs, root, uuid, tenant, binding, ended, pull).map(Some)
                }
                Some(pull) => inflight_sysdig_used(fs, root, uuid, tenant, binding, ended, pull)
                    .map(|()| None),
                None => record_sysdig(fs, root, uuid, tenant, binding).map(Some),
            };
            match written {
                Ok(stored) => stored.filter(|_| created).map(StateEffect::Recorded),
                Err(error) => Some(StateEffect::Refused(error)),
            }
        }
    }
}

/// What the deploy of *outcome* did: a deploy's, or a failed one's partial.
fn done_of(outcome: &RuleOutcome) -> Option<&DeployOutcome> {
    Some(match outcome {
        RuleOutcome::Done { done, .. } => done,
        RuleOutcome::RuleFailed { error, .. }
        | RuleOutcome::Refused { error, .. }
        | RuleOutcome::TenantFailed { error, .. }
        | RuleOutcome::Interrupted { error, .. } => error.partial.as_deref()?,
        RuleOutcome::Absent(_) => return None,
    })
}

/// Settles *deployed* under *plan* and writes the state change it makes.
#[must_use]
pub fn drive(
    deployed: Result<DeployOutcome, DeployError>,
    plan: &Plan<'_>,
    target: &StateTarget<'_>,
) -> Driven {
    let outcome = settle(deployed, plan);
    let done = done_of(&outcome);
    // The Sysdig binding the deploy left, with the rules it ended.
    let effect = match done.and_then(|done| done.sysdig.as_ref()) {
        Some((binding, ended)) => apply_binding(target, outcome.state(), binding, ended),
        None => apply_state(target, outcome.state()),
    };
    let effect = effect_or(effect, || settle_known(&outcome, target));
    // The policies it put the shard's rule in, which it cannot record there.
    let beside = (done.and_then(|done| done.sysdig_beside.as_ref()))
        .filter(|_| target.change.is_some())
        .and_then(|binding| {
            inflight_joined(target.fs, target.root, target.uuid, target.tenant, binding).err()
        });
    let effect = effect_or(effect, || beside);
    Driven { outcome, effect }
}

/// *effect*, or the refusal *then* gives when *effect* is not one.
fn effect_or(
    effect: Option<StateEffect>,
    then: impl FnOnce() -> Option<StateError>,
) -> Option<StateEffect> {
    if matches!(effect, Some(StateEffect::Refused(_))) {
        return effect;
    }
    then().map(StateEffect::Refused).or(effect)
}

/// Settles what the record says of the policies of the Sysdig rules this run
/// deployed or ended, once it deployed the rule whole and wrote the shard.
fn settle_known(outcome: &RuleOutcome, target: &StateTarget<'_>) -> Option<StateError> {
    let RuleOutcome::Done { done, .. } = outcome else {
        return None;
    };
    let (binding, ended) = done.sysdig.as_ref()?;
    if target.change.is_some() {
        return None;
    }
    let tenants: Vec<&str> = std::iter::once(target.tenant)
        .chain(target.beside.iter().map(String::as_str))
        .collect();
    settle_joined(
        target.fs,
        target.root,
        target.uuid,
        &tenants,
        binding,
        ended,
    )
    .err()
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
    /// The pull or merge request whose inflight id record the rule's state
    /// goes to ([`StateTarget::change`]); `None`: the shard.
    pub change: Option<Change>,
    /// The tenants whose record entries the request counted beside its own
    /// ([`StateTarget::beside`]).
    pub beside: Vec<String>,
}

/// What the host made of one rule before it is sent.
#[derive(Debug)]
pub enum Prepare {
    /// The host reported the rule itself (skipped, or failed to build): the
    /// tenant goes on with the next.
    Next,
    /// The host reported the rule, and the tenant's other rules are left out.
    Stop,
    /// The host reports the rule when its turn comes ([`TenantHost::report`]):
    /// after the rules before it end, though they are sent at once with the
    /// rules after it ([`drive_tenant_at_once`]). The tenant goes on with the
    /// next.
    Report,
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
    /// A rule begins: what was sent before is earlier rules'. Called before
    /// the rule is prepared and, when rules before it in its window were sent
    /// at once with it ([`drive_tenant_at_once`]), again before it ends:
    /// what those rules sent is then theirs.
    fn begin(&mut self, rule: &Self::Rule);
    /// Whether *rule* must wait for the rules already in its window
    /// (*window*, in plan order) to end before it is prepared, because its
    /// [`prepare`](Self::prepare) reads what they write (a Datadog rule whose
    /// query names a rule created in the same run reads the id that rule
    /// records). A rule that waits opens the next window. By default no rule
    /// waits.
    fn waits_for(&mut self, _rule: &Self::Rule, _window: &[&Self::Rule]) -> bool {
        false
    }
    /// Builds the rule's request, or reports why it has none.
    ///
    /// # Errors
    ///
    /// The run stops.
    fn prepare(&mut self, rule: &Self::Rule) -> Result<Prepare, Self::Error>;
    /// Sends *request* and waits for the answer.
    fn send(&mut self, request: &DeployRequest) -> Result<DeployOutcome, DeployError>;
    /// Sends *requests* at once and waits for every answer, in their order:
    /// by default one after another ([`send`](Self::send)).
    fn send_all(&mut self, requests: &[&DeployRequest]) -> Vec<Result<DeployOutcome, DeployError>> {
        requests.iter().map(|request| self.send(request)).collect()
    }
    /// Reports a rule its [`prepare`](Self::prepare) left for later
    /// ([`Prepare::Report`]); says whether the tenant goes on.
    ///
    /// # Errors
    ///
    /// The run stops.
    fn report(&mut self, rule: &Self::Rule) -> Result<Flow, Self::Error> {
        let _ = rule;
        Ok(Flow::Continue)
    }
    /// Renders how the rule ended; says whether the tenant goes on.
    ///
    /// # Errors
    ///
    /// The run stops.
    fn ended(&mut self, rule: &Self::Rule, driven: Driven) -> Result<Flow, Self::Error>;
    /// The turn of a rule of the window that is not rendered, as the tenant
    /// failed or the host raised on a rule before it: one that was sent, with
    /// how it ended (*driven*), or one to report ([`Prepare::Report`]). The
    /// host drops what it kept for the rule, and reports a state change that
    /// was not written ([`Driven::unwritten`]): nothing else says so.
    fn left_out(&mut self, rule: &Self::Rule, driven: Option<Driven>);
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
    drive_tenant_at_once(rules, host, fs, root, 1)
}

/// [`drive_tenant`], up to *width* rules' requests sent at once (#3415):
/// the rules are begun and prepared in order until *width* requests are
/// ready (or the rules end), the requests go together
/// ([`TenantHost::send_all`]), and each rule is settled, its state written
/// and rendered in plan order, before the next window is prepared. With a
/// width of 1 it is [`drive_tenant`]. A rule the host says waits for its
/// window ([`TenantHost::waits_for`]) is held for the next one, so it is
/// prepared after their state is written.
///
/// A host that reports a rule in [`TenantHost::prepare`] ([`Prepare::Next`],
/// [`Prepare::Stop`]) reports it before the rules prepared ahead of it in its
/// window end: one that keeps plan order answers [`Prepare::Report`]. When a
/// rule fails the tenant ([`Flow::Stop`]), the rules sent at once with it
/// still have their state written, so an id a tenant gave is never lost,
/// and those the tenant took are rendered; the others are left to the host
/// ([`TenantHost::left_out`]), as rules not attempted. A host that raises stops
/// the rendering, never the state. *rules* must end: an endless iterator is
/// driven for as long as the host lets it.
///
/// # Errors
///
/// What the host raised to stop the run.
pub fn drive_tenant_at_once<H: TenantHost>(
    rules: impl IntoIterator<Item = H::Rule>,
    host: &mut H,
    fs: &dyn WriteFs,
    root: &Path,
    width: usize,
) -> Result<(), H::Error> {
    let mut windows = Windows {
        rules: rules.into_iter(),
        held: None,
        host,
        fs,
        root,
        window: Vec::new(),
        answers: Vec::new(),
        raised: None,
    };
    drive_windows(&mut Tenant(&mut windows), width);
    windows.raised.map_or(Ok(()), Err)
}

/// A rule of a window with its request, or none when it is reported in its
/// turn; `None` once it has ended.
type Entry<R> = Option<(R, Option<Box<Prepared>>)>;

/// The work of each step of a tenant's deploy, which [`drive_windows`] puts
/// in order.
struct Windows<'a, H: TenantHost, I> {
    /// The rules not begun yet.
    rules: I,
    /// A rule that waited for the window before it opens the next one.
    held: Option<H::Rule>,
    host: &'a mut H,
    fs: &'a dyn WriteFs,
    root: &'a Path,
    /// The rules of the window.
    window: Vec<Entry<H::Rule>>,
    /// The answers to the window's requests, in their order, each taken once.
    answers: Vec<Option<Result<DeployOutcome, DeployError>>>,
    /// What the host raised to stop the run.
    raised: Option<H::Error>,
}

impl<H: TenantHost, I> Windows<'_, H, I> {
    /// Whether the run goes on after what the host answered; what it raised
    /// is kept.
    fn going(&mut self, said: Result<Flow, H::Error>) -> Going {
        match said {
            Ok(Flow::Continue) => Going::On,
            Ok(Flow::Stop) => Going::Stop,
            Err(raised) => {
                self.raised = Some(raised);
                Going::Raised
            }
        }
    }
}

impl<H: TenantHost, I: Iterator<Item = H::Rule>> Work for Windows<'_, H, I> {
    fn fill(&mut self, first: bool) -> Fill {
        if first {
            self.window.clear();
        }
        let Some(rule) = self.held.take().or_else(|| self.rules.next()) else {
            return Fill::End;
        };
        if !first {
            let before: Vec<&H::Rule> =
                self.window.iter().flatten().map(|(rule, _)| rule).collect();
            if self.host.waits_for(&rule, &before) {
                self.held = Some(rule);
                return Fill::Waits;
            }
        }
        self.host.begin(&rule);
        match self.host.prepare(&rule) {
            Err(raised) => {
                self.raised = Some(raised);
                Fill::Raised
            }
            Ok(Prepare::Next) => Fill::Next,
            Ok(Prepare::Stop) => Fill::Stop,
            Ok(Prepare::Report) => {
                self.window.push(Some((rule, None)));
                Fill::Report
            }
            Ok(Prepare::Send(prepared)) => {
                self.window.push(Some((rule, Some(prepared))));
                Fill::Send
            }
        }
    }

    fn send(&mut self) {
        let requests: Vec<&DeployRequest> = requests(&self.window)
            .into_iter()
            .map(|prepared| &prepared.request)
            .collect();
        self.answers = if requests.is_empty() {
            Vec::new()
        } else {
            self.host
                .send_all(&requests)
                .into_iter()
                .map(Some)
                .collect()
        };
    }

    fn settle(&mut self, at: usize, nth: usize, render: Render) -> Going {
        let Some((rule, Some(prepared))) = self.window.get_mut(at).and_then(Option::take) else {
            return Going::On;
        };
        let answer = self.answers.get_mut(nth).and_then(Option::take);
        let answer = answer.unwrap_or_else(|| {
            Err(DeployError::from(ConnectorError::Crashed {
                platform: prepared.platform.clone(),
                tenant: prepared.tenant.clone(),
                message: "the host gave no answer to the request".to_owned(),
            }))
        });
        let driven = drive(
            answer,
            &prepared.plan(),
            &prepared.target(self.fs, self.root),
        );
        let said = match render {
            Render::Always => {
                if at > 0 {
                    self.host.begin(&rule);
                }
                self.host.ended(&rule, driven)
            }
            Render::WhenTaken if matches!(driven.outcome, RuleOutcome::Done { .. }) => {
                self.host.ended(&rule, driven)
            }
            Render::WhenTaken | Render::Never => {
                self.host.left_out(&rule, Some(driven));
                return Going::On;
            }
        };
        self.going(said)
    }

    fn report(&mut self, at: usize, render: Render) -> Going {
        let Some((rule, _)) = self.window.get_mut(at).and_then(Option::take) else {
            return Going::On;
        };
        if render != Render::Always {
            self.host.left_out(&rule, None);
            return Going::On;
        }
        if at > 0 {
            self.host.begin(&rule);
        }
        let said = self.host.report(&rule);
        self.going(said)
    }
}

impl Prepared {
    /// What settling the rule's result needs.
    fn plan(&self) -> Plan<'_> {
        Plan {
            stored: self.stored.as_deref(),
            keeps: self.keeps,
            refusal: self.refusal.as_ref(),
            absent_on_not_found: self.absent_on_not_found,
        }
    }

    /// Where the rule's state is written.
    fn target<'a>(&'a self, fs: &'a dyn WriteFs, root: &'a Path) -> StateTarget<'a> {
        StateTarget {
            fs,
            root,
            uuid: &self.uuid,
            platform: &self.platform,
            tenant: &self.tenant,
            change: self.change.as_ref(),
            beside: &self.beside,
            pending: self.request.shard_replaces.as_deref(),
        }
    }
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
            change: None,
            beside: &[],
            pending: None,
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

    /// #3580: a CrowdStrike rule deleted and created again under a new id
    /// replaces the id its shard held, as the update that did it; and one
    /// whose create failed after the delete forgets it (the shard goes), so
    /// the next deploy creates the rule instead of updating one the tenant
    /// no longer holds.
    #[test]
    fn a_recreated_crowdstrike_rule_replaces_its_id_and_a_deleted_one_forgets_it() {
        use crate::deploy::outcome::keeps;
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "crowdstrike");
        let shard = || {
            std::fs::read_to_string(
                opentide_workspace::state::shard::state_dir(dir.path())
                    .join(format!("{UUID}.json")),
            )
            .unwrap_or_default()
        };
        let plan = |stored| Plan {
            stored,
            keeps: keeps(opentide_schema::platforms::PlatformId::Crowdstrike),
            refusal: None,
            absent_on_not_found: false,
        };
        let created = Ok(DeployOutcome::new(
            Some("cs-rule-1".into()),
            Operation::Create,
        ));
        let driven = drive(created, &plan(None), &target);
        assert!(matches!(&driven.effect, Some(StateEffect::Recorded(id)) if id == "cs-rule-1"));
        assert!(shard().contains("cs-rule-1"), "{}", shard());
        let recreated = Ok(DeployOutcome::with_id_change(
            super::super::outcome::IdChange::Record("cs-rule-2".into()),
            "cs-rule-1",
            Operation::Update,
        ));
        let driven = drive(recreated, &plan(Some("cs-rule-1")), &target);
        assert!(matches!(&driven.effect, Some(StateEffect::Recorded(id)) if id == "cs-rule-2"));
        assert!(shard().contains("cs-rule-2"), "{}", shard());
        assert!(!shard().contains("cs-rule-1"), "{}", shard());
        // The delete went through, the create did not.
        let failed = DeployError::rule(DeployFailure::new("tenant_refused", "m")).with_partial(
            DeployOutcome::new(None, Operation::Update).with_warnings(vec![
                crate::connector::DeployWarning::new(crate::crowdstrike::RULE_DELETED, "deleted"),
            ]),
        );
        let driven = drive(Err(failed), &plan(Some("cs-rule-2")), &target);
        assert!(matches!(driven.outcome, RuleOutcome::RuleFailed { .. }));
        assert!(matches!(driven.effect, Some(StateEffect::Forgotten)));
        assert_eq!(shard(), "");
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

    /// #3484: a tenant that failed after the create (its token refused on
    /// the next request) writes the id the create gave to the shard, so the
    /// next deploy updates the rule instead of creating it again.
    #[test]
    fn a_tenant_failure_after_a_create_records_the_created_id() {
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "graylog");
        let failed = DeployError::tenant(DeployFailure::new("tenant_unauthorized", "m"))
            .with_partial(DeployOutcome::new(Some(REMOTE.into()), Operation::Create));
        let driven = drive(Err(failed), &plan(None), &target);
        assert!(matches!(driven.outcome, RuleOutcome::TenantFailed { .. }));
        assert!(
            matches!(&driven.effect, Some(StateEffect::Recorded(id)) if id == REMOTE),
            "{driven:?}"
        );
        let shard = std::fs::read_to_string(
            opentide_workspace::state::shard::state_dir(dir.path()).join(format!("{UUID}.json")),
        )
        .unwrap();
        assert!(shard.contains(REMOTE), "{shard}");
    }

    fn sysdig_plan(refusal: Option<&DeployFailure>) -> Plan<'_> {
        Plan {
            stored: None,
            keeps: Keeps {
                id: IdKind::Number,
                gone_without_id: true,
            },
            refusal,
            absent_on_not_found: false,
        }
    }

    fn sysdig_outcome() -> DeployOutcome {
        use opentide_workspace::state::sysdig::Recorded;
        DeployOutcome::new(Some("42".into()), Operation::Create).with_sysdig(SysdigBinding::new(
            "42",
            Recorded::new("Shell in container", vec![7, 9]),
        ))
    }

    /// The shard a Sysdig rule's deploy wrote, after driving *deployed*.
    fn sysdig_shard(
        deployed: Result<DeployOutcome, DeployError>,
        plan: &Plan<'_>,
    ) -> (Driven, String) {
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "sysdig");
        let driven = drive(deployed, plan, &target);
        let shard = std::fs::read_to_string(
            opentide_workspace::state::shard::state_dir(dir.path()).join(format!("{UUID}.json")),
        )
        .unwrap();
        (driven, shard)
    }

    /// Each outcome that can carry a Sysdig binding writes it in the object
    /// form, with the policies and the name; a bare id would lose them.
    #[test]
    fn a_sysdig_binding_is_written_from_a_deploy_a_failure_and_a_refusal() {
        let held = |shard: &str| {
            shard.contains("Shell in container") && shard.contains('7') && shard.contains('9')
        };
        // A deploy that took the rule.
        let (driven, shard) = sysdig_shard(Ok(sysdig_outcome()), &sysdig_plan(None));
        assert!(matches!(driven.outcome, RuleOutcome::Done { .. }));
        assert!(held(&shard), "{shard}");
        // A rule that failed after it was created: the partial's binding.
        let failed = DeployError::rule(DeployFailure::new("sysdig_policy_failed", "m"))
            .with_partial(sysdig_outcome());
        let (driven, shard) = sysdig_shard(Err(failed), &sysdig_plan(None));
        assert!(matches!(driven.outcome, RuleOutcome::RuleFailed { .. }));
        assert!(held(&shard), "{shard}");
        // A refused recreate that left a partial.
        let refusal = DeployFailure::new("sysdig_refused", "m");
        let refused = DeployError::rule(DeployFailure::new("sysdig_refused", "m"))
            .with_partial(sysdig_outcome());
        let (driven, shard) = sysdig_shard(Err(refused), &sysdig_plan(Some(&refusal)));
        assert!(matches!(driven.outcome, RuleOutcome::Refused { .. }));
        assert!(held(&shard), "{shard}");
    }

    /// A Sysdig id is never recorded alone: a deploy that carries no binding
    /// is refused by the state, and nothing is written.
    #[test]
    fn a_sysdig_outcome_without_a_binding_is_not_recorded_as_a_bare_id() {
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "sysdig");
        let created = Ok(DeployOutcome::new(Some("42".into()), Operation::Create));
        let driven = drive(created, &sysdig_plan(None), &target);
        assert!(
            matches!(driven.effect, Some(StateEffect::Refused(_))),
            "{driven:?}"
        );
    }

    /// A host that scripts what each rule does and records the order of the
    /// calls.
    struct Script {
        calls: Vec<String>,
        root: std::path::PathBuf,
        answers: Vec<Result<DeployOutcome, DeployError>>,
        stop_on: Option<usize>,
        raise_on: Option<usize>,
        /// (rule, the rule it reads): it waits while that one is in its
        /// window.
        reads: Vec<(usize, usize)>,
    }

    impl TenantHost for Script {
        type Rule = usize;
        type Error = String;
        fn begin(&mut self, rule: &usize) {
            self.calls.push(format!("begin {rule}"));
        }
        fn waits_for(&mut self, rule: &usize, window: &[&usize]) -> bool {
            self.reads
                .iter()
                .any(|(reader, read)| reader == rule && window.contains(&read))
        }
        fn prepare(&mut self, rule: &usize) -> Result<Prepare, String> {
            self.calls.push(format!("prepare {rule}"));
            match rule {
                0 => Ok(Prepare::Next),
                5 => Ok(Prepare::Report),
                7 => Ok(Prepare::Stop),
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
                    change: None,
                    beside: Vec::new(),
                }))),
            }
        }
        fn send(&mut self, _: &DeployRequest) -> Result<DeployOutcome, DeployError> {
            self.calls.push("send".into());
            self.answers.remove(0)
        }
        fn send_all(
            &mut self,
            requests: &[&DeployRequest],
        ) -> Vec<Result<DeployOutcome, DeployError>> {
            self.calls.push(format!("send {}", requests.len()));
            let answers = self.answers.drain(..requests.len().min(self.answers.len()));
            answers.collect()
        }
        fn ended(&mut self, rule: &usize, driven: Driven) -> Result<Flow, String> {
            self.calls.push(format!(
                "ended {rule} {}",
                matches!(driven.effect, Some(StateEffect::Forgotten))
            ));
            if self.raise_on == Some(*rule) {
                return Err("raised".into());
            }
            Ok(if self.stop_on == Some(*rule) {
                Flow::Stop
            } else {
                Flow::Continue
            })
        }
        fn report(&mut self, rule: &usize) -> Result<Flow, String> {
            self.calls.push(format!("report {rule}"));
            Ok(Flow::Continue)
        }
        fn left_out(&mut self, rule: &usize, driven: Option<Driven>) {
            let unwritten = driven.map(|driven| driven.unwritten());
            self.calls.push(format!("left out {rule} {unwritten:?}"));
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
            raise_on: None,
            reads: Vec::new(),
        }
    }

    fn deleted() -> Result<DeployOutcome, DeployError> {
        Ok(DeployOutcome::new(None, Operation::Delete))
    }

    fn refused() -> Result<DeployOutcome, DeployError> {
        Err(DeployError::rule(DeployFailure::new("c", "m")))
    }

    /// Two rules' requests go at once; each rule is begun again, then ends,
    /// in plan order, and a rule reported later is reported in its turn.
    #[test]
    fn a_window_sends_its_requests_at_once_and_ends_them_in_plan_order() {
        let mut host = script(None);
        host.answers = vec![deleted(), deleted(), deleted()];
        let root = host.root.clone();
        drive_tenant_at_once([1, 0, 5, 2, 3], &mut host, &OsFs, &root, 2).unwrap();
        assert_eq!(
            host.calls,
            [
                "begin 1",
                "prepare 1",
                "begin 0",
                "prepare 0",
                "begin 5",
                "prepare 5",
                "begin 2",
                "prepare 2",
                "send 2",
                "ended 1 true",
                "begin 5",
                "report 5",
                "begin 2",
                "ended 2 true",
                "begin 3",
                "prepare 3",
                "send 1",
                "ended 3 true",
            ]
        );
    }

    /// A rule that reads what a rule in its window writes is prepared only
    /// after that rule ended and its state was written: it opens the next
    /// window, and the window before it is sent short.
    #[test]
    fn a_rule_that_reads_a_rule_in_its_window_waits_for_the_next() {
        let mut host = script(None);
        host.answers = vec![deleted(), deleted(), deleted(), deleted()];
        host.reads = vec![(3, 1), (4, 6)];
        let root = host.root.clone();
        drive_tenant_at_once([1, 2, 3, 4], &mut host, &OsFs, &root, 4).unwrap();
        assert_eq!(
            host.calls,
            [
                "begin 1",
                "prepare 1",
                "begin 2",
                "prepare 2",
                "send 2",
                "ended 1 true",
                "begin 2",
                "ended 2 true",
                "begin 3",
                "prepare 3",
                "begin 4",
                "prepare 4",
                "send 2",
                "ended 3 true",
                "begin 4",
                "ended 4 true",
            ]
        );
    }

    /// A rule reported later that opens its window is not begun again: no
    /// rule before it was sent with it.
    #[test]
    fn a_rule_reported_first_in_its_window_is_begun_once() {
        let mut host = script(None);
        let root = host.root.clone();
        drive_tenant_at_once([5, 1], &mut host, &OsFs, &root, 2).unwrap();
        assert_eq!(
            host.calls,
            [
                "begin 5",
                "prepare 5",
                "begin 1",
                "prepare 1",
                "send 1",
                "report 5",
                "begin 1",
                "ended 1 true"
            ]
        );
    }

    /// A host that keeps the default `send_all` sends a window's requests
    /// one after another, each answered.
    #[test]
    fn the_default_send_all_sends_each_request_in_turn() {
        struct OneByOne(Script);
        impl TenantHost for OneByOne {
            type Rule = usize;
            type Error = String;
            fn begin(&mut self, rule: &usize) {
                self.0.begin(rule);
            }
            fn prepare(&mut self, rule: &usize) -> Result<Prepare, String> {
                self.0.prepare(rule)
            }
            fn send(&mut self, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
                self.0.send(request)
            }
            fn ended(&mut self, rule: &usize, driven: Driven) -> Result<Flow, String> {
                self.0.ended(rule, driven)
            }
            fn left_out(&mut self, rule: &usize, driven: Option<Driven>) {
                self.0.left_out(rule, driven);
            }
        }
        let mut host = OneByOne(script(None));
        let root = host.0.root.clone();
        drive_tenant_at_once([1, 2], &mut host, &OsFs, &root, 2).unwrap();
        assert_eq!(
            host.0.calls,
            [
                "begin 1",
                "prepare 1",
                "begin 2",
                "prepare 2",
                "send",
                "send",
                "ended 1 true",
                "begin 2",
                "ended 2 true"
            ]
        );
        // The default report goes on with the next rule.
        assert_eq!(host.report(&5), Ok(Flow::Continue));
    }

    /// A width of 0 is 1, and a width of 1 sends as `drive_tenant` does.
    #[test]
    fn a_width_of_one_sends_one_rule_at_a_time() {
        for width in [0, 1] {
            let mut host = script(None);
            let root = host.root.clone();
            drive_tenant_at_once([1, 2], &mut host, &OsFs, &root, width).unwrap();
            assert_eq!(
                host.calls,
                [
                    "begin 1",
                    "prepare 1",
                    "send 1",
                    "ended 1 true",
                    "begin 2",
                    "prepare 2",
                    "send 1",
                    "ended 2 true",
                ],
                "{width}"
            );
        }
    }

    /// A rule that fails the tenant: the rules sent with it have their
    /// state written, the ones the tenant took are rendered, the others are
    /// not, and no rule after the window is prepared.
    #[test]
    fn a_stop_in_a_window_writes_every_state_and_renders_what_was_taken() {
        let mut host = script(Some(1));
        host.answers = vec![deleted(), refused(), deleted()];
        let root = host.root.clone();
        let shard = |root: &Path| {
            opentide_workspace::state::shard::state_dir(root).join(format!("{UUID}.json"))
        };
        record_created(
            &OsFs,
            &root,
            UUID,
            "graylog",
            "lab",
            &ExternalId::Text(REMOTE.into()),
        )
        .unwrap();
        drive_tenant_at_once([1, 2, 5, 3, 4], &mut host, &OsFs, &root, 3).unwrap();
        assert_eq!(
            host.calls,
            [
                "begin 1",
                "prepare 1",
                "begin 2",
                "prepare 2",
                "begin 5",
                "prepare 5",
                "begin 3",
                "prepare 3",
                "send 3",
                "ended 1 true",
                "left out 2 Some(false)",
                "left out 5 None",
                "ended 3 true",
            ]
        );
        // The last delete's state was written though rule 1 stopped the tenant.
        assert!(
            !std::fs::read_to_string(shard(&root))
                .unwrap_or_default()
                .contains(REMOTE)
        );
    }

    /// A host that raises on a rule's end: the rules sent with it still have
    /// their state written, and none is rendered after it.
    #[test]
    fn a_raise_in_a_window_still_writes_the_state_of_the_rules_sent_with_it() {
        let mut host = script(None);
        host.raise_on = Some(1);
        host.answers = vec![deleted(), deleted()];
        let root = host.root.clone();
        record_created(
            &OsFs,
            &root,
            UUID,
            "graylog",
            "lab",
            &ExternalId::Text(REMOTE.into()),
        )
        .unwrap();
        // Rule 1's delete forgets the id; rule 2's would too: written, not rendered.
        let raised = drive_tenant_at_once([1, 2, 3], &mut host, &OsFs, &root, 2).unwrap_err();
        assert_eq!(raised, "raised");
        assert_eq!(
            host.calls,
            [
                "begin 1",
                "prepare 1",
                "begin 2",
                "prepare 2",
                "send 2",
                "ended 1 true",
                "left out 2 Some(false)"
            ]
        );
    }

    /// A rule whose id could not be recorded, sent with one that stopped the
    /// tenant or raised: the host is told, though the rule is not rendered.
    #[test]
    fn a_state_change_not_written_reaches_the_host_after_a_stop_and_a_raise() {
        let partial = || {
            // Graylog keeps an id of its own shape.
            Err(DeployError::rule(DeployFailure::new("c", "m"))
                .with_partial(DeployOutcome::new(Some("no id".into()), Operation::Create)))
        };
        for raises in [false, true] {
            let mut host = script((!raises).then_some(1));
            host.raise_on = raises.then_some(1);
            host.answers = vec![deleted(), partial()];
            let root = host.root.clone();
            let run = drive_tenant_at_once([1, 2], &mut host, &OsFs, &root, 2);
            assert_eq!(run.is_err(), raises);
            assert_eq!(
                host.calls.last().map(String::as_str),
                Some("left out 2 Some(true)")
            );
        }
    }

    /// A host that answers fewer requests than it was sent: the rule without
    /// an answer fails, and nothing is recorded for it.
    #[test]
    fn a_request_the_host_did_not_answer_fails_its_rule() {
        let mut host = script(None);
        host.answers = vec![deleted()];
        let root = host.root.clone();
        drive_tenant_at_once([1, 2], &mut host, &OsFs, &root, 2).unwrap();
        assert_eq!(
            host.calls,
            [
                "begin 1",
                "prepare 1",
                "begin 2",
                "prepare 2",
                "send 2",
                "ended 1 true",
                "begin 2",
                "ended 2 false"
            ]
        );
    }

    /// A rule whose preparation stops the tenant: the rules prepared ahead of
    /// it in its window are still sent and end, and no rule after it begins.
    #[test]
    fn a_stop_while_preparing_sends_the_window_prepared_so_far() {
        let mut host = script(None);
        let root = host.root.clone();
        drive_tenant_at_once([1, 7, 2], &mut host, &OsFs, &root, 4).unwrap();
        assert_eq!(
            host.calls,
            [
                "begin 1",
                "prepare 1",
                "begin 7",
                "prepare 7",
                "send 1",
                "ended 1 true"
            ]
        );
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
                "send 1",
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

    /// A pull request run's Sysdig binding: a new rule (`Record`) goes to the
    /// record; one the run kept goes there unless the run used the shard's
    /// binding, which takes its change off an older one (deployment-state
    /// 1.39).
    #[test]
    fn a_pull_requests_sysdig_binding_skips_a_tenant_the_shard_binds() {
        use opentide_workspace::state::inflight::{DeploymentRecord, Forge};
        use opentide_workspace::state::shard::Shard;
        use opentide_workspace::state::sysdig::{Recorded, SysdigBinding};
        let binding = |id: &str| SysdigBinding::new(id, Recorded::new("Rule", [101]));
        let pull = Change {
            forge: Forge::GitHub,
            number: 41,
            url: "https://github.com/o/r/pull/41".to_owned(),
            version: Some(1),
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        };
        let dir = tempfile::tempdir().unwrap();
        let mut target = target(dir.path(), "sysdig");
        target.change = Some(&pull);
        let recorded = |root: &Path| {
            DeploymentRecord::load(&OsFs, root, UUID)
                .unwrap()
                .sysdig_binding("lab")
        };
        // No shard binding: a kept binding is written to the record.
        assert!(
            apply_binding(
                &target,
                &StateChange::Keep,
                &binding("42"),
                &OffTenant::default()
            )
            .is_none()
        );
        assert_eq!(recorded(dir.path()), Some(binding("42")));
        // The shard binds the tenant: a kept binding is the shard's.
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        shard.set_sysdig("lab", &binding("50")).unwrap();
        shard.save(&OsFs).unwrap();
        for kept in [StateChange::Keep, StateChange::None] {
            assert!(apply_binding(&target, &kept, &binding("50"), &OffTenant::default()).is_none());
            assert_eq!(recorded(dir.path()), None);
        }
        let record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(record.duplicates["sysdig"]["lab"][0]["id"], "42");
        // A new rule is recorded whatever the shard holds.
        assert!(matches!(
            apply_binding(&target, &StateChange::Record(RemoteId::Text("44".into())), &binding("44"), &OffTenant::default()),
            Some(StateEffect::Recorded(id)) if id == "44"
        ));
        assert_eq!(recorded(dir.path()), Some(binding("44")));
        // A run without a change writes the shard, as before.
        target.change = None;
        assert!(
            apply_binding(
                &target,
                &StateChange::Keep,
                &binding("51"),
                &OffTenant::default()
            )
            .is_none()
        );
        assert_eq!(
            Shard::load(&OsFs, dir.path(), UUID)
                .unwrap()
                .sysdig_binding("lab"),
            Some(binding("51"))
        );
    }

    /// #4781: only a run that writes the shard and deployed the rule whole
    /// settles what the record says of its policies, on its tenant and on the
    /// ones it counted; what is said of a rule it neither deployed nor ended
    /// stays.
    #[test]
    fn a_whole_production_deploy_settles_the_policies_a_rule_joined() {
        use opentide_workspace::state::inflight::DeploymentRecord;
        let entry = |id: &str| serde_json::json!({"id": id, "name": "Rule", "policies": [7]});
        let left = |deployed: Result<DeployOutcome, DeployError>| {
            let dir = tempfile::tempdir().unwrap();
            let mut record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
            for tenant in ["lab", "staging", "other"] {
                record
                    .set_joined(tenant, vec![entry("41"), entry("42")])
                    .unwrap();
            }
            record.save(&OsFs).unwrap();
            let beside = ["staging".to_owned()];
            let target = StateTarget {
                beside: &beside,
                ..target(dir.path(), "sysdig")
            };
            let _ = drive(deployed, &sysdig_plan(None), &target);
            let record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
            ["lab", "staging", "other"].map(|tenant| record.joined["sysdig"][tenant].len())
        };
        assert_eq!(left(Ok(sysdig_outcome())), [1, 1, 2]);
        let failed = DeployError::rule(DeployFailure::new("sysdig_policy_failed", "m"));
        assert_eq!(left(Err(failed.with_partial(sysdig_outcome()))), [2, 2, 2]);
    }

    /// A pull request run's state goes to the inflight id record, never the
    /// shard: a create binds its id, a run that used the binding is listed on
    /// it, and a delete forgets it; an id that cannot be kept writes nothing.
    #[test]
    fn a_pull_requests_state_change_is_the_inflight_records() {
        use opentide_workspace::state::inflight::{DeploymentRecord, Forge};
        let pull = |number: u64| Change {
            forge: Forge::GitHub,
            number,
            url: format!("https://github.com/o/r/pull/{number}"),
            version: Some(1),
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        };
        let (first, second) = (pull(41), pull(42));
        let dir = tempfile::tempdir().unwrap();
        let held = || {
            let record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
            (
                record.get("graylog", "lab").map(str::to_owned),
                record.changes_of("graylog", "lab").to_vec(),
            )
        };
        let mut target = target(dir.path(), "graylog");
        target.change = Some(&first);
        assert!(matches!(
            apply_state(&target, &StateChange::NoId),
            Some(StateEffect::NoId)
        ));
        assert!(matches!(
            apply_state(&target, &StateChange::NotANumber("x".into())),
            Some(StateEffect::NotANumber(id)) if id == "x"
        ));
        assert!(apply_state(&target, &StateChange::None).is_none());
        assert_eq!(held(), (None, Vec::new()));
        assert!(matches!(
            apply_state(&target, &StateChange::Record(RemoteId::Text(REMOTE.into()))),
            Some(StateEffect::Recorded(id)) if id == REMOTE
        ));
        assert_eq!(held(), (Some(REMOTE.to_owned()), vec![first.clone()]));
        let shard =
            opentide_workspace::state::shard::state_dir(dir.path()).join(format!("{UUID}.json"));
        assert!(!shard.exists());
        target.change = Some(&second);
        assert!(apply_state(&target, &StateChange::Keep).is_none());
        assert_eq!(
            held(),
            (Some(REMOTE.to_owned()), vec![first.clone(), second.clone()])
        );
        assert!(matches!(
            apply_state(&target, &StateChange::Forget),
            Some(StateEffect::Forgotten)
        ));
        assert_eq!(held(), (None, Vec::new()));
        assert!(!shard.exists());
    }

    fn pull() -> Change {
        Change {
            forge: opentide_workspace::state::inflight::Forge::GitHub,
            number: 41,
            url: "https://github.com/o/r/pull/41".to_owned(),
            version: Some(1),
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        }
    }

    /// Writes a shard and an inflight id record that do not read.
    fn unreadable_state(root: &Path) {
        for folder in ["states", "inflight"] {
            let folder = root.join(".opentide").join(folder).join("deployment");
            std::fs::create_dir_all(&folder).unwrap();
            std::fs::write(folder.join(format!("{UUID}.json")), "{").unwrap();
        }
    }

    #[track_caller]
    fn assert_refused(effect: Option<StateEffect>, says: &str) {
        let Some(StateEffect::Refused(error)) = effect else {
            panic!("refused: {effect:?}");
        };
        assert_eq!(error.code, "deployment_state_write_failed");
        assert!(error.message.contains(says), "{says}: {error}");
    }

    /// A state file that cannot be used refuses each change a run makes to it:
    /// the shard's for a production run, the inflight id record's for a pull
    /// request's.
    #[test]
    fn a_state_file_that_cannot_be_used_refuses_each_change() {
        use crate::deploy::outcome::{RemoteId, StateChange};
        let dir = tempfile::tempdir().unwrap();
        unreadable_state(dir.path());
        let shard = target(dir.path(), "graylog");
        let change = pull();
        let record = StateTarget {
            change: Some(&change),
            ..shard
        };
        let id = StateChange::Record(RemoteId::Text(REMOTE.into()));
        assert_refused(
            apply_state(&shard, &StateChange::Forget),
            "graylog deleted the rule for",
        );
        assert_refused(
            apply_state(&record, &StateChange::Keep),
            "but the inflight id record could not be updated",
        );
        assert_refused(
            apply_state(&record, &StateChange::Release),
            "graylog took back the rule the shard binds",
        );
        assert_refused(
            apply_state(&record, &StateChange::Forget),
            "graylog deleted the rule for",
        );
        assert_refused(
            apply_state(&record, &id),
            "but the inflight id record could not be written",
        );
    }

    /// A create that answered an id which is no number is said, and nothing is
    /// written.
    #[test]
    fn an_id_that_is_not_a_number_is_said_and_not_written() {
        use crate::deploy::outcome::StateChange;
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "sysdig");
        let effect = apply_state(&target, &StateChange::NotANumber("abc".into()));
        assert!(
            matches!(&effect, Some(StateEffect::NotANumber(id)) if id == "abc"),
            "{effect:?}"
        );
        assert!(!dir.path().join(".opentide").exists());
    }

    /// With a Sysdig binding, a change that is not a binding to write is
    /// applied as any other: a forget forgets, a missing id is said. A binding
    /// that cannot be written fails the rule.
    #[test]
    fn a_sysdig_change_without_a_binding_to_write_is_applied_as_it_is() {
        use crate::deploy::outcome::{RemoteId, StateChange};
        let dir = tempfile::tempdir().unwrap();
        let target = target(dir.path(), "sysdig");
        let binding = SysdigBinding::new(
            "42",
            opentide_workspace::state::sysdig::Recorded::new("S", vec![]),
        );
        let ended = OffTenant::default();
        let shard =
            opentide_workspace::state::shard::state_dir(dir.path()).join(format!("{UUID}.json"));
        record_sysdig(&OsFs, dir.path(), UUID, "lab", &binding).unwrap();

        let effect = apply_binding(&target, &StateChange::NoId, &binding, &ended);
        assert!(matches!(effect, Some(StateEffect::NoId)), "{effect:?}");
        assert!(shard.exists());
        let effect = apply_binding(&target, &StateChange::Forget, &binding, &ended);
        assert!(matches!(effect, Some(StateEffect::Forgotten)), "{effect:?}");
        assert!(!shard.exists());

        unreadable_state(dir.path());
        let created = StateChange::Record(RemoteId::Int(42));
        assert_refused(
            apply_binding(&target, &created, &binding, &ended),
            "sysdig holds rule 42",
        );
    }
}
