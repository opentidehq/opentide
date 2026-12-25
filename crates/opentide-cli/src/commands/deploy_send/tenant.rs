//! A tenant's rules, driven by the library (#2514): the command line's side
//! of [`TenantHost`]. The library owns the loop, the send's settling and the
//! state written for each rule; this file is how the command line builds a
//! rule's request (compile, warnings), waits on the wire with Ctrl-C watched,
//! and renders how the rule ended.

use opentide_connectors::connector::Deployer;
use opentide_connectors::connector::{
    DeployError, DeployFailure, DeployOutcome, DeployRequest, DeployWarning, Operation,
};
use opentide_connectors::deploy::driver::{
    Driven, Flow, Prepare, Prepared, TenantHost, drive_tenant_at_once,
};
use opentide_connectors::deploy::outcome::{IdKind, Keeps, keeps};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::OsFs;
use opentide_workspace::state::inflight::{Change, RecordOwner};
use opentide_workspace::state::sysdig::Recorded;

use super::{At, Connection, DeployLog, Planned, Raised, RuleResult, Sender};
use crate::commands::deploy_state::StateError;

/// A rule of a tenant, as the senders plan it.
pub(super) trait Ruled {
    /// The rule it is.
    fn rule(&self) -> &opentide_compile::Rule;
}

impl Ruled for &opentide_compile::Rule {
    fn rule(&self) -> &opentide_compile::Rule {
        self
    }
}

impl Ruled for (&opentide_compile::Rule, Planned) {
    fn rule(&self) -> &opentide_compile::Rule {
        self.0
    }
}

/// A rule's request and what rendering its end needs.
pub(super) struct Outgoing {
    /// The rule's row, begun.
    pub result: RuleResult,
    /// What the platform's deployer receives.
    pub request: DeployRequest,
    /// The id deployment state held for the rule.
    pub stored: Option<String>,
    /// The refusal to recreate the rule's state carried, as the row reads it.
    pub refusal: Option<StateError>,
    /// A deletion answered `404` is not a failure (Defender).
    pub absent_on_not_found: bool,
    /// Whether a rule failure's line names the rule.
    pub names_rule: bool,
    /// What the rule's planned action does, as a refusal names it.
    pub verb: &'static str,
}

/// What a sender made of a rule before it is sent.
pub(super) enum Prep {
    /// The rule was reported (skipped, or it did not build); the next goes.
    Next,
    /// The rule was reported and the tenant's other rules are left out.
    Stop,
    /// The rule fails with this, reported in its turn: after the rules
    /// before it, which may still be on the wire ([`Sender::run_tenant_at_once`]).
    Report(Box<(RuleResult, Raised)>),
    /// Send the request.
    Send(Box<Outgoing>),
}

/// A rule prepared and not yet reported, in plan order.
enum Pending {
    /// Sent: its row, the refusal it carried, whether a failure names the
    /// rule, and its verb.
    Sent(RuleResult, Option<StateError>, bool, &'static str),
    /// Failed before it was sent.
    Report(RuleResult, Raised),
}

/// What a platform's deployment state keeps, for a platform plugin too: a
/// text id, which a create must give.
pub(super) fn keeps_of(platform: &str) -> Keeps {
    PlatformId::parse(platform).map_or(
        Keeps {
            id: IdKind::Text,
            gone_without_id: false,
        },
        keeps,
    )
}

/// How a sender builds the request of one rule, reporting the rule itself
/// when it has none.
pub(super) type Prepare2<'f, 's, 'c, 'l, R> = dyn FnMut(&mut Sender<'s, 'c>, &Connection, &mut DeployLog<'l>, &R) -> Result<Prep, Raised>
    + 'f;

/// One tenant's rules in flight.
struct Run<'r, 's, 'c, 'l, 'f, R> {
    sender: &'r mut Sender<'s, 'c>,
    log: &'r mut DeployLog<'l>,
    connection: &'r Connection,
    deployer: &'r dyn Deployer,
    platform: &'r str,
    tenant: &'r str,
    /// A failure of the call itself is the tenant's (Elastic's, whatever
    /// scope the connector gave it).
    call_fails_tenant: bool,
    prepare: &'r mut Prepare2<'f, 's, 'c, 'l, R>,
    /// The rules prepared and not yet reported, in plan order.
    pending: std::collections::VecDeque<Pending>,
    /// Whether the platform adopts by marker (#4228): its requests carry
    /// the rule's UUID and the ids bound to other rules, and its deployer
    /// says which operation it applied.
    adopts: bool,
    /// The tenant's ids each rule's shard binds, by the rule's UUID, when
    /// the platform adopts: a lookup by marker never adopts another rule's.
    bound: Bound,
    /// Whether the tenant accepts `RELEASE` (row 3c).
    release_tenant: bool,
}

impl<R: Ruled> Run<'_, '_, '_, '_, '_, R> {
    /// Row 3c's warning for the rule *uuid*: its binding on this tenant must
    /// stay as it is in this run (the predicate planning and `--prune` use).
    fn keep_bound(&self, uuid: &str) -> Option<DeployWarning> {
        self.sender
            .with_planning(|planning| {
                planning.bound_kept(&OsFs, uuid, self.platform, self.tenant, self.release_tenant)
            })
            .map(|kept| DeployWarning::new(kept.code, kept.message))
    }

    /// The id the shard of the rule *uuid* binds on this tenant, which row 3c
    /// keeps: a connector tells it from a binding the inflight id record holds.
    fn shard_bound(&self, uuid: &str) -> Option<String> {
        self.sender
            .with_planning(|planning| planning.shard_bound(&OsFs, uuid, self.platform, self.tenant))
    }

    /// The Sysdig rule that the binding of the shard of *uuid* on this tenant
    /// still `replaces`, which row 3c keeps too.
    fn shard_replaces(&self, uuid: &str) -> Option<String> {
        if self.platform != opentide_workspace::state::sysdig::PLATFORM {
            return None;
        }
        self.sender
            .with_planning(|planning| planning.shard_replaces(&OsFs, uuid, self.tenant))
    }

    /// The id the inflight id record of the rule *uuid* binds on this tenant,
    /// whatever the shard binds.
    fn record_bound(&self, uuid: &str) -> Option<String> {
        self.sender.with_planning(|planning| {
            planning.record_bound(&OsFs, uuid, self.platform, self.tenant)
        })
    }

    /// [`keep_bound`](Self::keep_bound) for the rule that the shard of *uuid*
    /// binds on another tenant of the backend, by its id, where the record or
    /// the shard binds another copy here: a copy that is gone is looked up by its
    /// marker, and the lookup may find production's rule. Sysdig, which finds a
    /// rule by its name, asks for itself.
    fn keep_elsewhere(&self, uuid: &str) -> Option<(String, DeployWarning)> {
        if !self.adopts || self.platform == opentide_workspace::state::sysdig::PLATFORM {
            return None;
        }
        self.sender
            .with_planning(|planning| {
                planning.kept_elsewhere(&OsFs, uuid, self.platform, self.tenant)
            })
            .map(|(id, kept)| (id, DeployWarning::new(kept.code, kept.message)))
    }

    /// [`keep_bound`](Self::keep_bound) while no shard binds the rule *uuid*
    /// and production may have deployed it
    /// ([`unwritten_production`](opentide_compile::state_plan::Settings::unwritten_production)):
    /// a rule found by its marker, or that the inflight id record binds, is
    /// kept as one the shard binds is. A platform that keeps no id guards the
    /// addresses it derives.
    fn keep_unwritten(&self, uuid: &str) -> Option<DeployWarning> {
        if !self.adopts {
            return None;
        }
        let at = (self.platform, self.tenant);
        let root = self.sender.workspace.root();
        // A shard that does not read: planning refused its rule.
        let shard = opentide_workspace::state::shard::Shard::load(&OsFs, root, uuid).ok()?;
        self.sender
            .with_planning(|planning| {
                planning.unwritten_production(uuid, at, &shard, self.release_tenant)
            })
            .map(|kept| DeployWarning::new(kept.code, kept.message))
    }

    /// Whether *rule*, on a platform that keeps ids, is addressed by its uuid
    /// (a HarfangLab Sigma rule).
    fn keeps_no_id(&self, rule: &opentide_compile::Rule) -> bool {
        opentide_compile::plan::keeps_no_id(self.platform, rule.block(self.platform))
    }

    /// *request* of *rule* with what the run knows of the rule on this tenant
    /// ([`Sender::clearance`]).
    fn cleared(&self, rule: &opentide_compile::Rule, request: DeployRequest) -> DeployRequest {
        // A derived address has no shard that could bind it to another rule.
        let derived = PlatformId::parse(self.platform).is_some_and(super::derived::derives)
            && (self.keeps_no_id(rule) || self.platform != opentide_compile::harfanglab::PLATFORM);
        let others = if derived {
            Some(Vec::new())
        } else {
            let whole = self.bound.unknown.is_none();
            whole.then(|| self.bound.of_others(&rule.uuid))
        };
        let clearance = self.sender.clearance(
            (self.platform, self.tenant, self.release_tenant),
            (&rule.uuid, derived),
            request.operation,
            others,
        );
        request.with_clearance(clearance)
    }

    /// The Sysdig rule of *uuid* that production may have here while no shard
    /// says so: the one the inflight id record's binding `replaces`, else the
    /// one it binds. A binding has a `replaces` then only when this change
    /// created its own rule: beside one found by its marker, none is recorded
    /// (#4883).
    fn unwritten_bound(&self, uuid: &str) -> Option<String> {
        if self.platform != opentide_workspace::state::sysdig::PLATFORM {
            return None;
        }
        let root = self.sender.workspace.root();
        let record =
            opentide_workspace::state::inflight::DeploymentRecord::load(&OsFs, root, uuid).ok()?;
        let binding = record.sysdig_binding(self.tenant)?;
        let replaces = binding.recorded.replaces.map(|old| old.id);
        Some(replaces.unwrap_or(binding.id))
    }

    /// The other open changes the inflight id record's binding of the rule
    /// *uuid* lists on this tenant beside *change*, this run's, as a message
    /// names them: a rule of this change they hold is theirs too. A merged one
    /// is not open: its copy is the tenant's state, which a later change
    /// renames (#4782).
    fn shared_with(&self, uuid: &str, change: Option<&Change>) -> Vec<String> {
        let Some(change) = change else {
            return Vec::new();
        };
        self.sender
            .with_planning(|planning| {
                planning.record_changes(&OsFs, uuid, self.platform, self.tenant)
            })
            .into_iter()
            .filter(|held| {
                (held.forge, held.number) != (change.forge, change.number) && !held.merged
            })
            .map(|held| {
                if held.url.is_empty() {
                    format!("#{}", held.number)
                } else {
                    held.url
                }
            })
            .collect()
    }
}

impl<R: Ruled> TenantHost for Run<'_, '_, '_, '_, '_, R> {
    type Rule = R;
    type Error = Raised;

    fn begin(&mut self, _: &R) {
        self.connection.rule_begins();
    }

    /// A Datadog rule whose `from: signals` queries name a rule of its
    /// window waits for it: it reads the id that rule records.
    fn waits_for(&mut self, rule: &R, window: &[&R]) -> bool {
        if self.platform != opentide_compile::datadog::PLATFORM {
            return false;
        }
        let named = opentide_compile::datadog::referenced_rules(rule.rule());
        window
            .iter()
            .any(|before| named.iter().any(|uuid| *uuid == before.rule().uuid))
    }

    fn prepare(&mut self, rule: &R) -> Result<Prepare, Raised> {
        let out = match (self.prepare)(self.sender, self.connection, self.log, rule)? {
            Prep::Next => return Ok(Prepare::Next),
            Prep::Stop => return Ok(Prepare::Stop),
            Prep::Report(failed) => {
                let (result, raised) = *failed;
                self.pending.push_back(Pending::Report(result, raised));
                return Ok(Prepare::Report);
            }
            Prep::Send(out) => *out,
        };
        self.pending.push_back(Pending::Sent(
            out.result,
            out.refusal.clone(),
            out.names_rule,
            out.verb,
        ));
        let uuid = &rule.rule().uuid;
        // Row 3c: a binding this run may not change, whatever the request.
        // A rule to look up by its marker may be one the shard binds for
        // another tenant of the backend.
        let kept = (out.stored.is_some() || out.request.adopt)
            .then(|| self.keep_bound(uuid).or_else(|| self.keep_unwritten(uuid)))
            .flatten();
        let change = self.sender.inflight_change(rule.rule());
        let request = match kept {
            Some(warning) => {
                let request = out
                    .request
                    .keeping_bound(warning)
                    .with_shared_with(self.shared_with(uuid, change.as_ref()))
                    .with_record_bound(self.record_bound(uuid))
                    .with_shard_replaces(self.shard_replaces(uuid));
                match self.shard_bound(uuid) {
                    Some(id) => request.with_shard_bound(id),
                    None => request.with_unwritten_bound(self.unwritten_bound(uuid)),
                }
            }
            None => match self.keep_elsewhere(uuid).filter(|_| out.stored.is_some()) {
                Some((id, warning)) => out.request.keeping_bound(warning).with_shard_bound(id),
                None => out.request,
            },
        };
        // deployment 1.20: on a tenant that accepts RELEASE, a run that
        // cannot persist state takes a gone binding for no binding, and does
        // not look an unbound rule up to delete it.
        let request = if request.operation == opentide_connectors::connector::Operation::Delete
            && self.sender.with_planning(|planning| {
                planning.leaves_production(self.platform, self.tenant, self.release_tenant)
            }) {
            request.without_gone_lookup()
        } else {
            request
        };
        let request = self.cleared(rule.rule(), request);
        let request = if self.adopts {
            let removes = matches!(
                request.operation,
                opentide_connectors::connector::Operation::Delete
                    | opentide_connectors::connector::Operation::Disable
            );
            let request = request
                .marked(uuid.clone(), self.bound.elsewhere(uuid))
                .with_retiring(self.bound.retiring_ids())
                .with_tunings_bound(self.bound.tunings_named(uuid))
                .with_tunings_listed(self.bound.own_tunings(uuid, removes))
                .with_rules_displaced(self.bound.own_displaced(uuid))
                .with_policies_known(self.sender.policies_known(self.platform, self.tenant, uuid));
            match &self.bound.unknown {
                Some(why) => request.bound_unknown(why.clone()),
                None => request,
            }
        } else {
            request
        };
        Ok(Prepare::Send(Box::new(Prepared {
            request,
            stored: out.stored,
            // A rule addressed by its uuid (a HarfangLab Sigma rule) keeps no id.
            keeps: if self.keeps_no_id(rule.rule()) {
                Keeps {
                    id: IdKind::Nothing,
                    gone_without_id: false,
                }
            } else {
                keeps_of(self.platform)
            },
            refusal: out
                .refusal
                .map(|refusal| DeployFailure::new(refusal.code, refusal.message)),
            absent_on_not_found: out.absent_on_not_found,
            uuid: rule.rule().uuid.clone(),
            platform: self.platform.to_owned(),
            tenant: self.tenant.to_owned(),
            change,
            beside: self.sender.sysdig_staging(self.platform, self.tenant),
        })))
    }

    fn send(&mut self, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
        let context = self.sender.context(self.connection);
        let deployer = self.deployer;
        let call_fails_tenant = self.call_fails_tenant;
        let adopts = self.adopts;
        self.sender
            .block(async { Ok(deployer.deploy(context, request).await) })
            // State follows the operation asked for ([`echoed`]).
            .map(|answer| answer.map(|done| echoed(adopts, request, done)))
            .unwrap_or_else(|error| {
                let mut failed = DeployError::from(error);
                if call_fails_tenant {
                    failed.scope = opentide_connectors::connector::DeployScope::Tenant;
                }
                Err(failed)
            })
    }

    /// The requests of a window at once (#3415), each with the tenant's
    /// context, awaited together with Ctrl-C watched.
    fn send_all(&mut self, requests: &[&DeployRequest]) -> Vec<Result<DeployOutcome, DeployError>> {
        if let [request] = requests {
            return vec![self.send(request)];
        }
        let context = self.sender.context(self.connection);
        let deployer = self.deployer;
        let call_fails_tenant = self.call_fails_tenant;
        let adopts = self.adopts;
        let sends = requests
            .iter()
            .map(|request| deployer.deploy(context, request))
            .collect();
        let answers = self
            .sender
            .block(async { Ok(opentide_connectors::runtime::all(sends).await) });
        match answers {
            Ok(answers) => answers
                .into_iter()
                .zip(requests)
                .map(|(answer, request)| answer.map(|done| echoed(adopts, request, done)))
                .collect(),
            // Interrupted, or the runtime failed: no request has an answer.
            Err(error) => requests
                .iter()
                .map(|_| {
                    let mut failed = DeployError::from(again(&error));
                    if call_fails_tenant {
                        failed.scope = opentide_connectors::connector::DeployScope::Tenant;
                    }
                    Err(failed)
                })
                .collect(),
        }
    }

    fn report(&mut self, _: &R) -> Result<Flow, Raised> {
        let Some(Pending::Report(result, raised)) = self.pending.pop_front() else {
            return Ok(Flow::Continue);
        };
        self.sender.close(self.log, result, Err(raised))?;
        Ok(Flow::Continue)
    }

    fn ended(&mut self, rule: &R, mut driven: Driven) -> Result<Flow, Raised> {
        let Some(Pending::Sent(result, refusal, names_rule, verb)) = self.pending.pop_front()
        else {
            return Ok(Flow::Continue);
        };
        // A platform with no id keeps no state but, in a pull or merge
        // request run, the derived address of a staging copy.
        if driven.effect.is_none() {
            driven.effect = self.sender.derived_effect(
                (self.platform, self.tenant, self.release_tenant),
                rule.rule(),
                &driven.outcome,
            );
        }
        let at = At {
            platform: self.platform,
            verb,
            rule: rule.rule(),
            tenant: self.tenant,
            connection: self.connection,
            refusal: refusal.as_ref(),
            names_rule,
        };
        let stopped = self.sender.finish_rule(&at, result, driven, self.log)?;
        Ok(if stopped { Flow::Stop } else { Flow::Continue })
    }

    /// The rule's place in [`Self::pending`] goes, so the rules after it keep
    /// theirs. Its row stays the run's (not attempted), but for a state change
    /// that was not written, which fails it.
    fn left_out(&mut self, _: &R, driven: Option<Driven>) {
        let pending = self.pending.pop_front();
        if let (Some(Pending::Sent(mut result, ..)), Some(driven)) = (pending, driven)
            && driven.unwritten()
        {
            self.sender.render_effect(
                &mut result,
                (self.platform, self.tenant),
                driven.effect,
                &|| "the tenant created the rule without an id to record".to_owned(),
            );
            self.log.finished(result);
        }
    }
}

impl<'s, 'c> Sender<'s, 'c> {
    /// A tenant's rules through the library's driver: *prepare* builds each
    /// rule's request (reporting a rule that has none), the library sends it,
    /// settles the result and writes the state it changes, and the command
    /// line renders how the rule ended.
    #[expect(
        clippy::too_many_arguments,
        reason = "one tenant's run: its connection, deployer and names, and the sender's two hooks"
    )]
    pub(super) fn run_tenant<'l, R: Ruled>(
        &mut self,
        platform: &str,
        tenant: &str,
        connection: &Connection,
        deployer: &dyn Deployer,
        rules: impl IntoIterator<Item = R>,
        log: &mut DeployLog<'l>,
        call_fails_tenant: bool,
        prepare: &mut Prepare2<'_, 's, 'c, 'l, R>,
    ) -> Result<(), Raised> {
        self.run_tenant_at_once(
            platform,
            tenant,
            connection,
            deployer,
            rules,
            log,
            call_fails_tenant,
            prepare,
            1,
        )
    }

    /// [`run_tenant`](Self::run_tenant), up to *width* rules' requests sent
    /// at once and each rule reported in plan order (#3415): a rule that
    /// fails before it is sent answers [`Prep::Report`], to be reported in
    /// its turn.
    #[expect(
        clippy::too_many_arguments,
        reason = "run_tenant's arguments and the width"
    )]
    pub(super) fn run_tenant_at_once<'l, R: Ruled>(
        &mut self,
        platform: &str,
        tenant: &str,
        connection: &Connection,
        deployer: &dyn Deployer,
        rules: impl IntoIterator<Item = R>,
        log: &mut DeployLog<'l>,
        call_fails_tenant: bool,
        prepare: &mut Prepare2<'_, 's, 'c, 'l, R>,
        width: usize,
    ) -> Result<(), Raised> {
        let root = self.workspace.root().to_path_buf();
        let release_tenant = super::retire::accepts_release(
            opentide_compile::plan::tenants(
                self.compile.config,
                &opentide_schema::platforms::PlatformKey::new(platform),
            ),
            tenant,
        );
        let adopts = self.adopts_by_marker(platform);
        let bound = if adopts {
            let staging = self.with_planning(|planning| planning.records_inflight());
            let persists = self.with_planning(|planning| planning.persists());
            let mut bound = bound_on(&root, platform, tenant, (staging, persists));
            if platform == opentide_schema::platforms::PlatformId::Sysdig.as_str() {
                bound.shared_tunings = self.shared_tunings(tenant, release_tenant);
                if persists {
                    bound.shared_tunings.extend(copied_tunings(&root, tenant));
                }
            }
            bound
        } else {
            Bound::default()
        };
        let mut run = Run {
            sender: self,
            log,
            connection,
            deployer,
            platform,
            tenant,
            call_fails_tenant,
            prepare,
            pending: std::collections::VecDeque::new(),
            adopts,
            bound,
            release_tenant,
        };
        drive_tenant_at_once(rules, &mut run, &OsFs, &root, width)
    }
}

impl Sender<'_, '_> {
    /// What deployment state knows of the policies the Sysdig rule *uuid* was
    /// put in on *tenant*, by the id of the rule (sysdig-1.1, Reconcile): the
    /// tenant's own shard binding and all its inflight id record says there.
    /// A run that persists state also reads what the record says of the
    /// tenants of the same backend that pull requests deploy to, whose copy it
    /// takes over (#4781). A pull request's run does not read production's
    /// binding on another tenant, which names other policies on purpose.
    /// Empty on any other platform; a file that does not read refused the
    /// rule before.
    fn policies_known(&self, platform: &str, tenant: &str, uuid: &str) -> Vec<(String, Recorded)> {
        use opentide_workspace::state::{inflight::DeploymentRecord, shard::Shard};
        if platform != opentide_workspace::state::sysdig::PLATFORM {
            return Vec::new();
        }
        let root = self.workspace.root();
        let shard = Shard::load(&OsFs, root, uuid).ok();
        let bound = shard.and_then(|shard| shard.sysdig_binding(tenant));
        let mut known: Vec<_> = bound
            .map(|bound| (bound.id, bound.recorded))
            .into_iter()
            .collect();
        let Ok(record) = DeploymentRecord::load(&OsFs, root, uuid) else {
            return known;
        };
        known.extend(record.sysdig_known(tenant));
        if record.exists {
            let peers = self.sysdig_staging(platform, tenant);
            known.extend(peers.iter().flat_map(|peer| record.sysdig_known(peer)));
        }
        known
    }

    /// The tenants of *tenant*'s Sysdig backend that pull requests deploy to,
    /// whose rules a run that persists state takes over; none in any other run
    /// and on any other platform.
    fn sysdig_staging(&self, platform: &str, tenant: &str) -> Vec<String> {
        use opentide_compile::backend::{Holds, staging_peers};
        if platform != opentide_workspace::state::sysdig::PLATFORM
            || !self.with_planning(|planning| planning.persists())
        {
            return Vec::new();
        }
        let env = |name: &str| self.cx.env.get(name).map(str::to_owned);
        staging_peers(self.compile.config, platform, tenant, Holds::Rules, &env)
    }

    /// The Sysdig tunings another tenant that certainly is of *tenant*'s
    /// backend holds, each with its rule, id and name (deployment-state 1.46,
    /// "Tenants of one backend"): a tuning carries no marker, so only a file
    /// says whose it is, and its rule takes it by that name and id. In a pull
    /// or merge request run on a tenant that does not accept `RELEASE`
    /// (*release*), those the shards bind on production's tenant; in a run
    /// that persists state on one that does, those the inflight id records
    /// bind, replace, or list under `duplicates`, on a pull request's.
    fn shared_tunings(&self, tenant: &str, release: bool) -> Vec<(String, String, String)> {
        use opentide_compile::backend::{Holds, staging_peers};
        use opentide_workspace::state::{inflight, shard, shard::tenant_key, shard_bindings_whole};
        let (config, root) = (self.compile.config, self.workspace.root());
        let platform = opentide_schema::platforms::PlatformId::Sysdig.as_str();
        let mut shared = Vec::new();
        if release && self.with_planning(|planning| planning.persists()) {
            let env = |name: &str| self.cx.env.get(name).map(str::to_owned);
            let peers = staging_peers(config, platform, tenant, Holds::Rules, &env);
            if peers.is_empty() {
                return shared;
            }
            for held in inflight::record_bindings(&OsFs, root).0 {
                let on = |peer: &String| tenant_key(peer) == tenant_key(&held.tenant);
                if held.platform != platform || !peers.iter().any(on) {
                    continue;
                }
                match held.owner {
                    RecordOwner::Rule(uuid) => {
                        shared.extend(recorded_tunings(root, &uuid, &held.tenant));
                    }
                    RecordOwner::Retiring => {
                        if let (Some(uuid), Some(name)) = (held.listed_by, held.listed_tuning) {
                            shared.push((uuid, held.id, name));
                        }
                    }
                }
            }
        } else if !release && self.records() {
            let peers = super::release_peers(config, platform, tenant, self.cx.env);
            for peer in peers.iter().filter(|peer| peer.certain) {
                for (uuid, bindings) in shard_bindings_whole(&OsFs, root).0 {
                    let tuned = bindings.iter().any(|found| {
                        found.tuning
                            && found.binding.platform == platform
                            && tenant_key(&found.binding.tenant) == tenant_key(&peer.tenant)
                    });
                    if !tuned {
                        continue;
                    }
                    let held = shard::Shard::load(&OsFs, root, &uuid)
                        .ok()
                        .and_then(|shard| shard.sysdig_binding(&peer.tenant));
                    if let Some(held) = held.filter(|held| held.recorded.tuning) {
                        shared.push((uuid, held.id, held.recorded.name));
                    }
                }
            }
        }
        shared
    }
}

/// The Sysdig tunings the inflight id records under *root* bind on *tenant*,
/// or replace there, each with its rule, id and name: an open pull request's
/// copies. A tuning carries no marker, so a run that persists state takes the
/// copy its own rule's record names, as it adopts a rule's by its marker
/// (deployment-state, "An id taken back", #4630).
fn copied_tunings(root: &std::path::Path, tenant: &str) -> Vec<(String, String, String)> {
    use opentide_workspace::state::{inflight, shard::tenant_key};
    let platform = opentide_schema::platforms::PlatformId::Sysdig.as_str();
    let mut copied = Vec::new();
    for held in inflight::record_bindings(&OsFs, root).0 {
        if held.platform != platform || tenant_key(&held.tenant) != tenant_key(tenant) {
            continue;
        }
        if let RecordOwner::Rule(uuid) = held.owner {
            copied.extend(recorded_tunings(root, &uuid, &held.tenant));
        }
    }
    copied
}

/// The Sysdig tunings the binding of the rule *uuid*'s inflight id record names
/// on *tenant*, each with the rule, its id and its name: the one it binds, and
/// the one that one still replaces, which is on the tenant under the name
/// production deploys (#4836).
fn recorded_tunings(
    root: &std::path::Path,
    uuid: &str,
    tenant: &str,
) -> Vec<(String, String, String)> {
    use opentide_workspace::state::inflight::DeploymentRecord;
    let binding = DeploymentRecord::load(&OsFs, root, uuid)
        .ok()
        .and_then(|record| record.sysdig_binding(tenant));
    let Some(binding) = binding else {
        return Vec::new();
    };
    let recorded = binding.recorded;
    let own = recorded.tuning.then_some((binding.id, recorded.name));
    let replaced = (recorded.replaces)
        .filter(|old| old.tuning)
        .map(|old| (old.id, old.name));
    (own.into_iter().chain(replaced))
        .map(|(id, name)| (uuid.to_owned(), id, name))
        .collect()
}

/// The ids the shards under *root* bind on *platform*'s *tenant*, each with
/// its rule's UUID, read once for the tenant. A shard that cannot be used
/// makes them not known to be whole: a lookup by marker then fails rather
/// than adopt what that shard may bind. (The inflight records' bindings,
/// `displaced` and `duplicates` join them in #4231.)
///
/// A Sysdig tuning a binding names shares its name (sysdig 1.22, sysdig-1.1
/// line 591):
/// one a shard binds, and one another rule's record binds, in every run. One
/// only the rule's own record binds names it in a run that writes the records
/// (*staging*), whose copy it is; a run that persists state takes it instead
/// ([`copied_tunings`]), and any other refuses the name.
///
/// A rule takes back a `displaced` id of its own record in a run that
/// *persists* state or writes the records (deployment-state, "An id taken
/// back", #4702, #4785): any other could not say so.
pub(super) fn bound_on(
    root: &std::path::Path,
    platform: &str,
    tenant: &str,
    (staging, persists): (bool, bool),
) -> Bound {
    use opentide_workspace::state::shard::tenant_key;
    let tenant = tenant_key(tenant);
    let (bindings, unusable) = opentide_workspace::state::shard_bindings_whole(&OsFs, root);
    let mut tunings = Vec::new();
    let mut copies = Vec::new();
    let mut ids: Vec<(String, String)> = Vec::new();
    for (uuid, bindings) in bindings {
        for found in bindings {
            let binding = found.binding;
            if binding.platform != platform || tenant_key(&binding.tenant) != tenant {
                continue;
            }
            if found.tuning {
                tunings.push(binding.rule_id.clone());
            }
            ids.push((uuid.clone(), binding.rule_id));
        }
    }
    // The inflight id records bind ids too (deployment-state, "Adoption":
    // whichever file binds it): another rule's, and those `staging_cleanup`
    // deletes, which no rule adopts.
    let (records, unreadable) = opentide_workspace::state::inflight::record_bindings(&OsFs, root);
    // A listed id a shard binds since is that rule's, not one to delete: it
    // stays listed beside an older binding for the fold (deployment-state 1.39).
    let shards: std::collections::BTreeSet<String> = ids.iter().map(|(_, id)| id.clone()).collect();
    let mut retiring = Vec::new();
    let mut listed_tunings = Vec::new();
    let mut displaced_rules = Vec::new();
    for bound in records {
        if bound.platform != platform || tenant_key(&bound.tenant) != tenant {
            continue;
        }
        if bound.tuning {
            if staging {
                tunings.push(bound.id.clone());
            } else if let RecordOwner::Rule(uuid) = &bound.owner {
                copies.push((uuid.clone(), bound.id.clone()));
            }
        }
        match bound.owner {
            RecordOwner::Rule(uuid) => ids.push((uuid, bound.id)),
            RecordOwner::Retiring if shards.contains(&bound.id) => {}
            RecordOwner::Retiring => {
                let back = (bound.listed_by).filter(|_| persists || staging || !bound.displaced);
                if let Some(uuid) = &back {
                    let of = || (uuid.clone(), bound.id.clone());
                    listed_tunings.extend(bound.listed_tuning.map(|name| (of().0, of().1, name)));
                    displaced_rules.extend(bound.displaced_rule.map(|held| (of().0, of().1, held)));
                }
                retiring.push((bound.id, back));
            }
        }
    }
    ids.sort();
    retiring.sort();
    retiring.dedup();
    tunings.sort();
    tunings.dedup();
    let mut why = Vec::new();
    if !unusable.is_empty() {
        why.push(format!(
            ".opentide/states/deployment/ holds {} that cannot be read as a shard",
            unusable.join(", ")
        ));
    }
    if !unreadable.is_empty() {
        why.push(format!(
            ".opentide/inflight/deployment/ holds {} that cannot be read as an inflight id record",
            unreadable.join(", ")
        ));
    }
    let unknown = (!why.is_empty()).then(|| why.join("; "));
    Bound {
        ids,
        retiring,
        listed_tunings,
        displaced_rules,
        shared_tunings: Vec::new(),
        tunings,
        copies,
        unknown,
    }
}

/// The ids other rules bind on a tenant ([`bound_on`]).
#[derive(Default)]
pub(super) struct Bound {
    /// Each id with its rule's UUID, from the shards and the inflight id
    /// records.
    pub ids: Vec<(String, String)>,
    /// The ids under a record's `displaced` or `duplicates`, which no rule
    /// adopts, each with the one rule that may: a Sysdig rule takes back an
    /// id under its own record's `duplicates` (deployment-state 1.39) or, in
    /// a run that writes state or the records, its `displaced` (#4702, #4785).
    pub retiring: Vec<(String, Option<String>)>,
    /// Of [`Self::retiring`], those listed as tunings, which carry no marker:
    /// the rule that may take each back, its id and the name it is listed by.
    pub listed_tunings: Vec<(String, String, String)>,
    /// Of [`Self::retiring`], the displaced ids that are no tunings and that
    /// a rule may take back, whatever their marker: the rule, the id and what
    /// the list records of it.
    pub displaced_rules: Vec<(String, String, Recorded)>,
    /// The tunings the files of another tenant of the backend hold
    /// ([`Sender::shared_tunings`]) and, in a run that persists state, those
    /// the records bind on this one ([`copied_tunings`]), as
    /// [`Self::listed_tunings`].
    pub shared_tunings: Vec<(String, String, String)>,
    /// The ids a shard's or, in a run that writes the records, a record's
    /// binding names as a Sysdig tuning, every rule's (this one's included):
    /// a binding names its tuning (sysdig-1.1, line 591), so none takes a
    /// tuning's name.
    pub tunings: Vec<String>,
    /// In any other run, the tunings the records bind, each with its rule:
    /// they name the tuning of every rule but that one.
    pub copies: Vec<(String, String)>,
    /// Why they are not known to be whole: shards that cannot be read.
    pub unknown: Option<String>,
}

impl Bound {
    /// The ids the records retire, once each.
    pub(super) fn retiring_ids(&self) -> Vec<String> {
        let mut ids: Vec<String> = self.retiring.iter().map(|(id, _)| id.clone()).collect();
        ids.dedup();
        ids
    }

    /// The ids the records retire that the rule *uuid* does not take back.
    fn retired_elsewhere<'b>(&'b self, uuid: &'b str) -> impl Iterator<Item = String> + 'b {
        self.retiring
            .iter()
            .filter(move |(_, back)| back.as_deref() != Some(uuid))
            .map(|(id, _)| id.clone())
    }

    /// The ids no request of the rule *uuid* may touch: those other rules
    /// bind, and those the records retire that it does not take back.
    fn elsewhere(&self, uuid: &str) -> Vec<String> {
        let bound = self.ids.iter().filter(|(owner, _)| owner != uuid);
        bound
            .map(|(_, id)| id.clone())
            .chain(self.retired_elsewhere(uuid))
            .collect()
    }

    /// The ids known to be another rule's than *uuid*: those it binds, and
    /// those its record retires. A delete may not touch them. One the records
    /// retire for no rule in particular is nobody's to keep.
    pub(super) fn of_others(&self, uuid: &str) -> Vec<String> {
        let bound = self.ids.iter().map(|(owner, id)| (owner, id));
        let retiring = (self.retiring.iter()).filter_map(|(id, back)| Some((back.as_ref()?, id)));
        bound
            .chain(retiring)
            .filter(|(owner, _)| *owner != uuid)
            .map(|(_, id)| id.clone())
            .collect()
    }

    /// The ids bindings name as tunings, to the rule *uuid*: its own record's
    /// is not one in a run that does not write it.
    fn tunings_named(&self, uuid: &str) -> Vec<String> {
        let copies = self.copies.iter().filter(|(owner, _)| owner != uuid);
        self.tunings
            .iter()
            .chain(copies.map(|(_, id)| id))
            .cloned()
            .collect()
    }

    /// The tunings the rule *uuid* takes back, by id and name; those of
    /// another tenant, and an open change's copy, only for a run that does not
    /// remove the rule (*removes*).
    fn own_tunings(&self, uuid: &str, removes: bool) -> Vec<(String, String)> {
        let shared = self.shared_tunings.iter().filter(|_| !removes);
        self.listed_tunings
            .iter()
            .chain(shared)
            .filter(|(owner, _, _)| owner == uuid)
            .map(|(_, id, name)| (id.clone(), name.clone()))
            .collect()
    }

    /// The displaced rules the rule *uuid* takes back, by id.
    fn own_displaced(&self, uuid: &str) -> Vec<(String, Recorded)> {
        self.displaced_rules
            .iter()
            .filter(|(owner, _, _)| owner == uuid)
            .map(|(_, id, held)| (id.clone(), held.clone()))
            .collect()
    }
}

/// The error of a window's sends, once more for each of its requests: an
/// interrupt is one for each.
fn again(error: &opentide_connectors::ConnectorError) -> opentide_connectors::ConnectorError {
    match error {
        opentide_connectors::ConnectorError::Cancelled => {
            opentide_connectors::ConnectorError::Cancelled
        }
        other => opentide_connectors::ConnectorError::Crashed {
            platform: String::new(),
            tenant: String::new(),
            message: other.text(),
        },
    }
}

/// *done* with the operation *request* asked for: a plugin sets the one it
/// answers with, and may set another. Kept as answered only where a deployer
/// that adopts by marker (#4228) did something else on purpose: an adoption
/// (a create that updated, disabled or deleted the rule it found), an
/// adopted rule, or an update whose recorded rule was gone, created again
/// (deployment-state 1.22, row 3b). A plugin never adopts.
pub(super) fn echoed(
    adopts: bool,
    request: &DeployRequest,
    mut done: DeployOutcome,
) -> DeployOutcome {
    let on_purpose = adopts
        && (request.adopt
            || done.adopted()
            || (request.operation == Operation::Update && done.operation == Operation::Create));
    if !on_purpose {
        done.operation = request.operation;
    }
    done
}

#[cfg(test)]
mod tests {
    use opentide_connectors::connector::{DeployEvent, DeployOutcome, DeployRequest, Operation};

    use super::{Bound, bound_on, copied_tunings, echoed, recorded_tunings};

    /// #4836: a run that persists state may take the tuning its rule's record
    /// binds and the one that binding still replaces, each by its own name, and
    /// no rule that is not a tuning, nor one of another tenant.
    #[test]
    fn the_tunings_of_a_record_are_the_bound_and_the_replaced_one() {
        const UUID: &str = "00000000-0000-4000-8099-000000000001";
        let ws = tempfile::tempdir().unwrap();
        let records = ws.path().join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&records).unwrap();
        let cases = [
            (r#""tuning": true"#, vec!["44"]),
            (r#""replaces": "43", "replaces_name": "Old""#, vec![]),
            (
                r#""replaces": "43", "replaces_name": "Old", "replaces_tuning": true"#,
                vec!["43"],
            ),
            (
                r#""tuning": true, "replaces": "43", "replaces_name": "Old", "replaces_tuning": true"#,
                vec!["44", "43"],
            ),
        ];
        for (extra, ids) in cases {
            let text = format!(
                r#"{{"object_uuid": "{UUID}", "platforms": {{"sysdig": {{"lab": {{"id": "44", "name": "New", "policies": [], {extra}}}}}}}, "changes": {{"sysdig": {{"lab": [{{"number": 7, "platform": "github", "recorded_at": "2026-12-21T10:15:00+00:00", "url": "https://github.com/o/r/pull/7", "version": 1}}]}}}}, "schema": "inflight.deployment::1.0"}}"#
            );
            std::fs::write(records.join(format!("{UUID}.json")), text).unwrap();
            let named = |id: &str| {
                let name = if id == "44" { "New" } else { "Old" };
                (UUID.to_owned(), id.to_owned(), name.to_owned())
            };
            let wanted: Vec<_> = ids.into_iter().map(named).collect();
            assert_eq!(copied_tunings(ws.path(), "lab"), wanted, "{extra}");
            assert_eq!(copied_tunings(ws.path(), "other"), []);
        }
    }

    /// A record that binds no rule on the tenant names no tuning there.
    #[test]
    fn a_record_without_a_binding_on_the_tenant_names_no_tuning() {
        const UUID: &str = "00000000-0000-4000-8099-000000000001";
        let ws = tempfile::tempdir().unwrap();
        let records = ws.path().join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&records).unwrap();
        let text = format!(
            r#"{{"object_uuid": "{UUID}", "platforms": {{"sysdig": {{"lab": {{"id": "44", "name": "New", "policies": [], "tuning": true}}}}}}, "changes": {{"sysdig": {{"lab": [{{"number": 7, "platform": "github", "recorded_at": "2026-12-21T10:15:00+00:00", "url": "https://github.com/o/r/pull/7", "version": 1}}]}}}}, "schema": "inflight.deployment::1.0"}}"#
        );
        std::fs::write(records.join(format!("{UUID}.json")), text).unwrap();
        assert_eq!(recorded_tunings(ws.path(), UUID, "lab").len(), 1);
        assert_eq!(recorded_tunings(ws.path(), UUID, "other"), []);
    }

    /// A Sysdig rule takes back an id only its own record lists under
    /// `duplicates`, or, in a run that persists state, under `displaced`: one
    /// another record lists too, and one named as the rule the record binds
    /// stay excluded, in every run.
    #[test]
    fn only_the_rule_whose_record_lists_a_duplicate_takes_it_back() {
        const ONE: &str = "00000000-0000-4000-8099-000000000001";
        const TWO: &str = "00000000-0000-4000-8099-000000000002";
        let ws = tempfile::tempdir().unwrap();
        let records = ws.path().join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&records).unwrap();
        let entry = |id: &str| format!(r#"{{"id": "{id}", "name": "N{id}", "policies": []}}"#);
        let record = |uuid: &str, bound: Option<&str>, duplicates: &[&str], displaced: &str| {
            let duplicates: Vec<String> = duplicates.iter().map(|id| entry(id)).collect();
            let change = r#"{"number": 7, "platform": "github", "recorded_at": "2026-12-21T10:15:00+00:00", "url": "https://github.com/o/r/pull/7", "version": 1}"#;
            let (platforms, changes) = bound.map_or_else(Default::default, |id| {
                (
                    format!(r#""sysdig": {{"lab": {}}}"#, entry(id)),
                    format!(r#""sysdig": {{"lab": [{change}]}}"#),
                )
            });
            let text = format!(
                r#"{{"object_uuid": "{uuid}", "platforms": {{{platforms}}}, "changes": {{{changes}}}, "duplicates": {{"sysdig": {{"lab": [{}]}}}}, "displaced": {{"sysdig": {{"lab": [{}]}}}}, "schema": "inflight.deployment::1.0"}}"#,
                duplicates.join(", "),
                entry(displaced)
            );
            std::fs::write(records.join(format!("{uuid}.json")), text).unwrap();
        };
        record(ONE, None, &["43", "44"], "45");
        record(TWO, None, &["44", "46"], "47");
        let others = |bound: &Bound, uuid: &str| -> Vec<String> {
            let mut ids: Vec<String> = bound.retired_elsewhere(uuid).collect();
            ids.dedup();
            ids
        };
        let bound = bound_on(ws.path(), "sysdig", "lab", (false, false));
        assert_eq!(bound.unknown, None);
        assert_eq!(bound.retiring_ids(), ["43", "44", "45", "46", "47"]);
        assert_eq!(others(&bound, ONE), ["44", "45", "46", "47"]);
        assert_eq!(others(&bound, TWO), ["43", "44", "45", "47"]);
        assert_eq!(bound.own_displaced(ONE), []);
        // A run that writes the shard, or the record (#4785), takes its own
        // displaced rule too, by its name whatever its marker.
        for (staging, persists) in [(false, true), (true, false)] {
            let bound = bound_on(ws.path(), "sysdig", "lab", (staging, persists));
            assert_eq!(bound.retiring_ids(), ["43", "44", "45", "46", "47"]);
            assert_eq!(others(&bound, ONE), ["44", "46", "47"]);
            assert_eq!(others(&bound, TWO), ["43", "44", "45"]);
            let displaced =
                |id: &str| vec![(id.to_owned(), super::Recorded::new(format!("N{id}"), []))];
            assert_eq!(bound.own_displaced(ONE), displaced("45"));
            assert_eq!(bound.own_displaced(TWO), displaced("47"));
            assert_eq!(bound.own_tunings(ONE, false), []);
        }
        record(ONE, Some("48"), &["43", "44"], "45");
        let bound = bound_on(ws.path(), "sysdig", "lab", (false, false));
        assert_eq!(others(&bound, ONE), ["44", "45", "46", "47"]);
        assert_eq!(bound.own_tunings(ONE, false), []);
        // 43 and the bound rule of one name: two runs created it at once.
        let path = records.join(format!("{ONE}.json"));
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::write(&path, text.replace("N48", "N43")).unwrap();
        for staging in [true, false] {
            let bound = bound_on(ws.path(), "sysdig", "lab", (staging, false));
            let mut left = bound.retiring_ids();
            // The displaced one, which has another name, is still taken back.
            left.retain(|id| !staging || *id != "45");
            assert_eq!(others(&bound, ONE), left);
        }
        // Listed as tunings, they are named: by their own rule's record only.
        std::fs::write(
            &path,
            text.replace(r#""N44", "#, r#""N44", "tuning": true, "#)
                .replace(r#""N45", "#, r#""N45", "tuning": true, "#),
        )
        .unwrap();
        let bound = bound_on(ws.path(), "sysdig", "lab", (false, false));
        let own = vec![("44".to_owned(), "N44".to_owned())];
        assert_eq!(bound.own_tunings(ONE, false), own);
        assert_eq!(bound.own_tunings(TWO, false), []);
        let bound = bound_on(ws.path(), "sysdig", "lab", (false, true));
        let own = [own, vec![("45".to_owned(), "N45".to_owned())]].concat();
        let mut listed = bound.own_tunings(ONE, false);
        listed.sort();
        assert_eq!(listed, own);
        assert_eq!(bound.own_displaced(ONE), []);
        // Once a shard binds 44, which stays listed for the fold, it is that
        // rule's: named for every rule's tuning of its name, taken by none.
        assert_eq!(bound.tunings, Vec::<String>::new());
        let shards = ws.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&shards).unwrap();
        std::fs::write(
            shards.join(format!("{ONE}.json")),
            format!(
                r#"{{"object_uuid": "{ONE}", "platforms": {{"sysdig": {{"lab": {{"id": "44", "name": "N44", "policies": [], "tuning": true}}}}}}, "schema": "deployment.state::1.0"}}"#
            ),
        )
        .unwrap();
        for staging in [true, false] {
            let bound = bound_on(ws.path(), "sysdig", "lab", (staging, false));
            assert_eq!(bound.unknown, None);
            assert_eq!(bound.retiring_ids(), ["43", "45", "46", "47"]);
            assert_eq!(bound.tunings, ["44"]);
            let own = [("45".to_owned(), "N45".to_owned())];
            let taken = if staging { &own[..] } else { &[] };
            assert_eq!(bound.own_tunings(ONE, false), taken);
        }
    }

    fn asked(operation: Operation) -> DeployRequest {
        DeployRequest::new("r-1", operation, Vec::new())
    }

    fn answered(operation: Operation) -> DeployOutcome {
        DeployOutcome::new(Some("r-1".into()), operation)
    }

    /// The operation asked for is what state follows, unless a deployer that
    /// adopts answered another on purpose.
    #[test]
    fn only_an_adoption_or_a_recreate_keeps_the_operation_answered() {
        let echo = |adopts, request: &DeployRequest, done| echoed(adopts, request, done).operation;
        // Not adopting: always the operation asked for.
        assert_eq!(
            echo(
                false,
                &asked(Operation::Update),
                answered(Operation::Create)
            ),
            Operation::Update
        );
        // Adopting, a plain answer: still the operation asked for.
        assert_eq!(
            echo(
                true,
                &asked(Operation::Disable),
                answered(Operation::Update)
            ),
            Operation::Disable
        );
        assert_eq!(
            echo(true, &asked(Operation::Create), answered(Operation::Update)),
            Operation::Create
        );
        // An adoption request.
        assert_eq!(
            echo(
                true,
                &asked(Operation::Create).adopting(),
                answered(Operation::Update)
            ),
            Operation::Update
        );
        // An adopted rule (row 3b).
        let mut adopted = answered(Operation::Update);
        adopted.events = vec![DeployEvent::new("acme_rule_adopted")];
        assert_eq!(
            echo(true, &asked(Operation::Disable), adopted),
            Operation::Update
        );
        // An update created again.
        assert_eq!(
            echo(true, &asked(Operation::Update), answered(Operation::Create)),
            Operation::Create
        );
    }
}
