//! A tenant's rules, driven by the library (#2514): the command line's side
//! of [`TenantHost`]. The library owns the loop, the send's settling and the
//! state written for each rule; this file is how the command line builds a
//! rule's request (compile, warnings), waits on the wire with Ctrl-C watched,
//! and renders how the rule ended.

use opentide_connectors::connector::Deployer;
use opentide_connectors::connector::{DeployError, DeployFailure, DeployOutcome, DeployRequest};
use opentide_connectors::deploy::driver::{
    Driven, Flow, Prepare, Prepared, TenantHost, drive_tenant_at_once,
};
use opentide_connectors::deploy::outcome::{IdKind, Keeps, keeps};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::OsFs;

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
fn keeps_of(platform: &str) -> Keeps {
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
    bound: Vec<(String, String)>,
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
        let request = if self.adopts {
            let elsewhere = self
                .bound
                .iter()
                .filter(|(bound, _)| bound != uuid)
                .map(|(_, id)| id.clone())
                .collect();
            out.request.marked(uuid.clone(), elsewhere)
        } else {
            out.request
        };
        Ok(Prepare::Send(Box::new(Prepared {
            request,
            stored: out.stored,
            keeps: keeps_of(self.platform),
            refusal: out
                .refusal
                .map(|refusal| DeployFailure::new(refusal.code, refusal.message)),
            absent_on_not_found: out.absent_on_not_found,
            uuid: rule.rule().uuid.clone(),
            platform: self.platform.to_owned(),
            tenant: self.tenant.to_owned(),
        })))
    }

    fn send(&mut self, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
        let context = self.sender.context(self.connection);
        let deployer = self.deployer;
        let call_fails_tenant = self.call_fails_tenant;
        let adopts = self.adopts;
        self.sender
            .block(async { Ok(deployer.deploy(context, request).await) })
            // State follows the operation asked for: a plugin sets the one it
            // answers with, and may set another. A built-in deployer echoes it,
            // but on a platform that adopts, where a create can update the
            // rule it found and an update can create the one gone (#4228): a
            // plugin never adopts.
            .map(|answer| {
                answer.map(|mut done| {
                    if !adopts {
                        done.operation = request.operation;
                    }
                    done
                })
            })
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
                .map(|(answer, request)| {
                    answer.map(|mut done| {
                        if !adopts {
                            done.operation = request.operation;
                        }
                        done
                    })
                })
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

    fn ended(&mut self, rule: &R, driven: Driven) -> Result<Flow, Raised> {
        let Some(Pending::Sent(result, refusal, names_rule, verb)) = self.pending.pop_front()
        else {
            return Ok(Flow::Continue);
        };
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
        let adopts = self.adopts_by_marker(platform);
        let bound = if adopts {
            bound_on(&root, platform, tenant)
        } else {
            Vec::new()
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
        };
        drive_tenant_at_once(rules, &mut run, &OsFs, &root, width)
    }
}

/// The ids the shards under *root* bind on *platform*'s *tenant*, each with
/// its rule's UUID, read once for the tenant: a shard that cannot be used
/// binds none.
fn bound_on(root: &std::path::Path, platform: &str, tenant: &str) -> Vec<(String, String)> {
    use opentide_workspace::state::shard::tenant_key;
    let tenant = tenant_key(tenant);
    let mut bound: Vec<(String, String)> = opentide_workspace::state::bindings(&OsFs, root)
        .into_iter()
        .flat_map(|(uuid, bindings)| {
            bindings
                .into_iter()
                .filter(|binding| {
                    binding.platform == platform && tenant_key(&binding.tenant) == tenant
                })
                .map(move |binding| (uuid.clone(), binding.rule_id))
        })
        .collect();
    bound.sort();
    bound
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
