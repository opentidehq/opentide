//! What a deploy of one rule came to (#2514): the one model every platform's
//! sender reads, in place of a `match` on the `Result` of
//! [`Deployer::deploy`](crate::connector::Deployer::deploy) each repeats.
//!
//! [`settle`] sorts the result into a [`RuleOutcome`]: the rule deployed (what
//! was applied, and the change that makes to deployment state), the tenant's
//! refusal to recreate it, the rule failed (with the change a partial deploy
//! left), the tenant failed, or the run was interrupted. The caller renders
//! the outcome (log lines, result row, exit code) and applies its
//! [`StateChange`]; it reads nothing else of the result.
//!
//! These types are internal to the command line and the tenant driver: they
//! are not re-exported through `opentide`, so they carry no stability
//! promise, and they are exhaustive on purpose (a sender that matches one
//! fails to build when a variant is added instead of dropping it).
//!
//! # Rendering rules the model fixes
//!
//! - A rule failure is one row: its [`failures`] (the first, then the
//!   rule's further ones), each as a code-prefixed text.
//! - An interrupt stops the run. Where a platform's sender renders it as its
//!   tenant failure today (Graylog's `*_tenant_deployment_failed`) and where as
//!   `interrupted` (Elastic) differs; unifying them is a snapshot-reviewed
//!   change of its own (#2514).
//! - A [`DeployError`] of `Rule` scope that carries a cancelled connector
//!   error is a rule failure, as the scope wins (`settle` checks it first).

use opentide_schema::platforms::PlatformId;

use crate::connector::{DeployError, DeployFailure, DeployOutcome, DeployScope, Operation};

/// The id a platform gives a rule, in the type deployment state keeps it in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RemoteId {
    /// A text (a UUID, a Graylog definition id, an Exabeam rule id).
    Text(String),
    /// A number (a SentinelOne rule id, a Sysdig rule id).
    Int(i64),
}

/// The type of the id a platform's deployment state keeps for a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdKind {
    /// Nothing: the platform addresses a rule by its UUID (Sentinel,
    /// Defender, Splunk, Carbon Black Cloud, HarfangLab) or by its own id
    /// without recording one (Elastic).
    Nothing,
    /// The id as text.
    Text,
    /// The id as a number; one that is not a number is the sender's error.
    Number,
    /// The id as a number when it is one, otherwise as text (Sysdig).
    NumberOrText,
}

/// What a platform's deployment state keeps for a rule, and what an answer
/// without an id means there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Keeps {
    /// The type of the id, or nothing.
    pub id: IdKind,
    /// A deploy that is not a create and answers without an id says the rule
    /// is gone from the tenant (a Graylog definition lost, a Sysdig rule
    /// deleted under it): forget its id. Where it is `false`, such an answer
    /// leaves the state as it is (CrowdStrike, SentinelOne, platform plugins).
    pub gone_without_id: bool,
}

/// What the deployment state of *platform* keeps: the one table, so a sender
/// cannot record an id for a platform that keeps none, or in another type.
#[must_use]
pub const fn keeps(platform: PlatformId) -> Keeps {
    let (id, gone_without_id) = match platform {
        PlatformId::Sentinel
        | PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::CarbonBlackCloud
        | PlatformId::Harfanglab
        | PlatformId::Elastic => (IdKind::Nothing, false),
        PlatformId::Graylog
        | PlatformId::Bitdefender
        | PlatformId::GoogleSecops
        | PlatformId::Exabeam
        | PlatformId::Datadog => (IdKind::Text, true),
        PlatformId::Crowdstrike => (IdKind::Text, false),
        PlatformId::SentinelOne => (IdKind::Number, false),
        PlatformId::Sysdig => (IdKind::NumberOrText, true),
    };
    Keeps {
        id,
        gone_without_id,
    }
}

/// What a deploy does to the id deployment state holds for the rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StateChange {
    /// The platform keeps no ids, or the deploy leaves the state as it is.
    None,
    /// The rule is gone from the tenant: forget its id.
    Forget,
    /// The tenant gave the rule an id the state does not hold (a create, or a
    /// rule it created again): record it.
    Record(RemoteId),
    /// Nothing to change: the id the state holds still names the rule.
    Keep,
    /// A create answered without a usable id (none, or blank): the rule
    /// cannot be updated or deleted later. The sender's error, in its words.
    NoId,
    /// A create answered an id that is not a number, for a platform that keeps
    /// numbers.
    NotANumber(String),
}

/// What a deploy applied to the rule, as data (not parsed back from event
/// names).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Applied {
    /// The tenant did not have the rule; it does.
    Created,
    /// The tenant had the rule; it holds the new one.
    Updated,
    /// The tenant already held the rule as requested: nothing was written.
    Unchanged,
    /// The rule is disabled on the tenant.
    Disabled,
    /// The rule is deleted from the tenant.
    Deleted,
}

impl Applied {
    /// What *done* applied. A platform's `upsert` (Elastic, Sentinel,
    /// Defender: the plan does not know whether the tenant has the rule) is an
    /// update by its operation and reads as what the tenant did, from the
    /// event the deploy raised ([`created_or_updated`]): the hint the sender
    /// shows as the row's action.
    #[must_use]
    pub fn of(done: &DeployOutcome) -> Self {
        if done.unchanged() {
            return Self::Unchanged;
        }
        match done.operation {
            Operation::Create => Self::Created,
            Operation::Disable => Self::Disabled,
            Operation::Delete => Self::Deleted,
            Operation::Update => created_or_updated(done).unwrap_or(Self::Updated),
        }
    }
}

/// What an `upsert` did, from its events: a create after the tenant did not
/// have the rule (Kibana's `elastic_rule_created`, ARM's, Graph's), or an
/// update (a replace, or a rule created again); `None` when it raised none.
pub fn created_or_updated(done: &DeployOutcome) -> Option<Applied> {
    use crate::{microsoft_defender, sentinel};
    done.events
        .iter()
        .find_map(|event| match event.name.as_str() {
            "elastic_rule_created" => Some(Applied::Created),
            "elastic_rule_updated" | "elastic_rule_recreated" => Some(Applied::Updated),
            sentinel::RULE_CREATED | microsoft_defender::RULE_CREATED => Some(Applied::Created),
            sentinel::RULE_UPDATED | microsoft_defender::RULE_UPDATED => Some(Applied::Updated),
            _ => None,
        })
}

/// What a sender knows of a rule before it deploys it, and settles with.
#[derive(Clone, Copy, Debug)]
pub struct Plan<'a> {
    /// The id the state held for the rule.
    pub stored: Option<&'a str>,
    /// What the platform's state keeps ([`keeps`]).
    pub keeps: Keeps,
    /// The refusal the request carries (`refusing_recreate`): a failure of
    /// this code is [`RuleOutcome::Refused`].
    pub refusal: Option<&'a DeployFailure>,
    /// A deletion the tenant answered `404` to is [`RuleOutcome::Absent`], not
    /// a failure (Defender: a rule deployed under the bare uuid by an earlier
    /// opentide may still run there, #1886).
    pub absent_on_not_found: bool,
}

impl StateChange {
    /// The change *done* makes under *plan*: a delete forgets; with an id
    /// other than the stored one the id is recorded in the type the platform
    /// keeps; a create without a usable id is [`StateChange::NoId`]; any
    /// other deploy without one leaves the state as it is.
    #[must_use]
    pub fn of(done: &DeployOutcome, plan: &Plan<'_>) -> Self {
        if plan.keeps.id == IdKind::Nothing {
            return Self::None;
        }
        if done.operation == Operation::Delete {
            return Self::Forget;
        }
        let Some(id) = done.remote_id.as_deref().filter(|id| !id.trim().is_empty()) else {
            return match done.operation {
                Operation::Create => Self::NoId,
                _ if plan.keeps.gone_without_id => Self::Forget,
                _ => Self::Keep,
            };
        };
        if Some(id) == plan.stored {
            return Self::Keep;
        }
        Self::recorded(id, plan)
    }

    /// The change a deploy that *failed* leaves, from what it did before
    /// ([`DeployError::partial`]): an id the tenant gave the rule is recorded
    /// (a Sysdig rule created, then refused its runtime policies); a rule to
    /// retire that the tenant had lost is forgotten (Google SecOps's
    /// `RULE_MISSING` warning, raised before the failure that followed it); a
    /// partial without either says nothing about the rule, so the state stays
    /// as it is.
    #[must_use]
    pub fn of_partial(partial: &DeployOutcome, plan: &Plan<'_>) -> Self {
        if plan.keeps.id != IdKind::Nothing
            && partial
                .warnings
                .iter()
                .any(|warning| warning.code == crate::google_secops::deploy::RULE_MISSING)
        {
            return Self::Forget;
        }
        match partial
            .remote_id
            .as_deref()
            .filter(|id| !id.trim().is_empty())
        {
            Some(id) if plan.keeps.id != IdKind::Nothing && Some(id) != plan.stored => {
                Self::recorded(id, plan)
            }
            _ => Self::None,
        }
    }

    fn recorded(id: &str, plan: &Plan<'_>) -> Self {
        match (plan.keeps.id, id.parse::<i64>()) {
            (IdKind::Number, Err(_)) => Self::NotANumber(id.to_owned()),
            (IdKind::Number | IdKind::NumberOrText, Ok(number)) => {
                Self::Record(RemoteId::Int(number))
            }
            _ => Self::Record(RemoteId::Text(id.to_owned())),
        }
    }
}

/// How one rule's deploy ended.
#[derive(Debug)]
pub enum RuleOutcome {
    /// The tenant took the rule.
    Done {
        /// What the deploy did, with its warnings and events.
        done: DeployOutcome,
        /// What it applied.
        applied: Applied,
        /// The change to the id the state holds.
        state: StateChange,
    },
    /// The tenant refused to recreate the rule ([`Plan::refusal`]): the rule
    /// fails with the refusal's code, whatever else the deploy raised.
    Refused {
        /// The failure, the refusal's code first.
        error: DeployError,
        /// The change a partial deploy left.
        state: StateChange,
    },
    /// The rule failed; the tenant's other rules can still deploy.
    RuleFailed {
        /// The failure and the rule's further ones ([`failures`]).
        error: DeployError,
        /// The change a partial deploy left ([`StateChange::None`] or
        /// [`StateChange::Keep`] when it did nothing the state holds).
        state: StateChange,
    },
    /// A deletion found no rule on the tenant ([`Plan::absent_on_not_found`]):
    /// nothing was deleted, and nothing failed.
    Absent(DeployError),
    /// The tenant cannot take any rule: its other rules are not attempted.
    TenantFailed(DeployError),
    /// The run was interrupted (Ctrl-C, a cancelled MCP call).
    Interrupted(DeployError),
}

impl RuleOutcome {
    /// The change this outcome makes to deployment state.
    #[must_use]
    pub const fn state(&self) -> &StateChange {
        const NONE: StateChange = StateChange::None;
        match self {
            Self::Done { state, .. }
            | Self::Refused { state, .. }
            | Self::RuleFailed { state, .. } => state,
            Self::Absent(_) | Self::TenantFailed(_) | Self::Interrupted(_) => &NONE,
        }
    }
}

/// A rule's failures in order: the first, then its further ones.
pub fn failures(error: &DeployError) -> impl Iterator<Item = &DeployFailure> {
    std::iter::once(&error.failure).chain(&error.more)
}

/// Sorts a deploy's result into its [`RuleOutcome`] under *plan*.
#[must_use]
pub fn settle(deployed: Result<DeployOutcome, DeployError>, plan: &Plan<'_>) -> RuleOutcome {
    match deployed {
        Err(error) if plan.absent_on_not_found && error.failure.status == Some(404) => {
            RuleOutcome::Absent(error)
        }
        Ok(done) => RuleOutcome::Done {
            applied: Applied::of(&done),
            state: StateChange::of(&done, plan),
            done,
        },
        Err(error) if error.scope == DeployScope::Rule => {
            let state = error
                .partial
                .as_deref()
                .map_or(StateChange::None, |partial| {
                    StateChange::of_partial(partial, plan)
                });
            if plan
                .refusal
                .is_some_and(|refusal| refusal.code == error.failure.code)
            {
                RuleOutcome::Refused { error, state }
            } else {
                RuleOutcome::RuleFailed { error, state }
            }
        }
        Err(error) if error.is_interrupted() => RuleOutcome::Interrupted(error),
        Err(error) => RuleOutcome::TenantFailed(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ConnectorError;

    fn done(id: Option<&str>, operation: Operation) -> DeployOutcome {
        DeployOutcome::new(id.map(str::to_owned), operation)
    }

    fn kept(id: IdKind) -> Keeps {
        Keeps {
            id,
            gone_without_id: false,
        }
    }

    fn plan(stored: Option<&str>, keeps: Keeps) -> Plan<'_> {
        Plan {
            stored,
            keeps,
            refusal: None,
            absent_on_not_found: false,
        }
    }

    fn change(id: Option<&str>, operation: Operation, stored: Option<&str>) -> StateChange {
        StateChange::of(&done(id, operation), &plan(stored, kept(IdKind::Text)))
    }

    #[test]
    fn a_delete_forgets_a_new_id_records_and_the_same_id_keeps() {
        assert_eq!(
            change(None, Operation::Delete, Some("a")),
            StateChange::Forget
        );
        // A delete forgets with no stored id too.
        assert_eq!(change(None, Operation::Delete, None), StateChange::Forget);
        assert_eq!(
            change(Some("b"), Operation::Create, None),
            StateChange::Record(RemoteId::Text("b".into()))
        );
        // A rule the tenant created again under a new id.
        assert_eq!(
            change(Some("b"), Operation::Update, Some("a")),
            StateChange::Record(RemoteId::Text("b".into()))
        );
        assert_eq!(
            change(Some("a"), Operation::Update, Some("a")),
            StateChange::Keep
        );
        assert_eq!(
            change(Some("a"), Operation::Disable, Some("a")),
            StateChange::Keep
        );
    }

    #[test]
    fn an_answer_without_an_id_is_an_error_for_a_create_and_no_change_otherwise() {
        assert_eq!(change(None, Operation::Create, None), StateChange::NoId);
        assert_eq!(
            change(Some("  "), Operation::Create, None),
            StateChange::NoId
        );
        assert_eq!(
            change(None, Operation::Update, Some("a")),
            StateChange::Keep
        );
        assert_eq!(
            change(Some(""), Operation::Disable, Some("a")),
            StateChange::Keep
        );
    }

    #[test]
    fn an_answer_without_an_id_forgets_where_the_platform_says_the_rule_is_gone() {
        let gone = Keeps {
            id: IdKind::Text,
            gone_without_id: true,
        };
        let of =
            |keeps, operation| StateChange::of(&done(None, operation), &plan(Some("a"), keeps));
        assert_eq!(of(gone, Operation::Disable), StateChange::Forget);
        assert_eq!(of(gone, Operation::Update), StateChange::Forget);
        assert_eq!(of(kept(IdKind::Text), Operation::Update), StateChange::Keep);
        // A create without an id is the sender's error either way.
        assert_eq!(of(gone, Operation::Create), StateChange::NoId);
    }

    #[test]
    fn the_id_is_recorded_in_the_type_the_platform_keeps() {
        let of = |id, keeps| {
            StateChange::of(&done(Some(id), Operation::Create), &plan(None, kept(keeps)))
        };
        assert_eq!(
            of("7", IdKind::Number),
            StateChange::Record(RemoteId::Int(7))
        );
        assert_eq!(of("x", IdKind::Number), StateChange::NotANumber("x".into()));
        assert_eq!(
            of("7", IdKind::NumberOrText),
            StateChange::Record(RemoteId::Int(7))
        );
        assert_eq!(
            of("x", IdKind::NumberOrText),
            StateChange::Record(RemoteId::Text("x".into()))
        );
        assert_eq!(
            of("7", IdKind::Text),
            StateChange::Record(RemoteId::Text("7".into()))
        );
        // A platform that keeps nothing changes nothing, whatever it answers.
        assert_eq!(of("7", IdKind::Nothing), StateChange::None);
        assert_eq!(
            StateChange::of(
                &done(None, Operation::Delete),
                &plan(Some("a"), kept(IdKind::Nothing))
            ),
            StateChange::None
        );
    }

    #[test]
    fn the_platforms_that_address_a_rule_by_uuid_keep_no_id() {
        assert_eq!(keeps(PlatformId::Sentinel).id, IdKind::Nothing);
        assert_eq!(keeps(PlatformId::SentinelOne).id, IdKind::Number);
        assert_eq!(keeps(PlatformId::Sysdig).id, IdKind::NumberOrText);
        assert_eq!(keeps(PlatformId::Graylog).id, IdKind::Text);
    }

    #[test]
    fn what_was_applied_comes_from_the_operation_and_the_unchanged_event() {
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Create)),
            Applied::Created
        );
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Update)),
            Applied::Updated
        );
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Disable)),
            Applied::Disabled
        );
        assert_eq!(
            Applied::of(&done(None, Operation::Delete)),
            Applied::Deleted
        );
        let unchanged = done(Some("1"), Operation::Update).with_events(vec![
            crate::connector::DeployEvent::new(crate::connector::RULE_UNCHANGED),
        ]);
        assert_eq!(Applied::of(&unchanged), Applied::Unchanged);
    }

    #[test]
    fn a_result_is_sorted_by_what_the_failure_stops() {
        let text = plan(None, kept(IdKind::Text));
        assert!(matches!(
            settle(Ok(done(Some("1"), Operation::Create)), &text),
            RuleOutcome::Done {
                applied: Applied::Created,
                state: StateChange::Record(_),
                ..
            }
        ));
        let rule = settle(Err(DeployError::rule(DeployFailure::new("c", "m"))), &text);
        assert!(matches!(
            rule,
            RuleOutcome::RuleFailed {
                state: StateChange::None,
                ..
            }
        ));
        let tenant = settle(
            Err(DeployError::tenant(DeployFailure::new("c", "m"))),
            &text,
        );
        assert!(matches!(tenant, RuleOutcome::TenantFailed(_)));
    }

    #[test]
    fn a_failure_without_an_id_leaves_the_state_alone() {
        let mut error = DeployError::rule(DeployFailure::new("c", "m"));
        error.partial = Some(Box::new(done(None, Operation::Update)));
        let gone = Keeps {
            id: IdKind::Text,
            gone_without_id: true,
        };
        let outcome = settle(Err(error), &plan(Some("a"), gone));
        assert!(matches!(
            outcome,
            RuleOutcome::RuleFailed {
                state: StateChange::None,
                ..
            }
        ));
    }

    #[test]
    fn a_rule_to_retire_that_the_tenant_lost_is_forgotten_though_the_deploy_failed() {
        // Google SecOps: the recorded rule is gone, then the archive failed.
        let mut error = DeployError::rule(DeployFailure::new("c", "m"));
        error.partial = Some(Box::new(done(None, Operation::Delete).with_warnings(vec![
            crate::connector::DeployWarning::new(
                crate::google_secops::deploy::RULE_MISSING,
                "gone",
            ),
        ])));
        let outcome = settle(Err(error), &plan(Some("a"), kept(IdKind::Text)));
        assert!(matches!(
            outcome,
            RuleOutcome::RuleFailed {
                state: StateChange::Forget,
                ..
            }
        ));
    }

    #[test]
    fn a_rule_that_failed_after_the_tenant_gave_it_an_id_keeps_the_id() {
        // Sysdig: created, then refused its runtime policies.
        let mut error = DeployError::rule(DeployFailure::new("policies_refused", "m"));
        error.partial = Some(Box::new(done(Some("12"), Operation::Create)));
        let outcome = settle(Err(error), &plan(None, kept(IdKind::NumberOrText)));
        assert!(matches!(
            outcome,
            RuleOutcome::RuleFailed {
                state: StateChange::Record(RemoteId::Int(12)),
                ..
            }
        ));
    }

    #[test]
    fn the_refusal_to_recreate_is_a_refusal_when_the_failure_has_its_code() {
        let refusal = DeployFailure::new("refused", "no");
        let plan = Plan {
            stored: Some("a"),
            keeps: kept(IdKind::Text),
            refusal: Some(&refusal),
            absent_on_not_found: false,
        };
        let refused = settle(
            Err(DeployError::rule(DeployFailure::new("refused", "no"))),
            &plan,
        );
        assert!(matches!(refused, RuleOutcome::Refused { .. }));
        let other = settle(
            Err(DeployError::rule(DeployFailure::new("other", "x"))),
            &plan,
        );
        assert!(matches!(other, RuleOutcome::RuleFailed { .. }));
    }

    #[test]
    fn a_cancelled_deploy_is_an_interrupt_unless_the_failure_is_the_rules() {
        let text = plan(None, kept(IdKind::Text));
        let cancelled = DeployError::from(ConnectorError::Cancelled);
        assert!(matches!(
            settle(Err(cancelled), &text),
            RuleOutcome::Interrupted(_)
        ));
        // The scope wins: a rule's failure that carries a cancelled error is
        // the rule's.
        let mut rule = DeployError::rule(DeployFailure::new("c", "m"));
        rule.connector = Some(Box::new(ConnectorError::Cancelled));
        assert!(matches!(
            settle(Err(rule), &text),
            RuleOutcome::RuleFailed { .. }
        ));
    }

    #[test]
    fn a_delete_answered_not_found_is_absent_only_where_the_plan_says_so() {
        let mut plan = plan(Some("a"), kept(IdKind::Nothing));
        let missing = || {
            let mut failure = DeployFailure::new("c", "m");
            failure.status = Some(404);
            Err(DeployError::rule(failure))
        };
        assert!(matches!(
            settle(missing(), &plan),
            RuleOutcome::RuleFailed { .. }
        ));
        plan.absent_on_not_found = true;
        assert!(matches!(settle(missing(), &plan), RuleOutcome::Absent(_)));
    }

    #[test]
    fn an_upsert_reads_as_what_the_tenant_did() {
        let event = |name: &str| {
            done(None, Operation::Update)
                .with_events(vec![crate::connector::DeployEvent::new(name)])
        };
        assert_eq!(
            Applied::of(&event("elastic_rule_created")),
            Applied::Created
        );
        assert_eq!(
            Applied::of(&event("elastic_rule_recreated")),
            Applied::Updated
        );
        assert_eq!(
            Applied::of(&event(crate::sentinel::RULE_CREATED)),
            Applied::Created
        );
        assert_eq!(Applied::of(&event("other")), Applied::Updated);
    }

    #[test]
    fn a_rules_failures_are_the_first_then_the_further_ones() {
        let error = DeployError::rule(DeployFailure::new("a", "1"))
            .with_more(vec![DeployFailure::new("b", "2")]);
        let codes: Vec<&str> = failures(&error).map(|failure| failure.code).collect();
        assert_eq!(codes, ["a", "b"]);
    }
}
