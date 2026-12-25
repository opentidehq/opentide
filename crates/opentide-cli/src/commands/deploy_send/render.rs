//! The one rendering of a rule's [`RuleOutcome`] (#2514): the log lines, the
//! result row and the state change of every platform that deploys through
//! [`settle`](opentide_connectors::deploy::outcome::settle).
//!
//! A sender builds the request, deploys, settles the result and hands the
//! outcome to [`Sender::finish_rule`], which reads nothing else of it. What
//! differs between platforms (a warning said but not raised, the event a
//! failure is logged under, the code a tenant failure carries) is data in
//! [`rendering`], not a copy of the rendering.

use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{
    DeployError, DeployOutcome, DeployScope, DeployWarning, Operation,
};
use opentide_connectors::deploy::driver::Driven;
use opentide_connectors::deploy::outcome::{
    Applied, RuleOutcome, Unwritten, created_or_updated, unwritten,
};
use opentide_connectors::tenant_codes;
use opentide_schema::platforms::PlatformId;

use super::{
    Connection, DeployLog, Raised, RuleResult, Sender, Stops, TenantCause, UNCHANGED,
    coded_failure, coded_rule_text, coded_text, raised, scoped,
};
use crate::commands::deploy_state::StateError;

/// How a platform's outcomes read: the differences its snapshots and logs
/// keep.
#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent switches of how one platform's outcome reads"
)]
pub(super) struct Rendering {
    /// A warning the deploy only said (`raised` is `false`) does not make the
    /// run `warned`.
    pub said_is_not_warned: bool,
    /// Warnings logged elsewhere, not with the deploy's.
    pub quiet_warnings: &'static [&'static str],
    /// How a warning's line reads.
    pub warning: WarningLine,
    /// The warnings whose line names the rule.
    pub named_warnings: &'static [&'static str],
    /// Whether the deploy's events are logged as they come.
    pub log_events: bool,
    /// The events logged as they come where [`Self::log_events`] is off.
    pub logged_events: &'static [&'static str],
    /// The warnings that say a deploy found nothing to do: the row is
    /// skipped, with this reason (Defender's `microsoft_defender_rule_absent`).
    pub skips: &'static [(&'static str, &'static str)],
    /// The warnings whose text the row lists as `removed` (Splunk's renamed
    /// searches, #1657).
    pub lists_removed: &'static [&'static str],
    /// Why a deletion that found no rule is skipped ([`RuleOutcome::Absent`]).
    pub absent: fn(&opentide_compile::Rule) -> String,
    /// Whether a rule failure is logged (the by-uuid platforms report it in
    /// the row alone).
    pub log_failure: bool,
    /// How a rule failure with an event of its own is logged (Elastic's
    /// `FAILURE_EVENTS`).
    pub failure_style: FailureStyle,
    /// The event a rule failure is logged under, where it is not the
    /// failure's code.
    pub failure_event: Option<&'static str>,
    /// Where a refused re-creation is logged as the request it stopped
    /// (Graylog), under this code, and read as its own message; otherwise it
    /// is the state's refusal, reported as one (`report_failure`).
    pub refusal_is_request_failure: Option<&'static str>,
    /// How the row's error reads a rule failure.
    pub row: RowText,
    /// The code a tenant failure carries, from the failure; `None`: none.
    pub tenant_code: fn(&DeployError) -> Option<&'static str>,
    /// How a tenant failure reads.
    pub tenant_text: TenantText,
    /// The platform's own reading of a failure, as the exception that stops
    /// the rule or its tenant (SentinelOne, CrowdStrike, plugins): it
    /// replaces the row texts above, and may log what the platform logs.
    pub raiser: Option<fn(DeployError, &At<'_>) -> Raised>,
    /// The product's name, as a rule's error names it.
    pub product: &'static str,
    /// A create that answered no usable id: the rule's error.
    pub no_id: fn(&At<'_>) -> String,
    /// Whether a tenant failure is logged as `<platform>_tenant_deployment_failed`
    /// (otherwise as `tenant_deployment_failed`, naming the platform).
    pub tenant_event_per_platform: bool,
}

/// How a warning's line reads.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum WarningLine {
    /// `uuid`, `tenant`, the `detail` (and the rule's `name` where the table
    /// says).
    Rule,
    /// [`WarningLine::Rule`] with the warning's `code` as a field too.
    RuleWithCode,
    /// The Elasticsearch checks' warnings only, as `rule_id`, `rule` and
    /// `warning`.
    ElasticChecks,
    /// The message as `detail`, no rule.
    Detail,
    /// The message as `name` (the saved search Splunk deleted); a warning
    /// that raises the run's reads as [`WarningLine::Rule`].
    Name,
    /// The message as `report` (Carbon Black Cloud's); a warning that raises
    /// the run's reads as [`WarningLine::Rule`].
    Report,
    /// Not logged here (the request's own warnings were).
    Silent,
}

/// How a rule failure with an event of its own is logged.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FailureStyle {
    /// One line under the failure's code (or the table's event) with the
    /// fields it carries.
    Generic,
    /// Elastic's: the events of `FAILURE_EVENTS` with their own fields and the
    /// row's `code: HTTP status: message`; any other failure reads as its
    /// message.
    Elastic,
}

/// How a tenant failure reads, in its log line and its row.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TenantText {
    /// The connector's own text in both.
    Connector,
    /// The row's error leads with the failure's code, as a rule's does (#1909).
    Coded,
    /// The connector error as the run's exception describes it in the row
    /// (the tenant named), its plain text in the log; a failure the
    /// deployer made reads as its message.
    Described,
    /// As the by-uuid platforms always read it: the failure's code leading
    /// where it has one of its own ([`coded_failure`]).
    Raised,
}

/// How a rule failure reads in its row.
#[derive(Clone, Copy)]
pub(super) enum RowText {
    /// `code: message` always.
    Coded,
    /// `code: message`, but a failure a connector error made has no code of
    /// its own to show (#1909).
    CodedRule,
    /// The whole failure as the run's exception describes it, its code
    /// leading where it has one of its own ([`coded_failure`]): one row.
    Raised,
}

/// Why a planned update reads `create`: the tenant had lost the recorded
/// rule, and the deploy created it again (#3455).
pub(super) const RECREATED: &str = "recreated: missing on tenant";

/// Why a rule with no recorded id reads as an update (or a disable, or a
/// delete): one rule on the tenant carried its opentide marker, and the deploy
/// adopted it, its id recorded as a create's (#4228).
pub(super) const ADOPTED: &str = "adopted: found on tenant by its opentide marker";

/// The default: what Bitdefender's and Sysdig's senders did.
const BASE: Rendering = Rendering {
    said_is_not_warned: false,
    quiet_warnings: &[],
    warning: WarningLine::Rule,
    named_warnings: &[],
    log_events: true,
    logged_events: &[],
    skips: &[],
    lists_removed: &[],
    absent: |_| String::new(),
    log_failure: true,
    failure_style: FailureStyle::Generic,
    failure_event: None,
    refusal_is_request_failure: None,
    row: RowText::Coded,
    tenant_code: |_| None,
    tenant_text: TenantText::Connector,
    raiser: None,
    product: "",
    no_id: |at| format!("{} created the rule without an id to record", at.platform),
    tenant_event_per_platform: true,
};

/// The by-uuid platforms: their rule failures read in the row alone, their
/// tenant failures under the one `tenant_deployment_failed`, and the events
/// of a deploy are not logged.
const BY_UUID: Rendering = Rendering {
    warning: WarningLine::Silent,
    log_events: false,
    log_failure: false,
    row: RowText::Raised,
    tenant_text: TenantText::Raised,
    tenant_event_per_platform: false,
    ..BASE
};

/// The platforms whose failures the platform reads itself.
const STATE: Rendering = Rendering {
    log_failure: false,
    tenant_event_per_platform: false,
    ..BASE
};

/// A platform plugin's [`Rendering`]: its failures read as the plugin's
/// exceptions.
const PLUGIN: Rendering = Rendering {
    raiser: Some(plugin_raised_at),
    no_id: |at| {
        format!(
            "platform plugin {} created rule {} on tenant {} but returned no remote_id, so \
             deployment state cannot record it: the next deploy creates it again",
            at.platform,
            at.rule.uuid,
            at.tenant.trim()
        )
    },
    ..STATE
};

/// The [`Rendering`] of the platform named *name*: a built-in's, or a
/// plugin's.
pub(super) fn rendering_of(name: &str) -> Rendering {
    PlatformId::parse(name).map_or(PLUGIN, rendering)
}

/// One platform's [`Rendering`]: the one table of codes, field names and
/// warning rendering.
pub(super) const fn rendering(platform: PlatformId) -> Rendering {
    match platform {
        PlatformId::Graylog => Rendering {
            // The version's warning was given once for the tenant.
            quiet_warnings: &[opentide_connectors::graylog::VERSION_VULNERABLE],
            row: RowText::CodedRule,
            refusal_is_request_failure: Some(tenant_codes::GRAYLOG.request_failed),
            tenant_code: |error| {
                Some(match error.connector.as_deref() {
                    Some(opentide_connectors::ConnectorError::Authentication { .. }) => {
                        "graylog_tenant_unauthenticated"
                    }
                    _ => tenant_codes::GRAYLOG.unreachable,
                })
            },
            ..BASE
        },
        PlatformId::Datadog => Rendering {
            warning: WarningLine::RuleWithCode,
            tenant_code: |error| Some(error.failure.code),
            tenant_text: TenantText::Coded,
            ..BASE
        },
        PlatformId::Exabeam => Rendering {
            warning: WarningLine::RuleWithCode,
            named_warnings: &["exabeam_schedule_retained", "exabeam_rule_auto_disabled"],
            tenant_code: |error| Some(error.failure.code),
            tenant_text: TenantText::Coded,
            ..BASE
        },
        PlatformId::Bitdefender => Rendering {
            said_is_not_warned: true,
            ..BASE
        },
        PlatformId::Sysdig => Rendering {
            failure_event: Some("sysdig_request_failed"),
            ..BASE
        },
        PlatformId::GoogleSecops => Rendering {
            warning: WarningLine::RuleWithCode,
            tenant_code: |error| {
                // The connector put Google SecOps's code on the failure when
                // the error named one.
                [
                    opentide_connectors::google_secops::auth::CREDENTIALS_MISSING,
                    opentide_connectors::google_secops::auth::TENANT_UNAUTHORIZED,
                ]
                .into_iter()
                .find(|code| *code == error.failure.code)
                .or(Some(tenant_codes::GOOGLE_SECOPS.unreachable))
            },
            ..BASE
        },
        PlatformId::Elastic => Rendering {
            warning: WarningLine::ElasticChecks,
            log_events: false,
            failure_style: FailureStyle::Elastic,
            tenant_text: TenantText::Described,
            ..BASE
        },
        PlatformId::Sentinel => BY_UUID,
        // The Sigma rule a YARA rule left is a warning, or an event when another source
        // holds it (#4224); the request's own failures are the row's.
        PlatformId::Harfanglab => Rendering {
            warning: WarningLine::RuleWithCode,
            logged_events: &[opentide_connectors::harfanglab::RULE_LEFTOVER],
            ..BY_UUID
        },
        PlatformId::MicrosoftDefender => Rendering {
            warning: WarningLine::Detail,
            skips: &[(
                opentide_connectors::microsoft_defender::RULE_ABSENT,
                "not on the tenant: nothing to disable",
            )],
            absent: |rule| {
                format!(
                    "no rule {} on the tenant",
                    opentide_compile::microsoft_defender::rule_id_of(&rule.uuid)
                )
            },
            ..BY_UUID
        },
        PlatformId::Splunk => Rendering {
            warning: WarningLine::Name,
            lists_removed: &[opentide_connectors::splunk::RENAMED_DELETED],
            ..BY_UUID
        },
        PlatformId::CarbonBlackCloud => Rendering {
            warning: WarningLine::Report,
            ..BY_UUID
        },
        PlatformId::SentinelOne => Rendering {
            raiser: Some(sentinel_one_raised),
            product: "SentinelOne",
            no_id: |_| "SentinelOne created the rule without an id to record".to_owned(),
            ..STATE
        },
        PlatformId::Crowdstrike => Rendering {
            raiser: Some(crowdstrike_raised),
            product: "CrowdStrike",
            no_id: |_| "CrowdStrike created the rule without an id to record".to_owned(),
            ..STATE
        },
    }
}

/// The properties an update changed, as its event names them (Datadog's
/// `changed`, a comma-separated list): what the result's `changed` lists.
fn changed_of(done: &DeployOutcome) -> Vec<String> {
    done.events
        .iter()
        .flat_map(|event| event.fields.iter())
        .filter(|(key, _)| key == "changed")
        .flat_map(|(_, value)| value.split(','))
        .map(str::trim)
        .filter(|property| !property.is_empty())
        .map(str::to_owned)
        .collect()
}

/// Why row 3c kept the rule *done* did not write (#4549): its warning.
fn kept_why(done: &DeployOutcome) -> Option<&DeployWarning> {
    done.warnings
        .iter()
        .find(|warning| warning.code == opentide_compile::state_plan::SHARD_KEPT)
}

/// Marks *result* `skipped`, with why, when *done* wrote nothing on the tenant
/// ([`unwritten`], which it answers).
pub(super) fn skip_unwritten(
    result: &mut RuleResult,
    applied: Applied,
    done: &DeployOutcome,
) -> Option<Unwritten> {
    let nothing = unwritten(applied, done);
    match nothing {
        // A delete the tenant answered with its own "no such rule": skipped
        // as a retirement it answers `404` is (`retire.rs`), the binding
        // forgotten after.
        Some(Unwritten::Gone) => result.skip(super::retire::gone_reason(done)),
        Some(Unwritten::Waits) => {
            result.skip(done.waits().map_or("", |waits| waits.message.as_str()));
        }
        Some(Unwritten::Kept) => {
            result.kept = true;
            result.skip(kept_why(done).map_or("", |kept| kept.message.as_str()));
        }
        None => {}
    }
    nothing
}

/// Where a rule's outcome is rendered.
pub(super) struct At<'a> {
    /// The platform's name: a built-in's id, or a plugin's.
    pub platform: &'a str,
    /// What the rule's planned action does (`create`, `update`, `delete`), as
    /// a refusal names it.
    pub verb: &'a str,
    pub rule: &'a opentide_compile::Rule,
    pub tenant: &'a str,
    pub connection: &'a Connection,
    /// The refusal to recreate the rule's state carried, as the row reads it.
    pub refusal: Option<&'a StateError>,
    /// Whether a rule failure's line names the rule, where the failure names
    /// no object of its own (Exabeam: not on a delete).
    pub names_rule: bool,
}

impl Sender<'_, '_> {
    /// Renders *outcome* and applies its state change: what a rule's deploy
    /// came to, once for every platform. `true` when the tenant failed and
    /// the rest of its rules are left out.
    pub(super) fn finish_rule(
        &mut self,
        at: &At<'_>,
        mut result: RuleResult,
        driven: Driven,
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        let platform = at.platform;
        // Settled, and its change to deployment state written, by the
        // library: what is left here is saying it.
        let Driven { outcome, effect } = driven;
        let no_id = || (rendering_of(platform).no_id)(at);
        match outcome {
            RuleOutcome::Done { done, applied, .. } => {
                self.log_done(at, &mut result, &done);
                let adopted = Self::log_adopted(at, &done);
                if platform == opentide_compile::harfanglab::PLATFORM {
                    result.addressed.clone_from(&done.remote_id);
                }
                // The tenant already held the rule as requested: nothing
                // was written (#1711); an `upsert` reads as what the tenant
                // did (#1662, OT-3).
                match applied {
                    Applied::Unchanged => result.action = Some(UNCHANGED.to_owned()),
                    // Skipped below ([`skip_unwritten`]).
                    Applied::Gone => {}
                    // Only where the deploy said which (its events): a plain
                    // `upsert` stays one (Splunk's).
                    _ if log.planned_action(platform, Some(at.tenant), &at.rule.uuid)
                        == Some("upsert") =>
                    {
                        match created_or_updated(&done) {
                            Some(Applied::Created) => result.action = Some("create".to_owned()),
                            Some(_) => result.action = Some("update".to_owned()),
                            None => {}
                        }
                    }
                    // A planned update the tenant answered by creating the
                    // rule again, its recorded one gone (Datadog's
                    // `datadog_rule_recreated`, #3415; Sysdig's, #3455): what
                    // was done, and why.
                    Applied::Created => {
                        // On a platform that adopts, the deployer answers the
                        // create it made of a planned update (#4228).
                        if done.operation != Operation::Create
                            || log.planned_action(platform, Some(at.tenant), &at.rule.uuid)
                                == Some("update")
                        {
                            result.note(RECREATED);
                        }
                        result.action = Some("create".to_owned());
                    }
                    _ => {}
                }
                // A rule found on the tenant by its marker (#4228): what was
                // applied to it, not the planned create.
                if adopted {
                    result.adopted = true;
                    result.note(ADOPTED);
                    let applied_verb = match applied {
                        Applied::Created => Some("create"),
                        Applied::Updated => Some("update"),
                        Applied::Disabled => Some("disable"),
                        Applied::Deleted => Some("delete"),
                        Applied::Unchanged | Applied::Gone => None,
                    };
                    if let Some(verb) = applied_verb {
                        result.action = Some(verb.to_owned());
                    }
                }
                // Nothing was written: not a deployed row.
                let _ = skip_unwritten(&mut result, applied, &done);
                result.changed = changed_of(&done);
                self.render_effect(&mut result, (platform, at.tenant), effect, &no_id);
                self.record_applied(&mut result, (platform, at.tenant), at.rule);
                log.finished(result);
                Ok(false)
            }
            // A disable or a delete that found nothing carrying the rule's
            // marker (#4228): the warning a rule with no id raises, as
            // planning raised it before the platform adopted. A disable whose
            // recorded rule is gone also forgets it (row 3b).
            RuleOutcome::RuleFailed { error, .. }
                if error.failure.code == opentide_connectors::deploy::adopt::MISSING =>
            {
                self.log_beside(at, &mut result, error.partial.as_deref());
                // A disable whose recorded rule is gone forgets its binding.
                self.render_effect(&mut result, (platform, at.tenant), effect, &no_id);
                let missing = StateError {
                    code: opentide_connectors::deploy::adopt::MISSING,
                    message: error.failure.message,
                };
                self.report_failure(&missing, &at.rule.uuid, platform, at.tenant);
                result.skip(&missing.message);
                log.finished(result);
                Ok(false)
            }
            RuleOutcome::Absent(_) => {
                // Not "already gone": see [`Plan::absent_on_not_found`].
                result.skip(&(rendering_of(at.platform).absent)(at.rule));
                // Only a deletion is absent: nothing of it is applied there.
                self.record_applied(&mut result, (platform, at.tenant), at.rule);
                log.finished(result);
                Ok(false)
            }
            RuleOutcome::RuleFailed { error, .. } => {
                self.render_effect(&mut result, (platform, at.tenant), effect, &no_id);
                self.rule_failed(at, &mut result, error, false);
                log.finished(result);
                Ok(false)
            }
            RuleOutcome::Refused { error, .. } => {
                self.render_effect(&mut result, (platform, at.tenant), effect, &no_id);
                self.rule_failed(at, &mut result, error, true);
                log.finished(result);
                Ok(false)
            }
            // An interrupt stops the run, below, as the tenant's failure.
            // The id a partial deploy recorded is on the row (#3484).
            RuleOutcome::TenantFailed { error, .. } => {
                self.render_effect(&mut result, (platform, at.tenant), effect, &no_id);
                self.tenant_failed_on_rule(at, error, false, result, log)?;
                Ok(true)
            }
            RuleOutcome::Interrupted { error, .. } => {
                self.render_effect(&mut result, (platform, at.tenant), effect, &no_id);
                self.tenant_failed_on_rule(at, error, true, result, log)?;
                Ok(true)
            }
        }
    }

    /// Whether *done* adopted a rule found on the tenant by its marker
    /// (#4228), logged as `<platform>_rule_adopted` at `WARNING` with the
    /// platform, tenant, id and rule UUID. As `external_id_recorded`, it does
    /// not raise the run's warnings: the exit code stays what it was.
    fn log_adopted(at: &At<'_>, done: &DeployOutcome) -> bool {
        let name = format!("{}_rule_adopted", at.platform);
        let Some(event) = done.events.iter().find(|event| event.name == name) else {
            return false;
        };
        let rule_id = event
            .fields
            .iter()
            .find(|(key, _)| key == "rule_id")
            .map(|(_, value)| value.as_str());
        tracing::warn!(
            code = event.name.as_str(),
            uuid = at.rule.uuid.as_str(),
            platform = at.platform,
            tenant = at.tenant.trim(),
            rule_id,
            "{}",
            event.name
        );
        true
    }

    /// What a disable or a delete that found no rule says of the tenant beside
    /// that ([`MISSING`](opentide_connectors::deploy::adopt::MISSING), which the
    /// row says): a HarfangLab rule of the other kind, still running (#4894).
    fn log_beside(
        &mut self,
        at: &At<'_>,
        result: &mut RuleResult,
        partial: Option<&DeployOutcome>,
    ) {
        if let Some(mut found) = partial.cloned() {
            found
                .warnings
                .retain(|warning| warning.code != opentide_connectors::deploy::adopt::MISSING);
            self.log_done(at, result, &found);
        }
    }

    /// What a deploy did, failed or not: its warnings, then its events.
    pub(super) fn log_done(&mut self, at: &At<'_>, result: &mut RuleResult, done: &DeployOutcome) {
        let rendering = rendering_of(at.platform);
        let (uuid, tenant) = (at.rule.uuid.as_str(), at.tenant);
        // Not the deleted rule: its read-back leaves them (#4594).
        result.kept_copies = super::retire::kept_copies(done);
        result.kept_stop = opentide_connectors::crowdstrike::kept_stop(done).map(str::to_owned);
        for warning in &done.warnings {
            let DeployWarning { code, message, .. } = warning;
            if let Some((_, reason)) = rendering.skips.iter().find(|(skip, _)| skip == code) {
                result.skip(reason);
            }
            if rendering.lists_removed.contains(&code.as_str()) {
                result.removed.push(message.clone());
            }
            if rendering.quiet_warnings.contains(&code.as_str()) {
                continue;
            }
            let detail = message.as_str();
            // A line that is only a name (a saved search's, a report's) says
            // what was done. A warning that raises the run's is a sentence
            // that needs its rule and tenant (#4653).
            let line = match rendering.warning {
                WarningLine::Name | WarningLine::Report if warning.raised => WarningLine::Rule,
                line => line,
            };
            match line {
                WarningLine::Silent => {}
                WarningLine::ElasticChecks => {
                    if code == opentide_connectors::elastic::CHECK_WARNING {
                        self.warned = true;
                        tracing::warn!(
                            rule_id = uuid,
                            rule = at.rule.name.as_str(),
                            warning = detail,
                            "elasticsearch_check_warning"
                        );
                    }
                }
                WarningLine::Detail => {
                    self.warned |= warning.raised;
                    tracing::warn!(detail, "{}", code);
                }
                WarningLine::Name => tracing::warn!(name = detail, "{}", code),
                WarningLine::Report => tracing::warn!(report = detail, "{}", code),
                WarningLine::Rule | WarningLine::RuleWithCode => {
                    self.warned |= warning.raised || !rendering.said_is_not_warned;
                    tracing::warn!(
                        uuid,
                        tenant,
                        code = (rendering.warning == WarningLine::RuleWithCode)
                            .then_some(code.as_str()),
                        name = rendering
                            .named_warnings
                            .contains(&code.as_str())
                            .then_some(at.rule.name.as_str()),
                        detail,
                        "{}",
                        code
                    );
                }
            }
        }
        let adopted = format!("{}_rule_adopted", at.platform);
        for event in done.events.iter().filter(|event| {
            if rendering.log_events {
                // The kept rule's warning says it already.
                event.name != adopted && event.name != opentide_connectors::sysdig::RULE_KEPT
            } else {
                rendering.logged_events.contains(&event.name.as_str())
            }
        }) {
            let field = |name: &str| {
                event
                    .fields
                    .iter()
                    .find(|(key, _)| key == name)
                    .map(|(_, value)| value.as_str())
            };
            tracing::info!(
                uuid,
                rule_id = field("rule_id"),
                definition_id = field("definition_id"),
                changed = field("changed"),
                sigma_rule = field("sigma_rule"),
                yara_file = field("yara_file"),
                "{}",
                event.name
            );
        }
    }

    /// A rule the tenant refused: what the deploy did before the failure,
    /// then each failure, a refused re-creation as its own (`refused`).
    fn rule_failed(
        &mut self,
        at: &At<'_>,
        result: &mut RuleResult,
        error: DeployError,
        refused: bool,
    ) {
        let rendering = rendering_of(at.platform);
        if let Some(done) = &error.partial {
            self.log_done(at, result, done);
            Self::log_adopted(at, done);
        }
        if let Some(raise) = rendering.raiser {
            let text = raise(error, at).describe();
            self.rule_error(result, &text);
            return;
        }
        if matches!(rendering.row, RowText::Raised) && !refused {
            let text = coded_failure(error).describe();
            self.rule_error(result, &text);
            return;
        }
        for failure in std::iter::once(&error.failure).chain(&error.more) {
            let own = refused
                .then_some(rendering.refusal_is_request_failure)
                .flatten();
            if let (true, None, Some(refusal)) = (refused, own, at.refusal) {
                self.report_failure(refusal, &at.rule.uuid, at.platform, at.tenant);
                result.fail(&refusal.message);
                continue;
            }
            match rendering.failure_style {
                FailureStyle::Elastic => self.elastic_failure(at, result, failure),
                FailureStyle::Generic => {
                    if rendering.log_failure {
                        self.log_failure(at, failure, own);
                    }
                    // A refused re-creation reads as its own message, as it
                    // does on the other platforms.
                    let text = match rendering.row {
                        _ if own.is_some() => failure.message.clone(),
                        RowText::Coded => coded_text(failure),
                        RowText::CodedRule | RowText::Raised => coded_rule_text(&error),
                    };
                    self.rule_error(result, &text);
                }
            }
        }
    }

    /// One failure of a rule, logged under its code (or the table's event)
    /// with the fields it carries.
    fn log_failure(
        &self,
        at: &At<'_>,
        failure: &opentide_connectors::connector::DeployFailure,
        own: Option<&'static str>,
    ) {
        let rendering = rendering_of(at.platform);
        tracing::error!(
            uuid = at.rule.uuid.as_str(),
            tenant = at.tenant,
            status_code = failure.status,
            code = own.unwrap_or(failure.code),
            error = failure.message.as_str(),
            detail = failure.field("detail"),
            errors = failure.field("errors"),
            existing_id = failure.field("existing_id"),
            trace_id = failure.field("trace_id"),
            name = failure
                .field("name")
                .or_else(|| at.names_rule.then_some(at.rule.name.as_str())),
            "{}",
            own.or(rendering.failure_event).unwrap_or(failure.code)
        );
    }

    /// The failure of an Elastic rule, with the fields its event logs.
    fn elastic_failure(
        &mut self,
        at: &At<'_>,
        result: &mut RuleResult,
        failure: &opentide_connectors::connector::DeployFailure,
    ) {
        if !opentide_connectors::elastic::FAILURE_EVENTS.contains(&failure.code) {
            self.rule_error(result, &failure.message);
            return;
        }
        let (event, status, error) = (failure.code, failure.status, failure.message.as_str());
        let rule_id = at.rule.uuid.as_str();
        match (event, status) {
            ("elasticsearch_checks_failed", _) => {
                tracing::error!(rule_id, rule = at.rule.name.as_str(), error, "{}", event);
            }
            ("refusing_to_modify_prebuilt_rule", _) => {
                tracing::error!(rule_id, name = at.rule.name.as_str(), "{}", event);
            }
            (_, Some(status)) => {
                tracing::error!(rule_id, status_code = status, error, "{}", event);
            }
            (_, None) => tracing::error!(rule_id, error, "{}", event),
        }
        if event == "recreate_elastic_rule_failed" {
            tracing::error!(rule_id, "elastic_rule_deleted_not_recreated");
        }
        let message = match status {
            Some(status) => format!("HTTP {status}: {error}"),
            None => error.to_owned(),
        };
        // The code leads the row's error, as a rule's failure's does
        // (#1909); the prebuilt rule's refusal is its code in words.
        let message = if event == "refusing_to_modify_prebuilt_rule" && status.is_none() {
            event.replace('_', " ")
        } else {
            format!("{event}: {message}")
        };
        self.rule_error(result, &message);
    }

    /// A deploy the tenant failed on: the rule fails, an interrupt stops the
    /// run, and otherwise the tenant's other rules are not attempted. A
    /// failure before the tenant took anything ([`Sender::before_any_rule`])
    /// leaves the rule `not attempted` too.
    fn tenant_failed_on_rule(
        &mut self,
        at: &At<'_>,
        error: DeployError,
        interrupted: bool,
        mut result: RuleResult,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let rendering = rendering_of(at.platform);
        let platform = at.platform;
        // A rule adopted before the tenant failed: its id is recorded, so the
        // log names it (#4323).
        if let Some(done) = &error.partial {
            Self::log_adopted(at, done);
        }
        // An interrupt is the run's, whichever request it came on.
        let before_any =
            !interrupted && self.before_any_rule(at.connection, platform, at.tenant, log);
        let code = (rendering.tenant_code)(&error);
        let cause = TenantCause::of(&error);
        let (logged, row) = match rendering.tenant_text {
            _ if rendering.raiser.is_some() => {
                let raised = (rendering
                    .raiser
                    .unwrap_or(|error, _| raised(&error.into_connector())))(
                    error, at
                );
                (raised.error(), raised.describe())
            }
            TenantText::Coded => (error.failure.message.clone(), coded_text(&error.failure)),
            TenantText::Connector => {
                let text = error.into_connector().text();
                (text.clone(), text)
            }
            TenantText::Described => match error.connector {
                Some(connector) => (connector.to_string(), raised(&connector).describe()),
                None => (error.failure.message.clone(), error.failure.message),
            },
            TenantText::Raised => {
                let raised = coded_failure(error);
                (raised.error(), raised.describe())
            }
        };
        if rendering.tenant_event_per_platform {
            tracing::error!(
                tenant = at.tenant,
                code,
                error = logged.as_str(),
                critical = true,
                "{}_tenant_deployment_failed",
                platform
            );
        } else {
            tracing::error!(
                platform,
                tenant = at.tenant,
                error = logged.as_str(),
                critical = true,
                "tenant_deployment_failed"
            );
        }
        if before_any {
            // The key or the connection failed on the tenant's first
            // request: no rule was sent (#1701). Elastic's run lists the
            // connector's plain text, not the row's described one.
            let listed = if rendering.tenant_text == TenantText::Described {
                &logged
            } else {
                &row
            };
            self.unused(platform, at.tenant, log, listed, cause);
            return Ok(());
        }
        self.failed = true;
        result.fail(&row);
        log.finished(result);
        // An interrupt stops the run, not the tenant.
        if interrupted || self.interrupted() {
            return Err(Raised::new("interrupted").stopping(Stops::Run));
        }
        self.stop_tenant(platform, at.tenant, log);
        Ok(())
    }
}

/// SentinelOne's console refusal, by its code: each kind's event, the row's
/// error leading with the code (#1894), a refused key failing the tenant.
fn sentinel_one_raised(error: DeployError, at: &At<'_>) -> Raised {
    let cause = TenantCause::of(&error);
    let failure = &error.failure;
    let detail = failure.field("detail").unwrap_or_default();
    match failure.code {
        _ if error.connector.is_some() => return raised(&error.into_connector()),
        "sentinel_one_rule_invalid" => tracing::error!(
            detail,
            critical = true,
            "received_code_400_invalid_user_input_received"
        ),
        "sentinel_one_unauthorized" => tracing::error!(
            detail,
            advice = "Check your configuration and API permissions again",
            critical = true,
            "received_code_401_unauthorized_access"
        ),
        "sentinel_one_rule_not_found" => tracing::error!(
            detail,
            advice = "Check in the SentinelOne console whether the rule still exists. If not, remove its sentinel_one entry from the rule's deployment state in .opentide/states/deployment/",
            critical = true,
            "fatal_error"
        ),
        "sentinel_one_request_failed" => tracing::error!(
            detail = format!(
                "Unforeseen error with code [{}]",
                failure.status.unwrap_or_default()
            )
            .as_str(),
            context = detail,
            critical = true,
            "fatal_error"
        ),
        _ => {}
    }
    // A refused key (`sentinel_one_unauthorized`) fails the tenant: its other
    // rules are not attempted.
    let stops = if error.scope == DeployScope::Tenant {
        Stops::Tenant
    } else {
        Stops::Rule
    };
    Raised::new(format!(
        "{}: could not {} the rule on tenant '{}': {}",
        failure.code, at.verb, at.tenant, failure.message
    ))
    .stopping(stops)
    .caused_by(cause)
}

/// CrowdStrike's refusal: logged as a fatal error with the answer's context.
fn crowdstrike_raised(error: DeployError, at: &At<'_>) -> Raised {
    scoped(error, |error| match &error {
        ConnectorError::Refused {
            message, detail, ..
        } => {
            let context = detail
                .as_deref()
                .and_then(|text| serde_json::from_str::<opentide_compile::Json>(text).ok())
                .map(|value| crate::json::Json::to_text(&value))
                .unwrap_or_default();
            tracing::error!(
                detail = message.as_str(),
                context = context.as_str(),
                critical = true,
                "fatal_error"
            );
            Raised::new(format!("could not {} the rule: {message}", at.verb))
        }
        other => raised(other),
    })
}

/// A plugin's failure as the exception that stops the rule or the run.
fn plugin_raised_at(error: DeployError, _: &At<'_>) -> Raised {
    scoped(error, |error| super::plugin::plugin_raised(&error))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule_with_uuid(uuid: &str) -> opentide_compile::Rule {
        let yaml = format!("metadata:\n  uuid: {uuid}\nname: R\n");
        let document = opentide_schema::node::load(&yaml).unwrap();
        opentide_compile::Rule::new(document.root_node().unwrap(), None)
    }

    /// The platforms that report a failure in the row alone and log a tenant
    /// failure under the one `tenant_deployment_failed`: the by-uuid platforms,
    /// SentinelOne, CrowdStrike and plugins. Every other platform logs
    /// `<platform>_tenant_deployment_failed`.
    #[test]
    fn the_platforms_that_log_the_one_tenant_event_are_the_by_uuid_state_and_plugin_ones() {
        let one_event: Vec<&str> = PlatformId::ALL
            .into_iter()
            .filter(|id| !rendering(*id).tenant_event_per_platform)
            .map(PlatformId::as_str)
            .collect();
        assert_eq!(
            one_event,
            [
                "sentinel",
                "microsoft_defender",
                "splunk",
                "sentinel_one",
                "crowdstrike",
                "harfanglab",
                "carbon_black_cloud"
            ]
        );
        assert!(!rendering_of("an_acme_plugin").tenant_event_per_platform);
    }

    #[test]
    fn a_warning_is_said_not_raised_where_the_table_says_so() {
        assert!(rendering(PlatformId::Bitdefender).said_is_not_warned);
        for id in PlatformId::ALL {
            if id != PlatformId::Bitdefender {
                assert!(!rendering(id).said_is_not_warned, "{id:?}");
            }
        }
    }

    #[test]
    fn graylog_logs_the_versions_warning_once_and_a_refused_recreate_as_a_request() {
        let graylog = rendering(PlatformId::Graylog);
        assert_eq!(
            graylog.quiet_warnings,
            [opentide_connectors::graylog::VERSION_VULNERABLE]
        );
        assert_eq!(
            graylog.refusal_is_request_failure,
            Some(tenant_codes::GRAYLOG.request_failed)
        );
        assert!(matches!(graylog.row, RowText::CodedRule));
        // Nobody else's refusal is a request failure.
        for id in PlatformId::ALL {
            if id != PlatformId::Graylog {
                assert_eq!(rendering(id).refusal_is_request_failure, None, "{id:?}");
            }
        }
    }

    #[test]
    fn a_defender_delete_that_found_no_rule_says_which_rule_and_a_disable_that_did_says_so() {
        let defender = rendering(PlatformId::MicrosoftDefender);
        let uuid = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        let reason = (defender.absent)(&rule_with_uuid(uuid));
        assert_eq!(
            reason,
            format!(
                "no rule {} on the tenant",
                opentide_compile::microsoft_defender::rule_id_of(uuid)
            )
        );
        assert_eq!(
            defender.skips,
            [(
                opentide_connectors::microsoft_defender::RULE_ABSENT,
                "not on the tenant: nothing to disable"
            )]
        );
    }

    #[test]
    fn the_by_uuid_platforms_log_their_warnings_in_their_own_fields() {
        assert!(matches!(
            rendering(PlatformId::Splunk).warning,
            WarningLine::Name
        ));
        assert_eq!(
            rendering(PlatformId::Splunk).lists_removed,
            [opentide_connectors::splunk::RENAMED_DELETED]
        );
        assert!(matches!(
            rendering(PlatformId::CarbonBlackCloud).warning,
            WarningLine::Report
        ));
        assert!(matches!(
            rendering(PlatformId::MicrosoftDefender).warning,
            WarningLine::Detail
        ));
        assert!(matches!(
            rendering(PlatformId::Sentinel).warning,
            WarningLine::Silent
        ));
        assert!(!rendering(PlatformId::Sentinel).log_events);
        assert!(!rendering(PlatformId::Sentinel).log_failure);
    }

    #[test]
    fn a_plugins_rendering_reads_its_failures_as_its_own_exceptions() {
        let plugin = rendering_of("acme");
        assert!(plugin.raiser.is_some());
        assert!(!plugin.tenant_event_per_platform);
        // A built-in platform's is its own, never the plugin's.
        assert!(rendering_of("graylog").raiser.is_none());
        assert!(rendering_of("sentinel_one").raiser.is_some());
    }

    /// `changed` lists each property the update events name, trimmed, with
    /// the empty entries of a comma-separated list left out; other fields
    /// and an outcome without events list nothing.
    #[test]
    fn changed_lists_the_properties_the_events_name() {
        use opentide_connectors::connector::{DeployEvent, Operation};
        let done = DeployOutcome::new(Some("abc".to_owned()), Operation::Update).with_events(vec![
            DeployEvent::new("datadog_rule_updated")
                .with_field("id", "abc")
                .with_field("changed", "queries, cases,,message"),
            DeployEvent::new("other").with_field("changed", " tags "),
        ]);
        assert_eq!(changed_of(&done), ["queries", "cases", "message", "tags"]);
        assert!(changed_of(&DeployOutcome::new(None, Operation::Create)).is_empty());
    }
}
