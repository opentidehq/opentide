//! Deploys YARA-L rules to Google Security Operations.
//!
//! Google assigns every rule an id (`ru_<uuid>`) at create time; deployment
//! state keeps it, and every create, update, disable, archive and delete is
//! planned from it: deploy never finds a rule by name, and lists the
//! instance's rules only to confirm that a DELETION's `NOT_FOUND` is the
//! rule's, not a missing instance's (#3849). Each
//! create and each text update is compiled by `verifyRuleText` first; an
//! unchanged text is never sent again, so the rule keeps its revision. A
//! bound rule is unarchived first, and its text, `scope` and run state are
//! each updated only where they differ. `PREVIEW` runs the rule without
//! alerting, `RELEASE` and `UNIVERSAL` alert, `DISABLEMENT` disables it, and
//! `DELETION` archives it, or deletes it without `force` when the tenant
//! asks (archiving it when Google refuses). A create is never sent again
//! after a 5xx or no answer.

use opentide_compile::Json;
use opentide_compile::google_secops::{RunState, protobuf_seconds, scope_id};
use opentide_core::json::Object;
use opentide_schema::objects::platform::google_secops::assemble::AssembledRule;

use std::sync::Arc;

use opentide_compile::marker::{self, Marked};

use crate::connector::{CodedError, TenantContext};
use crate::error::ConnectorError;

use super::auth::Authorizer;
use super::client::{ApiError, Client, Failure};
use super::diagnostics::{VerifyOutcome, describe_diagnostic};

/// What a deploy does to the rule on the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// No id is recorded: create the rule.
    Create,
    /// The recorded id: update the rule, or disable it.
    Update(String),
    /// The recorded id, under a DELETION status: archive or delete it.
    Delete(String),
}

/// One rule to deploy to one instance.
#[derive(Clone, Debug, PartialEq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts about one rule's deploy, not a state machine"
)]
pub struct RuleDeploy {
    /// What to do.
    pub action: Action,
    /// The assembled rule (`opentide-compile`'s `google_secops::assemble`).
    pub assembled: AssembledRule,
    /// The run state the block's status strategy deploys (`run_state`).
    pub run_state: RunState,
    /// The block's `run_frequency`, when it names one.
    pub run_frequency: Option<String>,
    /// The strategy is DISABLEMENT.
    pub disabling: bool,
    /// The strategy is DISABLEMENT or DELETION: a lost rule is forgotten,
    /// not created again.
    pub retiring: bool,
    /// The tenant's `data_access_scope` as a resource name.
    pub scope: Option<String>,
    /// The tenant's `deletion` is `delete`.
    pub delete: bool,
    /// Why deployment state cannot take a rule created again, when it
    /// cannot: its code and message.
    pub recreate_refusal: Option<(&'static str, String)>,
    /// The adoption seam deploys the rule ([`crate::deploy::adopt`]): a
    /// recorded rule the instance no longer has is left
    /// marked gone for the seam to look up by its marker, not
    /// created again here.
    pub adopting: bool,
}

/// What deployment state makes of a deploy: the one enum the by-id
/// connectors share (#2939).
pub use crate::deploy::outcome::IdChange;

/// A warning a deploy raises, or a log line worth
/// keeping (`google_secops_compile_warning`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    /// The code (`google_secops_rule_missing`, `google_secops_compile_warning`, …).
    pub code: &'static str,
    /// What happened.
    pub detail: String,
}

/// A failure of this rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleFailure {
    /// The code (`google_secops_verify_failed`, `google_secops_request_failed`, …).
    pub code: &'static str,
    /// What failed.
    pub message: String,
}

/// What a deploy of one rule did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleOutcome {
    /// The deployment-state change, made whether a later request failed or
    /// not (a create is recorded before its run state is set).
    pub state: IdChange,
    /// Warnings raised, in order.
    pub warnings: Vec<Warning>,
    /// Failures, in order: under DISABLEMENT a failed text update fails the
    /// rule and the rule is disabled all the same.
    pub failures: Vec<RuleFailure>,
    /// The tenant already held the rule as this deploy would write it
    /// ([`unchanged`]), so nothing was written.
    pub unchanged: bool,
}

/// A rule's [`RuleOutcome`] as the deploy builds it, and whether the rule
/// addressed was found gone from the instance with nothing taking its place
/// here ([`RuleDeploy::adopting`]): the adoption seam then looks it up by
/// its marker (row 3b). Crate-private, so [`RuleOutcome`] keeps its fields.
#[derive(Debug)]
pub(crate) struct Traced {
    outcome: RuleOutcome,
    missing: bool,
}

impl std::ops::Deref for Traced {
    type Target = RuleOutcome;
    fn deref(&self) -> &RuleOutcome {
        &self.outcome
    }
}

impl std::ops::DerefMut for Traced {
    fn deref_mut(&mut self) -> &mut RuleOutcome {
        &mut self.outcome
    }
}

impl RuleOutcome {
    fn fail(&mut self, code: &'static str, message: impl Into<String>) {
        self.failures.push(RuleFailure {
            code,
            message: message.into(),
        });
    }

    fn warn(&mut self, code: &'static str, detail: impl Into<String>) {
        self.warnings.push(Warning {
            code,
            detail: detail.into(),
        });
    }

    fn request_failed(&mut self, error: &ApiError) {
        self.fail(
            crate::tenant_codes::GOOGLE_SECOPS.request_failed,
            error.short(),
        );
    }

    fn deployment_failed(&mut self, rule_id: &str, error: &ApiError) {
        self.fail(
            "google_secops_deployment_failed",
            format!(
                "rule {rule_id} is bound, but its run state could not be set ({error}); the next \
                 deploy repairs it"
            ),
        );
    }

    /// A text or scope update Google refused: a stale `etag` is a conflict.
    fn write_failed(&mut self, rule_id: &str, error: &ApiError) {
        if error.conflict() {
            self.fail(
                "google_secops_rule_conflict",
                format!(
                    "rule {rule_id} changed between its read and the update (etag mismatch); \
                     nothing was written. Deploy again"
                ),
            );
        } else {
            self.request_failed(error);
        }
    }
}

/// The `ru_<uuid>` id at the end of a rule resource `name`, or `None`.
pub fn returned_rule_id(name: Option<&Json>) -> Option<String> {
    let name = name?.as_str()?.trim();
    let id = name.rsplit('/').next()?;
    let uuid = id.strip_prefix("ru_")?;
    let groups: Vec<&str> = uuid.split('-').collect();
    let shape = [8, 4, 4, 4, 12];
    (groups.len() == shape.len()
        && groups.iter().zip(shape).all(|(group, length)| {
            group.len() == length
                && group
                    .chars()
                    .all(|ch| ch.is_ascii_digit() || ('a'..='f').contains(&ch))
        }))
    .then(|| id.to_owned())
}

fn etag(remote: &Json) -> Option<String> {
    remote
        .get("etag")
        .filter(|value| value.is_filled())
        .map(Json::to_text)
}

/// Whether a deploy would write nothing: the tenant already holds what it
/// would write.
///
/// `held` is what the tenant answers: `{"rule": <GET rules/<id>>,
/// "deployment": <GET rules/<id>/deployment>}`, the latest revision (a rule
/// read names no revision, and `revisionId` is never compared). `expected`
/// is what the deploy writes: `{"text", "scope", "deployment"}`, the text
/// as assembled, the scope as a resource name or id (empty: global) and the
/// run state's request body ([`RunState::body`]).
///
/// Every write is a merge (`PATCH` with an `updateMask`), so only what is
/// sent compares:
///
/// - the rule `text`, exactly (every text change is a new revision);
/// - the `scope`, by scope id; an empty `scope` is the global rule, so a
///   scope the rule holds that the deploy does not name is a difference;
/// - the run state's `enabled` and `alerting` (Google leaves a `false` out),
///   and `runFrequency` with its schedule only when `expected` names one
///   (without it the rule keeps its own).
///
/// An archived rule is a difference: a deploy unarchives it first. The only
/// members ignored are those Google writes itself: `name`, `etag`,
/// `revisionId`, `revisionCreateTime`, `createTime`, `author`, `severity`,
/// `metadata`, `compilationState`, `compilationDiagnostics`, `type`,
/// `referenceLists`, `allowedRunFrequencies`, `displayName`, and the
/// deployment's `executionState`, `lastAlertStatusChangeTime` and
/// `producerRules`/`consumerRules`. Any member compared whose form is not
/// the one Google documents (a text, scope or frequency that is not a
/// string, a boolean that is not one, a schedule duration that is not
/// `"<seconds>s"`) reads as changed.
pub fn unchanged(held: &Json, expected: &Json) -> bool {
    let (Some(rule), Some(deployment)) = (held.get("rule"), held.get("deployment")) else {
        return false;
    };
    let (Some(text), Some(Json::Object(body))) = (
        expected.get("text").and_then(Json::as_str),
        expected.get("deployment"),
    ) else {
        return false;
    };
    let scope = match expected.get("scope") {
        None | Some(Json::Null) => "",
        Some(Json::Str(scope)) => scope.as_str(),
        Some(_) => return false,
    };
    if !readable(rule, deployment, body) {
        return false;
    }
    if deployment.get("archived").is_some_and(Json::is_true) {
        return false;
    }
    if rule.get("text").and_then(Json::as_str) != Some(text) {
        return false;
    }
    let held_scope = match rule.get("scope") {
        None | Some(Json::Null) => "",
        Some(Json::Str(scope)) => scope.as_str(),
        Some(_) => return false,
    };
    // Compared by scope id: Google may name the project by number where the
    // tenant names it by id, and a rule's scope is always in its own instance.
    if scope_id(held_scope) != scope_id(scope) {
        return false;
    }
    let wanted = RunState {
        mask: String::new(),
        body: body.clone(),
    };
    !wanted.differs_from(deployment)
}

/// Whether a deploy leaves a bound rule alone because it is archived: a
/// `DISABLEMENT` never touches an archived rule, so it holds the rule as
/// the deploy leaves it whatever else the tenant has (`opentide drift`
/// asks the same).
pub fn left_archived(deployment: &Json, disabling: bool) -> bool {
    disabling && deployment.get("archived").is_some_and(Json::is_true)
}

/// Whether a deploy of the rule sends nothing to `held`: an archived rule a
/// `DISABLEMENT` leaves alone ([`left_archived`]), else [`unchanged`]. The
/// deploy's skip and `opentide drift`'s verdict are this function.
pub fn holds(held: &Json, expected: &Json, disabling: bool) -> bool {
    held.get("deployment")
        .is_some_and(|deployment| left_archived(deployment, disabling))
        || unchanged(held, expected)
}

/// Whether every member `unchanged` compares is in the form Google
/// documents, so that an unreadable one is never read as a default.
fn readable(rule: &Json, deployment: &Json, body: &Object) -> bool {
    let flag = |value: Option<&Json>| matches!(value, None | Some(Json::Null | Json::Bool(_)));
    let archived = flag(deployment.get("archived"));
    let flags = ["enabled", "alerting"]
        .iter()
        .all(|key| !body.contains_key(*key) || flag(deployment.get(key)));
    let frequency = !body.contains_key("runFrequency")
        || matches!(deployment.get("runFrequency"), None | Some(Json::Str(_)));
    let schedule = !body.contains_key("runFrequency")
        || match deployment.get("scheduleCustomizations") {
            None | Some(Json::Null) => true,
            Some(Json::Object(custom)) => {
                flag(custom.get("ensureEnrichmentCompleteness"))
                    && match custom.get("lateArrivingDataAdjustment") {
                        None | Some(Json::Null) => true,
                        value => protobuf_seconds(value).is_some(),
                    }
            }
            Some(_) => false,
        };
    archived
        && flags
        && frequency
        && schedule
        && rule.as_object().is_some()
        && deployment.as_object().is_some()
}

/// What the deploy writes, as [`unchanged`] reads it.
fn expected(rule: &RuleDeploy) -> Json {
    let mut object = Object::new();
    object.insert("text".into(), Json::Str(rule.assembled.text.clone()));
    object.insert(
        "scope".into(),
        Json::Str(rule.scope.clone().unwrap_or_default()),
    );
    object.insert(
        "deployment".into(),
        Json::Object(rule.run_state.body.clone()),
    );
    Json::Object(object)
}

/// `RuleDeployment.executionState` values under which Google does not run
/// the rule as asked.
const LIMITED: [&str; 2] = ["LIMITED", "PAUSED"];

/// Warns when Google says it limits, pauses, or cannot compile a bound rule.
fn health(rule: &Json, deployment: &Json, outcome: &mut RuleOutcome) {
    let state = deployment
        .get("executionState")
        .and_then(Json::as_str)
        .unwrap_or_default();
    if LIMITED.contains(&state) {
        outcome.warn(
            "google_secops_rule_execution_limited",
            format!(
                "Google reports the rule's execution as {state}: {}",
                if state == "PAUSED" {
                    "it is not run at all"
                } else {
                    "its runs are not guaranteed"
                }
            ),
        );
    }
    if rule.get("compilationState").and_then(Json::as_str) == Some("FAILED") {
        outcome.warn(
            "google_secops_rule_compilation_failed",
            "Google reports the rule's compilation as FAILED (a compiler change on Google's \
             side); check it with opentide validate query --platform google_secops --live",
        );
    }
}

/// Deploys one rule. A rule's failure is
/// in the outcome; an `Err` is the tenant's (refused credentials, an
/// instance that cannot be reached), which stops the tenant.
///
/// # Errors
///
/// The tenant's [`ConnectorError`], under Google SecOps's code when it names
/// one ([`CodedError`]).
pub async fn deploy_rule(
    cx: TenantContext<'_>,
    auth: &Authorizer,
    endpoint: &str,
    instance: &str,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, Stopped> {
    deploy_traced(cx, auth, endpoint, instance, rule)
        .await
        .map(|(outcome, _)| outcome)
}

/// [`deploy_rule`], with whether the rule addressed was found gone and left
/// to the adoption seam ([`Traced`]).
pub(crate) async fn deploy_traced(
    cx: TenantContext<'_>,
    auth: &Authorizer,
    endpoint: &str,
    instance: &str,
    rule: &RuleDeploy,
) -> Result<(RuleOutcome, bool), Stopped> {
    let client = Client::new(cx, auth, endpoint, instance);
    let mut outcome = Traced {
        outcome: RuleOutcome {
            state: IdChange::Keep,
            warnings: Vec::new(),
            failures: Vec::new(),
            unchanged: false,
        },
        missing: false,
    };
    let run = match &rule.action {
        Action::Delete(rule_id) => retire(&client, rule, rule_id, &mut outcome).await,
        Action::Create => create(&client, rule, &mut outcome).await,
        Action::Update(rule_id) => update(&client, rule, rule_id, &mut outcome).await,
    };
    match run {
        Ok(()) => Ok((outcome.outcome, outcome.missing)),
        Err(error) => Err(Stopped {
            error,
            outcome: outcome.outcome,
        }),
    }
}

/// The tenant's failure that stopped a rule's deploy, with what the deploy
/// did before it: a rule created, then its run state refused by a token the
/// tenant no longer takes, keeps [`IdChange::Record`] (#3484), so the next
/// deploy updates that rule instead of creating another.
#[derive(Debug)]
pub struct Stopped {
    /// The tenant's failure.
    pub error: CodedError,
    /// What the deploy did before it.
    pub outcome: RuleOutcome,
}

impl From<Stopped> for CodedError {
    fn from(stopped: Stopped) -> Self {
        stopped.error
    }
}

/// A failure the rule records, or the tenant's error.
fn api(failure: Failure) -> Result<ApiError, CodedError> {
    match failure {
        Failure::Api(error) => Ok(error),
        Failure::Tenant(error) => Err(error),
    }
}

/// `verifyRuleText` on the rule; `None` (and the rule failed) when it does
/// not compile.
async fn verify(
    client: &Client<'_>,
    assembled: &AssembledRule,
    outcome: &mut Traced,
) -> Result<Option<VerifyOutcome>, CodedError> {
    let verified = match client.verify(&assembled.text).await {
        Ok(outcome) => outcome,
        Err(failure) => {
            outcome.request_failed(&api(failure)?);
            return Ok(None);
        }
    };
    for warning in &verified.warnings {
        outcome.warn(
            "google_secops_compile_warning",
            describe_diagnostic(warning, assembled),
        );
    }
    if verified.ok() {
        return Ok(Some(verified));
    }
    let mut reasons: Vec<String> = verified
        .errors
        .iter()
        .map(|item| describe_diagnostic(item, assembled))
        .collect();
    if reasons.is_empty() {
        reasons.push("verifyRuleText did not report success".to_owned());
    }
    outcome.fail(
        "google_secops_verify_failed",
        format!(
            "Google SecOps does not compile rule {}: {}",
            assembled.name,
            reasons.join("; ")
        ),
    );
    Ok(None)
}

/// Whether Google allows the block's `run_frequency`; the rule fails when
/// it does not. A block that names none sends none.
fn frequency_allowed(rule: &RuleDeploy, allowed: &[String], outcome: &mut RuleOutcome) -> bool {
    match &rule.run_frequency {
        Some(frequency) if !allowed.is_empty() && !allowed.contains(frequency) => {
            outcome.fail(
                "google_secops_run_frequency_not_allowed",
                format!(
                    "run_frequency {frequency} is not one Google allows for this rule ({}); \
                     nothing was written",
                    allowed.join(", ")
                ),
            );
            false
        }
        _ => true,
    }
}

const UNCONFIRMED: &str = "so it may have succeeded with an id opentide does not know. Deploy \
     does not send it again: find the rule in Google SecOps (Detection, Rules) and delete it, or \
     record its ru_ id in .opentide/states/deployment/";

fn create_no_id(outcome: &mut Traced, assembled: &AssembledRule, answer: &str) {
    outcome.fail(
        "google_secops_create_no_id",
        format!(
            "rules.create for {} answered {answer}, which names no rule id; the rule may exist \
             without a binding",
            assembled.name
        ),
    );
}

async fn create(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut Traced,
) -> Result<(), CodedError> {
    let Some(verified) = verify(client, &rule.assembled, outcome).await? else {
        return Ok(());
    };
    if !frequency_allowed(rule, &verified.allowed, outcome) {
        return Ok(());
    }
    let name = &rule.assembled.name;
    let created = match client
        .create(&rule.assembled.text, rule.scope.as_deref())
        .await
    {
        Ok(created) => created,
        // Sent, and no answer: the rule may exist with an id opentide never saw.
        Err(Failure::Tenant(error))
            if matches!(
                *error.error,
                ConnectorError::Timeout { .. } | ConnectorError::Answer { .. }
            ) =>
        {
            outcome.fail(
                "google_secops_create_unconfirmed",
                format!("the create of rule {name} got no answer ({error}), {UNCONFIRMED}"),
            );
            return Ok(());
        }
        Err(Failure::Tenant(error)) => return Err(error),
        Err(Failure::Api(error)) => {
            if error.server_error() {
                // A 5xx may come after the rule was written: never resent.
                outcome.fail(
                    "google_secops_create_unconfirmed",
                    format!(
                        "the create of rule {name} answered HTTP {} {}: {}, {UNCONFIRMED}",
                        error.http_status, error.status, error.message
                    ),
                );
            } else if error.http_status < 300 {
                create_no_id(
                    outcome,
                    &rule.assembled,
                    &format!("a body that is not JSON ({})", error.message),
                );
            } else {
                outcome.request_failed(&error);
            }
            return Ok(());
        }
    };
    let Some(rule_id) = returned_rule_id(created.get("name")) else {
        let shown = match created.get("name") {
            None | Some(Json::Null) => "no name".to_owned(),
            Some(name) => format!("name {}", name.to_compact()),
        };
        create_no_id(outcome, &rule.assembled, &shown);
        return Ok(());
    };
    outcome.state = IdChange::Record(rule_id.clone());
    if let Err(failure) = client.update_deployment(&rule_id, &rule.run_state).await {
        outcome.deployment_failed(&rule_id, &api(failure)?);
    }
    Ok(())
}

/// The rule and its deployment, as Google answers them.
async fn read_bound(client: &Client<'_>, rule_id: &str) -> Result<(Json, Json), Failure> {
    let remote = client.get_rule(rule_id).await?;
    let deployment = client.get_deployment(rule_id).await?;
    Ok((remote, deployment))
}

/// A bound rule: read it, unarchive, update its text, its scope, then its
/// run state. Under DISABLEMENT a failed verify or text update fails the
/// rule, and the rule is disabled all the same; an archived rule is left as
/// it is.
async fn update(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    outcome: &mut Traced,
) -> Result<(), CodedError> {
    let disabling = rule.disabling;
    let (remote, mut deployment) = match read_bound(client, rule_id).await {
        Ok(read) => read,
        Err(failure) => {
            let error = api(failure)?;
            if rule_not_found(&error) {
                return gone(client, rule, outcome).await;
            }
            outcome.request_failed(&error);
            return Ok(());
        }
    };
    health(&remote, &deployment, outcome);
    let archived = deployment.get("archived").is_some_and(Json::is_true);
    if left_archived(&deployment, disabling) {
        // Held as a deploy leaves it: archived rules are not touched.
        outcome.unchanged = true;
        return Ok(());
    }
    let mut held = Object::new();
    held.insert("rule".into(), remote.clone());
    held.insert("deployment".into(), deployment.clone());
    let mut allowed: Vec<String> = match remote.get("allowedRunFrequencies") {
        Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
        _ => Vec::new(),
    };
    if unchanged(&Json::Object(held), &expected(rule)) {
        // A frequency Google no longer allows is a configuration error the
        // user must see, whether or not the rule matches.
        if !disabling && !frequency_allowed(rule, &allowed, outcome) {
            return Ok(());
        }
        outcome.unchanged = true;
        return Ok(());
    }
    let text = &rule.assembled.text;
    let changed = remote.get("text").and_then(Json::as_str) != Some(text.as_str());
    let mut text_ok = true;
    if changed {
        // Verify writes nothing: it comes before the unarchive, so a rule
        // that does not compile, or asks for a frequency Google refuses,
        // stays as it is.
        match verify(client, &rule.assembled, outcome).await? {
            Some(verified) => {
                if !verified.allowed.is_empty() {
                    allowed = verified.allowed;
                }
            }
            None if !disabling => return Ok(()),
            None => text_ok = false,
        }
    }
    if !disabling && !frequency_allowed(rule, &allowed, outcome) {
        return Ok(());
    }
    if archived {
        if let Err(failure) = client.set_archived(rule_id, false).await {
            return deployment_refused(client, rule, rule_id, outcome, failure).await;
        }
        if let Json::Object(object) = &mut deployment {
            object.insert("archived".into(), Json::Bool(false));
        }
    }
    let mut tag = etag(&remote);
    if changed && text_ok {
        match client.update_text(rule_id, text, tag.as_deref()).await {
            Ok(patched) => tag = etag(&patched).or(tag),
            Err(failure) => {
                let error = api(failure)?;
                if rule_not_found(&error) {
                    return gone(client, rule, outcome).await;
                }
                outcome.write_failed(rule_id, &error);
                if !disabling {
                    return Ok(());
                }
            }
        }
    }
    settle(
        client,
        rule,
        rule_id,
        outcome,
        &remote,
        &deployment,
        tag.as_deref(),
    )
    .await
}

/// The last writes of a bound rule's update: its scope where it differs,
/// then the run state fields that differ, each with the latest `etag`.
async fn settle(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    outcome: &mut Traced,
    remote: &Json,
    deployment: &Json,
    tag: Option<&str>,
) -> Result<(), CodedError> {
    let disabling = rule.disabling;
    let wanted = rule.scope.clone().unwrap_or_default();
    // Compared by scope id: Google may name the project by number where the
    // tenant names it by id, and a rule's scope is always in its own instance.
    let current = remote
        .get("scope")
        .filter(|value| value.is_filled())
        .map(Json::to_text)
        .unwrap_or_default();
    if scope_id(&current) != scope_id(&wanted)
        && let Err(failure) = client.update_scope(rule_id, &wanted, tag).await
    {
        let error = api(failure)?;
        if rule_not_found(&error) {
            return gone(client, rule, outcome).await;
        }
        outcome.write_failed(rule_id, &error);
        if !disabling {
            return Ok(());
        }
    }
    let Some(update) = rule.run_state.changes(deployment) else {
        return Ok(());
    };
    if let Err(failure) = client.update_deployment(rule_id, &update).await {
        return deployment_refused(client, rule, rule_id, outcome, failure).await;
    }
    Ok(())
}

/// An `update deployment` of a bound rule that failed: Google's "no such
/// rule" ([`rule_not_found`]) is the rule [`gone`], as it is for its other
/// calls (google-secops-1.0, "A recorded rule gone"); anything else fails the
/// rule, which stays bound. The
/// deployment of a rule just created is not one: its id is recorded, so a
/// `404` there is a failure.
async fn deployment_refused(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    outcome: &mut Traced,
    failure: Failure,
) -> Result<(), CodedError> {
    let error = api(failure)?;
    if rule_not_found(&error) {
        return gone(client, rule, outcome).await;
    }
    outcome.deployment_failed(rule_id, &error);
    Ok(())
}

/// The warning a rule to retire raises when the tenant lost it: its id is
/// forgotten (`IdChange::Forget`, and the command line's deployment state
/// follows, [`crate::deploy::outcome::StateChange::of_partial`]).
pub const RULE_MISSING: &str = "google_secops_rule_missing";
/// The warning of a recorded rule found gone and created again.
pub const RULE_RECREATED: &str = "google_secops_rule_recreated";

/// The event a rule adopted by its opentide marker is logged with.
pub const RULE_ADOPTED: &str = "google_secops_rule_adopted";

/// The failure of a rule several instance rules carry the marker of.
pub const RULE_DUPLICATED: &str = "google_secops_rule_duplicated";

/// The failure of a rule whose instance rules could not be listed to look
/// it up by its marker: nothing is written, never a create.
pub const RULE_LOOKUP_FAILED: &str = "google_secops_rule_lookup_failed";

/// An instance's rules as [`Marked`], listed once per run
/// ([`Client::list_marked`]), or why they could not be.
pub type MarkedListing = Result<Arc<Vec<Marked>>, String>;

/// Where a tenant's [`MarkedListing`] is kept for the run.
pub type MarkedSlot = Arc<tokio::sync::Mutex<Option<MarkedListing>>>;

/// Drops the rule *id* from the tenant's kept listing in *slot*: the run
/// deleted it, or found it gone, so a later lookup in the run must not find
/// it there (a delete then a create of the same rule on one SDK connection
/// would otherwise address the deleted id). Nothing happens when the tenant
/// has not been listed.
pub async fn forget(slot: &MarkedSlot, id: &str) {
    let mut held = slot.lock().await;
    if let Some(Ok(listing)) = held.as_mut()
        && listing.iter().any(|marked| marked.id == id)
    {
        Arc::make_mut(listing).retain(|marked| marked.id != id);
    }
}

/// Looks a rule up by its opentide marker (`opentide_uuid` in its
/// `meta:`) among the instance's rules, listed once per run.
#[derive(Debug)]
pub struct Lookup<'s> {
    /// The tenant's listing for the run.
    pub slot: MarkedSlot,
    /// The rule's UUID.
    pub uuid: &'s str,
    /// The ids bound to other rules
    /// ([`crate::connector::DeployRequest::bound_elsewhere`]): never this
    /// rule's, whatever marker they carry.
    pub bound: &'s [String],
}

impl<'s> Lookup<'s> {
    /// The lookup of the rule *uuid* over the tenant's listing in *slot*,
    /// never adopting the ids in *bound*; `None` when *uuid* is not a UUID,
    /// so no marker can name the rule.
    #[must_use]
    pub fn of(slot: &MarkedSlot, uuid: &'s str, bound: &'s [String]) -> Option<Self> {
        marker::is_uuid(uuid).then(|| Self {
            slot: Arc::clone(slot),
            uuid,
            bound,
        })
    }

    /// The ids of the instance's rules that carry the marker, but those
    /// bound to other rules, in listing order; `Ok(Err(message))` when the
    /// listing failed. A failed listing is never kept: the next lookup lists
    /// again. A tenant's failure (refused credentials, an instance that
    /// cannot be reached) is the `Err`, and is not kept either.
    ///
    /// # Errors
    ///
    /// The tenant's [`CodedError`].
    pub async fn ids(
        &self,
        client: &Client<'_>,
    ) -> Result<Result<Vec<String>, String>, CodedError> {
        let mut held = self.slot.lock().await;
        let listing = match held.as_ref() {
            Some(listing) => listing.clone(),
            None => {
                let listing = match client.list_marked().await {
                    Ok(listing) => Ok(Arc::new(listing)),
                    Err(Failure::Tenant(error)) => return Err(error),
                    Err(Failure::Api(error)) => Err(error.to_string()),
                };
                if listing.is_ok() {
                    *held = Some(listing.clone());
                }
                listing
            }
        };
        Ok(match listing {
            Ok(listing) => Ok(marker::ids_marked(&listing, self.uuid)
                .into_iter()
                .filter(|id| !self.bound.iter().any(|bound| bound == id))
                .map(str::to_owned)
                .collect()),
            Err(reason) => Err(format!(
                "the rules of the instance could not be listed ({reason})"
            )),
        })
    }

    /// Adds the rule this run just created, *id*, to the kept listing under
    /// the lookup's marker, so a later lookup of the same rule in the run
    /// finds it rather than creating it again. Nothing is kept when the
    /// tenant has not been listed yet: its listing will hold the rule.
    pub async fn created(&self, id: &str) {
        let mut held = self.slot.lock().await;
        if let Some(Ok(listing)) = held.as_mut() {
            Arc::make_mut(listing).push(Marked {
                id: id.to_owned(),
                uuids: vec![self.uuid.to_owned()],
            });
        }
    }
}

/// The bound rule no longer exists: forgotten when retiring it, left
/// [`RuleOutcome::missing`] for the adoption seam to look up, or else
/// created again. What was raised so far is dropped: it is about the lost
/// rule, or the text, which a create or the update of an adopted rule
/// compiles again. A failure (a DISABLEMENT whose text does not compile) is
/// dropped for the seam alone, which looks the rule up whatever its text, so
/// that a marked copy is disabled; where nothing looks it up, the failure
/// stays, with its warnings.
async fn gone(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut Traced,
) -> Result<(), CodedError> {
    if rule.adopting {
        outcome.failures.clear();
    }
    if outcome.failures.is_empty() {
        outcome.warnings.clear();
    }
    if rule.adopting {
        // The seam looks the rule up. A retired rule's binding is forgotten
        // with `google_secops_rule_missing` (the spec's Errors row); a create
        // the seam makes is said `google_secops_rule_recreated` there.
        outcome.missing = true;
        if rule.retiring {
            outcome.warn(
                RULE_MISSING,
                "the recorded rule no longer exists on the instance; its id is removed",
            );
            outcome.state = IdChange::Forget;
        }
        return Ok(());
    }
    if rule.retiring {
        outcome.warn(
            RULE_MISSING,
            "the recorded rule no longer exists on the instance; its id is removed",
        );
        outcome.state = IdChange::Forget;
        return Ok(());
    }
    outcome.warn(
        RULE_RECREATED,
        "the recorded rule no longer exists on the instance; creating it again",
    );
    if let Some((code, message)) = &rule.recreate_refusal {
        outcome.fail(code, message.clone());
        return Ok(());
    }
    create(client, rule, outcome).await
}

/// Whether a bound rule's failed request is Google's "no such rule": `404`
/// with `NOT_FOUND` in Google's error envelope. A `404` without it (a proxy's
/// page, an endpoint that is not the Chronicle API) is the route's, and
/// fails the rule. A project, location or instance that does not exist may
/// answer `NOT_FOUND` too, so the rule is gone only once the instance's rule
/// list confirms it ([`confirm_gone`], #3849).
pub(super) fn rule_not_found(error: &ApiError) -> bool {
    error.http_status == 404 && error.status == "NOT_FOUND"
}

/// The rule to retire is gone from the instance ([`rule_not_found`], then
/// [`confirm_gone`]): forgotten and said with [`RULE_MISSING`]. Nothing was
/// deleted, so the DELETION is gone already ([`deletion_found_gone`], #3849).
fn retired_gone(outcome: &mut Traced) {
    outcome.missing = true;
    outcome.warn(
        RULE_MISSING,
        "the recorded rule no longer exists on the instance; its id is removed",
    );
    outcome.state = IdChange::Forget;
}

/// A DELETION's request answered Google's `NOT_FOUND` (*error*): the rule's,
/// or a project, location or instance that does not exist. The instance's
/// rule list ([`Client::rule_listed`]) tells them apart (#3849): a list that
/// answers and does not name the rule confirms it gone ([`retired_gone`]); a
/// list that names it, or one that fails, fails the rule with *error* and
/// what the list showed, and keeps its id.
async fn confirm_gone(
    client: &Client<'_>,
    rule_id: &str,
    error: &ApiError,
    outcome: &mut Traced,
) -> Result<(), CodedError> {
    let shown = match client.rule_listed(rule_id).await {
        Ok(false) => {
            retired_gone(outcome);
            return Ok(());
        }
        Ok(true) => "the instance still lists the rule".to_owned(),
        Err(failure) => format!(
            "listing the instance's rules to confirm it gone failed ({})",
            api(failure)?.short()
        ),
    };
    outcome.fail(
        crate::tenant_codes::GOOGLE_SECOPS.request_failed,
        format!("{}; {shown}", error.short()),
    );
    Ok(())
}

/// Whether the *outcome* of a DELETION ([`Action::Delete`]) found the rule
/// gone from the instance already: its id forgotten with [`RULE_MISSING`],
/// which a DELETION raises only on Google's "no such rule" (`404` with
/// `NOT_FOUND` in Google's error envelope) that the instance's rule list
/// confirms ([`Client::rule_listed`]). Nothing was deleted (#3849). A DISABLEMENT
/// forgets a lost rule the same way, and is not a deletion.
pub fn deletion_found_gone(outcome: &RuleOutcome) -> bool {
    outcome.state == IdChange::Forget
        && outcome
            .warnings
            .iter()
            .any(|warning| warning.code == RULE_MISSING)
}

/// DELETION: archive the rule, or delete it without `force`.
async fn retire(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    outcome: &mut Traced,
) -> Result<(), CodedError> {
    if !rule.delete {
        return archive(client, rule_id, outcome).await;
    }
    if let Err(failure) = client.delete(rule_id).await {
        let error = api(failure)?;
        if error.refused_delete() {
            outcome.warn(
                "google_secops_delete_refused",
                format!(
                    "Google refused to delete rule {rule_id} (HTTP {} {}: {}); it is archived \
                     instead and keeps its binding",
                    error.http_status, error.status, error.message
                ),
            );
            return archive(client, rule_id, outcome).await;
        }
        if rule_not_found(&error) {
            return confirm_gone(client, rule_id, &error, outcome).await;
        }
        outcome.request_failed(&error);
        return Ok(());
    }
    outcome.state = IdChange::Forget;
    Ok(())
}

async fn archive(
    client: &Client<'_>,
    rule_id: &str,
    outcome: &mut Traced,
) -> Result<(), CodedError> {
    if let Err(failure) = disable_and_archive(client, rule_id).await {
        let error = api(failure)?;
        if rule_not_found(&error) {
            return confirm_gone(client, rule_id, &error, outcome).await;
        }
        outcome.request_failed(&error);
    }
    Ok(())
}

/// The rule *rule_id* disabled (`enabled`, `alerting` false) unless it is,
/// then archived, unless it is archived already: it stops running.
///
/// # Errors
///
/// The request that failed, as [`Client::request`].
pub(super) async fn disable_and_archive(client: &Client<'_>, rule_id: &str) -> Result<(), Failure> {
    let remote = client.get_deployment(rule_id).await?;
    if remote.get("archived").is_some_and(Json::is_true) {
        return Ok(());
    }
    let disabled = RunState::disabled();
    if disabled.differs_from(&remote) {
        client.update_deployment(rule_id, &disabled).await?;
    }
    client.set_archived(rule_id, true).await?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rule_ids_end_a_resource_name() {
        let id = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1";
        let name = Json::Str(format!(" projects/p/locations/eu/instances/i/rules/{id} "));
        assert_eq!(returned_rule_id(Some(&name)).as_deref(), Some(id));
        assert_eq!(
            returned_rule_id(Some(&Json::Str(id.to_owned()))).as_deref(),
            Some(id)
        );
        assert_eq!(
            returned_rule_id(Some(&Json::Str(
                "rules/ru_CFC80C6B-f918-42ed-8d5c-9518c13586c1".to_owned()
            ))),
            None
        );
        assert_eq!(
            returned_rule_id(Some(&Json::Str("rules/ru_1".to_owned()))),
            None
        );
        assert_eq!(returned_rule_id(Some(&Json::Int(1))), None);
        assert_eq!(returned_rule_id(None), None);
    }

    use opentide_compile::google_secops::{RunSettings, run_state};
    use opentide_compile::strategy::StatusStrategy;
    use opentide_schema::objects::platform::google_secops::RunFrequency;

    /// [`unchanged`] on a rule, its deployment and what the deploy writes.
    fn holds(rule: &Json, deployment: &Json, text: &str, scope: &str, state: &RunState) -> bool {
        let mut held = Object::new();
        held.insert("rule".into(), rule.clone());
        held.insert("deployment".into(), deployment.clone());
        let mut wanted = Object::new();
        wanted.insert("text".into(), Json::Str(text.into()));
        wanted.insert("scope".into(), Json::Str(scope.into()));
        wanted.insert("deployment".into(), Json::Object(state.body.clone()));
        unchanged(&Json::Object(held), &Json::Object(wanted))
    }

    #[test]
    fn a_member_in_a_form_google_does_not_document_reads_as_changed() {
        let (rule, deployment) = held();
        let live = run_state(
            &RunSettings {
                run_frequency: Some(RunFrequency::Live),
                ..RunSettings::default()
            },
            StatusStrategy::Release,
        );
        assert!(holds(&rule, &deployment, TEXT, "", &live));
        for (what, state) in [
            (
                "a string boolean",
                r#"{"enabled":"true","alerting":true,"runFrequency":"LIVE"}"#,
            ),
            (
                "a numeric boolean",
                r#"{"enabled":true,"alerting":1,"runFrequency":"LIVE"}"#,
            ),
            (
                "an object frequency",
                r#"{"enabled":true,"alerting":true,"runFrequency":{}}"#,
            ),
            (
                "a duration in minutes",
                r#"{"enabled":true,"alerting":true,"runFrequency":"LIVE",
                    "scheduleCustomizations":{"lateArrivingDataAdjustment":"30m"}}"#,
            ),
            (
                "a string schedule boolean",
                r#"{"enabled":true,"alerting":true,"runFrequency":"LIVE",
                    "scheduleCustomizations":{"ensureEnrichmentCompleteness":"false"}}"#,
            ),
            (
                "a schedule that is not an object",
                r#"{"enabled":true,"alerting":true,"runFrequency":"LIVE",
                    "scheduleCustomizations":"none"}"#,
            ),
            (
                "an archived flag that is a string",
                r#"{"enabled":true,"alerting":true,"archived":"false"}"#,
            ),
        ] {
            assert!(!holds(&rule, &json(state), TEXT, "", &live), "{what}");
        }
        // A scope or a text that is not a string.
        let odd = json(r#"{"text":"x","scope":7}"#);
        assert!(!holds(&odd, &deployment, "x", "", &live));
        let odd = json(r#"{"text":5}"#);
        assert!(!holds(&odd, &deployment, "5", "", &live));
        // A held rule or deployment that is not an object, and a missing half.
        assert!(!holds(&Json::Null, &deployment, TEXT, "", &live));
        assert!(!unchanged(&json("{}"), &json("{}")));
        let mut half = Object::new();
        half.insert("rule".into(), rule);
        assert!(!unchanged(&Json::Object(half), &json("{}")));
    }

    const TEXT: &str = "rule r {\n  events:\n    $e\n  condition:\n    $e\n}\n";
    const SCOPE: &str = "projects/p/locations/eu/instances/i/dataAccessScopes/s1";

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap()
    }

    fn release() -> RunState {
        run_state(&RunSettings::default(), StatusStrategy::Release)
    }

    /// The rule and the deployment Google answers after a RELEASE deploy.
    fn held() -> (Json, Json) {
        (
            json(
                r#"{"name":"rules/ru_1","text":"rule r {\n  events:\n    $e\n  condition:\n    $e\n}\n",
                    "etag":"e1","revisionId":"v_1","compilationState":"SUCCEEDED",
                    "createTime":"2026-01-01T00:00:00Z","author":"a"}"#,
            ),
            json(
                r#"{"name":"rules/ru_1/deployment","enabled":true,"alerting":true,
                    "executionState":"DEFAULT","runFrequency":"LIVE","archived":false,
                    "lastAlertStatusChangeTime":"2026-01-02T00:00:00Z"}"#,
            ),
        )
    }

    #[test]
    fn a_rule_held_as_sent_is_unchanged_whatever_google_writes_itself() {
        let (rule, deployment) = held();
        assert!(holds(&rule, &deployment, TEXT, "", &release()));
        // A false boolean is left out of Google's answer.
        let (rule, _) = held();
        let off = json(r#"{"executionState":"DEFAULT"}"#);
        assert!(holds(&rule, &off, TEXT, "", &RunState::disabled()));
    }

    #[test]
    fn each_field_the_deploy_sends_is_a_difference() {
        let (rule, deployment) = held();
        // The text, down to a byte.
        let edited = TEXT.replace("$e\n}", "$e \n}");
        assert!(!holds(&rule, &deployment, &edited, "", &release()));
        assert!(!holds(&json("{}"), &deployment, TEXT, "", &release()));
        // The run state.
        for held in [
            r#"{"enabled":false,"alerting":true}"#,
            r#"{"enabled":true,"alerting":false}"#,
            r#"{"enabled":true}"#,
            r"{}",
        ] {
            assert!(!holds(&rule, &json(held), TEXT, "", &release()), "{held}");
        }
        assert!(!holds(
            &rule,
            &json(r#"{"enabled":true,"alerting":true}"#),
            TEXT,
            "",
            &RunState::disabled()
        ));
        // An archived rule is unarchived by a deploy.
        let archived = json(r#"{"enabled":true,"alerting":true,"archived":true}"#);
        assert!(!holds(&rule, &archived, TEXT, "", &release()));
    }

    #[test]
    fn a_scope_is_compared_by_id_and_an_omitted_one_is_global() {
        let (mut rule, deployment) = held();
        let Json::Object(object) = &mut rule else {
            unreachable!()
        };
        object.insert("scope".into(), Json::Str(SCOPE.into()));
        assert!(holds(&rule, &deployment, TEXT, SCOPE, &release()));
        // Google names the project by number where the tenant names it by id.
        let numbered = "projects/1/locations/eu/instances/i/dataAccessScopes/s1";
        assert!(holds(&rule, &deployment, TEXT, numbered, &release()));
        assert!(holds(&rule, &deployment, TEXT, "s1", &release()));
        assert!(!holds(&rule, &deployment, TEXT, "s2", &release()));
        // A scope the deploy does not name is removed: a difference.
        assert!(!holds(&rule, &deployment, TEXT, "", &release()));
        // The rule is global and the deploy names one.
        let (global, deployment) = held();
        assert!(!holds(&global, &deployment, TEXT, SCOPE, &release()));
        // An empty scope on the rule is global too.
        let mut empty = global;
        let Json::Object(object) = &mut empty else {
            unreachable!()
        };
        object.insert("scope".into(), Json::Str(String::new()));
        assert!(holds(&empty, &deployment, TEXT, "", &release()));
    }

    #[test]
    fn the_run_frequency_and_schedule_count_only_when_the_deploy_names_one() {
        let (rule, deployment) = held();
        // Not named: the rule keeps its own, whatever it is.
        assert!(holds(&rule, &deployment, TEXT, "", &release()));
        let daily = run_state(
            &RunSettings {
                run_frequency: Some(RunFrequency::Daily),
                ..RunSettings::default()
            },
            StatusStrategy::Release,
        );
        assert!(!holds(&rule, &deployment, TEXT, "", &daily));
        let live = run_state(
            &RunSettings {
                run_frequency: Some(RunFrequency::Live),
                ..RunSettings::default()
            },
            StatusStrategy::Release,
        );
        assert!(holds(&rule, &deployment, TEXT, "", &live));
        // A schedule the rule holds that the deploy does not name is cleared.
        let scheduled = json(
            r#"{"enabled":true,"alerting":true,"runFrequency":"LIVE",
                "scheduleCustomizations":{"lateArrivingDataAdjustment":"1800s"}}"#,
        );
        assert!(!holds(&rule, &scheduled, TEXT, "", &live));
        // Durations compare by meaning, an absent boolean as false.
        let zeros = json(
            r#"{"enabled":true,"alerting":true,"runFrequency":"LIVE",
                "scheduleCustomizations":{"ensureEnrichmentCompleteness":false,
                                          "lateArrivingDataAdjustment":"0.000s"}}"#,
        );
        assert!(holds(&rule, &zeros, TEXT, "", &live));
    }
}
