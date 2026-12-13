//! Deploys YARA-L rules to Google Security Operations.
//!
//! Google assigns every rule an id (`ru_<uuid>`) at create time; deployment
//! state keeps it, and every create, update, disable, archive and delete is
//! planned from it: deploy never lists rules nor finds one by name. Each
//! create and each text update is compiled by `verifyRuleText` first; an
//! unchanged text is never sent again, so the rule keeps its revision. A
//! bound rule is unarchived first, and its text, `scope` and run state are
//! each updated only where they differ. `PREVIEW` runs the rule without
//! alerting, `RELEASE` and `UNIVERSAL` alert, `DISABLEMENT` disables it, and
//! `DELETION` archives it, or deletes it without `force` when the tenant
//! asks (archiving it when Google refuses). A create is never sent again
//! after a 5xx or no answer.

use opentide_compile::Json;
use opentide_compile::google_secops::{RunState, scope_id};
use opentide_schema::objects::platform::google_secops::assemble::AssembledRule;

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

/// Whether a write would change nothing: the tenant holds the rule, as its
/// two read endpoints answer it (`rule`: `GET rules/<id>`, `deployment`:
/// `GET rules/<id>/deployment`), as a deploy would write it.
///
/// A deploy writes three things, each a merge (`PATCH` with an
/// `updateMask`), so only what it sends is compared:
///
/// - the rule `text`, exactly (every text change is a new revision);
/// - the `scope`, by scope id; an empty `scope` is the global rule, so a
///   scope the rule holds that the deploy does not name is a difference;
/// - the run state ([`RunState::changes`]): `enabled` and `alerting`, a
///   missing boolean being `false`, and `runFrequency` with its schedule
///   only when the deploy names one (without it the rule keeps its own).
///
/// An archived rule is a difference: a deploy unarchives it first. The
/// `etag`, the revision, the compilation and execution state and every
/// other field Google writes itself are not compared.
pub fn unchanged(
    rule: &Json,
    deployment: &Json,
    text: &str,
    scope: &str,
    run_state: &RunState,
) -> bool {
    if deployment.get("archived").is_some_and(Json::is_true) {
        return false;
    }
    if rule.get("text").and_then(Json::as_str) != Some(text) {
        return false;
    }
    let held = rule
        .get("scope")
        .filter(|value| value.is_filled())
        .map(Json::to_text)
        .unwrap_or_default();
    // Compared by scope id: Google may name the project by number where the
    // tenant names it by id, and a rule's scope is always in its own instance.
    scope_id(&held) == scope_id(scope) && !run_state.differs_from(deployment)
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
) -> Result<RuleOutcome, CodedError> {
    let client = Client::new(cx, auth, endpoint, instance);
    let mut outcome = RuleOutcome {
        state: IdChange::Keep,
        warnings: Vec::new(),
        failures: Vec::new(),
        unchanged: false,
    };
    let run = match &rule.action {
        Action::Delete(rule_id) => retire(&client, rule, rule_id, &mut outcome).await,
        Action::Create => create(&client, rule, &mut outcome).await,
        Action::Update(rule_id) => update(&client, rule, rule_id, &mut outcome).await,
    };
    run.map(|()| outcome)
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
    outcome: &mut RuleOutcome,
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

fn create_no_id(outcome: &mut RuleOutcome, assembled: &AssembledRule, answer: &str) {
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
    outcome: &mut RuleOutcome,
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
    outcome: &mut RuleOutcome,
) -> Result<(), CodedError> {
    let disabling = rule.disabling;
    let (remote, mut deployment) = match read_bound(client, rule_id).await {
        Ok(read) => read,
        Err(failure) => {
            let error = api(failure)?;
            if error.not_found() {
                return gone(client, rule, outcome).await;
            }
            outcome.request_failed(&error);
            return Ok(());
        }
    };
    health(&remote, &deployment, outcome);
    let archived = deployment.get("archived").is_some_and(Json::is_true);
    if disabling && archived {
        // Held as a deploy leaves it: archived rules are not touched.
        outcome.unchanged = true;
        return Ok(());
    }
    let wanted = rule.scope.clone().unwrap_or_default();
    if unchanged(
        &remote,
        &deployment,
        &rule.assembled.text,
        &wanted,
        &rule.run_state,
    ) {
        outcome.unchanged = true;
        return Ok(());
    }
    let mut allowed: Vec<String> = match remote.get("allowedRunFrequencies") {
        Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
        _ => Vec::new(),
    };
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
            outcome.deployment_failed(rule_id, &api(failure)?);
            return Ok(());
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
                if error.not_found() {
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
    outcome: &mut RuleOutcome,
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
        if error.not_found() {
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
        outcome.deployment_failed(rule_id, &api(failure)?);
    }
    Ok(())
}

/// The warning a rule to retire raises when the tenant lost it: its id is
/// forgotten (`IdChange::Forget`, and the command line's deployment state
/// follows, [`crate::deploy::outcome::StateChange::of_partial`]).
pub const RULE_MISSING: &str = "google_secops_rule_missing";

/// The bound rule no longer exists: create it again, or forget it when
/// retiring it.
async fn gone(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), CodedError> {
    if rule.retiring {
        outcome.warn(
            RULE_MISSING,
            "the recorded rule no longer exists on the instance; its id is removed",
        );
        outcome.state = IdChange::Forget;
        return Ok(());
    }
    outcome.warn(
        "google_secops_rule_recreated",
        "the recorded rule no longer exists on the instance; creating it again",
    );
    if let Some((code, message)) = &rule.recreate_refusal {
        outcome.fail(code, message.clone());
        return Ok(());
    }
    create(client, rule, outcome).await
}

/// DELETION: archive the rule, or delete it without `force`.
async fn retire(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    outcome: &mut RuleOutcome,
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
        if !error.not_found() {
            outcome.request_failed(&error);
            return Ok(());
        }
    }
    outcome.state = IdChange::Forget;
    Ok(())
}

async fn archive(
    client: &Client<'_>,
    rule_id: &str,
    outcome: &mut RuleOutcome,
) -> Result<(), CodedError> {
    let steps = async {
        let remote = client.get_deployment(rule_id).await?;
        if remote.get("archived").is_some_and(Json::is_true) {
            return Ok(());
        }
        let disabled = RunState::disabled();
        if disabled.differs_from(&remote) {
            client.update_deployment(rule_id, &disabled).await?;
        }
        client.set_archived(rule_id, true).await?;
        Ok::<(), Failure>(())
    };
    if let Err(failure) = steps.await {
        let error = api(failure)?;
        if error.not_found() {
            outcome.warn(
                RULE_MISSING,
                "the recorded rule no longer exists on the instance; its id is removed",
            );
            outcome.state = IdChange::Forget;
        } else {
            outcome.request_failed(&error);
        }
    }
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
        assert!(unchanged(&rule, &deployment, TEXT, "", &release()));
        // A false boolean is left out of Google's answer.
        let (rule, _) = held();
        let off = json(r#"{"executionState":"DEFAULT"}"#);
        assert!(unchanged(&rule, &off, TEXT, "", &RunState::disabled()));
    }

    #[test]
    fn each_field_the_deploy_sends_is_a_difference() {
        let (rule, deployment) = held();
        // The text, down to a byte.
        let edited = TEXT.replace("$e\n}", "$e \n}");
        assert!(!unchanged(&rule, &deployment, &edited, "", &release()));
        assert!(!unchanged(&json("{}"), &deployment, TEXT, "", &release()));
        // The run state.
        for held in [
            r#"{"enabled":false,"alerting":true}"#,
            r#"{"enabled":true,"alerting":false}"#,
            r#"{"enabled":true}"#,
            r"{}",
        ] {
            assert!(
                !unchanged(&rule, &json(held), TEXT, "", &release()),
                "{held}"
            );
        }
        assert!(!unchanged(
            &rule,
            &json(r#"{"enabled":true,"alerting":true}"#),
            TEXT,
            "",
            &RunState::disabled()
        ));
        // An archived rule is unarchived by a deploy.
        let archived = json(r#"{"enabled":true,"alerting":true,"archived":true}"#);
        assert!(!unchanged(&rule, &archived, TEXT, "", &release()));
    }

    #[test]
    fn a_scope_is_compared_by_id_and_an_omitted_one_is_global() {
        let (mut rule, deployment) = held();
        let Json::Object(object) = &mut rule else {
            unreachable!()
        };
        object.insert("scope".into(), Json::Str(SCOPE.into()));
        assert!(unchanged(&rule, &deployment, TEXT, SCOPE, &release()));
        // Google names the project by number where the tenant names it by id.
        let numbered = "projects/1/locations/eu/instances/i/dataAccessScopes/s1";
        assert!(unchanged(&rule, &deployment, TEXT, numbered, &release()));
        assert!(unchanged(&rule, &deployment, TEXT, "s1", &release()));
        assert!(!unchanged(&rule, &deployment, TEXT, "s2", &release()));
        // A scope the deploy does not name is removed: a difference.
        assert!(!unchanged(&rule, &deployment, TEXT, "", &release()));
        // The rule is global and the deploy names one.
        let (global, deployment) = held();
        assert!(!unchanged(&global, &deployment, TEXT, SCOPE, &release()));
        // An empty scope on the rule is global too.
        let mut empty = global;
        let Json::Object(object) = &mut empty else {
            unreachable!()
        };
        object.insert("scope".into(), Json::Str(String::new()));
        assert!(unchanged(&empty, &deployment, TEXT, "", &release()));
    }

    #[test]
    fn the_run_frequency_and_schedule_count_only_when_the_deploy_names_one() {
        let (rule, deployment) = held();
        // Not named: the rule keeps its own, whatever it is.
        assert!(unchanged(&rule, &deployment, TEXT, "", &release()));
        let daily = run_state(
            &RunSettings {
                run_frequency: Some(RunFrequency::Daily),
                ..RunSettings::default()
            },
            StatusStrategy::Release,
        );
        assert!(!unchanged(&rule, &deployment, TEXT, "", &daily));
        let live = run_state(
            &RunSettings {
                run_frequency: Some(RunFrequency::Live),
                ..RunSettings::default()
            },
            StatusStrategy::Release,
        );
        assert!(unchanged(&rule, &deployment, TEXT, "", &live));
        // A schedule the rule holds that the deploy does not name is cleared.
        let scheduled = json(
            r#"{"enabled":true,"alerting":true,"runFrequency":"LIVE",
                "scheduleCustomizations":{"lateArrivingDataAdjustment":"1800s"}}"#,
        );
        assert!(!unchanged(&rule, &scheduled, TEXT, "", &live));
        // Durations compare by meaning, an absent boolean as false.
        let zeros = json(
            r#"{"enabled":true,"alerting":true,"runFrequency":"LIVE",
                "scheduleCustomizations":{"ensureEnrichmentCompleteness":false,
                                          "lateArrivingDataAdjustment":"0.000s"}}"#,
        );
        assert!(unchanged(&rule, &zeros, TEXT, "", &live));
    }
}
