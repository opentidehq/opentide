//! `opentide drift`'s read-back of a Google SecOps rule (drift 1.3).
//!
//! The reads are the ones a deploy makes on a bound rule: `GET rules/<id>`
//! and `GET rules/<id>/deployment`, by the id deployment state records.
//! The latest revision is what the first answers, and `revisionId` is never
//! compared. Nothing is written.
//!
//! **The verdict is the deploy's own check** ([`holds`]: [`unchanged`](super::deploy::unchanged) and
//! the archived rule a `DISABLEMENT` leaves alone), called on what the tenant
//! answered ([`held_of`]) and on what a deploy would write ([`expected_of`]).
//! [`explain`] only lists the members that differ.
//!
//! - A `404` that names the rule is a missing rule. Any other `404` is the
//!   route's (an instance or a region that is not there), and every rule of
//!   the tenant would read alike: `not_reached` for the rest of the tenant.
//!   `401` and `403` stop the tenant the same way.
//! - An answer the auditor cannot read as a rule and its deployment is
//!   `unreadable`, never in sync ([`held_of`]).
//! - A rule expected disabled is in sync when held disabled, as the deploy
//!   sets it, or absent: the disable creates nothing for a rule it does not
//!   find. An archived rule is left as it is.
//! - A `DELETION` expects the rule absent when the tenant's `deletion` is
//!   `delete`, and archived (what the deploy leaves, and keeps its binding)
//!   when it is `archive`.

use opentide_compile::Json;
use opentide_compile::google_secops::{
    RunSettings, RunState, protobuf_seconds, run_state, scope_id,
};
use opentide_compile::strategy::StatusStrategy;
use opentide_core::json::Object;

use crate::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, BoxFuture, Expect, TenantContext,
};
use crate::drift::{Difference, Profile, diff, no_default, no_seconds};

use super::client::{ApiError, Client, Failure};
use super::deploy::{holds, left_archived};
use super::{GoogleSecops, Instance};

/// What the comparison lists ([`explain`]): the members `unchanged`
/// compares, each in the form Google stores it (`comparable`). Everything
/// else Google writes itself, and is not in the compared document at all, so
/// the profile names no `server` member; the rule's `text` and the
/// scope's id are the repository's own, so nothing is a secret.
pub const DRIFT: Profile = Profile {
    owned: None,
    server: &[],
    report_added: false,
    default: no_default,
    omitted: no_default,
    required: &[],
    null_is_absent: false,
    empties_equal: false,
    false_is_empty: true,
    durations: &[],
    seconds: no_seconds,
    sets: &[],
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    secrets: &[],
};

/// What a deploy writes, as [`unchanged`](super::deploy::unchanged) reads
/// it: `{"text", "scope", "deployment"}`, from a plan payload ([`body`], the
/// dry run's body for the rule: `text` and the `run_state` its status
/// deploys) and the tenant's scope (`None`: the rule is global). A
/// disabling rule always carries the disabled run state, as the deploy sends
/// it whatever the payload was planned with. `None` for a body with no
/// `text` or a `run_state` that is not `{"body": object}`.
///
/// [`body`]: AuditRequest::body
pub fn expected_of(body: &Json, scope: Option<&str>, disabling: bool) -> Option<Json> {
    let text = body.get("text")?.as_str()?;
    let deployment = if disabling {
        RunState::disabled().body
    } else if let Some(state) = body.get("run_state") {
        state.get("body")?.as_object()?.clone()
    } else {
        // A body with the text alone runs as a RELEASE does.
        run_state(&RunSettings::default(), StatusStrategy::Release).body
    };
    let mut expected = Object::new();
    expected.insert("text".into(), Json::Str(text.to_owned()));
    expected.insert(
        "scope".into(),
        Json::Str(scope.unwrap_or_default().to_owned()),
    );
    expected.insert("deployment".into(), Json::Object(deployment));
    Some(Json::Object(expected))
}

/// What the tenant answered, as [`unchanged`](super::deploy::unchanged)
/// takes it: `{"rule", "deployment"}`. `None` when the answers are not a
/// rule (an object with a `text`) and its deployment (an object with its
/// `name`, which Google's reference marks required): the auditor cannot
/// read what it was given, which the client turns a body that is not a JSON
/// object into an empty one for.
pub fn held_of(rule: &Json, deployment: &Json) -> Option<Json> {
    rule.get("text")?.as_str()?;
    deployment.get("name")?.as_str()?;
    let mut held = Object::new();
    held.insert("rule".into(), rule.clone());
    held.insert("deployment".into(), deployment.clone());
    Some(Json::Object(held))
}

/// A boolean as Google stores it: left out is `false`; a value that is not a
/// boolean stays as it is, so that it differs from what a deploy sends.
fn flag(value: Option<&Json>) -> Json {
    match value {
        None | Some(Json::Null) => Json::Bool(false),
        Some(value) => value.clone(),
    }
}

/// A protobuf `Duration` in seconds, left out is `0`; a value that is not
/// one stays as it is.
fn seconds(value: Option<&Json>) -> Json {
    match value {
        None | Some(Json::Null) => Json::from(0.0),
        Some(value) => protobuf_seconds(Some(value)).map_or_else(|| value.clone(), Json::from),
    }
}

/// The members `unchanged` compares, of `text`, `scope` and a deployment:
/// the text exactly, the scope by id, `archived`, `enabled` and `alerting`
/// as stored, and `runFrequency` with its schedule only when `frequency`
/// (the deploy names one; without it the rule keeps its own).
fn comparable(
    text: Option<&Json>,
    scope: Option<&Json>,
    deployment: &Json,
    frequency: bool,
) -> Json {
    let mut view = Object::new();
    view.insert("text".into(), text.cloned().unwrap_or(Json::Null));
    view.insert(
        "scope".into(),
        match scope {
            None | Some(Json::Null) => Json::Str(String::new()),
            Some(Json::Str(scope)) => Json::Str(scope_id(scope).to_owned()),
            Some(other) => other.clone(),
        },
    );
    for key in ["archived", "enabled", "alerting"] {
        view.insert(key.into(), flag(deployment.get(key)));
    }
    if frequency {
        if let Some(held) = deployment
            .get("runFrequency")
            .filter(|held| !held.is_null())
        {
            view.insert("runFrequency".into(), held.clone());
        }
        let custom = deployment.get("scheduleCustomizations");
        let mut schedule = Object::new();
        let at = |key: &str| custom.and_then(|custom| custom.get(key));
        schedule.insert(
            "ensureEnrichmentCompleteness".into(),
            flag(at("ensureEnrichmentCompleteness")),
        );
        schedule.insert(
            "lateArrivingDataAdjustment".into(),
            seconds(at("lateArrivingDataAdjustment")),
        );
        view.insert("scheduleCustomizations".into(), Json::Object(schedule));
    }
    Json::Object(view)
}

/// The members of `held` that differ from `expected`
/// ([`expected_of`]'s answer), each in the form Google stores it.
/// A rule the deploy would write and this finds no member in is still
/// drifted, with none listed.
pub fn explain(expected: &Json, held: &Json) -> Vec<Difference> {
    let wanted = expected.get("deployment").unwrap_or(&Json::Null);
    let frequency = wanted.get("runFrequency").is_some();
    let sent = comparable(
        expected.get("text"),
        expected.get("scope"),
        wanted,
        frequency,
    );
    let (Some(rule), Some(deployment)) = (held.get("rule"), held.get("deployment")) else {
        return Vec::new();
    };
    let observed = comparable(rule.get("text"), rule.get("scope"), deployment, frequency);
    // `sent` never holds `archived: true`: a deploy unarchives the rule.
    diff(&sent, &observed, &DRIFT)
}

/// Whether the tenant's deploy retires a rule by archiving it (the default)
/// and not by deleting it (`deletion = "delete"`).
pub fn archives(tenant: &crate::Tenant) -> bool {
    tenant
        .setup
        .get("deletion")
        .and_then(crate::Credential::secret)
        .is_none_or(|value| value.expose() != "delete")
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has
/// none, as [`held_of`] builds it): [`holds`] decides, [`explain`] lists the
/// members, and `scope` is the tenant's data access scope as the deploy
/// writes it. The read-back's whole comparison, apart from the read, which
/// the parity fixtures run.
///
/// # Errors
///
/// [`AuditFailure::Unreadable`] when `held` is not what [`held_of`]
/// builds; [`AuditFailure::Crashed`] when the request's body is not what a
/// deploy would send ([`expected_of`]).
pub fn audit_held(
    request: &AuditRequest,
    scope: Option<&str>,
    archives: bool,
    held: Option<&Json>,
) -> Result<Audit, AuditError> {
    if let Some(held) = held
        && !(held
            .get("rule")
            .is_some_and(|rule| rule.get("text").and_then(Json::as_str).is_some())
            && held.get("deployment").and_then(Json::as_object).is_some())
    {
        return Err(AuditError::new(AuditFailure::Unreadable));
    }
    let is_archived = |held: &Json| {
        held.get("deployment")
            .is_some_and(|deployment| left_archived(deployment, true))
    };
    match request.expect {
        // What a retire leaves when it archives is an archived rule: held so,
        // the rule is as a deploy leaves it.
        Expect::Absent => Ok(Audit::of(
            Expect::Absent,
            held.filter(|held| !(archives && is_archived(held))),
            |_| false,
            |_| Vec::new(),
        )),
        // A disable creates nothing for a rule it does not find.
        Expect::Present if request.disabled && held.is_none() => Ok(Audit {
            found: None,
            state: AuditState::InSync,
            differences: Vec::new(),
            held: None,
        }),
        Expect::Present => {
            let expected = expected_of(&request.body, scope, request.disabled)
                .ok_or(AuditError::new(AuditFailure::Crashed))?;
            Ok(Audit::of(
                Expect::Present,
                held,
                |held| !holds(held, &expected, request.disabled),
                |held| explain(&expected, held),
            ))
        }
    }
}

/// What a failed read is: `None` for a rule Google does not find (a `404`
/// whose message names the rule), else the failure, by its class and status.
fn read_failed(failure: Failure, rule_id: &str) -> Option<AuditError> {
    match failure {
        Failure::Tenant(error) => Some(AuditError::of(&error.error)),
        Failure::Api(error) if error.not_found() => {
            if names_rule(&error, rule_id) {
                None
            } else {
                Some(AuditError::with_status(AuditFailure::Route, 404))
            }
        }
        Failure::Api(error) => Some(AuditError::answered(error.http_status)),
    }
}

/// Whether Google's message names the rule: its answer for a rule it does not
/// have, as against an instance, a region or a route it does not have.
fn names_rule(error: &ApiError, rule_id: &str) -> bool {
    !rule_id.is_empty() && error.message.contains(rule_id)
}

/// The rule and its deployment, read as a deploy reads them: `None` for a
/// rule Google does not find.
async fn read(client: &Client<'_>, rule_id: &str) -> Result<Option<Json>, AuditError> {
    let rule = match client.get_rule(rule_id).await {
        Ok(rule) => rule,
        Err(failure) => return read_failed(failure, rule_id).map_or(Ok(None), Err),
    };
    let deployment = match client.get_deployment(rule_id).await {
        Ok(deployment) => deployment,
        Err(failure) => return read_failed(failure, rule_id).map_or(Ok(None), Err),
    };
    held_of(&rule, &deployment)
        .map(Some)
        .ok_or(AuditError::new(AuditFailure::Unreadable))
}

impl crate::connector::Auditor for GoogleSecops {
    /// `GET rules/<id>?view=FULL` and `GET rules/<id>/deployment`, the reads a
    /// deploy makes on a bound rule, and the verdict of the deploy's own
    /// check ([`holds`]). [`explain`] lists the members that differ.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        Box::pin(async move {
            let instance = Instance::of(cx.tenant).map_err(|error| AuditError::of(&error))?;
            let authorizer = self
                .authorizer(cx.tenant)
                .map_err(|error| AuditError::of(&error.error))?;
            let client = Client::new(cx, &authorizer, &instance.endpoint, &instance.resource);
            let held = read(&client, &request.rule_id).await?;
            audit_held(
                request,
                instance.scope(cx.tenant).as_deref(),
                archives(cx.tenant),
                held.as_ref(),
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap_or_else(|error| panic!("{error}"))
    }

    fn api(status: u16, message: &str) -> ApiError {
        ApiError {
            earlier_copy_may_have_run: false,
            method: "GET".to_owned(),
            path: "rules/ru_1".to_owned(),
            http_status: status,
            status: String::new(),
            message: message.to_owned(),
        }
    }

    /// A `404` that names the rule is a missing rule; one that does not is
    /// the route's, and so is one with no message to say.
    #[test]
    fn a_404_is_a_missing_rule_only_when_it_names_the_rule() {
        let failed = |message: &str| read_failed(Failure::Api(api(404, message)), "ru_1");
        assert_eq!(failed("rule ru_1 not found"), None);
        let route = Some(AuditError::with_status(AuditFailure::Route, 404));
        assert_eq!(failed("instance not found"), route);
        assert_eq!(failed(""), route);
        // An empty id is named by every message: never a missing rule.
        assert_eq!(read_failed(Failure::Api(api(404, "anything")), ""), route);
        // Any other status is not a missing rule.
        assert_eq!(
            read_failed(Failure::Api(api(500, "rule ru_1")), "ru_1"),
            Some(AuditError::with_status(AuditFailure::Unavailable, 500))
        );
        assert_eq!(
            read_failed(Failure::Api(api(400, "rule ru_1")), "ru_1"),
            Some(AuditError::with_status(AuditFailure::Refused, 400))
        );
        assert_eq!(
            read_failed(Failure::Api(api(200, "not json")), "ru_1"),
            Some(AuditError::with_status(AuditFailure::Unreadable, 200))
        );
    }

    /// The tenant's failures stop the tenant: its credentials, its route.
    #[test]
    fn a_refused_credential_and_a_route_404_stop_the_tenant() {
        let refused = read_failed(
            Failure::Tenant(
                crate::error::ConnectorError::Authentication {
                    platform: "google_secops".to_owned(),
                    tenant: "t".to_owned(),
                    message: "refused".to_owned(),
                    detail: None,
                    status: Some(403),
                }
                .into(),
            ),
            "ru_1",
        )
        .unwrap();
        assert_eq!(refused.class, AuditFailure::Authentication);
        assert_eq!(refused.status, Some(403));
        assert!(refused.stops_the_tenant());
        assert!(
            read_failed(Failure::Api(api(404, "")), "ru_1")
                .unwrap()
                .stops_the_tenant()
        );
    }

    /// An answer that is not a rule with a `text` and a deployment with its
    /// `name` is not read.
    #[test]
    fn an_answer_that_is_not_a_rule_and_its_deployment_is_not_held() {
        let rule = json(r#"{"text": "rule a {}"}"#);
        let deployment = json(r#"{"name": "rules/ru_1/deployment"}"#);
        assert!(held_of(&rule, &deployment).is_some());
        assert!(held_of(&json("{}"), &deployment).is_none());
        assert!(held_of(&json(r#"{"text": 7}"#), &deployment).is_none());
        assert!(held_of(&rule, &json("{}")).is_none());
        assert!(held_of(&rule, &json(r#"{"name": 7}"#)).is_none());
    }

    fn request(body: &str, expect: Expect, disabled: bool) -> AuditRequest {
        AuditRequest {
            uuid: None,
            rule_id: "ru_1".to_owned(),
            expect,
            disabled,
            body: json(body),
            compiled: None,
        }
    }

    const BODY: &str = r#"{"text": "rule a {}",
        "run_state": {"mask": "enabled,alerting", "body": {"enabled": true, "alerting": true}}}"#;

    fn held(text: &str, deployment: &str) -> Json {
        json(&format!(
            r#"{{"rule": {{"text": "{text}"}},
                "deployment": {{"name": "rules/ru_1/deployment", {deployment}}}}}"#
        ))
    }

    #[test]
    fn the_expected_body_is_what_a_deploy_writes() {
        let body = json(BODY);
        let expected = expected_of(&body, Some("projects/p/dataAccessScopes/s"), false).unwrap();
        assert_eq!(
            expected,
            json(
                r#"{"text": "rule a {}", "scope": "projects/p/dataAccessScopes/s",
                    "deployment": {"enabled": true, "alerting": true}}"#
            )
        );
        // A disabling rule carries the disabled state whatever was planned.
        let disabled = expected_of(&body, None, true).unwrap();
        assert_eq!(
            disabled.get("deployment"),
            Some(&json(r#"{"enabled": false, "alerting": false}"#))
        );
        assert_eq!(disabled.get("scope"), Some(&Json::Str(String::new())));
        // A body with the text alone runs as a RELEASE does.
        let text_only = expected_of(&json(r#"{"text": "t"}"#), None, false).unwrap();
        assert_eq!(
            text_only.get("deployment"),
            Some(&json(r#"{"enabled": true, "alerting": true}"#))
        );
        // Not a body a deploy sends.
        assert!(expected_of(&json("{}"), None, false).is_none());
        assert!(expected_of(&json(r#"{"text": "t", "run_state": {}}"#), None, false).is_none());
        assert!(
            expected_of(
                &json(r#"{"text": "t", "run_state": {"body": 1}}"#),
                None,
                false
            )
            .is_none()
        );
    }

    #[test]
    fn a_rule_the_deploy_would_not_write_is_in_sync_and_one_it_would_is_drifted() {
        let request = request(BODY, Expect::Present, false);
        let same = held("rule a {}", r#""enabled": true, "alerting": true"#);
        let audit = audit_held(&request, None, true, Some(&same)).unwrap();
        assert_eq!(audit.state, AuditState::InSync);
        assert!(audit.differences.is_empty());
        let edited = held("rule b {}", r#""enabled": true, "alerting": true"#);
        let audit = audit_held(&request, None, true, Some(&edited)).unwrap();
        assert_eq!(audit.state, AuditState::Drifted);
        assert_eq!(audit.differences.len(), 1);
        assert_eq!(audit.differences[0].path, "text");
        // Absent: missing.
        let audit = audit_held(&request, None, true, None).unwrap();
        assert_eq!(audit.state, AuditState::Missing);
    }

    #[test]
    fn a_held_answer_that_is_not_a_rule_and_its_deployment_is_unreadable() {
        let request = request(BODY, Expect::Present, false);
        for held in [
            json("{}"),
            json(r#"{"rule": {"text": "rule a {}"}}"#),
            json(r#"{"rule": {"text": 1}, "deployment": {}}"#),
            json(r#"{"rule": {"text": "rule a {}"}, "deployment": 1}"#),
        ] {
            assert_eq!(
                audit_held(&request, None, true, Some(&held)),
                Err(AuditError::new(AuditFailure::Unreadable)),
                "{held:?}"
            );
        }
        // A body no deploy sends is no comparison.
        let bad = request_with_body("{}");
        assert_eq!(
            audit_held(&bad, None, true, Some(&held("t", r#""enabled": true"#))),
            Err(AuditError::new(AuditFailure::Crashed))
        );
    }

    fn request_with_body(body: &str) -> AuditRequest {
        request(body, Expect::Present, false)
    }

    /// DISABLEMENT: held disabled or absent is in sync, an enabled rule is
    /// not, and an archived rule is left as it is.
    #[test]
    fn a_rule_expected_disabled_is_in_sync_held_disabled_archived_or_absent() {
        let request = request(BODY, Expect::Present, true);
        let state = |held: Option<&Json>| audit_held(&request, None, true, held).unwrap().state;
        assert_eq!(state(None), AuditState::InSync);
        let off = held("rule a {}", r#""archived": false"#);
        assert_eq!(state(Some(&off)), AuditState::InSync);
        let on = held("rule a {}", r#""enabled": true, "alerting": true"#);
        assert_eq!(state(Some(&on)), AuditState::Drifted);
        let archived = held("rule other {}", r#""enabled": true, "archived": true"#);
        assert_eq!(state(Some(&archived)), AuditState::InSync);
        // Only a disable leaves it: a rule to deploy that is archived is drift.
        let deploy = self::request(BODY, Expect::Present, false);
        let held = held(
            "rule a {}",
            r#""enabled": true, "alerting": true, "archived": true"#,
        );
        let audit = audit_held(&deploy, None, true, Some(&held)).unwrap();
        assert_eq!(audit.state, AuditState::Drifted);
        assert_eq!(audit.differences[0].path, "archived");
    }

    /// DELETION: an archived rule is what the deploy leaves when it
    /// archives; a deploy that deletes expects it gone.
    #[test]
    fn a_deleted_rule_is_absent_or_archived_as_the_tenant_retires_it() {
        let request = request(BODY, Expect::Absent, false);
        let live = held("rule a {}", r#""enabled": false"#);
        let archived = held("rule a {}", r#""archived": true"#);
        let state = |archives: bool, held: Option<&Json>| {
            audit_held(&request, None, archives, held).unwrap().state
        };
        assert_eq!(state(true, None), AuditState::InSync);
        assert_eq!(state(true, Some(&archived)), AuditState::InSync);
        assert_eq!(state(true, Some(&live)), AuditState::Lingering);
        assert_eq!(state(false, None), AuditState::InSync);
        assert_eq!(state(false, Some(&archived)), AuditState::Lingering);
        assert_eq!(state(false, Some(&live)), AuditState::Lingering);
    }
}
