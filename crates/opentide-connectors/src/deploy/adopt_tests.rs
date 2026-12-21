//! Tests of [`super`]: none, one, several and a failed lookup, under each
//! operation, and a request that does not adopt.

use std::cell::{Cell, RefCell};

use super::*;
use crate::ConnectorError;
use crate::connector::DeployScope;
use crate::deploy::outcome::{IdKind, Keeps, Plan, RemoteId, RuleOutcome, StateChange, settle};

const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

const CODES: Codes = Codes {
    product: "Acme",
    adopted: "acme_rule_adopted",
    duplicated: "acme_rule_duplicated",
};

fn request(operation: Operation) -> DeployRequest {
    DeployRequest::new(UUID, operation, b"{}".to_vec()).adopting()
}

fn ids(ids: &[&str]) -> Result<Vec<String>, DeployError> {
    Ok(ids.iter().map(|id| (*id).to_owned()).collect())
}

/// [`deploy`] with *found* as the lookup's answer and an `apply` that answers
/// *answer* (`Ok` an outcome of the request's operation with that id), and
/// the targets `apply` was called with.
fn run(
    request: &DeployRequest,
    found: Result<Vec<String>, DeployError>,
    answer: Result<DeployOutcome, DeployError>,
) -> (Result<DeployOutcome, DeployError>, Vec<Target>, usize) {
    let applied = RefCell::new(Vec::new());
    let looked = Cell::new(0);
    let result = crate::runtime::block_on(deploy(
        &CODES,
        request,
        async {
            looked.set(looked.get() + 1);
            found
        },
        |target| {
            applied.borrow_mut().push(target);
            async { answer }
        },
    ))
    .unwrap();
    (result, applied.into_inner(), looked.get())
}

fn adopted_event(id: &str) -> DeployEvent {
    DeployEvent::new("acme_rule_adopted").with_field("rule_id", id)
}

fn text_plan() -> Plan<'static> {
    Plan {
        stored: None,
        keeps: Keeps {
            id: IdKind::Text,
            gone_without_id: false,
        },
        refusal: None,
        absent_on_not_found: false,
    }
}

#[test]
fn none_found_creates_and_records_the_created_id_without_an_adoption_event() {
    let created = DeployOutcome::new(Some("new-1".into()), Operation::Create);
    let (result, targets, looked) = run(&request(Operation::Create), ids(&[]), Ok(created.clone()));
    assert_eq!(looked, 1);
    assert_eq!(targets, [Target::Create]);
    let done = result.unwrap();
    assert_eq!(done, created);
    assert!(done.events.is_empty());
}

#[test]
fn one_found_is_adopted_its_id_recorded_and_the_event_raised_first() {
    for operation in [Operation::Create, Operation::Disable] {
        // The connector's answer for an update by id: the id it was given
        // still names the rule (a by-id connector's `Keep`), and an event of
        // its own.
        let answer = DeployOutcome::with_id_change(IdChange::Keep, "r-7", Operation::Update)
            .with_events(vec![DeployEvent::new("acme_rule_updated")]);
        let (result, targets, looked) = run(&request(operation), ids(&[" r-7 "]), Ok(answer));
        assert_eq!(looked, 1, "{operation:?}");
        assert_eq!(targets, [Target::Existing("r-7".into())], "{operation:?}");
        let done = result.unwrap();
        assert_eq!(done.remote_id.as_deref(), Some("r-7"));
        assert_eq!(done.id_change, Some(IdChange::Record("r-7".into())));
        assert_eq!(
            done.events,
            [adopted_event("r-7"), DeployEvent::new("acme_rule_updated")]
        );
        // Deployment state records it as it records a create's id.
        assert_eq!(
            StateChange::of(&done, &text_plan()),
            StateChange::Record(RemoteId::Text("r-7".into()))
        );
    }
}

#[test]
fn an_adopted_rule_answered_with_its_own_id_keeps_it_and_a_blank_one_is_replaced() {
    let answered = DeployOutcome::new(Some("r-7".into()), Operation::Update);
    let done = adopted(&CODES, "r-7", answered);
    assert_eq!(done.remote_id.as_deref(), Some("r-7"));
    assert_eq!(done.id_change, None);
    let blank = DeployOutcome::new(Some("  ".into()), Operation::Update);
    assert_eq!(
        adopted(&CODES, "r-7", blank).remote_id.as_deref(),
        Some("r-7")
    );
    // A connector that recorded another id (the rule created again) is
    // followed, not overwritten.
    let recreated =
        DeployOutcome::with_id_change(IdChange::Record("r-8".into()), "r-7", Operation::Update);
    let done = adopted(&CODES, "r-7", recreated);
    assert_eq!(done.id_change, Some(IdChange::Record("r-8".into())));
    assert_eq!(done.remote_id.as_deref(), Some("r-8"));
}

#[test]
fn an_adopted_rule_that_is_deleted_records_nothing() {
    let deleted = DeployOutcome::with_id_change(IdChange::Forget, "r-7", Operation::Delete);
    let (result, targets, _) = run(&request(Operation::Delete), ids(&["r-7"]), Ok(deleted));
    assert_eq!(targets, [Target::Existing("r-7".into())]);
    let done = result.unwrap();
    assert_eq!(done.remote_id, None);
    assert_eq!(done.id_change, Some(IdChange::Forget));
    assert_eq!(done.events, [adopted_event("r-7")]);
    assert_eq!(StateChange::of(&done, &text_plan()), StateChange::Forget);
    // A delete answered with the id it removed records nothing either.
    let plain = adopted(&CODES, "r-7", DeployOutcome::new(None, Operation::Delete));
    assert_eq!(plain.remote_id, None);
    assert_eq!(plain.id_change, None);
}

#[test]
fn several_found_fail_the_rule_naming_every_id_and_nothing_is_written() {
    let (result, targets, _) = run(
        &request(Operation::Create),
        ids(&["r-1", "r-2", "r-1", "", "r-3"]),
        Ok(DeployOutcome::new(None, Operation::Create)),
    );
    assert!(targets.is_empty());
    let error = result.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "acme_rule_duplicated");
    assert_eq!(error.failure.field("ids"), Some("r-1,r-2,r-3"));
    assert_eq!(
        error.failure.message,
        format!(
            "3 Acme rules on this tenant carry the opentide marker of rule {UUID}: r-1, r-2, r-3. \
             Nothing was written. Delete all but one of them, or all of them, and deploy again."
        )
    );
    assert!(error.partial.is_none());
}

#[test]
fn two_ids_are_already_several() {
    let error = resolve(&CODES, &request(Operation::Delete), ids(&["a", "b"])).unwrap_err();
    assert_eq!(error.failure.code, "acme_rule_duplicated");
    assert_eq!(error.failure.field("ids"), Some("a,b"));
}

#[test]
fn a_lookup_that_fails_fails_the_rule_with_its_own_error_and_creates_nothing() {
    let failed = DeployError::from(ConnectorError::Refused {
        platform: "acme".into(),
        tenant: "lab".into(),
        message: "listing refused".into(),
        detail: None,
        status: Some(500),
    });
    let code = failed.failure.code;
    let (result, targets, looked) = run(
        &request(Operation::Create),
        Err(failed),
        Ok(DeployOutcome::new(Some("new".into()), Operation::Create)),
    );
    assert_eq!(looked, 1);
    assert!(targets.is_empty());
    let error = result.unwrap_err();
    assert_eq!(error.failure.code, code);
    assert!(error.partial.is_none());
}

#[test]
fn a_disable_or_delete_that_finds_nothing_is_external_id_missing_and_writes_nothing() {
    for (operation, verb) in [
        (Operation::Disable, "disable"),
        (Operation::Delete, "delete"),
    ] {
        let (result, targets, _) = run(
            &request(operation),
            ids(&["  "]),
            Ok(DeployOutcome::new(None, operation)),
        );
        assert!(targets.is_empty(), "{operation:?}");
        let error = result.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, MISSING);
        assert_eq!(
            error.failure.message,
            format!(
                "rule {UUID} has no Acme id recorded for this tenant, and no rule there carries \
                 its opentide marker, so there is nothing to {verb}. If a remote copy exists \
                 without the marker, it must be removed by hand."
            )
        );
    }
}

#[test]
fn a_request_that_does_not_adopt_is_applied_to_its_own_id_without_a_lookup() {
    for (operation, target) in [
        (Operation::Create, Target::Create),
        (Operation::Update, Target::Existing(UUID.into())),
        (Operation::Disable, Target::Existing(UUID.into())),
        (Operation::Delete, Target::Existing(UUID.into())),
    ] {
        let plain = DeployRequest::new(UUID, operation, Vec::new());
        assert!(!plain.adopt);
        let answer = DeployOutcome::new(Some("x".into()), operation);
        let (result, targets, looked) = run(&plain, ids(&["r-1", "r-2"]), Ok(answer.clone()));
        assert_eq!(looked, 0, "{operation:?}");
        assert_eq!(targets, [target], "{operation:?}");
        assert_eq!(result.unwrap(), answer);
    }
}

#[test]
fn a_failure_after_adopting_keeps_the_adopted_id_and_event_on_its_partial() {
    let refused = DeployError::rule(DeployFailure::new("acme_update_failed", "no"));
    let (result, _, _) = run(&request(Operation::Create), ids(&["r-7"]), Err(refused));
    let error = result.unwrap_err();
    assert_eq!(error.failure.code, "acme_update_failed");
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some("r-7"));
    assert_eq!(partial.events, [adopted_event("r-7")]);
    // The next run updates the adopted rule by its id.
    match settle(Err(error), &text_plan()) {
        RuleOutcome::RuleFailed { state, .. } => {
            assert_eq!(state, StateChange::Record(RemoteId::Text("r-7".into())));
        }
        other => panic!("{other:?}"),
    }
    // A delete that failed after adopting records nothing.
    let refused = DeployError::rule(DeployFailure::new("acme_delete_failed", "no"));
    let (result, _, _) = run(&request(Operation::Delete), ids(&["r-7"]), Err(refused));
    let partial = result.unwrap_err().partial.unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(partial.events, [adopted_event("r-7")]);
}

#[test]
fn a_partial_that_already_names_an_id_is_kept() {
    let refused = DeployError::rule(DeployFailure::new("acme_policy_failed", "no"))
        .with_partial(DeployOutcome::new(Some("r-9".into()), Operation::Update));
    let (result, _, _) = run(&request(Operation::Create), ids(&["r-7"]), Err(refused));
    let partial = result.unwrap_err().partial.unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some("r-9"));
}
