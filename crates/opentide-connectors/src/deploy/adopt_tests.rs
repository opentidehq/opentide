//! Tests of [`super`]: none, one, several and a failed lookup, under each
//! operation; a request that does not adopt, and one whose recorded rule is
//! gone (row 3b).

use std::cell::{Cell, RefCell};

use opentide_workspace::state::delete::{Clearance, Deploys, Production, Reason};

use super::*;
use crate::ConnectorError;
use crate::connector::{DeployScope, DeployWarning, RULE_GONE, RULE_KEPT};
use crate::deploy::outcome::{
    Applied, IdKind, Keeps, Plan, RemoteId, RuleOutcome, StateChange, settle,
};

const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

const CODES: Codes = Codes {
    product: "Acme",
    adopted: "acme_rule_adopted",
    duplicated: "acme_rule_duplicated",
    lookup_failed: "acme_rule_lookup_failed",
};

fn request(operation: Operation) -> DeployRequest {
    DeployRequest::new(UUID, operation, b"{}".to_vec()).adopting()
}

fn ids(ids: &[&str]) -> Result<Listing, DeployError> {
    Ok(Listing::Complete(
        ids.iter().map(|id| (*id).to_owned()).collect(),
    ))
}

/// [`deploy`] with *found* as the lookup's answer and an `apply` that
/// answers *answers* in turn (`Done` when given an outcome), and the targets
/// `apply` was called with, and how often the lookup ran.
fn run_all(
    request: &DeployRequest,
    found: Result<Listing, DeployError>,
    answers: Vec<Result<Sent, DeployError>>,
) -> (Result<DeployOutcome, DeployError>, Vec<Target>, usize) {
    let applied = RefCell::new(Vec::new());
    let answers = RefCell::new(answers.into_iter());
    let looked = Cell::new(0);
    let result = crate::runtime::block_on(deploy(
        &CODES,
        ("acme-prod", request),
        |_| {
            looked.set(looked.get() + 1);
            async { found }
        },
        |target| {
            applied.borrow_mut().push(target);
            let answer = answers.borrow_mut().next().expect("an answer per call");
            async { answer }
        },
    ))
    .unwrap();
    (result, applied.into_inner(), looked.get())
}

/// [`run_all`] with one answer.
fn run(
    request: &DeployRequest,
    found: Result<Listing, DeployError>,
    answer: Result<DeployOutcome, DeployError>,
) -> (Result<DeployOutcome, DeployError>, Vec<Target>, usize) {
    run_all(request, found, vec![answer.map(Sent::Done)])
}

/// The target of a delete of the rule *id* that its clearance permits.
fn delete(id: &str) -> Target {
    let permit = Clearance::by_caller().permit(id, Identity::Recorded);
    Target::Delete(permit.unwrap())
}

/// The target of *operation* on the rule *id*.
fn to(operation: Operation, id: &str) -> Target {
    if operation == Operation::Delete {
        delete(id)
    } else {
        Target::Existing(id.into())
    }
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
fn an_adopted_rule_is_recorded_under_its_id_whatever_the_connector_answered() {
    let answered = DeployOutcome::new(Some("r-7".into()), Operation::Update);
    let done = adopted(&CODES, "r-7", answered);
    assert_eq!(done.remote_id.as_deref(), Some("r-7"));
    assert_eq!(done.id_change, Some(IdChange::Record("r-7".into())));
    for answer in [None, Some("  "), Some("other")] {
        let done = adopted(
            &CODES,
            "r-7",
            DeployOutcome::new(answer.map(str::to_owned), Operation::Disable),
        );
        assert_eq!(done.remote_id.as_deref(), Some("r-7"), "{answer:?}");
        assert_eq!(done.id_change, Some(IdChange::Record("r-7".into())));
        assert_eq!(done.events, [adopted_event("r-7")]);
    }
    // A connector that recorded another id (the rule created again) is
    // followed, not overwritten.
    let recreated =
        DeployOutcome::with_id_change(IdChange::Record("r-8".into()), "r-7", Operation::Update);
    let done = adopted(&CODES, "r-7", recreated);
    assert_eq!(done.id_change, Some(IdChange::Record("r-8".into())));
    assert_eq!(done.remote_id.as_deref(), Some("r-8"));
}

/// A rule that was found was not created: a connector that echoes the
/// create it was asked for is reported as the update it made, also when it
/// deleted the rule and created it again (#4838).
#[test]
fn an_adopted_rule_is_never_reported_as_created() {
    for (change, id) in [
        (IdChange::Keep, "r-7"),
        (IdChange::Record("r-8".into()), "r-8"),
    ] {
        let answered = DeployOutcome::with_id_change(change, "r-7", Operation::Create);
        let done = adopted(&CODES, "r-7", answered);
        assert_eq!(Applied::of(&done), Applied::Updated, "{id}");
        assert_eq!(
            StateChange::of(&done, &text_plan()),
            StateChange::Record(RemoteId::Text(id.into()))
        );
    }
    for operation in [Operation::Update, Operation::Disable, Operation::Delete] {
        let done = adopted(&CODES, "r-7", DeployOutcome::new(None, operation));
        assert_eq!(done.operation, operation);
    }
}

#[test]
fn an_adopted_rule_that_is_deleted_records_nothing() {
    let deleted = DeployOutcome::with_id_change(IdChange::Forget, "r-7", Operation::Delete);
    let (result, targets, _) = run(&request(Operation::Delete), ids(&["r-7"]), Ok(deleted));
    assert_eq!(targets, [delete("r-7")]);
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
fn a_lookup_the_rule_failed_is_lookup_failed_keeps_its_detail_and_creates_nothing() {
    let failed = DeployError::rule(
        DeployFailure::new("acme_request_failed", "the listing answered 500")
            .with_status(500)
            .with_field("tenant", "lab"),
    );
    let (result, targets, looked) = run(
        &request(Operation::Create),
        Err(failed),
        Ok(DeployOutcome::new(Some("new".into()), Operation::Create)),
    );
    assert_eq!(looked, 1);
    assert!(targets.is_empty());
    let error = result.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "acme_rule_lookup_failed");
    assert_eq!(
        error.failure.message,
        format!(
            "the lookup of rule {UUID} by its opentide marker failed, so nothing was written: \
             the listing answered 500"
        )
    );
    assert_eq!(error.failure.status, Some(500));
    assert_eq!(error.failure.field("tenant"), Some("lab"));
    assert!(error.partial.is_none());
}

#[test]
fn a_lookup_the_tenant_failed_or_an_interrupt_is_passed_on_as_it_is() {
    let tenant = || DeployError::tenant(DeployFailure::new("tenant_unreachable", "down"));
    let error = resolve(&CODES, &request(Operation::Create), Err(tenant())).unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure, tenant().failure);
    let interrupted = DeployError::from(ConnectorError::Cancelled);
    let code = interrupted.failure.code;
    let error = resolve(&CODES, &request(Operation::Create), Err(interrupted)).unwrap_err();
    assert!(error.is_interrupted());
    assert_eq!(error.failure.code, code);
}

#[test]
fn a_listing_stopped_at_its_cap_or_short_of_its_total_is_lookup_failed_never_none() {
    for operation in [Operation::Create, Operation::Disable, Operation::Delete] {
        let (result, targets, _) = run(
            &request(operation),
            Ok(Listing::Capped { read: 10_000 }),
            Ok(DeployOutcome::new(Some("new".into()), operation)),
        );
        assert!(targets.is_empty(), "{operation:?}");
        let error = result.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, "acme_rule_lookup_failed");
        assert_eq!(error.failure.field("read"), Some("10000"));
        assert_eq!(
            error.failure.message,
            format!(
                "the Acme listing stopped at its page cap after 10000 rules, with more to read, \
                 so whether a rule there carries the opentide marker of rule {UUID} is not \
                 known. Nothing was written."
            )
        );
    }
    let error = resolve(
        &CODES,
        &request(Operation::Create),
        Ok(Listing::Short {
            read: 99,
            total: 100,
        }),
    )
    .unwrap_err();
    assert_eq!(error.failure.code, "acme_rule_lookup_failed");
    assert_eq!(error.failure.field("read"), Some("99"));
    assert_eq!(error.failure.field("total"), Some("100"));
    assert_eq!(
        error.failure.message,
        format!(
            "the Acme listing ended after 99 of the 100 rules the tenant reported, so whether a \
             rule there carries the opentide marker of rule {UUID} is not known. Nothing was \
             written."
        )
    );
}

#[test]
fn an_id_bound_to_another_rule_is_never_a_candidate() {
    let bound = request(Operation::Create).marked(UUID, vec!["b-1".into(), "b-2".into()]);
    assert_eq!(
        resolve(&CODES, &bound, ids(&["b-1", " b-2 "])).unwrap(),
        None
    );
    assert_eq!(
        resolve(&CODES, &bound, ids(&["b-1", "r-7", "b-2"])).unwrap(),
        Some("r-7".into())
    );
    // Two left after the bound ones are dropped are still several.
    let error = resolve(&CODES, &bound, ids(&["r-6", "b-1", "r-7"])).unwrap_err();
    assert_eq!(error.failure.field("ids"), Some("r-6,r-7"));
    // A disable whose only match is bound elsewhere finds nothing.
    let disable = request(Operation::Disable).marked(UUID, vec!["b-1".into()]);
    assert_eq!(
        resolve(&CODES, &disable, ids(&["b-1"]))
            .unwrap_err()
            .failure
            .code,
        MISSING
    );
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
                "rule {UUID}: it has no Acme id recorded for this tenant, and no rule there \
                 carries its opentide marker, so there is nothing to {verb}. If a remote copy \
                 exists without the marker, it must be removed by hand."
            )
        );
        assert!(error.partial.is_none(), "{operation:?}");
    }
}

#[test]
fn a_request_that_does_not_adopt_is_applied_to_its_own_id_without_a_lookup() {
    for (operation, target) in [
        (Operation::Create, Target::Create),
        (Operation::Update, Target::Existing(UUID.into())),
        (Operation::Disable, Target::Existing(UUID.into())),
        (Operation::Delete, delete(UUID)),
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

/// A request sent to its recorded id *old*, which `opentide deploy` marked
/// with the rule's UUID.
fn recorded(operation: Operation) -> DeployRequest {
    DeployRequest::new("old", operation, b"{}".to_vec()).marked(UUID, vec!["b-1".into()])
}

fn gone(operation: Operation) -> DeployOutcome {
    DeployOutcome::new(None, operation)
        .with_warnings(vec![DeployWarning::new("acme_rule_gone", "it is gone")])
}

#[test]
fn a_recorded_rule_that_is_there_is_never_looked_up() {
    let done = DeployOutcome::with_id_change(IdChange::Keep, "old", Operation::Update);
    let (result, targets, looked) = run(
        &recorded(Operation::Update),
        ids(&["r-7"]),
        Ok(done.clone()),
    );
    assert_eq!(looked, 0);
    assert_eq!(targets, [Target::Existing("old".into())]);
    assert_eq!(result.unwrap(), done);
}

#[test]
fn an_update_whose_recorded_rule_is_gone_creates_it_when_no_other_carries_the_marker() {
    let created =
        DeployOutcome::with_id_change(IdChange::Record("new-1".into()), "old", Operation::Create)
            .with_events(vec![DeployEvent::new("acme_rule_created")]);
    let (result, targets, looked) = run_all(
        &recorded(Operation::Update),
        // One bound to another rule.
        ids(&["b-1"]),
        vec![
            Ok(Sent::Gone(gone(Operation::Update))),
            Ok(Sent::Done(created)),
        ],
    );
    assert_eq!(looked, 1);
    assert_eq!(targets, [Target::Existing("old".into()), Target::Create]);
    let done = result.unwrap();
    assert_eq!(done.operation, Operation::Create);
    assert_eq!(done.id_change, Some(IdChange::Record("new-1".into())));
    assert_eq!(done.warnings, gone(Operation::Update).warnings);
    assert_eq!(done.events, [DeployEvent::new("acme_rule_created")]);
    let plan = Plan {
        stored: Some("old"),
        ..text_plan()
    };
    assert_eq!(
        StateChange::of(&done, &plan),
        StateChange::Record(RemoteId::Text("new-1".into()))
    );
}

#[test]
fn a_recorded_rule_that_is_gone_is_replaced_by_the_one_that_carries_the_marker() {
    for operation in [Operation::Update, Operation::Disable] {
        let answer = DeployOutcome::with_id_change(IdChange::Keep, "r-7", operation);
        let (result, targets, looked) = run_all(
            &recorded(operation),
            ids(&["r-7"]),
            vec![Ok(Sent::Gone(gone(operation))), Ok(Sent::Done(answer))],
        );
        assert_eq!(looked, 1, "{operation:?}");
        assert_eq!(
            targets,
            [
                Target::Existing("old".into()),
                Target::Existing("r-7".into())
            ]
        );
        let done = result.unwrap();
        assert_eq!(done.id_change, Some(IdChange::Record("r-7".into())));
        assert_eq!(done.warnings, gone(operation).warnings);
        assert_eq!(done.events, [adopted_event("r-7")]);
        let plan = Plan {
            stored: Some("old"),
            ..text_plan()
        };
        assert_eq!(
            StateChange::of(&done, &plan),
            StateChange::Record(RemoteId::Text("r-7".into()))
        );
    }
    // A delete deletes the one found, and the stale id is forgotten.
    let deleted = DeployOutcome::with_id_change(IdChange::Forget, "r-7", Operation::Delete);
    let (result, targets, _) = run_all(
        &recorded(Operation::Delete),
        ids(&["r-7"]),
        vec![
            Ok(Sent::Gone(gone(Operation::Delete))),
            Ok(Sent::Done(deleted)),
        ],
    );
    assert_eq!(targets.len(), 2);
    let done = result.unwrap();
    assert_eq!(done.id_change, Some(IdChange::Forget));
    assert_eq!(done.events, [adopted_event("r-7")]);
}

/// #4345: the recorded rule's `rule_gone` says nothing was deleted, and its
/// marked copy was: it is dropped, the gone rule's other events kept first.
#[test]
fn a_delete_of_the_marked_copy_drops_the_recorded_rules_gone_event() {
    let note = DeployEvent::new("acme_rule_noted");
    let recorded_gone = gone(Operation::Delete).with_events(vec![
        DeployEvent::new(RULE_GONE).with_field("rule_id", "old"),
        note.clone(),
    ]);
    let own = DeployEvent::new("acme_rule_deleted");
    let deleted = DeployOutcome::with_id_change(IdChange::Forget, "r-7", Operation::Delete)
        .with_events(vec![own.clone()]);
    let (result, _, _) = run_all(
        &recorded(Operation::Delete),
        ids(&["r-7"]),
        vec![
            Ok(Sent::Gone(recorded_gone.clone())),
            Ok(Sent::Done(deleted)),
        ],
    );
    let done = result.unwrap();
    assert_eq!(done.events, [note, adopted_event("r-7"), own]);
    assert_eq!(done.warnings, gone(Operation::Delete).warnings);
    assert!(!done.gone(), "the adopted copy was deleted");
    assert_eq!(Applied::of(&done), Applied::Deleted);
    // With no copy found, nothing was deleted: the event stays.
    let (result, _, _) = run_all(
        &recorded(Operation::Delete),
        ids(&[]),
        vec![Ok(Sent::Gone(recorded_gone.clone()))],
    );
    let done = result.unwrap();
    assert_eq!(done, recorded_gone);
    assert_eq!(Applied::of(&done), Applied::Gone);
}

/// An outcome that adopted a rule is never "already gone", whatever its
/// connector's own events say.
#[test]
fn an_outcome_that_adopted_is_not_gone() {
    let gone =
        DeployOutcome::new(None, Operation::Delete).with_events(vec![DeployEvent::new(RULE_GONE)]);
    assert!(gone.gone() && !gone.adopted());
    let done = adopted(&CODES, "r-7", gone);
    assert_eq!(
        done.events,
        [adopted_event("r-7"), DeployEvent::new(RULE_GONE)]
    );
    assert!(done.adopted() && !done.gone());
}

#[test]
fn a_delete_whose_recorded_rule_is_gone_and_unmatched_is_done() {
    let (result, targets, looked) = run_all(
        &recorded(Operation::Delete),
        ids(&[]),
        vec![Ok(Sent::Gone(gone(Operation::Delete)))],
    );
    assert_eq!(looked, 1);
    assert_eq!(targets, [delete("old")]);
    assert_eq!(result.unwrap(), gone(Operation::Delete));
}

#[test]
fn a_disable_whose_recorded_rule_is_gone_and_unmatched_is_missing_and_forgets_it() {
    let (result, targets, looked) = run_all(
        &recorded(Operation::Disable),
        ids(&[]),
        vec![Ok(Sent::Gone(gone(Operation::Disable)))],
    );
    assert_eq!(looked, 1);
    assert_eq!(targets, [Target::Existing("old".into())]);
    let error = result.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, MISSING);
    let message = format!(
        "rule {UUID}: its recorded Acme rule old is gone from this tenant, and no rule there \
         carries its opentide marker, so there is nothing to disable. If a remote copy exists \
         without the marker, it must be removed by hand."
    );
    assert_eq!(error.failure.message, message);
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(
        partial.warnings,
        [
            DeployWarning::new("acme_rule_gone", "it is gone"),
            DeployWarning::new(MISSING, message.clone()),
        ]
    );
    // Settled, the partial forgets the stale binding.
    let plan = Plan {
        stored: Some("old"),
        ..text_plan()
    };
    match settle(Err(error), &plan) {
        RuleOutcome::RuleFailed { state, error } => {
            assert_eq!(state, StateChange::Forget);
            assert_eq!(error.failure.code, MISSING);
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn only_a_missing_warning_makes_a_partial_without_an_id_forget_it() {
    let plan = Plan {
        stored: Some("old"),
        ..text_plan()
    };
    let other = DeployOutcome::new(None, Operation::Disable)
        .with_warnings(vec![DeployWarning::new("acme_rule_gone", "it is gone")]);
    assert_eq!(StateChange::of_partial(&other, &plan), StateChange::None);
    let missing = DeployOutcome::new(None, Operation::Disable)
        .with_warnings(vec![DeployWarning::new(MISSING, "nothing to disable")]);
    assert_eq!(
        StateChange::of_partial(&missing, &plan),
        StateChange::Forget
    );
}

#[test]
fn a_gone_rule_whose_lookup_fails_or_finds_several_writes_nothing_more() {
    let (result, targets, _) = run_all(
        &recorded(Operation::Update),
        ids(&["r-6", "r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Update)))],
    );
    assert_eq!(targets.len(), 1);
    assert_eq!(result.unwrap_err().failure.code, "acme_rule_duplicated");
    let (result, targets, _) = run_all(
        &recorded(Operation::Update),
        Ok(Listing::Capped { read: 5 }),
        vec![Ok(Sent::Gone(gone(Operation::Update)))],
    );
    assert_eq!(targets.len(), 1);
    assert_eq!(result.unwrap_err().failure.code, "acme_rule_lookup_failed");
}

#[test]
fn a_gone_rule_that_state_cannot_record_again_fails_with_the_refusal_unlooked() {
    let refusal = DeployFailure::new("deployment_state_ignored", "state is ignored");
    for operation in [Operation::Update, Operation::Disable] {
        let request = recorded(operation).refusing_recreate(refusal.clone());
        let (result, targets, looked) = run_all(
            &request,
            ids(&["r-7"]),
            vec![Ok(Sent::Gone(gone(operation)))],
        );
        assert_eq!(looked, 0, "{operation:?}");
        assert_eq!(targets.len(), 1);
        let error = result.unwrap_err();
        assert_eq!(error.failure, refusal);
        assert_eq!(
            error
                .partial
                .as_deref()
                .map(|partial| partial.warnings.clone()),
            Some(gone(operation).warnings)
        );
    }
    // A delete of a rule already gone is done.
    let request = recorded(Operation::Delete).refusing_recreate(refusal);
    let (result, _, looked) = run_all(
        &request,
        ids(&["r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Delete)))],
    );
    assert_eq!(looked, 0);
    assert_eq!(result.unwrap(), gone(Operation::Delete));
}

#[test]
fn a_rule_listed_with_the_marker_then_answered_gone_is_lookup_failed() {
    let (result, targets, _) = run_all(
        &request(Operation::Create),
        ids(&["r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Update)))],
    );
    assert_eq!(targets, [Target::Existing("r-7".into())]);
    let error = result.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "acme_rule_lookup_failed");
    assert_eq!(error.failure.field("rule_id"), Some("r-7"));
    assert_eq!(
        error.failure.message,
        format!(
            "the Acme rule r-7 carries the opentide marker of rule {UUID}, but the tenant \
             answered not found when it was sent there. Nothing was written; deploy again."
        )
    );
}

#[test]
fn a_create_is_never_followed_by_a_lookup_whatever_it_answers() {
    let plain = DeployRequest::new(UUID, Operation::Create, Vec::new());
    let answer = DeployOutcome::new(Some("x".into()), Operation::Create);
    let (result, targets, looked) =
        run_all(&plain, ids(&["r-1"]), vec![Ok(Sent::Gone(answer.clone()))]);
    assert_eq!(looked, 0);
    assert_eq!(targets, [Target::Create]);
    let error = result.unwrap_err();
    assert_eq!(error.failure.code, CREATE_GONE);
    assert_eq!(error.partial.as_deref(), Some(&answer));
}

#[test]
fn a_create_answered_gone_fails_the_rule_and_is_never_a_success() {
    for (request, found) in [
        // A create with no id the lookup found nowhere.
        (request(Operation::Create), ids(&[])),
        // An update whose recorded rule was gone, created again.
        (recorded(Operation::Update), ids(&[])),
    ] {
        let answers = if request.adopt {
            vec![Ok(Sent::Gone(gone(Operation::Create)))]
        } else {
            vec![
                Ok(Sent::Gone(gone(Operation::Update))),
                Ok(Sent::Gone(gone(Operation::Create))),
            ]
        };
        let (result, _, _) = run_all(&request, found, answers);
        let error = result.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, CREATE_GONE);
        assert!(error.failure.message.contains("bug in the connector"));
        assert!(error.partial.is_some());
    }
}

#[test]
fn bindings_not_known_to_be_whole_fail_the_lookup_and_write_nothing() {
    let why = "states/deployment/x.json cannot be read";
    // An adoption, and a recorded rule gone (row 3b).
    let (result, targets, _) = run(
        &request(Operation::Create).bound_unknown(why),
        ids(&["r-7"]),
        Ok(DeployOutcome::new(None, Operation::Create)),
    );
    assert!(targets.is_empty());
    let error = result.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "acme_rule_lookup_failed");
    assert_eq!(
        error.failure.message,
        format!(
            "the ids other rules bind on this tenant are not known ({why}), so a Acme rule \
             carrying the opentide marker of rule {UUID} could be another rule's. Nothing was \
             written."
        )
    );
    let (result, targets, _) = run_all(
        &recorded(Operation::Update).bound_unknown(why),
        ids(&["r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Update)))],
    );
    assert_eq!(targets, [Target::Existing("old".into())]);
    assert_eq!(result.unwrap_err().failure.code, "acme_rule_lookup_failed");
    // A recorded rule that is there is never looked up, so never refused.
    let (result, _, looked) = run(
        &recorded(Operation::Update).bound_unknown(why),
        ids(&["r-7"]),
        Ok(DeployOutcome::with_id_change(
            IdChange::Keep,
            "old",
            Operation::Update,
        )),
    );
    assert_eq!(looked, 0);
    assert!(result.is_ok());
}

/// A request sent to its id that names no marker (an SDK caller's).
fn unmarked(operation: Operation) -> DeployRequest {
    DeployRequest::new("old", operation, b"{}".to_vec())
}

/// A gone rule on a request that names no marker is never a success with
/// nothing done (#4265's review): it is not looked up, and is decided as
/// one no rule carries. An update creates it again, a disable is
/// [`MISSING`], a delete is done, and a refusal to record a new id fails
/// the update.
#[test]
fn a_gone_rule_with_no_marker_is_never_a_success_with_nothing_done() {
    let created =
        DeployOutcome::with_id_change(IdChange::Record("new-1".into()), "old", Operation::Create);
    let (result, targets, looked) = run_all(
        &unmarked(Operation::Update),
        ids(&["r-7"]),
        vec![
            Ok(Sent::Gone(gone(Operation::Update))),
            Ok(Sent::Done(created)),
        ],
    );
    assert_eq!(looked, 0);
    assert_eq!(targets, [Target::Existing("old".into()), Target::Create]);
    let done = result.unwrap();
    assert_eq!(done.id_change, Some(IdChange::Record("new-1".into())));
    assert_eq!(done.warnings, gone(Operation::Update).warnings);

    let (result, targets, looked) = run_all(
        &unmarked(Operation::Disable),
        ids(&["r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Disable)))],
    );
    assert_eq!((looked, targets.len()), (0, 1));
    let error = result.unwrap_err();
    assert_eq!(error.failure.code, MISSING);
    // No lookup was made, and the message says so.
    let message = "rule old: its recorded Acme rule old is gone from this tenant, and the \
                   request names no opentide marker to look one up by, so there is nothing to \
                   disable. If a remote copy exists without the marker, it must be removed by \
                   hand.";
    assert_eq!(error.failure.message, message);
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(
        partial.warnings,
        [
            DeployWarning::new("acme_rule_gone", "it is gone"),
            DeployWarning::new(MISSING, message),
        ]
    );
    // Settled, the partial forgets the stale binding.
    let plan = Plan {
        stored: Some("old"),
        ..text_plan()
    };
    match settle(Err(error), &plan) {
        RuleOutcome::RuleFailed { state, error } => {
            assert_eq!(state, StateChange::Forget);
            assert_eq!(error.failure.code, MISSING);
        }
        other => panic!("{other:?}"),
    }

    let (result, _, looked) = run_all(
        &unmarked(Operation::Delete),
        ids(&["r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Delete)))],
    );
    assert_eq!(looked, 0);
    assert_eq!(result.unwrap(), gone(Operation::Delete));

    let refusing = DeployRequest {
        recreate_refusal: Some(DeployFailure::new("acme_state_unpersisted", "not here")),
        ..unmarked(Operation::Update)
    };
    let (result, targets, looked) = run_all(
        &refusing,
        ids(&["r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Update)))],
    );
    assert_eq!((looked, targets.len()), (0, 1));
    let error = result.unwrap_err();
    assert_eq!(error.failure.code, "acme_state_unpersisted");
    assert_eq!(
        error.partial.as_deref().unwrap().warnings,
        gone(Operation::Update).warnings
    );
}

/// #4507: a recorded rule answered not found that the tenant still lists,
/// with its marker or without it, is not known to be gone: nothing more is
/// written, whatever the operation and whatever else carries the marker, and
/// no partial outcome forgets its id.
#[test]
fn a_recorded_rule_that_is_still_listed_is_not_gone() {
    for operation in [Operation::Update, Operation::Disable, Operation::Delete] {
        for found in [
            Ok(Listing::StillListed),
            ids(&["old"]),
            ids(&["r-7", " old "]),
        ] {
            let (result, targets, looked) = run_all(
                &recorded(operation),
                found,
                vec![Ok(Sent::Gone(gone(operation)))],
            );
            assert_eq!(looked, 1);
            assert_eq!(targets, [to(operation, "old")], "{operation:?}");
            let error = result.unwrap_err();
            assert_eq!(error.failure.code, "acme_rule_lookup_failed");
            assert_eq!(error.failure.field("rule_id"), Some("old"));
            assert!(error.failure.message.contains("Acme rule old"));
            assert!(error.failure.message.contains(UUID));
            assert_eq!(error.scope, DeployScope::Rule);
            assert!(error.partial.is_none(), "{operation:?}");
        }
    }
}

/// The lookup of a rule answered not found is told its id; that of a rule
/// with no recorded id is told none.
#[test]
fn the_lookup_is_told_the_id_answered_not_found() {
    for (request, told) in [
        (recorded(Operation::Delete), Some("old".to_owned())),
        (request(Operation::Create), None),
    ] {
        let heard = RefCell::new(None);
        let done = crate::runtime::block_on(deploy(
            &CODES,
            ("acme-prod", &request),
            |gone| {
                *heard.borrow_mut() = Some(gone);
                async { ids(&[]) }
            },
            |target| async move {
                Ok(match target {
                    Target::Create => Sent::Done(DeployOutcome::new(None, Operation::Create)),
                    Target::Existing(_) | Target::Delete(_) => Sent::Gone(gone(Operation::Delete)),
                })
            },
        ))
        .unwrap();
        assert!(done.is_ok());
        assert_eq!(heard.into_inner(), Some(told));
    }
}

#[test]
fn only_a_recorded_rule_that_names_its_marker_is_looked_up_when_gone() {
    let refusal = DeployFailure::new("deployment_state_ignored", "state is ignored");
    let recorded = recorded(Operation::Update);
    assert!(looks_up_gone(&recorded, "old"));
    assert!(!looks_up_gone(&recorded, "r-7"));
    assert!(!looks_up_gone(&recorded.refusing_recreate(refusal), "old"));
    assert!(!looks_up_gone(&request(Operation::Create), UUID));
    let unmarked = DeployRequest::new("old", Operation::Update, b"{}".to_vec());
    assert!(!looks_up_gone(&unmarked, "old"));
}

/// deployment 1.20: a marked delete that may not look up an unbound rule
/// (`no_gone_lookup`) is done once its recorded rule is gone, and no lookup by
/// its marker finds another rule to delete, even one only it carries. The
/// flag is a delete's alone: a marked update still looks up.
#[test]
fn a_delete_without_gone_lookup_is_done_when_the_recorded_rule_is_gone() {
    let request = recorded(Operation::Delete).without_gone_lookup();
    assert!(!looks_up_gone(&request, "old"));
    let (result, targets, looked) = run_all(
        &request,
        ids(&["r-7"]),
        vec![Ok(Sent::Gone(gone(Operation::Delete)))],
    );
    assert_eq!(looked, 0);
    assert_eq!(targets, [delete("old")]);
    assert_eq!(result.unwrap(), gone(Operation::Delete));

    // Without the flag, the same delete looks up and deletes what it finds.
    let (_, targets, looked) = run_all(
        &recorded(Operation::Delete),
        ids(&["r-7"]),
        vec![
            Ok(Sent::Gone(gone(Operation::Delete))),
            Ok(Sent::Done(DeployOutcome::new(None, Operation::Delete))),
        ],
    );
    assert_eq!(looked, 1);
    assert_eq!(targets, [delete("old"), delete("r-7")]);

    let update = recorded(Operation::Update).without_gone_lookup();
    assert!(looks_up_gone(&update, "old"));
}

/// What a pull request's run knows of a rule production binds as "prod-1".
fn production() -> Clearance {
    Clearance {
        reason: Reason::Asked,
        persists: false,
        production: vec![Production {
            bound: Some("prod-1".into()),
            replaces: None,
            deploys: Deploys::Yes,
        }],
        others: Some(vec!["other-1".into()]),
        shared: Vec::new(),
    }
}

#[test]
fn a_delete_with_no_permit_is_sent_nowhere_and_keeps_the_rule() {
    let by_id = |id: &str| {
        DeployRequest::new(id, Operation::Delete, Vec::new())
            .marked(UUID, Vec::new())
            .with_clearance(production())
    };
    let by_marker = request(Operation::Delete).with_clearance(production());
    for (request, found, looks) in [
        (by_id("prod-1"), "prod-1", 0),
        (by_marker.clone(), "prod-1", 1),
    ] {
        let (result, targets, looked) = run_all(&request, ids(&[found]), Vec::new());
        assert!(targets.is_empty(), "{found}: {targets:?}");
        assert_eq!(looked, looks, "{found}");
        let done = result.unwrap();
        assert_eq!(
            done.events,
            [DeployEvent::new(RULE_KEPT).with_field("rule_id", found)]
        );
        assert_eq!(done.warnings.len(), 1);
        assert_eq!(
            done.warnings[0].code,
            opentide_compile::state_plan::SHARD_KEPT
        );
        let said = format!("nothing was sent: Acme rule {found} on tenant \"acme-prod\" was not");
        let message = &done.warnings[0].message;
        assert!(message.starts_with(&said), "{message}");
        let plan = Plan {
            stored: Some(found),
            ..text_plan()
        };
        assert_eq!(StateChange::of(&done, &plan), StateChange::Keep);
    }
    // One that state binds to another rule too is a failure to repair.
    let (result, targets, _) = run_all(&by_id("other-1"), ids(&[]), Vec::new());
    assert!(targets.is_empty(), "{targets:?}");
    let failure = result.unwrap_err().failure;
    assert_eq!(failure.code, "deployment_state_delete_undecided");
    assert!(failure.message.contains("bound to another rule"));
    // The change's own copy goes, by its id or found by its marker.
    for (request, looks) in [(by_id("copy-1"), 0), (by_marker, 1)] {
        let answer = DeployOutcome::new(None, Operation::Delete);
        let (result, targets, looked) = run(&request, ids(&["copy-1"]), Ok(answer));
        assert_eq!((targets, looked), (vec![delete("copy-1")], looks));
        result.unwrap();
    }
}

#[test]
fn a_recorded_copy_that_is_gone_never_leads_to_production_s_rule() {
    let request = recorded(Operation::Delete).with_clearance(production());
    let answers = vec![Ok(Sent::Gone(gone(Operation::Delete)))];
    let (result, targets, _) = run_all(&request, ids(&["prod-1"]), answers);
    assert_eq!(targets, [delete("old")]);
    let done = result.unwrap();
    assert!(done.kept() && !done.events.iter().any(|event| event.name == RULE_GONE));
}

#[test]
fn production_s_rule_is_still_updated_and_disabled() {
    for operation in [Operation::Update, Operation::Disable] {
        let request = DeployRequest::new("prod-1", operation, Vec::new())
            .marked(UUID, Vec::new())
            .with_clearance(production());
        let answer = DeployOutcome::with_id_change(IdChange::Keep, "prod-1", operation);
        let (result, targets, _) = run(&request, ids(&[]), Ok(answer));
        assert_eq!(targets, [Target::Existing("prod-1".into())]);
        result.unwrap();
    }
}

/// What the steps decide on is the request, field by field: the proofs take it
/// as given.
#[test]
fn an_ask_is_its_request() {
    let plain = DeployRequest::new("7", Operation::Update, b"{\"a\":1}".to_vec());
    let ask = Ask::of(&plain);
    assert_eq!(ask.operation, Operation::Update);
    assert_eq!((ask.rule_id, ask.body), ("7", &b"{\"a\":1}"[..]));
    assert_eq!((ask.adopt, ask.uuid, ask.bound), (false, None, &[][..]));
    assert_eq!(
        (ask.bound_known, ask.refused, ask.no_gone_lookup),
        (true, false, false)
    );
    assert_eq!(ask.clearance, plain.cleared());

    let mut full = DeployRequest::new(UUID, Operation::Delete, Vec::new()).adopting();
    full.uuid = Some("u".to_owned());
    full.bound_elsewhere = vec!["8".to_owned()];
    full.bound_unknown = Some("x".to_owned());
    full.recreate_refusal = Some(DeployFailure::new("x", "y"));
    full.no_gone_lookup = true;
    let ask = Ask::of(&full);
    assert_eq!(ask.operation, Operation::Delete);
    assert_eq!((ask.adopt, ask.rule_id), (true, UUID));
    assert_eq!(ask.uuid, Some("u"));
    assert_eq!(ask.bound, ["8".to_owned()]);
    assert_eq!(
        (ask.bound_known, ask.refused, ask.no_gone_lookup),
        (false, true, true)
    );
}
