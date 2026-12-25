//! Verus: proved in #5377
//!
//! What a deploy and a staging clean-up send to Datadog, and when.
//!
//! The promise is two licences ([`Wire`] refuses any request they do not
//! allow, and the proof is that none is refused), to be read without the code:
//!
//! - `may_send`, for one rule sent to one target. A **create** carries the
//!   compiled body, which Datadog validated in this deploy. A second one is
//!   sent only when the first was not confirmed (`unconfirmed`), and the org's
//!   whole listing, begun after it ended, holds no rule with the body's tag. An
//!   **update** goes to the rule a read of this deploy showed, one that is not
//!   Datadog's own, with the version that read gave and the validated compiled
//!   body (`updates`), or, for a disable, `isEnabled: false` alone
//!   (`disables`). A **delete** names a rule so read, and no other. No rule but
//!   the target is ever written.
//! - `deploys`, for a whole deploy: the same, to a target that is the
//!   request's (`rightful`). A create is sent only when the caller asked for it
//!   with no lookup, or the org's whole listing holds no rule of ours, or the
//!   recorded rule is answered gone and the request names no tag to look for.
//! - `may_retire`, for the clean-up of a staging copy. A delete names the copy
//!   alone, its clearance permits it, and a read of it showed that it is not
//!   Datadog's own and, where the copy must carry the rule's tag, that it does.
//!
//! And what is reported is what Datadog said (`came_to`, `reported`, and the
//! contract of [`retire`]): a rule is created only when an answer names it, or
//! the listing after an unconfirmed create shows it; and gone only when a read
//! says it is deleted, a delete was taken, or a `404` was confirmed by the
//! org's whole listing, begun after it (#3849).
//!
//! Outside the proof: what Datadog does with a request; which property of a
//! rule differs from the compiled body (`agrees`), so that a rule is reported
//! unchanged; and the texts and events of an outcome (the functions that write
//! them are marked, and claim nothing). A normal build erases the specs and
//! proofs.

use std::sync::Arc;

use opentide_compile::datadog::{UUID_TAG, VALIDATION_PATH};
#[cfg(verus_keep_ghost)]
use opentide_core::ids::shaped;
use opentide_core::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
#[cfg(verus_keep_ghost)]
use opentide_workspace::state::delete::may_delete;
use opentide_workspace::state::delete::{DeletePermit, Identity, Refusal};
use vstd::prelude::*;

use super::body::{disable_body, update_body, version};
#[cfg(verus_keep_ghost)]
use super::body::{disables, updates, version_of};
use super::listed::{Gone, Held, Made, Place, list};
#[cfg(verus_keep_ghost)]
use super::listed::{
    deletes, lacks, names_rule, not_found, reads_deleted, removal, rule_url, rules_url, said,
    segment,
};
use super::read::{holds, is_true, rule_id, rule_tags};
#[cfg(verus_keep_ghost)]
use super::read::{id_in, not_custom, says, tags_in};
use super::{
    Action, ApiError, CONCURRENT_MODIFICATION, CREATE_CONFIRMED, CREATE_UNCONFIRMED, Event,
    Failure, Listings, PLATFORM, RULE_CREATED, RULE_DEFAULT, RULE_DELETED, RULE_DISABLED,
    RULE_DUPLICATED, RULE_LOOKUP_FAILED, RULE_MISSING, RULE_RECREATED, RULE_UPDATED, RULES_PATH,
    RuleDeploy, RuleOutcome, THIRD_PARTY_CASES_KEPT, TenantFailure, api_error, differences,
    holds_third_party_cases, rule_failure, tenant_error, unlisted,
};
use crate::answer::Answer;
use crate::connector::{
    DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployWarning, Operation, RULE_GONE,
    RULE_UNCHANGED,
};
#[cfg(verus_keep_ghost)]
use crate::connector::{events_of, raised};
#[cfg(verus_keep_ghost)]
use crate::deploy::adopt::{Listing, id_of, left};
use crate::deploy::adopt::{Sent as Answered, Target, looks_up_gone};
#[cfg(verus_keep_ghost)]
use crate::deploy::kept::lemma_unlisted;
#[cfg(verus_keep_ghost)]
use crate::deploy::listed::{
    Change, Place as _, Seen as SeenOf, all_of, begun_since, lemma_lacks, lemma_lists, lists,
    marks_one, names as texts_of,
};
use crate::deploy::listing::Moment;
#[cfg(verus_keep_ghost)]
use crate::deploy::listing::{Keyed, listed as kept_lists, name_of};
use crate::deploy::members::get;
#[cfg(verus_keep_ghost)]
use crate::deploy::members::member;
use crate::deploy::ours::{Staged, looked_for, ours};
#[cfg(verus_keep_ghost)]
use crate::deploy::ours::{
    lemma_found, lemma_right, recorded, rests, rightful, seen_of, uuid_of, withheld,
};
use crate::deploy::outcome::IdChange;
#[cfg(verus_keep_ghost)]
use crate::deploy::steps::{Ask, Grounds, grounded, names};
use crate::deploy::steps::{Rule, Step};
use crate::error::ConnectorError;
use crate::segment::seg;
use crate::tenant::TenantLabel;
use crate::wire::{Call, Line, Verb, Wire, parsed, succeeded};
#[cfg(verus_keep_ghost)]
use crate::wire::{Exchange, License, Sent, got, happened, json_of, success};

/// One org, as a deploy reaches it.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) struct Org<'a> {
    /// How it is reached.
    pub(super) line: Line<'a, Failure>,
    /// Where its rules are.
    pub(super) at: &'a Place,
    /// The run's listings, and its own among them.
    pub(super) kept: &'a Listings,
    /// The key of the org in them.
    pub(super) key: &'a str,
    /// The tenant, for the messages.
    pub(super) label: &'a TenantLabel,
}

/// What a deploy did besides what it came to: for the tests, the log and the
/// warnings.
#[verus_verify]
pub(super) struct Notes {
    calls: Vec<&'static str>,
    changed: Vec<&'static str>,
    warnings: Vec<Event>,
}

#[verus_verify]
impl Notes {
    /// Nothing yet.
    #[verus_spec]
    pub(super) fn new() -> Self {
        Self {
            calls: Vec::new(),
            changed: Vec::new(),
            warnings: Vec::new(),
        }
    }
}

/// What a rule's deploy to its target came to.
#[verus_verify]
pub(super) enum Did {
    /// Datadog created the rule under this id.
    Created(String),
    /// A create it did not confirm made this rule: the org lists it.
    Found(String),
    /// It took the update.
    Updated,
    /// It took the update that turns the rule off.
    Disabled,
    /// The rule is as compiled (or off already): nothing was written.
    Unchanged,
    /// The rule is deleted by this run.
    Deleted,
    /// The rule went between the read and the delete: nothing was deleted.
    Vanished,
    /// The rule to turn off or to delete is gone.
    Gone,
    /// The rule to update is answered gone, and the request names a tag to
    /// look for: nothing was written.
    Absent,
    /// The rule failed.
    Failed(Event),
}

/// Why a rule is not known to be gone.
#[verus_verify]
enum Unsure {
    /// The org still lists it, or could not be listed: what was shown.
    Shown(String),
    /// The tenant failed.
    Failed(Failure),
}

/// The address of the rule *id*.
///
/// # Errors
///
/// *id* cannot be a segment of a path.
#[verus_spec(r => ensures r matches Ok(url) ==> url@ == rule_url(org.at@, id@))]
fn address(org: &Org<'_>, id: &str) -> Result<String, Failure> {
    let segment = segment_of(org, id)?;
    let mut url = org.at.rules();
    url.push('/');
    url.push_str(segment.as_str());
    proof! {
        reveal_strlit("/");
        assert("/"@ =~= seq!['/']);
        assert(url@ =~= rule_url(org.at@, id@));
    }
    Ok(url)
}

/// The read of the rule at *url*.
#[verus_spec(r => ensures r@ == got(url@))]
fn read(url: &str) -> Call {
    Call {
        verb: Verb::Get,
        url: url.to_owned(),
        body: None,
    }
}

/// The delete of the rule *permit* is for.
///
/// # Errors
///
/// Its id cannot be a segment of a path.
#[verus_spec(r => ensures r matches Ok(call) ==> call@ == removal(org.at@, permit@))]
fn delete(org: &Org<'_>, permit: DeletePermit) -> Result<Call, Failure> {
    let id = permit.spend();
    let url = address(org, id.as_str())?;
    Ok(Call {
        verb: Verb::Delete,
        url,
        body: None,
    })
}

/// *permit*, for the same rule.
// unproved(library): the derived `Clone`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == permit@)]
fn again(permit: &DeletePermit) -> DeletePermit {
    permit.clone()
}

/// The validation of *body*.
#[verus_spec(r => ensures r matches Ok(call) ==> call@ == validation_of(org.at@, *body))]
fn validation(org: &Org<'_>, body: &Json) -> Result<Call, Failure> {
    let bytes = bytes(org, body)?;
    let mut url = org.at.base.as_str().to_owned();
    url.push_str(VALIDATION_PATH);
    Ok(Call {
        verb: Verb::Post,
        url,
        body: Some(bytes),
    })
}

/// The create of *body*.
#[verus_spec(r => ensures r matches Ok(call) ==> call@ == create_of(org.at@, *body))]
fn creation(org: &Org<'_>, body: &Json) -> Result<Call, Failure> {
    let bytes = bytes(org, body)?;
    Ok(Call {
        verb: Verb::Post,
        url: org.at.rules(),
        body: Some(bytes),
    })
}

/// The update of the rule at *url* with *body*.
#[verus_spec(r =>
    ensures
        r matches Ok(call) ==> call@ == (Sent {
            verb: Verb::Put,
            url: url@,
            body: Some(bytes_of(*body)),
        }),
)]
fn update(org: &Org<'_>, url: &str, body: &Json) -> Result<Call, Failure> {
    let bytes = bytes(org, body)?;
    Ok(Call {
        verb: Verb::Put,
        url: url.to_owned(),
        body: Some(bytes),
    })
}

/// Has Datadog validate the compiled body of *rule*: the rule's failure when it
/// does not.
///
/// # Errors
///
/// The tenant's failure.
#[verus_spec(r =>
    requires
        allows(old(wire).license(), order_of(*rule), org.at@),
    ensures
        final(wire).license() == old(wire).license(),
        extends(old(wire).log(), final(wire).log()),
        no_create(org.at@, old(wire).log()) ==> no_create(org.at@, final(wire).log()),
        quiet(org.at@, old(wire).log()) ==> quiet(org.at@, final(wire).log()),
        // Nothing but the validation is sent.
        adds_only(old(wire).log(), final(wire).log(), validation_of(org.at@, rule.body)),
        r matches Ok(None) ==> validated(org.at@, rule.body, final(wire).log()),
)]
async fn validate(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &RuleDeploy,
    notes: &mut Notes,
) -> Result<Option<Event>, Failure> {
    notes.calls.push("POST validation");
    let call = match validation(org, &rule.body) {
        Ok(call) => call,
        Err(failure) => return failure_of(failure),
    };
    proof_decl! { let ghost log = wire.log(); }
    let answer = match wire.send(call).await {
        Ok(answer) => answer,
        Err(failure) => {
            proof! { lemma_validation(org.at@, log, wire.log().last()); }
            return failure_of(failure);
        }
    };
    proof! { lemma_validation(org.at@, log, wire.log().last()); }
    if !succeeded(answer.status) {
        return Ok(Some(refused_validation(&answer)));
    }
    // Datadog answers 204: another 2xx that says something is not its verdict.
    // <https://docs.datadoghq.com/api/latest/security-monitoring/validate-a-detection-rule.md>
    if answer.status != 204 && says_something(&answer) {
        return Ok(Some(no_verdict(&answer)));
    }
    proof! {
        assert(validates(org.at@, rule.body, wire.log().last()));
        assert(wire.log()[log.len() as int] == wire.log().last());
    }
    Ok(None)
}

/// What the create of *rule* came to.
#[verus_verify]
enum Posted {
    /// Datadog created the rule with this id.
    Created(String),
    /// No answer, a `5xx`, or an answer with no rule: Datadog may have
    /// created it.
    Unconfirmed(Event),
    /// Datadog refused it.
    Failed(Event),
}

/// Sends the create of *rule*, and keeps the rule it made in the run's
/// listing with the tags it was sent with, so that a later lookup of its tag
/// finds it rather than create a second.
///
/// # Errors
///
/// The tenant's failure.
#[verus_spec(r =>
    requires
        (old(wire).license())(old(wire).log(), create_of(org.at@, rule.body)),
    ensures
        final(wire).license() == old(wire).license(),
        r matches Ok(Posted::Created(id)) ==> created_as(
            org.at@,
            rule.body,
            final(wire).log().last(),
            id@,
        ),
        r matches Ok(Posted::Unconfirmed(_)) ==> final(wire).log() == old(wire).log().push(
            final(wire).log().last(),
        ) && final(wire).log().last().sent == create_of(org.at@, rule.body) && unconfirmed(
            final(wire).log().last(),
        ),
        r matches Ok(Posted::Created(id)) ==> remembered(*org, rule.body, id@),
        (r is Err || r matches Ok(Posted::Failed(_))) ==> {
            ||| final(wire).log() == old(wire).log()
            ||| {
                &&& final(wire).log() == old(wire).log().push(final(wire).log().last())
                &&& final(wire).log().last().sent == create_of(org.at@, rule.body)
                &&& turned_down(final(wire).log().last())
            }
        },
)]
async fn post(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &RuleDeploy,
    notes: &mut Notes,
) -> Result<Posted, Failure> {
    notes.calls.push("POST");
    let call = match creation(org, &rule.body) {
        Ok(call) => call,
        Err(failure) => return refused_post(failure),
    };
    let answer = match wire.send(call).await {
        Ok(answer) => answer,
        // Whether Datadog took it is not known, unless the run was cancelled or
        // the answer was a rate limit's or a refused key's.
        Err(failure) => {
            proof_decl! { let ghost by = wire.log().last(); }
            proof_with! { Ghost(by) }
            let unknown = unanswered(&failure);
            if unknown {
                return Ok(Posted::Unconfirmed(got_no_answer(rule, failure)));
            }
            return refused_post(failure);
        }
    };
    if answer.status >= 500 {
        return Ok(Posted::Unconfirmed(got_status(rule, &answer)));
    }
    if !succeeded(answer.status) {
        return Ok(Posted::Failed(refused("POST", RULES_PATH, &answer)));
    }
    let Some(body) = answer.json() else {
        return Ok(Posted::Unconfirmed(got_no_rule(rule, &answer)));
    };
    let Some(id) = rule_id(&body) else {
        return Ok(Posted::Unconfirmed(got_no_id(rule, &answer, &body)));
    };
    proof! { assert(created_as(org.at@, rule.body, wire.log().last(), id@)); }
    proof_decl! { let ghost by = seq![wire.log().last()]; }
    proof_with! { Ghost(by) }
    made(org, rule, id.as_str());
    Ok(Posted::Created(id))
}

/// Keeps the rule *id*, which the run created from *rule*, in its listing.
#[verus_spec(
    with
        Ghost(by): Ghost<Seq<Exchange>>,
    requires
        <Place as crate::deploy::listed::Place>::creates(org.at@, by, id@),
    ensures
        remembered(*org, rule.body, id@),
)]
fn made(org: &Org<'_>, rule: &RuleDeploy, id: &str) {
    let tags = rule_tags(&rule.body).unwrap_or_default();
    proof_with! { Ghost(by) }
    let made = Made::new(org.at, id, tags);
    proof! {
        assert(texts_of(Seq::<String>::empty()) =~= Seq::empty());
    }
    proof_decl! { let ghost kept = made; }
    record(org, &rule.body, made);
    proof! { assert(keeps(*org, rule.body, id@, kept)); }
}

/// Creates *rule*, once Datadog validated its body. A create Datadog may have
/// made without saying so is looked for in the org's listing, begun after it
/// (#3433), by the rule's tag: none, it is sent once more; one, that is the
/// rule; more, the rule fails naming them ([`RULE_DUPLICATED`]). A listing
/// that fails leaves the create unconfirmed.
///
/// # Errors
///
/// The tenant's failure.
#[verus_spec(r =>
    requires
        allows(old(wire).license(), order_of(*rule), org.at@),
        no_create(org.at@, old(wire).log()),
        quiet(org.at@, old(wire).log()),
        creates(order_of(*rule), org.at@),
    ensures
        final(wire).license() == old(wire).license(),
        r matches Ok(did) ==> did is Created || did is Found || did is Failed,
        went(*org, *rule, final(wire).log(), r),
)]
async fn create(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &RuleDeploy,
    notes: &mut Notes,
) -> Result<Did, Failure> {
    match validate(wire, org, rule, notes).await {
        Ok(None) => {}
        Ok(Some(why)) => return Ok(Did::Failed(why)),
        Err(failure) => return Err(failure),
    }
    proof! { assert(may_send(order_of(*rule), org.at@, wire.log(), create_of(org.at@, rule.body))); }
    proof_decl! { let ghost log = wire.log(); }
    let why = match post(wire, org, rule, notes).await {
        Ok(Posted::Created(id)) => return Ok(Did::Created(id)),
        Ok(Posted::Failed(why)) => return Ok(Did::Failed(why)),
        Ok(Posted::Unconfirmed(why)) => why,
        Err(failure) => return Err(failure),
    };
    proof_decl! { let ghost lost = wire.log().last(); }
    let answered = wire.now();
    proof! { assert(wire.log()[log.len() as int].ended < answered@); }
    // After the answer, not before the create: a listing that another rule's
    // deploy began while the create was on its way can lack its rule.
    let moment = moment(org);
    let Some(tag) = tag(&rule.body) else {
        return Ok(Did::Failed(why));
    };
    // A rule made with no such tag, as it is written, is never found by it.
    let tagged = match rule_tags(&rule.body) {
        Ok(tags) => holds(&tags, tag.as_str()),
        Err(()) => false,
    };
    if !tagged {
        return Ok(Did::Failed(why));
    }
    notes.calls.push("GET rules");
    let held = match listed_after(org, moment).await {
        Ok(held) => held,
        Err(failure) => return not_listed(why, failure),
    };
    if !held.is_of(org.at) || !held.since(answered) {
        return Ok(Did::Failed(why));
    }
    let ids = held.marked(tag.as_str());
    proof! { held.lemma_sound(); }
    proof_decl! { let ghost seen = (*held).seen(); }
    if ids.is_empty() {
        proof! {
            assert(nowhere(org.at@, rule.body, lost.ended, seen));
            assert(wire.log()[log.len() as int] == lost);
            assert(is_create(org.at@, lost));
            assert(one_lost(org.at@, rule.body, wire.log(), log.len() as int));
            assert(lost_once(org.at@, rule.body, wire.log()));
            lemma_validated(org.at@, rule.body, log, lost);
            assert(may_send(
                order_of(*rule),
                org.at@,
                wire.log(),
                create_of(org.at@, rule.body),
            ));
        }
        return match post(wire, org, rule, notes).await {
            Ok(Posted::Created(id)) => Ok(Did::Created(id)),
            Ok(Posted::Failed(why) | Posted::Unconfirmed(why)) => Ok(Did::Failed(why)),
            Err(failure) => Err(failure),
        };
    }
    if ids.len() > 1 {
        return Ok(Did::Failed(duplicated(rule, tag.as_str(), &ids)));
    }
    let id = ids[0].as_str();
    notes.warnings.push(confirmed(rule, tag.as_str(), id, &why));
    proof! {
        assert(marks_one(seen.rules(), tag@, id@));
        lemma_made(seen, id@);
    }
    proof_decl! { let ghost by = choose|by: Seq<Exchange>| #[trigger] makes(org.at@, by, id@); }
    // The run made it: a later listing may lack it still.
    proof_with! { Ghost(by) }
    made(org, rule, id);
    proof! {
        assert(found_as(org.at@, rule.body, seen, id@));
        assert(wire.log()[log.len() as int] == lost);
        assert(found_lost(org.at@, rule.body, wire.log(), log.len() as int, seen, id@));
    }
    Ok(Did::Found(id.to_owned()))
}

/// Confirms the `404` that the request just sent for the rule *id* was
/// answered (#3849). Datadog's `404` body does not name the rule, so a route's
/// is told apart only by the org's own listing (every page, as drift confirms
/// a `404`), begun after it: the rule is gone once that lacks it.
///
/// # Errors
///
/// Why the rule is not known to be gone.
#[verus_spec(r =>
    requires
        old(wire).log().len() > 0,
        not_found(org.at@, old(wire).log().last(), id@),
    ensures
        final(wire).license() == old(wire).license(),
        final(wire).log() == old(wire).log(),
        r matches Ok(gone) ==> goes(gone, org.at@, id@),
)]
async fn confirmed_gone(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    id: &str,
) -> Result<Gone, Unsure> {
    proof_decl! { let ghost by = wire.log().last(); }
    let answered = wire.now();
    proof! { assert(wire.log()[wire.log().len() - 1].ended < answered@); }
    let held = match listed_without(org, id).await {
        Ok(Some(held)) => held,
        Ok(None) => return Err(Unsure::Shown(still_listed())),
        Err(failure) => return Err(unsure(failure)),
    };
    if !held.is_of(org.at) || !held.since(answered) || held.lists(id) {
        return Err(Unsure::Shown(still_listed()));
    }
    proof! {
        held.lemma_sound();
        lemma_gone((*held).seen(), by, id@);
    }
    proof_decl! {
        let ghost from = choose|from: Seq<Exchange>| #[trigger] shows_gone(org.at@, from, id@);
    }
    proof_with! { Ghost(from) }
    let gone = Gone::new(org.at, id);
    Ok(gone)
}

/// The rule *id* that *rule* targets is gone: *answered* is the request that a
/// `404` answered, else the read just sent said `isDeleted: true`.
///
/// A rule to delete or to turn off is confirmed gone, then forgotten. One to
/// update is left for the deploy to look up by its tag when the request names
/// one (row 3b), else created again ([`RULE_RECREATED`]), unless deployment
/// state could not record it.
///
/// # Errors
///
/// The tenant's failure.
#[verus_spec(r =>
    requires
        allows(old(wire).license(), order_of(*rule), org.at@),
        no_create(org.at@, old(wire).log()),
        quiet(org.at@, old(wire).log()),
        old(wire).log().len() > 0,
        targets(*rule, id@),
        if answered is Some {
            not_found(org.at@, old(wire).log().last(), id@)
        } else {
            reads_deleted(org.at@, old(wire).log().last(), id@)
        },
    ensures
        final(wire).license() == old(wire).license(),
        went(*org, *rule, final(wire).log(), r),
)]
async fn gone(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &RuleDeploy,
    id: &str,
    answered: Option<&'static str>,
    notes: &mut Notes,
) -> Result<Did, Failure> {
    proof_decl! { let ghost by = wire.log().last(); }
    let deleting = matches!(&rule.action, Action::Delete(_));
    if rule.disable || deleting {
        let gone = match answered {
            Some(verb) => {
                notes.calls.push("GET rules");
                match confirmed_gone(wire, org, id).await {
                    Ok(gone) => gone,
                    Err(Unsure::Shown(shown)) => {
                        return Ok(Did::Failed(not_known_gone(org, verb, id, shown.as_str())));
                    }
                    Err(Unsure::Failed(failure)) => return Err(failure),
                }
            }
            None => {
                proof_decl! { let ghost from = seq![by]; }
                proof_with! { Ghost(from) }
                Gone::new(org.at, id)
            }
        };
        proof! { lemma_goes(gone, org.at@, id@); }
        forget(org, id, gone);
        if !rule.marked {
            notes.warnings.push(missing(id));
        }
        return Ok(Did::Gone);
    }
    proof! {
        assert(answers_gone(org.at@, by, id@));
        assert(answered_gone(org.at@, id@));
    }
    if rule.marked {
        return Ok(Did::Absent);
    }
    // The answer alone does not say it is gone: the org is listed again
    // before the run looks another rule up.
    doubt(org, id);
    notes.warnings.push(recreated(id));
    if let Some((code, message)) = &rule.recreate_refusal {
        return Ok(Did::Failed(event(code, message.as_str())));
    }
    create(wire, org, rule, notes).await
}

/// Deletes the rule *id* at *url*, which *rule* names and a read just showed as
/// *stored*.
///
/// # Errors
///
/// The tenant's failure.
#[verus_spec(r =>
    requires
        allows(old(wire).license(), order_of(*rule), org.at@),
        order_of(*rule).aim == Aim::Delete(permit@),
        permit@ == id@,
        old(wire).log().len() > 0,
        shows(org.at@, old(wire).log().last(), id@, *stored),
        no_create(org.at@, old(wire).log()),
        quiet(org.at@, old(wire).log()),
    ensures
        final(wire).license() == old(wire).license(),
        went(*org, *rule, final(wire).log(), r),
)]
async fn remove(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &RuleDeploy,
    id: &str,
    permit: DeletePermit,
    stored: &Json,
    notes: &mut Notes,
) -> Result<Did, Failure> {
    // What the delete rests on: the proof reads them.
    let _ = (rule, stored);
    notes.calls.push("DELETE");
    proof! {
        assert(shows(org.at@, wire.log()[wire.log().len() - 1], id@, *stored));
        assert(may_send(order_of(*rule), org.at@, wire.log(), removal(org.at@, id@)));
    }
    let call = match delete(org, permit) {
        Ok(call) => call,
        Err(failure) => return ended(failure),
    };
    let answer = match wire.send(call).await {
        Ok(answer) => answer,
        Err(failure) => return ended(failure),
    };
    proof_decl! { let ghost by = wire.log().last(); }
    if answer.status == 404 {
        notes.calls.push("GET rules");
        let gone = match confirmed_gone(wire, org, id).await {
            Ok(gone) => gone,
            Err(Unsure::Shown(shown)) => {
                return Ok(Did::Failed(not_known_gone(
                    org,
                    "DELETE",
                    id,
                    shown.as_str(),
                )));
            }
            Err(Unsure::Failed(failure)) => return Err(failure),
        };
        proof! { lemma_goes(gone, org.at@, id@); }
        forget(org, id, gone);
        proof! { assert(removal_missed(org.at@, by, id@)); }
        if answer.earlier_copy_may_have_run {
            proof! { assert(removes(org.at@, by, id@)); }
            // The earlier copy deleted it (#3911).
            return Ok(Did::Deleted);
        }
        notes.warnings.push(missing(id));
        return Ok(Did::Vanished);
    }
    if !succeeded(answer.status) {
        return Ok(Did::Failed(refused(
            "DELETE",
            path_of(org, id).as_str(),
            &answer,
        )));
    }
    proof_decl! { let ghost from = seq![by]; }
    proof! { assert(deletes(org.at@, from[0], id@) && removes(org.at@, by, id@)); }
    proof_with! { Ghost(from) }
    let gone = Gone::new(org.at, id);
    proof! { lemma_goes(gone, org.at@, id@); }
    forget(org, id, gone);
    Ok(Did::Deleted)
}

/// Updates the rule *id* at *url*, which *rule* names and a read just showed as
/// *stored*, or turns it off.
///
/// # Errors
///
/// The tenant's failure.
#[verus_spec(r =>
    requires
        allows(old(wire).license(), order_of(*rule), org.at@),
        rule.action matches Action::Update(to) && to@ == id@,
        url@ == rule_url(org.at@, id@),
        old(wire).log().len() > 0,
        shows(org.at@, old(wire).log().last(), id@, *stored),
        no_create(org.at@, old(wire).log()),
        quiet(org.at@, old(wire).log()),
    ensures
        final(wire).license() == old(wire).license(),
        went(*org, *rule, final(wire).log(), r),
)]
async fn rewrite(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &RuleDeploy,
    id: &str,
    url: &str,
    stored: &Json,
    notes: &mut Notes,
) -> Result<Did, Failure> {
    proof_decl! {
        let ghost log = wire.log();
        let ghost by = log.last();
    }
    let version = version(stored);
    let body = if rule.disable {
        // A DISABLEMENT turns the rule off and nothing else (RFC §8.2): it is
        // not validated, so a rule whose content Datadog would now refuse is
        // still disabled.
        disable_body(version)
    } else {
        match validate(wire, org, rule, notes).await {
            Ok(None) => {}
            Ok(Some(why)) => return Ok(Did::Failed(why)),
            Err(failure) => return Err(failure),
        }
        update_body(&rule.body, version)
    };
    notes.calls.push("PUT");
    proof_decl! { let ghost fields = body; }
    let body = Json::Object(body);
    let call = match update(org, url, &body) {
        Ok(call) => call,
        Err(failure) => return ended(failure),
    };
    proof! {
        assert(wire.log()[log.len() - 1] == by);
        assert(fresh(org.at@, rule.body, wire.log(), by));
        assert(call@ == update_of(org.at@, id@, fields));
        assert(rewrites(order_of(*rule), org.at@, wire.log(), id@, by, *stored, fields));
        assert(may_send(order_of(*rule), org.at@, wire.log(), call@));
    }
    let answer = match wire.send(call).await {
        Ok(answer) => answer,
        Err(failure) => return ended(failure),
    };
    if answer.status == 404 {
        return gone(wire, org, rule, id, Some("PUT"), notes).await;
    }
    third_party_cases_left(rule, id, stored, &answer, notes);
    if succeeded(answer.status) {
        proof! {
            assert(wrote(order_of(*rule), org.at@, id@, wire.log().last(), by, *stored, fields));
        }
        return Ok(if rule.disable {
            Did::Disabled
        } else {
            Did::Updated
        });
    }
    if answer.status == 409 {
        return Ok(Did::Failed(changed_meanwhile(org, id, &answer)));
    }
    Ok(Did::Failed(refused(
        "PUT",
        path_of(org, id).as_str(),
        &answer,
    )))
}

/// Sends *rule* to its target: validated and created, or read, then deleted,
/// updated or turned off. A rule that is as compiled is sent nothing.
///
/// # Errors
///
/// The tenant's failure: a refused key, no answer to a request other than a
/// create.
#[verus_spec(r =>
    requires
        allows(old(wire).license(), order_of(*rule), org.at@),
        no_create(org.at@, old(wire).log()),
        quiet(org.at@, old(wire).log()),
    ensures
        final(wire).license() == old(wire).license(),
        went(*org, *rule, final(wire).log(), r),
)]
async fn run(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &RuleDeploy,
    notes: &mut Notes,
) -> Result<Did, Failure> {
    let id = match &rule.action {
        Action::Create => return create(wire, org, rule, notes).await,
        Action::Update(id) => id.as_str(),
        Action::Delete(permit) => permit.id(),
    };
    notes.calls.push("GET");
    let url = match address(org, id) {
        Ok(url) => url,
        Err(failure) => return ended(failure),
    };
    let answer = match wire.send(read(url.as_str())).await {
        Ok(answer) => answer,
        Err(failure) => return ended(failure),
    };
    if answer.status == 404 {
        return gone(wire, org, rule, id, Some("GET"), notes).await;
    }
    if !succeeded(answer.status) {
        return Ok(Did::Failed(refused(
            "GET",
            path_of(org, id).as_str(),
            &answer,
        )));
    }
    let Some(stored) = answer.json() else {
        return Ok(Did::Failed(no_rule(org, id, &answer)));
    };
    // An answer that is not this rule (a proxy's `{}`) proves nothing: nothing
    // is written on it.
    let same = match rule_id(&stored) {
        Some(held) => held.as_str() == id,
        None => false,
    };
    if !same {
        return Ok(Did::Failed(another_rule(org, id, &answer)));
    }
    if is_true(&stored, "isDeleted") {
        return gone(wire, org, rule, id, None, notes).await;
    }
    if is_true(&stored, "isDefault") {
        return Ok(Did::Failed(default_rule(id)));
    }
    proof_decl! { let ghost by = wire.log().last(); }
    proof! { assert(shows(org.at@, by, id@, stored)); }
    if let Action::Delete(permit) = &rule.action {
        return remove(wire, org, rule, id, again(permit), &stored, notes).await;
    }
    let changed = unlike(&rule.body, rule.disable, &stored);
    if changed.is_empty() {
        proof! { assert(kept_as(order_of(*rule), org.at@, id@, by, stored)); }
        return Ok(Did::Unchanged);
    }
    notes.changed = changed;
    rewrite(wire, org, rule, id, url.as_str(), &stored, notes).await
}

/// Sends *rule* to its target and nothing else, for a caller that asks for
/// that itself ([`super::deploy_rule`]).
///
/// # Errors
///
/// The tenant's failure.
#[verus_spec(r =>
    ensures
        r matches Ok(outcome) ==> exists|did: Did| #[trigger]
            came_to(order_of(*rule), org.at@, did) && concludes(*rule, did, outcome),
)]
pub(super) async fn alone(org: &Org<'_>, rule: &RuleDeploy) -> Result<RuleOutcome, Failure> {
    proof_with! { Ghost(one(order_of(*rule), org.at@)) }
    let mut wire = Wire::open(org.line);
    let mut notes = Notes::new();
    match run(&mut wire, org, rule, &mut notes).await {
        Ok(did) => {
            let outcome = concluded(rule, did, notes);
            Ok(outcome)
        }
        Err(failure) => Err(failure),
    }
}

/// The outcome of *rule*'s deploy, which came to *did*.
#[verus_spec(r => ensures concludes(*rule, did, r))]
fn concluded(rule: &RuleDeploy, did: Did, notes: Notes) -> RuleOutcome {
    let id = match &rule.action {
        Action::Create => String::new(),
        Action::Update(id) => id.as_str().to_owned(),
        Action::Delete(permit) => permit.id().to_owned(),
    };
    let deleting = matches!(&rule.action, Action::Delete(_));
    let mut outcome = RuleOutcome {
        state: IdChange::Keep,
        done: None,
        changed: notes.changed,
        calls: notes.calls,
        warnings: notes.warnings,
        failure: None,
        gone: false,
    };
    match did {
        Did::Created(id) | Did::Found(id) => {
            outcome.done = Some((RULE_CREATED, id.as_str().to_owned()));
            outcome.state = IdChange::Record(id);
        }
        Did::Updated => outcome.done = Some((RULE_UPDATED, id)),
        Did::Disabled => outcome.done = Some((RULE_DISABLED, id)),
        Did::Unchanged => outcome.done = Some((RULE_UNCHANGED, id)),
        Did::Deleted => {
            outcome.done = Some((RULE_DELETED, id));
            outcome.state = IdChange::Forget;
        }
        Did::Vanished => {
            outcome.done = Some((RULE_GONE, id));
            outcome.state = IdChange::Forget;
        }
        Did::Gone => {
            if deleting {
                outcome.done = Some((RULE_GONE, id));
            }
            outcome.state = IdChange::Forget;
            outcome.gone = rule.marked;
        }
        Did::Absent => outcome.gone = true,
        Did::Failed(why) => outcome.failure = Some(why),
    }
    outcome
}

/// Deploys *rule* to *org*.
///
/// A request that adopts ([`DeployRequest::adopt`](crate::connector::DeployRequest::adopt),
/// #4228) looks the rule up by its opentide tag first, over one listing of the
/// org per run; so does one whose recorded rule Datadog answers gone (row 3b).
/// What each step is for is said in [`adopt`](crate::deploy::adopt).
///
/// # Errors
///
/// The rule's failure, or the tenant's.
#[verus_spec(r => ensures r matches Ok(done) ==> reported(*rule.ask, org.at@, done))]
pub(super) async fn deploy(org: &Org<'_>, rule: Rule<'_>) -> Result<DeployOutcome, DeployError> {
    let body = match body_of(&rule) {
        Ok(body) => body,
        Err(error) => return Err(error),
    };
    if !tagged_as_itself(&rule, &body) {
        return Err(another_tag(org, &rule));
    }
    proof_with! { Ghost(deploys(*rule.ask, org.at@)) }
    let mut wire = Wire::open(org.line);
    let uuid = looked_for(&rule);
    // The answer that the recorded rule is gone: a create after it makes the
    // rule again.
    let mut lost = false;
    let mut step = rule.start();
    proof_decl! { let ghost mut seen: Option<Seen> = None; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            wire.license() == deploys(*rule.ask, org.at@),
            body == body_in(*rule.ask),
            own_tag(*rule.ask),
            uuid matches Some(uuid) ==> uuid@ == uuid_of(*rule.ask) && (rule.ask.adopt
                ==> shaped(uuid@, false)),
            step.sound(*rule.ask),
            step is End || no_create(org.at@, wire.log()),
            step matches Step::End(end) ==> *end is Ok || quiet(org.at@, wire.log()),
            step is End || quiet(org.at@, wire.log()),
            step matches Step::End(end) ==> (*end matches Ok(done) ==> reported(*rule.ask, org.at@, done)),
            step matches Step::LookUp(looking) ==> follows_gone(*rule.ask, org.at@, looking.stale(), looking.said()),
            step matches Step::Send(_, sending) ==> grounds_hold(*rule.ask, org.at@, sending.grounds(), seen),
        decreases step.left(),
    ))]
    loop {
        step = match step {
            Step::End(end) => return *end,
            Step::LookUp(looking) => {
                let found = match uuid {
                    Some(uuid) => {
                        let gone = looking.gone();
                        let marker = marker(uuid);
                        match listing(org, uuid, gone).await {
                            Ok(held) => match ours(held, org.at, marker.as_str(), gone) {
                                Some((found, held)) => {
                                    proof! { seen = seen_of(held); }
                                    let _ = held;
                                    Ok(found)
                                }
                                None => Err(elsewhere(org, uuid)),
                            },
                            Err(error) => Err(error),
                        }
                    }
                    None => Err(unmarked(org, &rule)),
                };
                proof! {
                    if let Ok(Listing::Complete(listed)) = &found {
                        lemma_found(
                            *rule.ask,
                            marker_of(uuid_of(*rule.ask)),
                            org.at@,
                            looking.stale(),
                            listed@,
                            seen,
                            answered_gone(org.at@, rule.ask.rule_id@),
                        );
                    }
                }
                looking.found(found)
            }
            Step::Send(target, sending) => {
                proof! {
                    lemma_licensed(*rule.ask, org.at@, target, sending.grounds(), seen);
                }
                proof_decl! {
                    let ghost to = target;
                    let ghost grounds = sending.grounds();
                }
                let answer = send_to(&mut wire, org, &rule, &body, target, lost).await;
                proof! { lemma_reported(*rule.ask, org.at@, to, grounds, seen, answer); }
                lost = match &answer {
                    Ok(Answered::Gone(_)) => true,
                    _ => lost,
                };
                sending.answered(answer)
            }
        };
    }
}

/// Sends *rule*, whose compiled body is *body*, to *target*; *lost* says that
/// its recorded rule was answered gone before.
///
/// # Errors
///
/// The rule's failure, or the tenant's.
#[verus_spec(r =>
    requires
        *body == body_in(*rule.ask),
        allows(old(wire).license(), asked(*rule.ask, target), org.at@),
        no_create(org.at@, old(wire).log()),
        quiet(org.at@, old(wire).log()),
    ensures
        final(wire).license() == old(wire).license(),
        r matches Ok(Answered::Gone(_)) ==> no_create(org.at@, final(wire).log()),
        // What Datadog took is never told as a failure.
        !(r matches Ok(Answered::Done(_))) ==> quiet(org.at@, final(wire).log()),
        answers(*rule.ask, org.at@, target, r),
)]
async fn send_to(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    rule: &Rule<'_>,
    body: &Json,
    target: Target,
    lost: bool,
) -> Result<Answered, DeployError> {
    proof_decl! { let ghost to = target; }
    let ask = rule.ask;
    let id = match &target {
        Target::Create => ask.rule_id.to_owned(),
        Target::Existing(id) => id.as_str().to_owned(),
        Target::Delete(permit) => permit.id().to_owned(),
    };
    let mut notes = Notes::new();
    let action = match target {
        Target::Create => {
            if lost {
                notes.warnings.push(recreated(ask.rule_id));
            }
            Action::Create
        }
        Target::Existing(id) => Action::Update(id),
        Target::Delete(permit) => Action::Delete(permit),
    };
    let sent = RuleDeploy {
        action,
        body: body.copied(),
        disable: matches!(ask.operation, Operation::Disable),
        recreate_refusal: refusal(rule),
        marked: ask.adopt || ask.uuid.is_some(),
    };
    proof! { assert(order_of(sent) == asked(*ask, to)); }
    let did = match run(wire, org, &sent, &mut notes).await {
        Ok(did) => did,
        Err(failure) => return Err(stopped(org, failure)),
    };
    let outcome = concluded(&sent, did, notes);
    if outcome.gone && !left_to_the_lookup(rule, id.as_str()) {
        // One the deploy is about to look up is left for that lookup to judge
        // (#4507).
        doubt(org, id.as_str());
    }
    let gone = outcome.gone;
    let done = match told(rule, id.as_str(), outcome) {
        Ok(done) => done,
        Err(error) => return Err(error),
    };
    Ok(if gone {
        Answered::Gone(done)
    } else {
        Answered::Done(done)
    })
}

/// What *rule*'s deploy to the rule *id* reports: its *outcome*, or its failure
/// with what it did before. *id* is the rule's own for a create.
///
/// # Errors
///
/// The rule's failure.
#[verus_spec(r =>
    requires
        outcome.failure is Some ==> outcome.state is Keep,
    ensures
        r is Ok <==> outcome.failure is None,
        r matches Ok(done) ==> done.id_change == Some(outcome.state) && match outcome.state {
            IdChange::Record(new) => id_of(done) == Some(new@),
            IdChange::Keep => id_of(done) == Some(id@),
            IdChange::Forget => done.remote_id is None,
        } && done.operation == rule.ask.operation && !done.released && (outcome.done matches Some(
            said,
        ) ==> raised(events_of(done), said.0@)),
)]
fn told(rule: &Rule<'_>, id: &str, outcome: RuleOutcome) -> Result<DeployOutcome, DeployError> {
    let events = events(&outcome);
    let remote_id = match &outcome.state {
        IdChange::Record(id) => Some(id.as_str().to_owned()),
        IdChange::Keep => Some(id.to_owned()),
        IdChange::Forget => None,
    };
    let done = DeployOutcome {
        id_change: Some(outcome.state),
        sysdig: None,
        sysdig_beside: None,
        events,
        remote_id,
        operation: rule.ask.operation,
        warnings: warned(outcome.warnings),
        released: false,
    };
    match outcome.failure {
        None => Ok(done),
        Some(why) => Err(failed(rule, why, done)),
    }
}

/// What came of a staging copy.
#[verus_verify]
pub(super) enum Cleaned {
    /// The org does not hold it: nothing was deleted.
    Absent,
    /// It is Datadog's own rule: left.
    Default,
    /// It does not carry the rule's tag: left.
    Unmarked,
    /// It may not be deleted: left.
    Kept(Refusal),
    /// This run deleted it.
    Deleted,
}

/// Why a staging copy is not known to be cleaned up.
#[verus_verify]
pub(super) enum Unclean {
    /// The read or the delete failed.
    Failed(Failure),
    /// It answered a `404` that the org's listing does not confirm: which
    /// request, and what was shown.
    Unsure(&'static str, String),
}

/// Deletes the staging copy *copy*, once its ownership is checked
/// (deployment-state "The ownership check", datadog-1.0 "Retiring a closed
/// pull request").
///
/// # Errors
///
/// Why it is not known to be gone.
#[verus_spec(r => ensures r matches Ok(cleaned) ==> cleans(*org, *copy, cleaned))]
pub(super) async fn retire(org: &Org<'_>, copy: &Staged<'_>) -> Result<Cleaned, Unclean> {
    proof_with! { Ghost(retires(*copy, org.at@)) }
    let mut wire = Wire::open(org.line);
    clean(&mut wire, org, copy).await
}

/// [`retire`], over *wire*.
///
/// # Errors
///
/// Why it is not known to be gone.
#[verus_spec(r =>
    requires
        old(wire).license() == retires(*copy, org.at@),
        old(wire).log().len() == 0,
    ensures
        r matches Ok(cleaned) ==> cleans(*org, *copy, cleaned),
        !(r matches Ok(Cleaned::Deleted)) ==> quiet(org.at@, final(wire).log()),
)]
async fn clean(
    wire: &mut Wire<'_, Failure>,
    org: &Org<'_>,
    copy: &Staged<'_>,
) -> Result<Cleaned, Unclean> {
    let id = copy.id;
    let url = match address(org, id) {
        Ok(url) => url,
        Err(failure) => return Err(Unclean::Failed(failure)),
    };
    let answer = match wire.send(read(url.as_str())).await {
        Ok(answer) => answer,
        Err(failure) => return Err(Unclean::Failed(failure)),
    };
    if answer.status == 404 {
        return match confirmed_gone(wire, org, id).await {
            Ok(gone) => {
                proof! { lemma_goes(gone, org.at@, id@); }
                forget(org, id, gone);
                Ok(Cleaned::Absent)
            }
            Err(Unsure::Shown(shown)) => Err(Unclean::Unsure("GET", shown)),
            Err(Unsure::Failed(failure)) => Err(Unclean::Failed(failure)),
        };
    }
    if !succeeded(answer.status) {
        return Err(Unclean::Failed(refusal_of("GET", org, id, &answer)));
    }
    let Some(rule) = answer.json() else {
        return Err(Unclean::Failed(another(org, id, &answer)));
    };
    // A `2xx` that is not this rule (a proxy's `{}`) proves nothing: nothing
    // is deleted on it, nor on an id that is this one but for its spaces.
    let named = match get(&rule, "id") {
        Some(Json::Str(held)) => held.as_str() == id,
        _ => false,
    };
    let same = match rule_id(&rule) {
        Some(held) => held.as_str() == id,
        None => false,
    };
    if !named || !same {
        return Err(Unclean::Failed(another(org, id, &answer)));
    }
    proof_decl! { let ghost by = wire.log().last(); }
    proof! { assert(reads(org.at@, by, id@, rule)); }
    // Read `isDeleted: true`, once it is this rule: Datadog's own word that it
    // is gone.
    if is_true(&rule, "isDeleted") {
        proof_decl! { let ghost from = seq![by]; }
        proof_with! { Ghost(from) }
        let gone = Gone::new(org.at, id);
        proof! { lemma_goes(gone, org.at@, id@); }
        forget(org, id, gone);
        return Ok(Cleaned::Absent);
    }
    if is_true(&rule, "isDefault") {
        return Ok(Cleaned::Default);
    }
    if copy.marked {
        let tag = marker(copy.uuid);
        let marked = match rule_tags(&rule) {
            Ok(tags) => holds(&tags, tag.as_str()),
            Err(()) => false,
        };
        if !marked {
            return Ok(Cleaned::Unmarked);
        }
    }
    let permit = match copy.clearance.permit(id, Identity::Proven) {
        Ok(permit) => permit,
        Err(why) => return Ok(Cleaned::Kept(why)),
    };
    let call = match delete(org, permit) {
        Ok(call) => call,
        Err(failure) => return Err(Unclean::Failed(failure)),
    };
    proof! { assert(clears(*copy, org.at@, by, rule)); }
    let answer = match wire.send(call).await {
        Ok(answer) => answer,
        Err(failure) => return Err(Unclean::Failed(failure)),
    };
    proof_decl! { let ghost by = wire.log().last(); }
    if answer.status == 404 {
        proof! {
            assert(removal_missed(org.at@, by, id@));
            assert(answer.earlier_copy_may_have_run ==> removes(org.at@, by, id@));
        }
        return match confirmed_gone(wire, org, id).await {
            Ok(gone) => {
                proof! { lemma_goes(gone, org.at@, id@); }
                forget(org, id, gone);
                // The earlier copy of the delete did it (#3911).
                Ok(if answer.earlier_copy_may_have_run {
                    Cleaned::Deleted
                } else {
                    Cleaned::Absent
                })
            }
            Err(Unsure::Shown(shown)) => Err(Unclean::Unsure("DELETE", shown)),
            Err(Unsure::Failed(failure)) => Err(Unclean::Failed(failure)),
        };
    }
    if !succeeded(answer.status) {
        return Err(Unclean::Failed(refusal_of("DELETE", org, id, &answer)));
    }
    proof_decl! { let ghost from = seq![by]; }
    proof! { assert(deletes(org.at@, from[0], id@) && removes(org.at@, by, id@)); }
    proof_with! { Ghost(from) }
    let gone = Gone::new(org.at, id);
    proof! { lemma_goes(gone, org.at@, id@); }
    forget(org, id, gone);
    Ok(Cleaned::Deleted)
}

/// Whether *body*, the compiled one of *rule*, if it is to be written, does not
/// carry the tag of another rule: a create that was not confirmed is looked for by it.
#[verus_spec(r =>
    requires
        *body == body_in(*rule.ask),
    ensures
        r == own_tag(*rule.ask),
)]
fn tagged_as_itself(rule: &Rule<'_>, body: &Json) -> bool {
    if !matches!(rule.ask.operation, Operation::Create | Operation::Update) {
        return true;
    }
    let uuid = if rule.ask.adopt {
        rule.ask.rule_id
    } else {
        match rule.ask.uuid {
            Some(uuid) => uuid,
            None => return true,
        }
    };
    match tag(body) {
        Some(tag) => tag.as_str() == marker(uuid).as_str(),
        None => true,
    }
}

/// The compiled body of *rule*; none for a delete that has none.
///
/// # Errors
///
/// It is not JSON.
#[verus_spec(r => ensures r matches Ok(body) ==> body == body_in(*rule.ask))]
fn body_of(rule: &Rule<'_>) -> Result<Json, DeployError> {
    let ask = rule.ask;
    if matches!(ask.operation, Operation::Delete) && ask.body.is_empty() {
        return Ok(Json::Null);
    }
    match parsed(ask.body) {
        Some(body) => Ok(body),
        None => Err(not_json(rule)),
    }
}

/// Why *rule* cannot be created again, when it cannot.
#[verus_spec(r => ensures r is Some <==> rule.ask.refused)]
fn refusal(rule: &Rule<'_>) -> Option<(&'static str, String)> {
    if rule.ask.refused {
        Some(refused_again(rule))
    } else {
        None
    }
}

/// The rule *uuid*'s `opentide_uuid:<uuid>` tag, as compile writes it.
#[verus_spec(r => ensures r@ == marker_of(uuid@))]
pub(super) fn marker(uuid: &str) -> String {
    let mut tag = UUID_TAG.to_owned();
    tag.push(':');
    tag.push_str(lowered(uuid.trim()).as_str());
    proof! {
        reveal_strlit(":");
        assert(":"@ =~= seq![':']);
        assert(tag@ =~= marker_of(uuid@));
    }
    tag
}

/// The properties a deploy of *body* (or a disable) would change on the rule
/// *stored*: none when it is as it should be. A disable reads `isEnabled`
/// alone.
#[verus_spec(r => ensures r@.len() == 0 <==> alike(*body, disable, *stored))]
fn unlike(body: &Json, disable: bool, stored: &Json) -> Vec<&'static str> {
    if !disable {
        return differing(body, stored);
    }
    let off = match get(stored, "isEnabled") {
        Some(Json::Bool(on)) => !*on,
        _ => false,
    };
    let mut changed = Vec::new();
    if !off {
        changed.push("isEnabled");
    }
    changed
}

// What the run keeps and what is said: nothing here sends a deploy's request,
// and nothing is claimed of it but what its contract says.

/// *id* as one segment of a path ([`seg`]).
///
/// # Errors
///
/// It is empty, `.` or `..`: nothing is sent.
// unproved(library): the bytes are `path::seg_spec`'s, proved; that they are written as
// their characters is `Display`'s, and
// `a_rule_id_is_one_segment_of_the_path_it_is_asked_for_by` holds it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(text) ==> text@ == segment(id@))]
fn segment_of(org: &Org<'_>, id: &str) -> Result<String, Failure> {
    Ok(seg(org.label, id)?.to_string())
}

/// *body* as it is sent: serde_json's compact JSON.
///
/// # Errors
///
/// It cannot be written.
// unproved(library): serde_json's
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(bytes) ==> bytes@ == bytes_of(*body))]
fn bytes(org: &Org<'_>, body: &Json) -> Result<Vec<u8>, Failure> {
    serde_json::to_vec(body).map_err(|error| {
        Failure::NoAnswer(ConnectorError::Setup {
            platform: PLATFORM.to_owned(),
            tenant: org.label.tenant.clone(),
            message: error.to_string(),
        })
    })
}

/// *text* in lower case.
// unproved(library): the standard library's Unicode tables
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == lower(text@))]
fn lowered(text: &str) -> String {
    text.to_lowercase()
}

/// The rule's `opentide_uuid:<uuid>` tag, lower case, as the body carries it.
/// None when it names two rules: which one it is, the body does not say.
// unproved(library): the standard library's Unicode tables
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some <==> tag_of(*body) is Some,
        r matches Some(tag) ==> tag_of(*body) == Some(tag@),
)]
pub(super) fn tag(body: &Json) -> Option<String> {
    let Some(Json::Array(tags)) = body.get("tags") else {
        return None;
    };
    let head = format!("{UUID_TAG}:");
    let mut found = tags
        .iter()
        .map(|tag| tag.to_text().trim().to_lowercase())
        .filter(|tag| tag.len() > head.len() && tag.starts_with(&head));
    let tag = found.next()?;
    found.all(|other| other == tag).then_some(tag)
}

/// The properties opentide owns that differ on the rule *stored*
/// ([`differences`]).
// unproved(pending #5277)
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@.len() == 0 <==> agrees(*body, *stored))]
fn differing(body: &Json, stored: &Json) -> Vec<&'static str> {
    match stored {
        Json::Object(stored) => differences(body, stored),
        _ => differences(body, &Object::new()),
    }
}

/// The run's listings, as its cache keeps them.
#[verus_verify(external_body)]
#[verus_spec(r => ensures *r == kept_by(*org.kept))]
fn cache<'a>(org: &Org<'a>) -> &'a crate::deploy::listing::Listings<Held> {
    &org.kept.0
}

/// This moment of the run, in listings.
#[verus_spec(r => ensures kept_by(*org.kept).timed(r))]
fn moment(org: &Org<'_>) -> Moment {
    cache(org).now()
}

/// The run's listing of *org* begun after *moment*: the kept one when it was,
/// else a new one.
///
/// Trusted for one thing, as the two below: a closure that returns the future
/// of an `async fn` that borrows is what this Verus stops on. The promise is
/// the cache's own.
///
/// # Errors
///
/// The org's rules could not be listed.
// unproved(library): Verus stops on the closure's borrowing future; its contract is `after`'s own.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(held) ==> kept_by(*org.kept).gives(org.key@, *held))]
async fn listed_after(org: &Org<'_>, moment: Moment) -> Result<Arc<Held>, Failure> {
    cache(org).after(org.key, moment, || listed(org)).await
}

/// Whether a listing of *org* begun after this call lacks the rule *id*, which
/// the org answered not found just now.
///
/// # Errors
///
/// The org's rules could not be listed.
// unproved(library): Verus stops on the closure's borrowing future; its contract is `gone`'s own.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Ok(true) ==> kept_by(*org.kept).confirms(org.key@, id@),
        r matches Ok(false) ==> kept_by(*org.kept).contradicts(org.key@, id@),
)]
async fn unlisted_since(org: &Org<'_>, id: &str) -> Result<bool, Failure> {
    cache(org).gone(org.key, id, || listed(org)).await
}

/// The run's listing of *org*, when one begun after this call lacks the rule
/// *id*, which the org answered not found just now; `None` when it does not.
/// Another deploy may have had the org listed again since: the caller reads
/// what the listing says.
///
/// # Errors
///
/// The org's rules could not be listed.
#[verus_spec(r =>
    ensures
        r matches Ok(Some(held)) ==> kept_by(*org.kept).gives(org.key@, *held) && kept_by(
            *org.kept,
        ).confirms(org.key@, id@),
        r matches Ok(None) ==> kept_by(*org.kept).contradicts(org.key@, id@) || kept_by(
            *org.kept,
        ).unread(org.key@),
)]
async fn listed_without(org: &Org<'_>, id: &str) -> Result<Option<Arc<Held>>, Failure> {
    match unlisted_since(org, id).await {
        Ok(true) => Ok(cache(org).kept(org.key)),
        Ok(false) => Ok(None),
        Err(failure) => Err(failure),
    }
}

/// Lists *org*'s rules.
async fn listed(org: &Org<'_>) -> Result<Held, Failure> {
    list(org.line, org.at).await.map_err(unlisted)
}

/// The cache's `proving` of *org*'s listings, each load one whole listing.
///
/// # Errors
///
/// The org's rules could not be listed.
// unproved(library): Verus stops on the closure's borrowing future; its contract is `proving`'s own.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Ok(Some(held)) ==> kept_by(*org.kept).gives(org.key@, *held),
        r matches Ok(Some(held)) ==> (gone matches Some(id) ==> !kept_lists(*held, name_of::<Held>(id@))),
        r matches Ok(None) ==> (gone matches Some(id) && kept_by(*org.kept).contradicts(org.key@, id@)),
)]
async fn proving(org: &Org<'_>, gone: Option<&str>) -> Result<Option<Arc<Held>>, Failure> {
    cache(org).proving(org.key, gone, || listed(org)).await
}

/// The run's listing of *org*, taken at most once, for the lookup of the rule
/// *uuid* by its tag: any listing of the run serves, since a rule is looked up
/// before it is created. `None` when the org still lists *gone*, the recorded
/// id it answered not found
/// ([`Listings::proving`](crate::deploy::listing::Listings::proving)).
///
/// A listing that failed for the rule's reason (a refusal, a rate limit) is
/// kept for the run when it has no listing: the next rule looked up fails at
/// once.
///
/// # Errors
///
/// [`RULE_LOOKUP_FAILED`], or the tenant's failure (a refused key, no answer).
#[verus_spec(r =>
    ensures
        r matches Ok(Some(held)) ==> kept_by(*org.kept).gives(org.key@, *held),
        r matches Ok(Some(held)) ==> (gone matches Some(id) ==> !lists(held.seen().rules(), id@)),
        r matches Ok(None) ==> (gone matches Some(id) && kept_by(*org.kept).contradicts(org.key@, id@)),
)]
async fn listing(
    org: &Org<'_>,
    uuid: &str,
    gone: Option<&str>,
) -> Result<Option<Arc<Held>>, DeployError> {
    if let Some(why) = cache(org).failure(org.key) {
        return Err(lookup_failed(org, uuid, &why));
    }
    match proving(org, gone).await {
        Ok(held) => {
            proof! {
                if let (Some(held), Some(id)) = (&held, &gone) {
                    lemma_unlisted(held, id@);
                }
            }
            Ok(held)
        }
        Err(failure) => Err(unread(org, uuid, failure)),
    }
}

/// Why the lookup of the rule *uuid* failed when the listing did, *failure*:
/// one for the rule's reason is kept for the run when it has no listing.
// unproved(no-promise): it chooses the words of a failure, and whether the next lookup fails at
// once; the tests hold both
#[verus_verify(external_body)]
fn unread(org: &Org<'_>, uuid: &str, failure: Failure) -> DeployError {
    let why = match failure {
        Failure::Api(error) => error.to_string(),
        Failure::RateLimited(message) => message,
        failure => return stopped(org, failure),
    };
    // A listing kept from before still serves the rules it can.
    if cache(org).kept(org.key).is_none() {
        cache(org).keep_failure(org.key, why.clone());
    }
    lookup_failed(org, uuid, &why)
}

/// The run created *made* from *body*: a later lookup of its tag finds it.
#[verus_spec(
    requires
        tagged_as(*body, made.change()),
    ensures
        kept_by(*org.kept).created(org.key@, made.key()->Some_0, made),
)]
fn record(org: &Org<'_>, body: &Json, made: Made) {
    let _ = body;
    let id = made.id().to_owned();
    cache(org).record(org.key, id.as_str(), made);
}

/// The org does not hold the rule *id* any more, as *gone* says: the run never
/// finds it again.
#[verus_spec(
    requires
        goes(gone, org.at@, id@),
    ensures
        forgotten(*org, id@),
)]
fn forget(org: &Org<'_>, id: &str, gone: Gone) {
    // The proof reads it.
    let _ = id;
    cache(org).forget_rule(org.key, gone);
}

/// The org answered not found for the rule *id*: it is listed again before the
/// next lookup.
#[verus_spec(
    ensures
        kept_by(*org.kept).doubts(org.key@, id@) || kept_by(*org.kept).unlisted(org.key@),
)]
fn doubt(org: &Org<'_>, id: &str) {
    cache(org).doubt(org.key, id);
}

/// Whether the deploy itself looks the rule *id* up next.
#[verus_verify(external_body)]
fn left_to_the_lookup(rule: &Rule<'_>, id: &str) -> bool {
    looks_up_gone(rule.request, id)
}

/// Whether *answer* has a body that is not blank.
// unproved(no-promise): what a 2xx other than a 204 says is not Datadog's to say
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == !blank(answer@.body))]
fn says_something(answer: &Answer) -> bool {
    !answer.text().trim().is_empty()
}

/// Whether *failure* leaves it unknown whether Datadog took the request: no
/// answer came. A cancelled run says nothing of it either, and stops.
// unproved(no-promise): which failures end the run is not a promise of the deploy's
#[verus_verify(external_body)]
#[verus_spec(r =>
    with
        Ghost(by): Ghost<Exchange>,
    ensures
        !r ==> dismissed(by),
)]
fn unanswered(failure: &Failure) -> bool {
    matches!(failure, Failure::NoAnswer(error) if !matches!(error, ConnectorError::Cancelled))
}

/// *failure* as the rule's, or the tenant's.
///
/// # Errors
///
/// The tenant's.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(did) ==> did is Failed)]
fn ended(failure: Failure) -> Result<Did, Failure> {
    rule_failure(failure).map(Did::Failed)
}

/// *failure* as the rule's, or the tenant's.
///
/// # Errors
///
/// The tenant's.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(why) ==> why is Some)]
fn failure_of(failure: Failure) -> Result<Option<Event>, Failure> {
    rule_failure(failure).map(Some)
}

/// *failure* as the refusal of a create, or the tenant's.
///
/// # Errors
///
/// The tenant's.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(posted) ==> posted is Failed)]
fn refused_post(failure: Failure) -> Result<Posted, Failure> {
    rule_failure(failure).map(Posted::Failed)
}

/// A create that was not confirmed, *why*, whose org could not be listed.
///
/// # Errors
///
/// The run was cancelled.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(did) ==> did is Failed)]
fn not_listed(why: Event, failure: Failure) -> Result<Did, Failure> {
    if let Failure::NoAnswer(ConnectorError::Cancelled) = failure {
        return Err(failure);
    }
    Ok(Did::Failed(
        why.with("listing", TenantFailure::of(failure).message),
    ))
}

/// Why the listing of an org does not say that a rule is gone.
#[verus_verify(external_body)]
fn unsure(failure: Failure) -> Unsure {
    let shown = match failure {
        Failure::Api(error) => error.to_string(),
        Failure::RateLimited(message) => message,
        failure => return Unsure::Failed(failure),
    };
    Unsure::Shown(format!(
        "listing the org's rules to confirm it gone failed ({shown})"
    ))
}

/// What a listing that holds the rule says.
#[verus_verify(external_body)]
fn still_listed() -> String {
    "the org's rule listing still holds the rule".to_owned()
}

/// The tenant's failure.
#[verus_verify(external_body)]
fn stopped(org: &Org<'_>, failure: Failure) -> DeployError {
    tenant_error(&org.label.tenant, TenantFailure::of(failure))
}

/// The rule *id*'s path.
#[verus_verify(external_body)]
pub(super) fn path_of(org: &Org<'_>, id: &str) -> String {
    let segment = seg(org.label, id).map_or_else(|_| id.to_owned(), |segment| segment.to_string());
    format!("{RULES_PATH}/{segment}")
}

/// Datadog refused *verb* on *path* with *answer*.
#[verus_verify(external_body)]
fn refused(verb: &str, path: &str, answer: &Answer) -> Event {
    super::failed(&api_error(&format!("{verb} {path}"), answer))
}

/// Datadog refused *verb* on the rule *id* with *answer*.
#[verus_verify(external_body)]
fn refusal_of(verb: &str, org: &Org<'_>, id: &str, answer: &Answer) -> Failure {
    api_error(&format!("{verb} {}", path_of(org, id)), answer).into()
}

/// Datadog refused the validation with *answer*.
#[verus_verify(external_body)]
fn refused_validation(answer: &Answer) -> Event {
    refused("POST", VALIDATION_PATH, answer)
}

/// *answer* is not the validation's.
#[verus_verify(external_body)]
fn no_verdict(answer: &Answer) -> Event {
    super::failed(&ApiError::new(
        format!("POST {VALIDATION_PATH}"),
        answer.status,
        "the answer is not the validation's",
    ))
}

/// *answer*, to the read of the rule *id*, is no rule.
#[verus_verify(external_body)]
fn no_rule(org: &Org<'_>, id: &str, answer: &Answer) -> Event {
    super::failed(&ApiError::new(
        format!("GET {}", path_of(org, id)),
        answer.status,
        "the answer is not a rule",
    ))
}

/// *answer*, to the read of the rule *id*, is not that rule.
fn not_this_rule(org: &Org<'_>, id: &str, answer: &Answer) -> ApiError {
    ApiError::new(
        format!("GET {}", path_of(org, id)),
        answer.status,
        "the answer is not the rule asked for",
    )
}

/// *answer*, to the read of the rule *id*, is not that rule.
#[verus_verify(external_body)]
fn another_rule(org: &Org<'_>, id: &str, answer: &Answer) -> Event {
    super::failed(&not_this_rule(org, id, answer))
}

/// *answer*, to the read of the rule *id*, is not that rule.
#[verus_verify(external_body)]
fn another(org: &Org<'_>, id: &str, answer: &Answer) -> Failure {
    not_this_rule(org, id, answer).into()
}

/// The event *code*, saying *message*.
#[verus_verify(external_body)]
fn event(code: &'static str, message: &str) -> Event {
    Event::new(code, message)
}

/// The rule *id* is Datadog's own.
#[verus_verify(external_body)]
fn default_rule(id: &str) -> Event {
    Event::new(
        RULE_DEFAULT,
        format!(
            "Datadog rule {id} is a default rule, which opentide never changes or deletes: \
             remove its id from .opentide/states/deployment/"
        ),
    )
}

/// The rule *id* is gone, and forgotten.
#[verus_verify(external_body)]
fn missing(id: &str) -> Event {
    Event::new(
        RULE_MISSING,
        format!("Datadog rule {id} no longer exists on the tenant; its id is removed"),
    )
}

/// The recorded rule *id* is gone, and no other rule holds its tag (or it
/// has none to look for), so it is created again.
#[verus_verify(external_body)]
fn recreated(id: &str) -> Event {
    Event::new(
        RULE_RECREATED,
        format!("Datadog rule {id} no longer exists on the tenant; creating it again"),
    )
}

/// The `404` that *verb* on the rule *id* was answered is not confirmed.
#[verus_verify(external_body)]
fn not_known_gone(org: &Org<'_>, verb: &str, id: &str, shown: &str) -> Event {
    Event::new(
        super::REQUEST_FAILED,
        format!(
            "{verb} {}: HTTP 404, which a route answers too, so Datadog rule {id} is not known \
             gone: {shown}; its id is kept",
            path_of(org, id)
        ),
    )
}

/// The rule *id* changed between the read and the update.
#[verus_verify(external_body)]
fn changed_meanwhile(org: &Org<'_>, id: &str, answer: &Answer) -> Event {
    let action = format!("PUT {}", path_of(org, id));
    Event::new(
        CONCURRENT_MODIFICATION,
        format!(
            "Datadog rule {id} changed after deploy read it (HTTP 409 on the update, which \
             carries the version read): run the deploy again"
        ),
    )
    .with("detail", api_error(&action, answer).detail)
}

/// The name of *rule*, quoted.
fn quoted(rule: &RuleDeploy) -> String {
    let name = rule.body.get("name").map(Json::to_text).unwrap_or_default();
    opentide_schema::configuration::repr::quote(&name)
}

/// The create of *rule* went so, *how*, and is not confirmed.
fn unconfirmed_event(rule: &RuleDeploy, how: &str) -> Event {
    let quoted = quoted(rule);
    Event::new(
        CREATE_UNCONFIRMED,
        format!(
            "the create of {quoted} {how}, so Datadog may have created it with an id opentide \
             does not know; it is not sent again. Find the rule in Datadog: delete it, or record \
             its id in .opentide/states/deployment/"
        ),
    )
}

/// The create of *rule* got no answer.
#[verus_verify(external_body)]
fn got_no_answer(rule: &RuleDeploy, failure: Failure) -> Event {
    unconfirmed_event(rule, "got no answer").with("detail", TenantFailure::of(failure).message)
}

/// The create of *rule* got a gateway's or a server's *answer*.
#[verus_verify(external_body)]
fn got_status(rule: &RuleDeploy, answer: &Answer) -> Event {
    let error = api_error(&format!("POST {RULES_PATH}"), answer);
    unconfirmed_event(rule, &format!("got HTTP {}", answer.status))
        .with("detail", error.to_string())
}

/// The create of *rule* got an *answer* that is no rule.
#[verus_verify(external_body)]
fn got_no_rule(rule: &RuleDeploy, answer: &Answer) -> Event {
    let error = ApiError::new(
        format!("POST {RULES_PATH}"),
        answer.status,
        "the answer is not a rule",
    );
    unconfirmed_event(rule, "was answered with no rule").with("detail", error.to_string())
}

/// The create of *rule* got an *answer*, *body*, that names no rule.
#[verus_verify(external_body)]
fn got_no_id(rule: &RuleDeploy, answer: &Answer, body: &Json) -> Event {
    if let Json::Object(_) = body {
        return unconfirmed_event(rule, "was answered with no rule id");
    }
    got_no_rule(rule, answer)
}

/// The create of *rule* was not confirmed, *why*, and the org lists the rule
/// *id* with its *tag*.
#[verus_verify(external_body)]
fn confirmed(rule: &RuleDeploy, tag: &str, id: &str, why: &Event) -> Event {
    Event::new(
        CREATE_CONFIRMED,
        format!(
            "the create of {} was not confirmed, and the org's rules hold one tagged {tag}: \
             Datadog rule {id}, whose id is recorded",
            quoted(rule)
        ),
    )
    .with("detail", why.message.clone())
}

/// The create of *rule* was not confirmed, and the org lists the rules *ids*
/// with its *tag*.
#[verus_verify(external_body)]
fn duplicated(rule: &RuleDeploy, tag: &str, ids: &[String]) -> Event {
    Event::new(
        RULE_DUPLICATED,
        format!(
            "the create of {} was not confirmed, and the org's rules hold {} tagged {tag}: {}. \
             Delete all but one in Datadog and record its id in .opentide/states/deployment/, or \
             delete them all and deploy again",
            quoted(rule),
            ids.len(),
            ids.join(", ")
        ),
    )
}

/// Whether the update takes the rule out of `third_party`: the tenant's rule
/// *stored* holds third-party cases and the compiled *body* sends none.
fn left_third_party(body: &Json, stored: &Json) -> bool {
    body.get("thirdPartyCases").is_none() && holds_third_party_cases(stored)
}

/// [`THIRD_PARTY_CASES_KEPT`]: what a rule that stopped being `third_party`
/// is told when its `PUT` was refused with a `400`, or when the rule Datadog
/// answers still holds its third-party cases (#4835). A `PUT` keeps what it
/// leaves out, and Datadog refuses one with both kinds of cases, so deploy
/// knows no request that clears them. An answer that is no rule says nothing:
/// verification reads the rule again.
// unproved(no-promise): a warning; the deploy goes on as it would
#[verus_verify(external_body)]
fn third_party_cases_left(
    rule: &RuleDeploy,
    id: &str,
    stored: &Json,
    answer: &Answer,
    notes: &mut Notes,
) {
    if rule.disable || !left_third_party(&rule.body, stored) {
        return;
    }
    let what = match answer.status {
        200..=299 => match answer.json() {
            Some(answered) if holds_third_party_cases(&answered) => {
                "was updated, and still holds its old third-party cases"
            }
            _ => return,
        },
        400 => "holds third-party cases, and Datadog refused the update to another method",
        _ => return,
    };
    notes.warnings.push(Event::new(
        THIRD_PARTY_CASES_KEPT,
        format!(
            "Datadog rule {id} {what}. To replace it, deploy the rule once with a DELETION \
             status, then with its own status again: Datadog then creates it under a new id"
        ),
    ));
}

/// What was done, as the deploy's event.
#[verus_verify(external_body)]
#[verus_spec(r => ensures outcome.done matches Some(said) ==> raised(r@, said.0@))]
fn events(outcome: &RuleOutcome) -> Vec<DeployEvent> {
    outcome
        .done
        .iter()
        .map(|(event, id)| {
            let mut event = DeployEvent::new(*event).with_field("rule_id", id);
            if !outcome.changed.is_empty() {
                event = event.with_field("changed", outcome.changed.join(", "));
            }
            event
        })
        .collect()
}

/// *warnings*, as the deploy's.
#[verus_verify(external_body)]
fn warned(warnings: Vec<Event>) -> Vec<DeployWarning> {
    warnings
        .into_iter()
        .map(|warning| DeployWarning::new(warning.code, warning.message))
        .collect()
}

/// *failure* of a rule of *org*, placed.
fn placed(tenant: &str, failure: DeployFailure) -> DeployFailure {
    failure
        .with_field("platform", PLATFORM)
        .with_field("tenant", tenant)
}

/// *rule*'s failure *why*, with what it did before, *done*. One that is the
/// request's own refusal is the refusal as it was given.
#[verus_verify(external_body)]
#[verus_spec(requires done.id_change == Some(IdChange::Keep))]
fn failed(rule: &Rule<'_>, why: Event, mut done: DeployOutcome) -> DeployError {
    let refusal = rule
        .request
        .recreate_refusal
        .as_ref()
        .filter(|refusal| refusal.code == why.code && refusal.message == why.message);
    let mut failure = placed(
        rule.tenant,
        match refusal {
            Some(refusal) => refusal.clone(),
            None => DeployFailure::new(why.code, why.message),
        },
    );
    for (key, value) in why.fields {
        failure = failure.with_field(key, value);
    }
    done.remote_id = None;
    DeployError::rule(failure).with_partial(done)
}

/// The request's refusal of a rule created again.
#[verus_verify(external_body)]
fn refused_again(rule: &Rule<'_>) -> (&'static str, String) {
    rule.request
        .recreate_refusal
        .as_ref()
        .map_or((super::REQUEST_FAILED, String::new()), |refusal| {
            (refusal.code, refusal.message.clone())
        })
}

/// The compiled body is not JSON.
#[verus_verify(external_body)]
fn not_json(rule: &Rule<'_>) -> DeployError {
    let why = serde_json::from_slice::<Json>(rule.ask.body)
        .err()
        .map_or_else(String::new, |error| format!(": {error}"));
    DeployError::from(ConnectorError::refused(
        PLATFORM,
        rule.tenant,
        // Found before any request: no answer.
        None,
        format!("the compiled body is not JSON{why}"),
        None,
    ))
}

/// [`RULE_LOOKUP_FAILED`] for the rule *uuid*, whose lookup by tag failed:
/// *why*.
// unproved(no-promise): it only chooses the words of a failure
#[verus_verify(external_body)]
fn lookup_failed(org: &Org<'_>, uuid: &str, why: &str) -> DeployError {
    let tag = marker(uuid);
    DeployError::rule(placed(
        &org.label.tenant,
        DeployFailure::new(
            RULE_LOOKUP_FAILED,
            format!(
                "listing the org's rules to find the rule tagged {tag} failed, so it is not known \
                 whether Datadog already holds it; nothing was created: {why}"
            ),
        ),
    ))
}

/// The compiled body is tagged as another rule: nothing is sent.
// unproved(no-promise): it only chooses the words of a failure
#[verus_verify(external_body)]
fn another_tag(org: &Org<'_>, rule: &Rule<'_>) -> DeployError {
    DeployError::rule(placed(
        &org.label.tenant,
        DeployFailure::new(
            RULE_LOOKUP_FAILED,
            format!(
                "the compiled body of rule {:?} has the {UUID_TAG} tag of another rule, so a \
                 lookup would find that one; nothing was sent",
                rule.request.rule_id
            ),
        ),
    ))
}

/// Why a request whose UUID names no tag is not looked up: an adoption is
/// decided by its tag alone. Never an empty listing, which would say the org
/// was read.
#[verus_verify(external_body)]
fn unmarked(org: &Org<'_>, rule: &Rule<'_>) -> DeployError {
    DeployError::rule(placed(
        &org.label.tenant,
        DeployFailure::new(
            RULE_LOOKUP_FAILED,
            format!(
                "{:?} is not a UUID, so no tag can name it",
                rule.request.rule_id
            ),
        ),
    ))
}

/// The run's listing is of another address than the one deployed to: the
/// tenant's site changed within the run.
#[verus_verify(external_body)]
fn elsewhere(org: &Org<'_>, uuid: &str) -> DeployError {
    lookup_failed(org, uuid, "the rules listed are another site's")
}

// The contract: which request may leave. Ghost only, erased from a normal build.
verus! {

/// What a listing was read from.
#[cfg(verus_keep_ghost)]
pub(super) type Seen = SeenOf<Place>;

/// What a rule's deploy goes to.
#[cfg(verus_keep_ghost)]
pub(super) ghost enum Aim {
    Create,
    /// The rule under this id: to update, or to turn off.
    Update(Seq<char>),
    Delete(Seq<char>),
}

/// A [`RuleDeploy`], as the licences read it.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Order {
    pub(super) aim: Aim,
    pub(super) body: Json,
    pub(super) disable: bool,
    /// The request names a tag to look the rule up by.
    pub(super) marked: bool,
    /// Deployment state cannot record the rule created again.
    pub(super) refused: bool,
}

/// `rule`, as the licences read it.
pub(super) open(super) spec fn order_of(rule: RuleDeploy) -> Order {
    Order {
        aim: match rule.action {
            Action::Create => Aim::Create,
            Action::Update(id) => Aim::Update(id@),
            Action::Delete(permit) => Aim::Delete(permit@),
        },
        body: rule.body,
        disable: rule.disable,
        marked: rule.marked,
        refused: rule.recreate_refusal is Some,
    }
}

/// `rule` updates, turns off or deletes the rule `id`.
pub(super) open(super) spec fn targets(rule: RuleDeploy, id: Seq<char>) -> bool {
    match rule.action {
        Action::Create => false,
        Action::Update(to) => to@ == id,
        Action::Delete(permit) => permit@ == id,
    }
}

/// `text` in lower case.
pub(super) uninterp spec fn lower(text: Seq<char>) -> Seq<char>;

/// The tag that names the rule `uuid`.
pub(super) open(super) spec fn marker_of(uuid: Seq<char>) -> Seq<char> {
    UUID_TAG@ + ":"@ + lower(trimmed(uuid))
}

/// The tag of its rule that `body` carries.
pub(super) uninterp spec fn tag_of(body: Json) -> Option<Seq<char>>;

/// The tag of its rule that a rule made from `body` is listed with.
pub(super) open(super) spec fn carried(body: Json) -> Option<Seq<char>> {
    match (tag_of(body), tags_in(body)) {
        (Some(tag), Some(tags)) => if tags.contains(tag) {
            Some(tag)
        } else {
            None
        },
        _ => None,
    }
}

/// The body `ask` writes, if it does, is not tagged as another rule than the
/// one it names.
pub(super) open(super) spec fn own_tag(ask: Ask<'_>) -> bool {
    named(ask) && (ask.operation is Create || ask.operation is Update) ==> (tag_of(body_in(ask)) matches Some(tag) ==> tag == marker_of(uuid_of(ask)))
}

/// `body`, written.
pub(super) uninterp spec fn bytes_of(body: Json) -> Seq<u8>;

/// No property opentide owns differs between `body` and the rule `stored`.
pub(super) uninterp spec fn agrees(body: Json, stored: Json) -> bool;

/// The rule `stored` is as a deploy of `body`, or a disable, leaves it.
pub(super) open(super) spec fn alike(body: Json, disable: bool, stored: Json) -> bool {
    if disable {
        member(stored, "isEnabled"@) == Some(Json::Bool(false))
    } else {
        agrees(body, stored)
    }
}

/// The validation of `body`.
pub(super) open(super) spec fn validation_of(at: Seq<char>, body: Json) -> Sent {
    Sent { verb: Verb::Post, url: at + VALIDATION_PATH@, body: Some(bytes_of(body)) }
}

/// The create of `body`.
pub(super) open(super) spec fn create_of(at: Seq<char>, body: Json) -> Sent {
    Sent { verb: Verb::Post, url: rules_url(at), body: Some(bytes_of(body)) }
}

/// The update of the rule `id` with `fields`.
pub(super) open(super) spec fn update_of(at: Seq<char>, id: Seq<char>, fields: Object) -> Sent {
    Sent { verb: Verb::Put, url: rule_url(at, id), body: Some(bytes_of(Json::Object(fields))) }
}

/// `by` asked for a create.
pub(super) open(super) spec fn is_create(at: Seq<char>, by: Exchange) -> bool {
    by.sent.verb is Post && by.sent.url == rules_url(at)
}

/// No create was sent.
pub(super) open(super) spec fn no_create(at: Seq<char>, log: Seq<Exchange>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> !is_create(at, #[trigger] log[i])
}

/// `log` goes on from `before`.
spec fn extends(before: Seq<Exchange>, log: Seq<Exchange>) -> bool {
    before.len() <= log.len() && forall|i: int|
        0 <= i < before.len() ==> #[trigger] log[i] == before[i]
}

/// What `log` has more than `before` is the call `sent`.
spec fn adds_only(before: Seq<Exchange>, log: Seq<Exchange>, sent: Sent) -> bool {
    forall|i: int| before.len() <= i < log.len() ==> (#[trigger] log[i]).sent == sent
}

/// Datadog accepted `body`, answering `by`.
pub(super) open(super) spec fn validates(at: Seq<char>, body: Json, by: Exchange) -> bool {
    &&& happened(by)
    &&& by.sent == validation_of(at, body)
    &&& by.reply matches Some(reply) && success(reply.status) && (reply.status == 204 || blank(
        reply.body,
    ))
}

/// `body` says nothing.
pub(super) uninterp spec fn blank(body: Seq<u8>) -> bool;

/// Datadog accepted `body` in `log`.
pub(super) open(super) spec fn validated(at: Seq<char>, body: Json, log: Seq<Exchange>) -> bool {
    exists|i: int| 0 <= i < log.len() && validates(at, body, #[trigger] log[i])
}

/// The create `by` may have made a rule, and no answer names it: none came, or
/// a server's error, or a success with no rule's id.
pub(super) open(super) spec fn unconfirmed(by: Exchange) -> bool {
    match by.reply {
        None => true,
        Some(reply) => reply.status >= 500 || success(reply.status) && match json_of(reply.body) {
            Some(rule) => id_in(rule) is None,
            None => true,
        },
    }
}

/// The send of `by` ended with no answer, for a reason that says Datadog did
/// not take it, or that the run stops.
pub(super) uninterp spec fn dismissed(by: Exchange) -> bool;

/// The create `by` made no rule, as far as is known.
pub(super) open(super) spec fn turned_down(by: Exchange) -> bool {
    match by.reply {
        Some(reply) => reply.status < 500 && !success(reply.status),
        None => dismissed(by),
    }
}

/// `by` changed nothing on the org that Datadog said: a read, a validation, a
/// refusal, or a create that names no rule.
pub(super) open(super) spec fn denied(at: Seq<char>, by: Exchange) -> bool {
    ||| by.sent.verb is Get
    ||| by.sent.url == at + VALIDATION_PATH@
    ||| !(by.reply matches Some(reply) && success(reply.status))
    ||| by.sent.verb is Post && unconfirmed(by)
}

/// Datadog did not say of any request of `log` that it took it.
pub(super) open(super) spec fn quiet(at: Seq<char>, log: Seq<Exchange>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> denied(at, #[trigger] log[i])
}

/// `by` is in `log`, and only validations of `body` came after it.
pub(super) open(super) spec fn fresh(
    at: Seq<char>,
    body: Json,
    log: Seq<Exchange>,
    by: Exchange,
) -> bool {
    exists|i: int| #![trigger log[i]]
        0 <= i < log.len() && log[i] == by && forall|j: int|
            i < j < log.len() ==> (#[trigger] log[j]).sent == validation_of(at, body)
}

/// `seen`, the org's whole listing begun after `ended`, holds no rule with the
/// tag of `body`.
pub(super) open(super) spec fn nowhere(at: Seq<char>, body: Json, ended: nat, seen: Seen) -> bool {
    &&& seen.sound()
    &&& seen.at == at
    &&& ended <= seen.begun
    &&& carried(body) matches Some(tag) && forall|id: Seq<char>|
        !#[trigger] marks_one(seen.rules(), tag, id)
}

/// One create was sent, `lost`, the `k`th of `log`: it is not confirmed.
pub(super) open(super) spec fn one_lost(
    at: Seq<char>,
    body: Json,
    log: Seq<Exchange>,
    k: int,
) -> bool {
    &&& 0 <= k < log.len()
    &&& log[k].sent == create_of(at, body)
    &&& unconfirmed(log[k])
    &&& forall|i: int| 0 <= i < log.len() && i != k ==> !is_create(at, #[trigger] log[i])
}

/// One create was sent, which is not confirmed, and the org, listed whole
/// since, holds no rule it made.
pub(super) open(super) spec fn lost_once(at: Seq<char>, body: Json, log: Seq<Exchange>) -> bool {
    exists|k: int, seen: Seen| #[trigger]
        one_lost(at, body, log, k) && #[trigger] nowhere(at, body, log[k].ended, seen)
}

/// The read `by` showed the rule `id` as `rule`: a custom one, not deleted.
pub(super) open(super) spec fn shows(
    at: Seq<char>,
    by: Exchange,
    id: Seq<char>,
    rule: Json,
) -> bool {
    &&& by.sent == got(rule_url(at, id))
    &&& said(by) == Some(rule)
    &&& id_in(rule) == Some(id)
    &&& !not_custom(rule)
}

/// `by` answers that the org does not find the rule `id`, or that it is
/// deleted.
pub(super) open(super) spec fn answers_gone(at: Seq<char>, by: Exchange, id: Seq<char>) -> bool {
    not_found(at, by, id) || reads_deleted(at, by, id)
}

/// The org answered that the rule `id` is not there.
pub(super) open(super) spec fn answered_gone(at: Seq<char>, id: Seq<char>) -> bool {
    exists|by: Exchange| #[trigger] answers_gone(at, by, id)
}

/// `from` shows that the org does not hold the rule `id`.
pub(super) open(super) spec fn shows_gone(
    at: Seq<char>,
    from: Seq<Exchange>,
    id: Seq<char>,
) -> bool {
    <Place as crate::deploy::listed::Place>::shows_gone(at, from, id)
}

/// The org does not hold the rule `id`.
pub(super) open(super) spec fn gone_for_good(at: Seq<char>, id: Seq<char>) -> bool {
    exists|from: Seq<Exchange>| #[trigger] shows_gone(at, from, id)
}

/// `by` shows that the org holds the rule `id`, which the run made.
spec fn makes(at: Seq<char>, by: Seq<Exchange>, id: Seq<char>) -> bool {
    <Place as crate::deploy::listed::Place>::creates(at, by, id)
}

/// `gone` is the rule `id` of the org at `at`.
pub(super) open(super) spec fn goes(gone: Gone, at: Seq<char>, id: Seq<char>) -> bool {
    &&& gone.at() == at
    &&& gone.change() matches Change::Gone { from, id: held } && held == id && shows_gone(
        at,
        from,
        id,
    )
}

/// The rule that `order` is may be created: the order is to create it, or its
/// rule is answered gone, no tag names it, and deployment state can record it.
pub(super) open(super) spec fn creates(order: Order, at: Seq<char>) -> bool {
    match order.aim {
        Aim::Create => true,
        Aim::Update(id) => !order.disable && !order.marked && !order.refused && answered_gone(
            at,
            id,
        ),
        Aim::Delete(_) => false,
    }
}

/// `fields` are what `order` writes over `rule`.
pub(super) open(super) spec fn content(order: Order, rule: Json, fields: Object) -> bool {
    if order.disable {
        disables(version_of(rule), fields)
    } else {
        updates(order.body, version_of(rule), fields)
    }
}

/// After `log`, `order` may write `fields` over the rule `id`, which `by`
/// showed as `rule`.
pub(super) open(super) spec fn rewrites(
    order: Order,
    at: Seq<char>,
    log: Seq<Exchange>,
    id: Seq<char>,
    by: Exchange,
    rule: Json,
    fields: Object,
) -> bool {
    &&& order.aim == Aim::Update(id)
    &&& fresh(at, order.body, log, by)
    &&& shows(at, by, id, rule)
    &&& content(order, rule, fields)
    &&& order.disable || validated(at, order.body, log)
}

/// The licence of one rule's deploy to its target: what may be sent for
/// `order` to the org at `at`, after `log`.
pub(super) open(super) spec fn may_send(
    order: Order,
    at: Seq<char>,
    log: Seq<Exchange>,
    sent: Sent,
) -> bool {
    match sent.verb {
        Verb::Get => true,
        Verb::Post => sent == validation_of(at, order.body) || {
            &&& sent == create_of(at, order.body)
            &&& creates(order, at)
            &&& validated(at, order.body, log)
            &&& no_create(at, log) || lost_once(at, order.body, log)
        },
        Verb::Put => exists|id: Seq<char>, by: Exchange, rule: Json, fields: Object| #[trigger]
            rewrites(order, at, log, id, by, rule, fields) && sent == update_of(at, id, fields),
        Verb::Delete => order.aim matches Aim::Delete(id) && sent == removal(at, id) && exists|
            by: Exchange,
            rule: Json,
        | #[trigger]
            shows(at, by, id, rule) && log.len() > 0 && log.last() == by,
    }
}

/// `license` allows whatever `order` may send.
spec fn allows(license: License, order: Order, at: Seq<char>) -> bool {
    forall|log: Seq<Exchange>, sent: Sent|
        may_send(order, at, log, sent) ==> #[trigger] license(log, sent)
}

/// `may_send`, as a licence.
spec fn one(order: Order, at: Seq<char>) -> License {
    |log: Seq<Exchange>, sent: Sent| may_send(order, at, log, sent)
}

/// The body of `ask`'s rule: none for a delete that has none.
pub(super) open(super) spec fn body_in(ask: Ask<'_>) -> Json {
    if ask.operation is Delete && ask.body@.len() == 0 {
        Json::Null
    } else {
        match json_of(ask.body@) {
            Some(body) => body,
            None => Json::Null,
        }
    }
}

/// The request names a tag to look its rule up by.
pub(super) open(super) spec fn named(ask: Ask<'_>) -> bool {
    ask.adopt || ask.uuid is Some
}

/// What `ask` orders of `target`.
pub(super) open(super) spec fn asked(ask: Ask<'_>, target: Target) -> Order {
    Order {
        aim: match target {
            Target::Create => Aim::Create,
            Target::Existing(id) => Aim::Update(id@),
            Target::Delete(permit) => Aim::Delete(permit@),
        },
        body: body_in(ask),
        disable: ask.operation is Disable,
        marked: named(ask),
        refused: ask.refused,
    }
}

/// `target` is one that `ask` may be sent to (`rightful`): a rule is ours when
/// the org's whole listing shows it with our tag.
pub(super) open(super) spec fn right(ask: Ask<'_>, at: Seq<char>, target: Target) -> bool {
    rightful::<Place>(ask, marker_of(uuid_of(ask)), at, target, answered_gone(at, ask.rule_id@))
}

/// The licence of a deploy: what may be sent for `ask` to the org at `at`,
/// after `log`.
pub(super) open(super) spec fn may_deploy(
    ask: Ask<'_>,
    at: Seq<char>,
    log: Seq<Exchange>,
    sent: Sent,
) -> bool {
    sent.verb is Get || own_tag(ask) && exists|target: Target| #[trigger]
        right(ask, at, target) && may_send(asked(ask, target), at, log, sent)
}

/// `may_deploy`, as a licence.
spec fn deploys(ask: Ask<'_>, at: Seq<char>) -> License {
    |log: Seq<Exchange>, sent: Sent| may_deploy(ask, at, log, sent)
}

/// The read `by` showed the staging copy `copy` as `rule`, and it may be
/// deleted.
pub(super) open(super) spec fn clears(
    copy: Staged<'_>,
    at: Seq<char>,
    by: Exchange,
    rule: Json,
) -> bool {
    &&& shows(at, by, copy.id@, rule)
    &&& member(rule, "id"@) matches Some(Json::Str(held)) && held@ == copy.id@
    &&& may_delete(copy.clearance, copy.id@, Identity::Proven)
    &&& copy.marked ==> (tags_in(rule) matches Some(tags) && tags.contains(marker_of(copy.uuid@)))
}

/// The licence of a clean-up: what may be sent for the staging copy `copy`.
pub(super) open(super) spec fn may_retire(
    copy: Staged<'_>,
    at: Seq<char>,
    log: Seq<Exchange>,
    sent: Sent,
) -> bool {
    match sent.verb {
        Verb::Get => true,
        Verb::Delete => sent == removal(at, copy.id@) && exists|by: Exchange, rule: Json|
         #[trigger]
            clears(copy, at, by, rule) && log.len() > 0 && log.last() == by,
        _ => false,
    }
}

/// `may_retire`, as a licence.
spec fn retires(copy: Staged<'_>, at: Seq<char>) -> License {
    |log: Seq<Exchange>, sent: Sent| may_retire(copy, at, log, sent)
}

/// The answer `by` to the create of `body` names the rule `id`.
pub(super) open(super) spec fn created_as(
    at: Seq<char>,
    body: Json,
    by: Exchange,
    id: Seq<char>,
) -> bool {
    by.sent == create_of(at, body) && names_rule(by, id)
}

/// The org, listed whole, holds one rule with the tag of `body`: `id`.
pub(super) open(super) spec fn found_as(
    at: Seq<char>,
    body: Json,
    seen: Seen,
    id: Seq<char>,
) -> bool {
    &&& seen.sound()
    &&& seen.at == at
    &&& carried(body) matches Some(tag) && marks_one(seen.rules(), tag, id) && forall|
        other: Seq<char>,
    | #[trigger]
        marks_one(seen.rules(), tag, other) ==> other == id
}

/// The org holds the rule `id`, made from `body`.
pub(super) open(super) spec fn came(at: Seq<char>, body: Json, id: Seq<char>) -> bool {
    ||| exists|by: Exchange| #[trigger] created_as(at, body, by, id)
    ||| exists|seen: Seen| #[trigger] found_as(at, body, seen, id)
}

/// Datadog took the update `after` of the rule `id`, which `by` showed as
/// `rule`: it wrote what `order` writes over it.
pub(super) open(super) spec fn wrote(
    order: Order,
    at: Seq<char>,
    id: Seq<char>,
    after: Exchange,
    by: Exchange,
    rule: Json,
    fields: Object,
) -> bool {
    &&& happened(after)
    &&& after.sent == update_of(at, id, fields)
    &&& after.reply matches Some(reply) && success(reply.status)
    &&& shows(at, by, id, rule)
    &&& content(order, rule, fields)
}

/// The read `by` showed the rule `id` as `order` would leave it.
pub(super) open(super) spec fn kept_as(
    order: Order,
    at: Seq<char>,
    id: Seq<char>,
    by: Exchange,
    rule: Json,
) -> bool {
    shows(at, by, id, rule) && alike(order.body, order.disable, rule)
}

/// The rule `id` was updated as `order` says.
pub(super) open(super) spec fn updated(order: Order, at: Seq<char>, id: Seq<char>) -> bool {
    exists|after: Exchange, by: Exchange, rule: Json, fields: Object| #[trigger]
        wrote(order, at, id, after, by, rule, fields)
}

/// The rule `id` is as `order` says.
pub(super) open(super) spec fn unchanged(order: Order, at: Seq<char>, id: Seq<char>) -> bool {
    exists|by: Exchange, rule: Json| #[trigger] kept_as(order, at, id, by, rule)
}

/// What `did` says is what Datadog said.
pub(super) open(super) spec fn came_to(order: Order, at: Seq<char>, did: Did) -> bool {
    match did {
        Did::Created(id) | Did::Found(id) => creates(order, at) && came(at, order.body, id@),
        Did::Updated => !order.disable && (order.aim matches Aim::Update(id) && updated(
            order,
            at,
            id,
        )),
        Did::Disabled => order.disable && (order.aim matches Aim::Update(id) && updated(
            order,
            at,
            id,
        )),
        Did::Unchanged => order.aim matches Aim::Update(id) && unchanged(order, at, id),
        Did::Deleted => order.aim matches Aim::Delete(id) && gone_for_good(at, id) && removed(
            at,
            id,
        ),
        Did::Vanished => order.aim matches Aim::Delete(id) && gone_for_good(at, id) && missed(
            at,
            id,
        ),
        Did::Gone => match order.aim {
            Aim::Create => false,
            Aim::Update(id) => order.disable && gone_for_good(at, id),
            Aim::Delete(id) => gone_for_good(at, id),
        },
        Did::Absent => order.marked && !order.disable && (order.aim matches Aim::Update(id)
            && answered_gone(at, id)),
        Did::Failed(_) => true,
    }
}

/// The answer `by` says that a delete sent here removed the rule `id`: it was
/// taken, or was answered not found after an earlier copy of it had been sent.
pub(super) open(super) spec fn removes(at: Seq<char>, by: Exchange, id: Seq<char>) -> bool {
    deletes(at, by, id) || removal_missed(at, by, id) && by.reply->Some_0.resent
}

/// The delete `by` of the rule `id` was answered not found.
pub(super) open(super) spec fn removal_missed(at: Seq<char>, by: Exchange, id: Seq<char>) -> bool {
    not_found(at, by, id) && by.sent == removal(at, id)
}

/// The rule `id` was removed by a delete sent here.
pub(super) open(super) spec fn removed(at: Seq<char>, id: Seq<char>) -> bool {
    exists|by: Exchange| #[trigger] removes(at, by, id)
}

/// The rule `id` was gone before the one delete sent here.
pub(super) open(super) spec fn missed(at: Seq<char>, id: Seq<char>) -> bool {
    exists|by: Exchange| #[trigger]
        removal_missed(at, by, id) && !by.reply->Some_0.resent
}

/// The run's listing of `org` was told of `made`: the rule `id`, with the tags
/// of `body`.
pub(super) open(super) spec fn keeps(org: Org<'_>, body: Json, id: Seq<char>, made: Made) -> bool {
    &&& kept_by(*org.kept).created(org.key@, made.key()->Some_0, made)
    &&& tagged_as(body, made.change())
    &&& made.change() matches Change::Made { rule, .. } && rule.id == id
}

/// The run's listing of `org` holds the rule `id`, made from `body`.
pub(super) open(super) spec fn remembered(org: Org<'_>, body: Json, id: Seq<char>) -> bool {
    exists|made: Made| #[trigger] keeps(org, body, id, made)
}

/// The run's listing of `org`, if there is one, was told that the rule `id` is
/// gone.
pub(super) open(super) spec fn forgotten(org: Org<'_>, id: Seq<char>) -> bool {
    kept_by(*org.kept).unlisted(org.key@) || exists|gone: Gone| #[trigger]
        goes(gone, org.at@, id) && kept_by(*org.kept).deleted(org.key@, gone)
}

/// The run's listing of `org` was told what `did` did to `rule`.
pub(super) open(super) spec fn minded(org: Org<'_>, rule: RuleDeploy, did: Did) -> bool {
    match did {
        Did::Created(id) | Did::Found(id) => remembered(org, rule.body, id@),
        Did::Deleted | Did::Vanished | Did::Gone => forall|id: Seq<char>| #[trigger]
            targets(rule, id) ==> forgotten(org, id),
        _ => true,
    }
}

/// The create `log[k]` is not confirmed, and the org, listed whole since, holds
/// one rule with the tag of `body`: `id`.
pub(super) open(super) spec fn found_lost(
    at: Seq<char>,
    body: Json,
    log: Seq<Exchange>,
    k: int,
    seen: Seen,
    id: Seq<char>,
) -> bool {
    &&& 0 <= k < log.len()
    &&& log[k].sent == create_of(at, body)
    &&& unconfirmed(log[k])
    &&& log[k].ended <= seen.begun
    &&& found_as(at, body, seen, id)
}

/// `did` says that Datadog took a request.
spec fn writes(did: Did) -> bool {
    did is Created || did is Updated || did is Disabled || did is Deleted
}

/// What the deploy of `rule` to `org` answers, `r`, is what `log` says: what
/// was done, that nothing was, or, where it failed, nothing that Datadog said
/// it took.
spec fn went(
    org: Org<'_>,
    rule: RuleDeploy,
    log: Seq<Exchange>,
    r: Result<Did, Failure>,
) -> bool {
    match r {
        Err(_) => quiet(org.at@, log),
        Ok(did) => {
            &&& came_to(order_of(rule), org.at@, did)
            &&& minded(org, rule, did)
            &&& writes(did) || quiet(org.at@, log)
            &&& leaves(did) ==> no_create(org.at@, log)
            &&& did matches Did::Found(id) ==> exists|k: int, seen: Seen| #[trigger]
                found_lost(org.at@, rule.body, log, k, seen, id@)
        },
    }
}

/// The read `by` showed the staging copy `id` as `rule`.
pub(super) open(super) spec fn reads(at: Seq<char>, by: Exchange, id: Seq<char>, rule: Json) -> bool {
    by.sent == got(rule_url(at, id)) && said(by) == Some(rule) && id_in(rule) == Some(id)
}

/// `rule` does not carry the marker of the staging copy `copy`, which must.
pub(super) open(super) spec fn unmarked_copy(copy: Staged<'_>, rule: Json) -> bool {
    copy.marked && !(tags_in(rule) matches Some(tags) && tags.contains(marker_of(copy.uuid@)))
}

/// What the clean-up of `copy` says is what Datadog said.
pub(super) open(super) spec fn cleans(org: Org<'_>, copy: Staged<'_>, cleaned: Cleaned) -> bool {
    let at = org.at@;
    let id = copy.id@;
    match cleaned {
        Cleaned::Default => exists|by: Exchange, rule: Json| #[trigger]
            reads(at, by, id, rule) && says(rule, "isDefault"@),
        Cleaned::Unmarked => exists|by: Exchange, rule: Json| #[trigger]
            reads(at, by, id, rule) && unmarked_copy(copy, rule),
        Cleaned::Kept(_) => !may_delete(copy.clearance, id, Identity::Proven),
        Cleaned::Deleted => gone_for_good(at, id) && removed(at, id) && forgotten(org, id),
        Cleaned::Absent => gone_for_good(at, id) && forgotten(org, id),
    }
}

/// `did` left the rule for the deploy to look up.
spec fn leaves(did: Did) -> bool {
    did is Absent || did is Gone
}

/// `outcome` says what `did` does.
pub(super) open(super) spec fn concludes(rule: RuleDeploy, did: Did, outcome: RuleOutcome) -> bool {
    &&& outcome.failure is Some <==> did is Failed
    &&& outcome.gone == (did is Absent || did is Gone && rule.marked)
    &&& match did {
        Did::Created(id) | Did::Found(id) => outcome.state matches IdChange::Record(new) && new@
            == id@,
        Did::Deleted | Did::Vanished | Did::Gone => outcome.state is Forget,
        _ => outcome.state is Keep,
    }
    &&& match event_of(rule, did) {
        Some((name, id)) => outcome.done matches Some(said) && said.0@ == name && said.1@ == id,
        None => outcome.done is None,
    }
}

/// The event that says what `did` did, and the id it names: of a rule made, the
/// new one, else the one ordered.
pub(super) open(super) spec fn event_of(rule: RuleDeploy, did: Did) -> Option<(Seq<char>, Seq<char>)> {
    let id = match rule.action {
        Action::Create => Seq::empty(),
        Action::Update(id) => id@,
        Action::Delete(permit) => permit@,
    };
    match did {
        Did::Created(made) | Did::Found(made) => Some((RULE_CREATED@, made@)),
        Did::Updated => Some((RULE_UPDATED@, id)),
        Did::Disabled => Some((RULE_DISABLED@, id)),
        Did::Unchanged => Some((RULE_UNCHANGED@, id)),
        Did::Deleted => Some((RULE_DELETED@, id)),
        Did::Vanished => Some((RULE_GONE@, id)),
        Did::Gone => if rule.action is Delete {
            Some((RULE_GONE@, id))
        } else {
            None
        },
        Did::Absent | Did::Failed(_) => None,
    }
}

/// Deployment state records `new`, the id the outcome names.
pub(super) open(super) spec fn records(done: DeployOutcome, new: Seq<char>) -> bool {
    &&& done.id_change matches Some(IdChange::Record(id)) && id@ == new
    &&& id_of(done) == Some(new)
}

/// Deployment state forgets the id, and the outcome names none.
pub(super) open(super) spec fn forgets(done: DeployOutcome) -> bool {
    done.id_change == Some(IdChange::Forget) && done.remote_id is None
}

/// The rule that `order` is, on the org, is as `done` says.
pub(super) open(super) spec fn settled(order: Order, at: Seq<char>, done: DeployOutcome) -> bool {
    match order.aim {
        Aim::Create => id_of(done) matches Some(id) && records(done, id) && came(
            at,
            order.body,
            id,
        ),
        Aim::Update(to) => {
            // Updated, or as it was asked to be already.
            ||| {
                &&& id_of(done) == Some(to)
                &&& done.id_change == Some(IdChange::Keep) || records(done, to)
                &&& updated(order, at, to) || unchanged(order, at, to)
            }
            // Gone, and made again.
            ||| {
                &&& !order.marked
                &&& !order.disable
                &&& id_of(done) matches Some(id) && records(done, id) && came(at, order.body, id)
            }
            // To turn off, and gone.
            ||| !order.marked && order.disable && forgets(done) && gone_for_good(at, to)
        },
        Aim::Delete(id) => forgets(done) && gone_for_good(at, id),
    }
}

/// `done` is of the operation of `ask`: a create that found its rule updated
/// it.
pub(super) open(super) spec fn operated(ask: Ask<'_>, order: Order, done: DeployOutcome) -> bool {
    &&& !done.released
    &&& done.operation == ask.operation || ask.operation is Create && done.operation is Update
        && order.aim is Update
}

/// What a deploy that did not fail says is what Datadog said: the rule was left
/// for its delete is not permitted, and it says so; or a rule that is `ask`'s
/// is as it asked, under the id it gives.
pub(super) open(super) spec fn reported(ask: Ask<'_>, at: Seq<char>, done: DeployOutcome) -> bool {
    ||| left(done) && withheld::<Place>(ask, marker_of(uuid_of(ask)), at)
    ||| exists|target: Target| #[trigger]
        right(ask, at, target) && settled(asked(ask, target), at, done) && operated(
            ask,
            asked(ask, target),
            done,
        )
}

/// What `send_to` ensures of its `answer`.
spec fn answers(
    ask: Ask<'_>,
    at: Seq<char>,
    target: Target,
    answer: Result<Answered, DeployError>,
) -> bool {
    match answer {
        Ok(Answered::Gone(done)) => named(ask) && match target {
            Target::Create => false,
            Target::Existing(id) => if ask.operation is Disable {
                gone_for_good(at, id@)
            } else {
                answered_gone(at, id@)
            },
            Target::Delete(permit) => settled(asked(ask, target), at, done) && !done.released
                && done.operation == ask.operation,
        },
        Ok(Answered::Done(done)) => settled(asked(ask, target), at, done) && !done.released
            && done.operation == ask.operation,
        Err(_) => true,
    }
}

/// `stale` is the recorded id of a rule not found, which `said` answers, or
/// there is none and the request adopts.
spec fn follows_gone(
    ask: Ask<'_>,
    at: Seq<char>,
    stale: Option<Seq<char>>,
    said: Option<DeployOutcome>,
) -> bool {
    match stale {
        Some(id) => {
            &&& !ask.adopt
            &&& ask.uuid is Some
            &&& id == ask.rule_id@
            &&& ask.operation is Update ==> answered_gone(at, id)
            &&& ask.operation is Disable ==> gone_for_good(at, id)
            &&& ask.operation is Delete ==> (said matches Some(done) && reported(ask, at, done))
        },
        None => ask.adopt && said is None,
    }
}

/// [`follows_gone`], once the lookup has been made.
spec fn looked_after(ask: Ask<'_>, at: Seq<char>, stale: Option<Seq<char>>) -> bool {
    exists|said: Option<DeployOutcome>| #[trigger] follows_gone(ask, at, stale, said)
}

/// What the grounds of a step rest on here.
spec fn grounds_hold(ask: Ask<'_>, at: Seq<char>, grounds: Grounds, seen: Option<Seen>) -> bool {
    &&& rests::<Place>(
        ask,
        marker_of(uuid_of(ask)),
        at,
        grounds,
        seen,
        answered_gone(at, ask.rule_id@),
    )
    &&& grounds matches Grounds::Looked { stale, .. } ==> looked_after(ask, at, stale)
}

/// `change` says that the rule made carries the tags of `body`, as a listing
/// reads them.
pub(super) open(super) spec fn tagged_as(body: Json, change: Change) -> bool {
    change matches Change::Made { rule, .. } && rule.uuids == match tags_in(body) {
        Some(tags) => tags,
        None => Seq::empty(),
    }
}

/// A validation is no create.
proof fn lemma_validation(at: Seq<char>, log: Seq<Exchange>, by: Exchange)
    requires
        by.sent.url == at + VALIDATION_PATH@,
    ensures
        !is_create(at, by),
        no_create(at, log) ==> no_create(at, log.push(by)),
{
    reveal_strlit("/api/v2/security_monitoring/rules");
    reveal_strlit("/api/v2/security_monitoring/rules/validation");
    assert((at + VALIDATION_PATH@).len() != rules_url(at).len());
}

/// What was validated stays so.
proof fn lemma_validated(at: Seq<char>, body: Json, log: Seq<Exchange>, by: Exchange)
    requires
        validated(at, body, log),
    ensures
        validated(at, body, log.push(by)),
{
    let i = choose|i: int| 0 <= i < log.len() && validates(at, body, #[trigger] log[i]);
    assert(log.push(by)[i] == log[i]);
}

/// What goes is gone.
proof fn lemma_goes(gone: Gone, at: Seq<char>, id: Seq<char>)
    requires
        goes(gone, at, id),
    ensures
        gone_for_good(at, id),
{
}

/// A rule answered not found that the listing begun after it lacks is gone.
proof fn lemma_gone(seen: Seen, by: Exchange, id: Seq<char>)
    requires
        seen.sound(),
        not_found(seen.at, by, id),
        by.ended <= seen.begun,
        !lists(seen.rules(), id),
    ensures
        gone_for_good(seen.at, id),
{
    let rules = crate::deploy::listed::listed::<Place>(seen.at, seen.pages);
    lemma_lacks(rules, seen.changes, id);
    if !lists(rules, id) {
        reveal(begun_since);
        let from = seq![by] + seen.pages;
        assert(from.skip(1) =~= seen.pages);
        assert(from[0] == by);
        assert(lacks(seen.at, from.skip(1), by.ended, id));
        assert(shows_gone(seen.at, from, id));
    } else {
        let i = choose|i: int|
            0 <= i < seen.changes.len() && (#[trigger] seen.changes[i] matches Change::Gone {
                id: gone,
                ..
            } && gone == id);
        if let Change::Gone { from, .. } = seen.changes[i] {
            assert(shows_gone(seen.at, from, id));
        }
    }
}

/// A rule that a listing holds was read, or made by the run.
proof fn lemma_made(seen: Seen, id: Seq<char>)
    requires
        seen.sound(),
        lists(seen.rules(), id),
    ensures
        exists|by: Seq<Exchange>| #[trigger] makes(seen.at, by, id),
{
    let rules = crate::deploy::listed::listed::<Place>(seen.at, seen.pages);
    lemma_lists(rules, seen.changes, id);
    if lists(rules, id) {
        assert(makes(seen.at, seen.pages, id));
    } else {
        let i = choose|i: int|
            0 <= i < seen.changes.len() && (#[trigger] seen.changes[i] matches Change::Made {
                rule,
                ..
            } && rule.id == id);
        if let Change::Made { by, .. } = seen.changes[i] {
            assert(makes(seen.at, by, id));
        }
    }
}

/// A step with its grounds goes to a target the licence allows.
proof fn lemma_licensed(
    ask: Ask<'_>,
    at: Seq<char>,
    target: Target,
    grounds: Grounds,
    seen: Option<Seen>,
)
    requires
        grounded(ask, target, grounds),
        grounds_hold(ask, at, grounds, seen),
        own_tag(ask),
    ensures
        right(ask, at, target),
        allows(deploys(ask, at), asked(ask, target), at),
{
    lemma_right::<Place>(
        ask,
        marker_of(uuid_of(ask)),
        at,
        target,
        grounds,
        seen,
        answered_gone(at, ask.rule_id@),
    );
    let order = asked(ask, target);
    assert forall|log: Seq<Exchange>, sent: Sent|
        may_send(order, at, log, sent) implies #[trigger] deploys(ask, at)(log, sent) by {
        assert(right(ask, at, target) && may_send(asked(ask, target), at, log, sent));
    }
}

/// An outcome that names the rule as the `answer` does reports what Datadog
/// said.
proof fn lemma_reported(
    ask: Ask<'_>,
    at: Seq<char>,
    target: Target,
    grounds: Grounds,
    seen: Option<Seen>,
    answer: Result<Answered, DeployError>,
)
    requires
        grounded(ask, target, grounds),
        grounds_hold(ask, at, grounds, seen),
        answers(ask, at, target, answer),
        own_tag(ask),
    ensures
        answer matches Ok(Answered::Done(sent)) ==> forall|done: DeployOutcome| #[trigger]
            names(grounds, sent, done) ==> reported(ask, at, done),
        answer matches Ok(Answered::Gone(gone)) ==> {
            &&& named(ask)
            &&& grounds is Recorded && ask.operation is Update ==> answered_gone(
                at,
                ask.rule_id@,
            )
            &&& grounds is Recorded && ask.operation is Disable ==> gone_for_good(
                at,
                ask.rule_id@,
            )
            &&& ask.operation is Delete ==> reported(ask, at, gone)
        },
{
    lemma_licensed(ask, at, target, grounds, seen);
    let order = asked(ask, target);
    if let Ok(Answered::Done(sent)) = answer {
        assert forall|done: DeployOutcome| #[trigger] names(grounds, sent, done) implies reported(
            ask,
            at,
            done,
        ) by {
            assert(right(ask, at, target) && settled(order, at, done) && operated(
                ask,
                order,
                done,
            ));
        }
    }
    if let Ok(Answered::Gone(gone)) = answer {
        if ask.operation is Delete {
            assert(right(ask, at, target) && settled(order, at, gone) && operated(
                ask,
                order,
                gone,
            ));
        }
    }
}

/// The run's listings: read by the functions above, which are trusted.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExListings(Listings);

/// The cache in `listings`.
pub(super) uninterp spec fn kept_by(listings: Listings) -> crate::deploy::listing::Listings<Held>;

/// The tenant's name, for the messages.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTenantLabel(TenantLabel);

/// A warning or a failure: carried, never read.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExEvent(Event);

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connector::{BoxFuture, DeployRequest};
    use crate::deploy::steps::Ask;
    use crate::wire::Carrier;

    /// An org whose every answer is *0*.
    struct Org(String);

    impl Carrier<Failure> for Org {
        fn carry(&self, _call: Call) -> BoxFuture<'_, Result<Answer, Failure>> {
            Box::pin(async {
                let mut answer = crate::answer::answer_to_bearer(&self.0);
                answer.status = 200;
                Ok(answer)
            })
        }
    }

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    #[test]
    fn a_rule_is_marked_by_its_uuid_tag_alone() {
        const TAG: &str = "opentide_uuid:0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        let rules = [
            ("a", "env:prod".to_owned()),
            ("b", format!(" {TAG} ")),
            // The same tag in another case: no case folding.
            ("c", TAG.to_uppercase()),
            // Another UUID that starts with ours, and a longer value.
            ("d", format!("{TAG}0")),
            ("e", format!("{TAG}-2")),
            // The UUID in another tag's value.
            ("f", format!("note:{TAG}")),
            ("g", TAG.to_owned()),
        ]
        .map(|(id, tag)| format!(r#"{{"id": "{id}", "tags": ["x:1", "{tag}"]}}"#));
        let org = Org(format!(
            r#"{{"data": [{}], "meta": {{"page": {{"total_count": 7}}}}}}"#,
            rules.join(",")
        ));
        let at = Place {
            base: "https://example.test".to_owned(),
        };
        let held = crate::runtime::block_on(list(Line::new(&org), &at)).unwrap();
        let held = held.unwrap_or_else(|_| panic!("the org is listed"));
        assert_eq!(held.marked(TAG), ["b", "g"]);
        assert_eq!(held.marked("opentide_uuid:"), Vec::<String>::new());
        assert_eq!(
            marker(" 0B4D0E4E-1C33-4F53-8A6B-4C5B6E7F8A9B "),
            TAG,
            "the tag as compile writes it"
        );
    }

    #[test]
    fn the_uuid_tag_is_read_from_the_body() {
        for (body, read) in [
            (
                r#"{"tags": ["source:okta", " OPENTIDE_UUID:AB-1 "]}"#,
                Some("opentide_uuid:ab-1"),
            ),
            (r#"{"tags": ["opentide_uuid:"]}"#, None),
            // The block's own tag names another rule than compile's.
            (
                r#"{"tags": ["opentide_uuid:ab-2", "opentide_uuid:ab-1"]}"#,
                None,
            ),
            (
                r#"{"tags": ["opentide_uuid:ab-1", "opentide_uuid:AB-1"]}"#,
                Some("opentide_uuid:ab-1"),
            ),
            (r#"{"tags": ["source:okta"]}"#, None),
            (r#"{"tags": "opentide_uuid:a"}"#, None),
            ("{}", None),
        ] {
            assert_eq!(tag(&json(body)).as_deref(), read, "{body}");
        }
    }

    /// A failure that is the request's recreate refusal, its code and its
    /// message both, is the refusal as it was given (its status and fields);
    /// one that shares only the code or only the message is its own.
    #[test]
    fn only_the_refusal_itself_is_reported_as_the_refusal() {
        let refusal = DeployFailure::new("deployment_state_unpersisted", "state is read-only")
            .with_status(409)
            .with_field("shard", "r.json");
        let mut request = DeployRequest::new("r1", Operation::Update, "{}");
        request.recreate_refusal = Some(refusal.clone());
        let ask = Ask::of(&request);
        let rule = Rule {
            codes: &super::super::ADOPTION,
            tenant: "lab",
            request: &request,
            ask: &ask,
        };
        let failed = |code, message: &str| {
            let mut notes = Notes::new();
            notes.warnings.push(missing("r1"));
            let why = Event::new(code, message).with("detail", "d");
            let sent = RuleDeploy {
                action: Action::Create,
                body: Json::Null,
                disable: false,
                recreate_refusal: None,
                marked: false,
            };
            let outcome = concluded(&sent, Did::Failed(why), notes);
            let error = told(&rule, "r1", outcome).unwrap_err();
            let partial = error.partial.as_ref().unwrap();
            assert_eq!(partial.remote_id, None);
            assert_eq!(partial.warnings.len(), 1);
            error.failure
        };
        let located = |failure: DeployFailure| {
            failure
                .with_field("platform", PLATFORM)
                .with_field("tenant", "lab")
                .with_field("detail", "d")
        };
        assert_eq!(
            failed("deployment_state_unpersisted", "state is read-only"),
            located(refusal.clone())
        );
        for (code, message) in [
            ("deployment_state_unpersisted", "another reason"),
            ("datadog_rule_invalid", "state is read-only"),
            ("datadog_rule_invalid", "another reason"),
        ] {
            assert_eq!(
                failed(code, message),
                located(DeployFailure::new(code, message)),
                "{code}: {message}"
            );
        }
    }
}
