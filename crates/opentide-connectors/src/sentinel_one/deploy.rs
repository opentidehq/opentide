//! Verus: proved in #5276
//!
//! What a deploy and a staging clean-up send to the console, and when.
//!
//! The promise is two licences ([`Wire`] refuses any request they do not
//! allow, and the proof is that none is refused), to be read without the code:
//!
//! - `may_send`, for one rule's deploy. A **create** carries the compiled
//!   body, is the only one of the deploy, and is sent only when the caller
//!   asked for it with no lookup (the SDK's create, which names no rule to look
//!   for), or when the whole listing of the tenant holds no rule of ours
//!   (`none_ours`). An **update** (or a
//!   disable, which is one) carries the compiled body, whole and unchanged,
//!   to the recorded rule or to the only one of the listing that is ours
//!   (`one_ours`). A **delete** names that one rule and no other, and the
//!   request's clearance permits it.
//! - `may_retire`, for the clean-up of a staging copy. A delete names the copy
//!   alone, its clearance permits it, and, where the copy must carry the
//!   rule's marker, a read of it showed that it does and that it sits in the
//!   tenant's own scope.
//!
//! And what is reported is what the console said (`reported`, and the contract
//! of [`retire`]): a create or an update is done only when a `200` names the
//! rule, a rule is gone only when a read of the console's list no longer shows
//! it. One report is outside the proof: a staging copy whose read is a `404`
//! that names the rule is reported gone by `unread_staged`, nothing deleted.
//!
//! What the console does with a request is not proved, nor the texts and
//! events of an outcome (the functions that write them are marked, and claim
//! nothing). A normal build erases the specs and proofs.

use std::sync::Arc;

use opentide_compile::marker::is_uuid;
#[cfg(verus_keep_ghost)]
use opentide_core::ids::shaped;
use opentide_core::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
#[cfg(verus_keep_ghost)]
use opentide_workspace::state::delete::may_delete;
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity, Refusal};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

#[cfg(verus_keep_ghost)]
use super::listed::{At, one_url, rule_url, rules_url, shows_gone};
use super::listed::{Gone, Held, Made, Place, list};
use super::read::{RuleId, Shown, affects_none, item_marker, named_rule, shown, sits_in};
#[cfg(verus_keep_ghost)]
use super::read::{holds, marker_in, matched_none, named, scope_in};
use super::{
    NotGone, PLATFORM, RULE_LOOKUP_FAILED, SentinelOne, SentinelOneError, http_error,
    unlisted_error,
};
use crate::answer::Answer;
use crate::connector::{
    DELETE_PASSES, Deletion, DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest,
    DeployScope, Operation, RULE_GONE,
};
use crate::deploy::adopt::{self, Listing, Sent as Answered, Target};
#[cfg(verus_keep_ghost)]
use crate::deploy::adopt::{candidate, id_of, left, texts};
#[cfg(verus_keep_ghost)]
use crate::deploy::kept::lemma_unlisted;
#[cfg(verus_keep_ghost)]
use crate::deploy::listed::{Change, lists, marks_one};
use crate::deploy::listing::Listings;
#[cfg(verus_keep_ghost)]
use crate::deploy::listing::{Keyed, listed, name_of};
#[cfg(verus_keep_ghost)]
use crate::deploy::steps::{Ask, Grounds, grounded, names};
use crate::deploy::steps::{Rule, Step};
use crate::error::ConnectorError;
use crate::wire::{Call, Line, Verb, Wire, is_json, succeeded};
#[cfg(verus_keep_ghost)]
use crate::wire::{Exchange, License, Sent, got, happened, json_of, none_by, success};

/// Why a create or an update was not taken.
#[verus_verify]
pub(super) enum Untaken {
    /// The console could not be reached: it may have taken it.
    Failed(ConnectorError),
    /// HTTP 404.
    NotFound(Answer),
    /// Any other status than 200.
    Refused(Answer),
    /// A 200 that names no rule.
    Unnamed(Answer),
}

/// A rule the console no longer lists.
#[verus_verify]
pub(super) struct Removed {
    /// The read that shows it.
    pub(super) gone: Gone,
    /// Whether this run deleted it.
    pub(super) deletion: Deletion,
}

/// The create of *body* at *at*.
#[verus_spec(r => ensures r@ == post_of(at@, body@))]
pub(super) fn create(at: &Place, body: &[u8]) -> Call {
    Call {
        verb: Verb::Post,
        url: at.rules(),
        body: Some(copied(body)),
    }
}

/// The update of the rule *id* at *at* with *body*.
#[verus_spec(r => ensures r@ == put_of(at@, id@, body@))]
pub(super) fn update(at: &Place, id: &RuleId, body: &[u8]) -> Call {
    Call {
        verb: Verb::Put,
        url: at.rule(id),
        body: Some(copied(body)),
    }
}

/// *verb* on the rules at *at* whose id is *id*: `{"filter":{"ids":[<id>]}}`.
#[verus_spec(r => ensures r@ == (Sent { verb, url: rules_url(at@), body: Some(filter_of(id@)) }))]
pub(super) fn filtered(verb: Verb, at: &Place, id: &RuleId) -> Call {
    let mut filter = "{\"filter\":{\"ids\":[".to_owned();
    filter.push_str(id.as_str());
    filter.push_str("]}}");
    let filter = filter.as_str();
    Call {
        verb,
        url: at.rules(),
        body: Some(copied(filter.as_bytes())),
    }
}

/// The read of the rule *id* at *at*.
#[verus_spec(r => ensures r@ == got(one_url(at@, id@)))]
pub(super) fn one(at: &Place, id: &RuleId) -> Call {
    Call {
        verb: Verb::Get,
        url: at.one(id),
        body: None,
    }
}

/// *bytes*, owned.
#[verus_spec(r => ensures r@ == bytes@)]
fn copied(bytes: &[u8]) -> Vec<u8> {
    let mut owned: Vec<u8> = Vec::new();
    owned.extend_from_slice(bytes);
    proof! { assert(owned@ =~= bytes@); }
    owned
}

/// Sends *call* and nothing else, for a caller that asks for that one request
/// itself (the SDK's calls of one rule): no deploy goes this way.
///
/// # Errors
///
/// The console could not be reached.
#[verus_spec(r =>
    ensures
        r matches Ok(answer) ==> exists|by: Exchange| #[trigger]
            happened(by) && by.sent == call@ && by.reply == Some(answer@),
)]
pub(super) async fn alone(line: Line<'_>, call: Call) -> Result<Answer, ConnectorError> {
    proof_with! { Ghost(only(call@)) }
    let mut wire = Wire::open(line);
    let answer = wire.send(call).await;
    proof! {
        if answer is Ok {
            assert(happened(wire.log().last()));
        }
    }
    answer
}

/// The rule that *answer*, to a create or an update, names.
///
/// # Errors
///
/// Why it was not taken.
#[verus_spec(r =>
    ensures
        r matches Ok(id) ==> answer.status == 200 && match json_of(answer.body@) {
            Some(body) => named(body) == Some(id@),
            None => false,
        },
        r matches Err(Untaken::NotFound(_)) ==> answer.status == 404,
)]
pub(super) fn taken(answer: Answer) -> Result<RuleId, Untaken> {
    if answer.status == 404 {
        return Err(Untaken::NotFound(answer));
    }
    if answer.status != 200 {
        return Err(Untaken::Refused(answer));
    }
    let id = match answer.json() {
        Some(body) => named_rule(&body),
        None => None,
    };
    match id {
        Some(id) => Ok(id),
        None => Err(Untaken::Unnamed(answer)),
    }
}

/// Sends the create or the update *call*: the rule the console's 200 names.
///
/// # Errors
///
/// Why it was not taken.
#[verus_spec(r =>
    requires
        (old(wire).license())(old(wire).log(), call@),
    ensures
        final(wire).license() == old(wire).license(),
        final(wire).log() == old(wire).log().push(final(wire).log().last()),
        final(wire).log().last().sent == call@,
        r matches Ok(id) ==> took(final(wire).log().last(), id@),
        r matches Err(Untaken::NotFound(_)) ==> missing(final(wire).log().last()),
)]
pub(super) async fn write(wire: &mut Wire<'_>, call: Call) -> Result<RuleId, Untaken> {
    let answer = match wire.send(call).await {
        Ok(answer) => answer,
        Err(error) => return Err(Untaken::Failed(error)),
    };
    taken(answer)
}

/// Deletes the rule *permit* is for (#3849), and says what came of it.
/// The delete is a filter: SentinelOne answers `200` with `data.affected`, the
/// count of the rules it matched, and a filter that names an id it does not
/// hold with `400` "Could not find rule with id"; a `404` may be the route's.
/// A `200` does not prove the rule deleted either: the console counts in
/// `affected` a rule it only disabled (one still activating, or `Active`
/// ones), and the vendor's notes on the [Custom Detection Rule API][s1] say to
/// list the ids again and delete those still listed. So every `DELETE` is
/// followed by the read of the rule (`GET ?ids=`):
///
/// - a 2xx that does not list it: deleted when a pass's `200` matched the
///   rule, else gone;
/// - the rule still listed after a `200` that matched it: deleted again and
///   read again, [`DELETE_PASSES`] passes at most, then the rule fails;
/// - anything else fails the rule with the `DELETE`'s answer and what the
///   read showed. A `DELETE` answered otherwise than `200`, `400` or `404`
///   fails it with nothing read.
///
/// [s1]: https://github.com/Sentinel-One/ai-siem/blob/main/plugins/s1-secops-skills/skills/mgmt-console-api/references/detection-rules.md
///
/// # Errors
///
/// The delete's refusal, with what the read showed in its detail.
#[verus_spec(r =>
    requires
        forall|log: Seq<Exchange>| #[trigger]
            (old(wire).license())(log, delete_of(at@, permit@)),
        forall|log: Seq<Exchange>, url: Seq<char>| #[trigger]
            (old(wire).license())(log, got(url)),
    ensures
        final(wire).license() == old(wire).license(),
        none_by(old(wire).log(), Verb::Post) ==> none_by(final(wire).log(), Verb::Post),
        r matches Ok(removed) ==> {
            &&& removed.gone.at() == at@
            &&& removed.gone.change() matches Change::Gone { id, .. } && id == permit@
            &&& final(wire).log().len() > 0
            &&& shows_gone(at@, final(wire).log().last(), permit@)
            // It is this run's delete only when a 200 matched the rule.
            &&& removed.deletion is Deleted ==> exists|i: int|
                0 <= i < final(wire).log().len() && matched(
                    #[trigger] final(wire).log()[i],
                    at@,
                    permit@,
                )
        },
)]
pub(super) async fn remove(
    wire: &mut Wire<'_>,
    at: &Place,
    permit: DeletePermit,
) -> Result<Removed, SentinelOneError> {
    let Some(id) = RuleId::of(permit.id()) else {
        return Err(bad_id(permit.id()));
    };
    let _ = permit.spend();
    let mut deleted = false;
    let mut unanswered = false;
    let mut pass: usize = 1;
    proof_decl! { let ghost first = wire.log(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= pass <= DELETE_PASSES,
            id@ == permit@,
            wire.license() == old(wire).license(),
            forall|log: Seq<Exchange>| #[trigger] (wire.license())(log, delete_of(at@, id@)),
            forall|log: Seq<Exchange>, url: Seq<char>| #[trigger] (wire.license())(log, got(url)),
            none_by(old(wire).log(), Verb::Post) ==> none_by(wire.log(), Verb::Post),
            deleted ==> exists|i: int|
                0 <= i < wire.log().len() && matched(#[trigger] wire.log()[i], at@, id@),
        decreases DELETE_PASSES - pass,
    ))]
    loop {
        proof_decl! { let ghost log = wire.log(); }
        let answer = match wire.send(filtered(Verb::Delete, at, &id)).await {
            Ok(answer) => answer,
            Err(error) => return Err(unreached(error)),
        };
        proof_decl! { let ghost sent = wire.log().last(); }
        unanswered = unanswered || answer.earlier_copy_may_have_run;
        let none = match answer.json() {
            Some(body) => affects_none(&body),
            None => false,
        };
        let taken = answer.status == 200 && !none;
        if answer.status != 200 && answer.status != 400 && answer.status != 404 {
            return Err(refusal(&answer));
        }
        proof! {
            if deleted {
                let i = choose|i: int| 0 <= i < log.len() && matched(#[trigger] log[i], at@, id@);
                assert(wire.log()[i] == log[i]);
            }
            if taken {
                assert(matched(sent, at@, id@));
                assert(wire.log()[log.len() as int] == sent);
            }
        }
        deleted = deleted || taken;
        proof_decl! { let ghost log = wire.log(); }
        let read = match wire.send(one(at, &id)).await {
            Ok(read) => read,
            Err(error) => return Err(unreached(error)),
        };
        proof! {
            if deleted {
                let i = choose|i: int| 0 <= i < log.len() && matched(#[trigger] log[i], at@, id@);
                assert(wire.log()[i] == log[i]);
            }
        }
        let body = if succeeded(read.status) {
            read.json()
        } else {
            None
        };
        let there = match &body {
            Some(body) => shown(body, id.as_str()),
            None => Shown::Unreadable,
        };
        match there {
            Shown::Absent => {
                proof_decl! { let ghost by = seq![wire.log().last()]; }
                proof_with! { Ghost(by) }
                let gone = Gone::new(at, id.as_str());
                let deletion = if deleted {
                    Deletion::Deleted
                } else if unanswered {
                    Deletion::DeletedUnanswered
                } else {
                    Deletion::AlreadyGone
                };
                return Ok(Removed { gone, deletion });
            }
            Shown::Held(_) if taken && pass < DELETE_PASSES => {
                pass += 1;
            }
            there => return Err(not_removed(&answer, taken, read.status, there)),
        }
    }
}

/// The uuid a lookup of *rule* looks for in the markers, and whether it can:
/// an adoption is decided by its marker alone, so only a UUID will do. A
/// recorded rule's marker that is not a UUID names no rule, but the listing
/// still says whether the recorded id is gone.
#[verus_spec(r =>
    ensures
        r matches Some(uuid) ==> uuid@ == marker_of(*rule.ask) && (rule.ask.adopt ==> shaped(
            uuid@,
            false,
        )),
)]
fn looked_for<'r>(rule: &Rule<'r>) -> Option<&'r str> {
    if rule.ask.adopt {
        if is_uuid(rule.ask.rule_id) {
            Some(rule.ask.rule_id)
        } else {
            None
        }
    } else {
        rule.ask.uuid
    }
}

/// Deploys *rule* to the tenant at *at*, reached by *line*.
///
/// A request that adopts ([`DeployRequest::adopt`](crate::connector::DeployRequest::adopt),
/// #4228) looks the rule up by its opentide marker first, over one listing of
/// the tenant's scope per tenant per run; so does one whose recorded rule the
/// console answers not found (row 3b). What each step is for is said in
/// [`adopt`](crate::deploy::adopt).
///
/// # Errors
///
/// The rule's failure, or the tenant's.
#[verus_spec(r => ensures r matches Ok(done) ==> reported(*rule.ask, at@, done))]
pub(super) async fn deploy(
    platform: &SentinelOne,
    line: Line<'_>,
    at: &Place,
    rule: Rule<'_>,
) -> Result<DeployOutcome, DeployError> {
    proof_with! { Ghost(deploys(*rule.ask, at@)) }
    let mut wire = Wire::open(line);
    let marker = looked_for(&rule);
    let mut step = rule.start();
    proof_decl! { let ghost mut seen: Option<Seen> = None; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            wire.license() == deploys(*rule.ask, at@),
            marker matches Some(uuid) ==> uuid@ == marker_of(*rule.ask) && (rule.ask.adopt
                ==> shaped(uuid@, false)),
            step.sound(*rule.ask),
            step is End || none_by(wire.log(), Verb::Post),
            step matches Step::End(end) ==> (*end matches Ok(done) ==> reported(*rule.ask, at@, done)),
            step matches Step::LookUp(looking) ==> follows_gone(*rule.ask, at@, looking.stale(), wire.log()),
            step matches Step::Send(_, sending) ==> rests(*rule.ask, at@, sending.grounds(), seen, wire.log()),
        decreases step.left(),
    ))]
    loop {
        step = match step {
            Step::End(end) => return *end,
            Step::LookUp(looking) => {
                let found = match marker {
                    Some(uuid) => {
                        let gone = looking.gone();
                        let held = listing(platform, line, at, rule.tenant, gone).await;
                        let (found, held) = ours(held, at, &rule, uuid, gone);
                        proof! { seen = seen_of(held); }
                        let _ = held;
                        found
                    }
                    None => Err(unmarked(&rule)),
                };
                looking.found(found)
            }
            Step::Send(target, sending) => {
                proof! { lemma_licensed(*rule.ask, at@, target, sending.grounds(), seen, wire.log()); }
                proof_decl! {
                    let ghost to = target;
                    let ghost grounds = sending.grounds();
                }
                let answer = send_to(platform, &mut wire, at, &rule, marker, target).await;
                proof! { lemma_reported(*rule.ask, at@, to, grounds, answer, wire.log()); }
                sending.answered(answer)
            }
        };
    }
}

/// What the tenant's listing *held* says of *rule*: the ids of the rules that
/// carry its marker *uuid*, and that listing. A listing that still holds the
/// recorded id *gone*, marked or not, contradicts the answer that it is gone.
#[verus_spec(r =>
    ensures
        r.0 matches Ok(Listing::Complete(ids)) ==> r.1 matches Some(held) && {
            let seen = (*held).seen();
            &&& seen.sound()
            &&& seen.at == at@
            &&& tied(seen, uuid@, ids@)
            &&& gone matches Some(id) ==> !lists(seen.rules(), id@)
        },
)]
fn ours(
    held: Result<Option<Arc<Held>>, DeployError>,
    at: &Place,
    rule: &Rule<'_>,
    uuid: &str,
    gone: Option<&str>,
) -> (Result<Listing, DeployError>, Option<Arc<Held>>) {
    let held = match held {
        Ok(Some(held)) => held,
        Ok(None) => return (Ok(Listing::StillListed), None),
        Err(error) => return (Err(error), None),
    };
    if !held.is_of(at) {
        return (Err(elsewhere(rule)), None);
    }
    let still = match gone {
        Some(id) => held.lists(id),
        None => false,
    };
    if still {
        return (Ok(Listing::StillListed), None);
    }
    let ids = held.marked(uuid);
    proof! { held.lemma_sound(); }
    (Ok(Listing::Complete(ids)), Some(held))
}

/// Sends the request of *rule* to *target*, and keeps the run's listing in
/// step: the rule it created is found by its *marker* for the rest of the run,
/// one it deleted never again, and one answered not found makes the tenant be
/// listed again.
///
/// # Errors
///
/// The rule's failure, or the tenant's.
#[verus_spec(r =>
    requires
        targeted(old(wire).license(), old(wire).log(), *rule.ask, at@, target),
        marker matches Some(uuid) ==> uuid@ == marker_of(*rule.ask),
        forall|log: Seq<Exchange>, url: Seq<char>| #[trigger]
            (old(wire).license())(log, got(url)),
    ensures
        final(wire).license() == old(wire).license(),
        !(target is Create) && none_by(old(wire).log(), Verb::Post) ==> none_by(
            final(wire).log(),
            Verb::Post,
        ),
        // What it answers is what the console said.
        answers(*rule.ask, at@, target, r, final(wire).log()),
)]
async fn send_to(
    platform: &SentinelOne,
    wire: &mut Wire<'_>,
    at: &Place,
    rule: &Rule<'_>,
    marker: Option<&str>,
    target: Target,
) -> Result<Answered, DeployError> {
    let ask = rule.ask;
    match target {
        Target::Create => {
            if !is_json(ask.body) {
                return Err(not_json(rule));
            }
            let id = match write(wire, create(at, ask.body)).await {
                Ok(id) => id,
                Err(why) => return Err(untaken(rule, why)),
            };
            if let Some(uuid) = marker {
                proof_decl! { let ghost by = wire.log().last(); }
                let held = if is_uuid(uuid) { Some(uuid) } else { None };
                proof_with! { Ghost(by) }
                let made = Made::new(at, id.as_str(), held);
                created(platform, rule, made);
            }
            Ok(Answered::Done(done(ask.operation, Some(id.as_str()))))
        }
        // A disabled rule is the rule with `status` "Disabled".
        Target::Existing(to) => {
            let Some(id) = RuleId::of(to.as_str()) else {
                return Err(failed(rule, bad_id(to.as_str())));
            };
            if !is_json(ask.body) {
                return Err(not_json(rule));
            }
            match write(wire, update(at, &id, ask.body)).await {
                Ok(id) => Ok(Answered::Done(done(ask.operation, Some(id.as_str())))),
                // A request that names no rule UUID (the SDK's) is never
                // looked up: the console's refusal stands.
                Err(Untaken::NotFound(answer)) if ask.adopt || ask.uuid.is_some() => {
                    // Nothing written: the rule is looked up, or fails.
                    let _ = answer;
                    answered_not_found(platform, rule, marker, to.as_str());
                    proof! {
                        let log = wire.log();
                        assert(missing(log[log.len() - 1]));
                    }
                    Ok(Answered::Gone(done(ask.operation, None)))
                }
                Err(why) => Err(untaken(rule, why)),
            }
        }
        Target::Delete(permit) => {
            let id = permit.id().to_owned();
            let removed = match remove(wire, at, permit).await {
                Ok(removed) => removed,
                Err(why) => return Err(failed(rule, why)),
            };
            proof! {
                let log = wire.log();
                assert(shows_gone(at@, log[log.len() - 1], permit@));
            }
            if let Deletion::Deleted = removed.deletion {
                deleted(platform, rule.tenant, removed.gone);
                return Ok(Answered::Done(done(ask.operation, None)));
            }
            answered_not_found(platform, rule, marker, id.as_str());
            let mut gone = done(ask.operation, None);
            if let Deletion::AlreadyGone = removed.deletion {
                gone = already_gone(gone, id.as_str());
            }
            Ok(Answered::Gone(gone))
        }
    }
}

/// The outcome of *operation* on the rule *id*, nothing to say of it.
#[verus_spec(r =>
    ensures
        r.remote_id is Some <==> id is Some,
        r.remote_id matches Some(held) ==> id matches Some(id) && held@ == id@,
)]
#[expect(clippy::manual_map, reason = "Verus reasons about the `match`")]
fn done(operation: Operation, id: Option<&str>) -> DeployOutcome {
    DeployOutcome {
        id_change: None,
        sysdig: None,
        sysdig_beside: None,
        events: Vec::new(),
        remote_id: match id {
            Some(id) => Some(id.to_owned()),
            None => None,
        },
        operation,
        warnings: Vec::new(),
        released: false,
    }
}

/// A staging copy to clean up: the fields of a
/// [`StagedDelete`](crate::connector::StagedDelete), each as it is.
#[verus_verify]
#[derive(Debug)]
pub(super) struct Staged<'r> {
    /// Its id on the console.
    pub(super) id: &'r str,
    /// The rule it was deployed for.
    pub(super) uuid: &'r str,
    /// Whether it must carry the rule's marker.
    pub(super) marked: bool,
    /// What its delete is decided on.
    pub(super) clearance: Clearance,
}

/// What came of a staging copy.
#[verus_verify]
pub(super) enum Cleaned {
    /// The id is not a rule's, exactly as recorded: nothing was sent.
    NotAnId,
    /// The read does not list it: nothing was deleted.
    Absent,
    /// It is not in the tenant's scope: left.
    OtherScope,
    /// It does not carry the rule's marker: left.
    Unmarked,
    /// It may not be deleted: left.
    Kept(Refusal),
    /// The console no longer lists it.
    Removed(Removed),
}

/// Why a staging copy is not known to be cleaned up.
#[verus_verify]
pub(super) enum Unclean {
    /// The read could not be sent.
    Failed(ConnectorError),
    /// The read shows neither the copy nor that it is gone.
    Unread(Answer),
    /// The delete failed.
    Undeleted(SentinelOneError),
}

/// Deletes the staging copy *copy*, once its ownership is checked
/// (deployment-state "The ownership check", sentinel-one-1.0 "Pull-request
/// staging").
///
/// # Errors
///
/// Why it is not known to be gone.
#[verus_spec(r =>
    ensures
        r matches Ok(Cleaned::Removed(removed)) ==> {
            &&& removed.gone.at() == at@
            &&& removed.gone.change() matches Change::Gone { id, .. } && id == copy.id@
            &&& exists|by: Exchange| #[trigger] shows_gone(at@, by, copy.id@)
        },
        r matches Ok(Cleaned::Absent) ==> exists|by: Exchange| #[trigger]
            shows_gone(at@, by, copy.id@),
)]
pub(super) async fn retire(
    line: Line<'_>,
    at: &Place,
    copy: &Staged<'_>,
) -> Result<Cleaned, Unclean> {
    proof_with! { Ghost(retires(*copy, at@)) }
    let mut wire = Wire::open(line);
    // Only the exact id the caller checked is acted on, never one normalised
    // into another rule's.
    let Some(id) = RuleId::of(copy.id) else {
        return Ok(Cleaned::NotAnId);
    };
    if copy.marked {
        let answer = match wire.send(one(at, &id)).await {
            Ok(answer) => answer,
            Err(error) => return Err(Unclean::Failed(error)),
        };
        let body = if succeeded(answer.status) {
            answer.json()
        } else {
            None
        };
        let there = match &body {
            Some(body) => shown(body, id.as_str()),
            None => Shown::Unreadable,
        };
        let rule = match there {
            Shown::Held(rule) => rule,
            Shown::Absent => {
                proof! { assert(shows_gone(at@, wire.log().last(), copy.id@)); }
                return Ok(Cleaned::Absent);
            }
            Shown::Unreadable => return Err(Unclean::Unread(answer)),
        };
        if !sits_in(rule, at.scope.as_str()) {
            return Ok(Cleaned::OtherScope);
        }
        let marked = match item_marker(rule) {
            Ok(Some(uuid)) => uuid == copy.uuid,
            _ => false,
        };
        if !marked {
            return Ok(Cleaned::Unmarked);
        }
        proof! { assert(showed(wire.log().last(), at@, copy.id@, copy.uuid@)); }
    }
    let permit = match copy.clearance.permit(copy.id, Identity::Proven) {
        Ok(permit) => permit,
        Err(why) => return Ok(Cleaned::Kept(why)),
    };
    match remove(&mut wire, at, permit).await {
        Ok(removed) => {
            proof! { assert(shows_gone(at@, wire.log().last(), copy.id@)); }
            Ok(Cleaned::Removed(removed))
        }
        Err(why) => Err(Unclean::Undeleted(why)),
    }
}

// What the run keeps and what is said: nothing here sends a deploy's request,
// and nothing is claimed of it.

/// The run's listing of the tenant's rules, read once and kept; a listing that
/// failed is not, so the next lookup lists again. `None` when the tenant still
/// lists *gone*, the recorded id it answered not found
/// ([`Listings::proving`](crate::deploy::listing::Listings::proving)). What a
/// listing is known from is its own ([`Held`]).
///
/// # Errors
///
/// The tenant's failure when the listing fails the way that stops the tenant;
/// otherwise a [`RULE_LOOKUP_FAILED`] rule failure.
#[verus_spec(r =>
    ensures
        r matches Ok(Some(held)) ==> kept_by(*platform).gives(tenant@, *held),
        r matches Ok(Some(held)) ==> (gone matches Some(id) ==> !lists(held.seen().rules(), id@)),
        r matches Ok(None) ==> (gone matches Some(id) && kept_by(*platform).contradicts(tenant@, id@)),
)]
async fn listing(
    platform: &SentinelOne,
    line: Line<'_>,
    at: &Place,
    tenant: &str,
    gone: Option<&str>,
) -> Result<Option<Arc<Held>>, DeployError> {
    match proving(platform, line, at, tenant, gone).await {
        Ok(held) => {
            proof! {
                if let (Some(held), Some(id)) = (&held, &gone) {
                    lemma_unlisted(held, id@);
                }
            }
            Ok(held)
        }
        Err(error) => Err(not_listed(tenant, error)),
    }
}

/// The run's listings.
#[verus_verify(external_body)]
#[verus_spec(r => ensures *r == kept_by(*platform))]
fn marked(platform: &SentinelOne) -> &Listings<Held> {
    &platform.marked
}

/// [`Listings::proving`] of the run's listings, each load one whole listing of
/// the tenant ([`list`]).
///
/// Trusted for one thing: a closure that returns the future of an `async fn`
/// that borrows, as the load does, is what this Verus stops on (an internal
/// error, "ill-typed AIR code"). The promise is `proving`'s own, word for word.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Ok(Some(held)) ==> kept_by(*platform).gives(tenant@, *held),
        r matches Ok(Some(held)) ==> (gone matches Some(id) ==> !listed(*held, name_of::<Held>(id@))),
        r matches Ok(None) ==> (gone matches Some(id) && kept_by(*platform).contradicts(tenant@, id@)),
)]
async fn proving(
    platform: &SentinelOne,
    line: Line<'_>,
    at: &Place,
    tenant: &str,
    gone: Option<&str>,
) -> Result<Option<Arc<Held>>, SentinelOneError> {
    let load = || async move {
        list(line, at)
            .await
            .map_err(|why| unlisted_error(tenant, why))
    };
    marked(platform).proving(tenant, gone, load).await
}

/// Why a rule's lookup failed when the listing did: the tenant's failure when
/// it is one, else the rule's.
// unproved(pending #5317)
#[verus_verify(external_body)]
fn not_listed(tenant: &str, error: SentinelOneError) -> DeployError {
    let reason = error.to_string();
    let failed = error.into_deploy(tenant);
    if failed.scope == DeployScope::Tenant {
        return failed;
    }
    lookup_failed(
        tenant,
        format!("the SentinelOne STAR rules of tenant {tenant:?} could not be listed ({reason})"),
    )
}

/// The run created *made*: a later lookup of the rule finds it.
#[verus_spec(
    requires
        marked_as(*rule.ask, made.change()),
    ensures
        kept_by(*platform).created(rule.tenant@, made.key()->Some_0, made),
)]
fn created(platform: &SentinelOne, rule: &Rule<'_>, made: Made) {
    let id = made.id().to_owned();
    marked(platform).record(rule.tenant, id.as_str(), made);
}

/// The run deleted *gone*: it is never found again in the run (a delete then a
/// create of the same rule on one SDK connection).
#[verus_spec(ensures kept_by(*platform).deleted(tenant@, gone) || kept_by(*platform).unlisted(tenant@))]
pub(super) fn deleted(platform: &SentinelOne, tenant: &str, gone: Gone) {
    marked(platform).forget_rule(tenant, gone);
}

/// The console answered not found for the rule *id*: the tenant is listed
/// again, unless the deploy itself looks it up next.
#[verus_spec(
    ensures
        marker is None ==> kept_by(*platform).doubts(rule.tenant@, id@) || kept_by(*platform).unlisted(rule.tenant@),
)]
fn answered_not_found(platform: &SentinelOne, rule: &Rule<'_>, marker: Option<&str>, id: &str) {
    if marker.is_none() || !looked_up_next(rule.request, id) {
        marked(platform).doubt(rule.tenant, id);
    }
}

/// [`adopt::looks_up_gone`].
#[verus_verify(external_body)]
fn looked_up_next(request: &DeployRequest, id: &str) -> bool {
    adopt::looks_up_gone(request, id)
}

/// *gone*, saying that the rule *id* was gone already.
#[verus_verify(external_body)]
fn already_gone(mut gone: DeployOutcome, id: &str) -> DeployOutcome {
    gone.events
        .push(DeployEvent::new(RULE_GONE).with_field("rule_id", id));
    gone
}

/// The rule's failure [`RULE_LOOKUP_FAILED`], saying *message*: nothing is
/// written.
fn lookup_failed(tenant: &str, message: String) -> DeployError {
    DeployError::rule(
        DeployFailure::new(RULE_LOOKUP_FAILED, message)
            .with_field("platform", PLATFORM)
            .with_field("tenant", tenant),
    )
}

/// Why a request whose UUID names no marker is not looked up: an adoption is
/// decided by its marker alone. Never an empty listing, which would say the
/// tenant was read (a recorded rule answered not found is looked for by its id
/// instead).
#[verus_verify(external_body)]
fn unmarked(rule: &Rule<'_>) -> DeployError {
    lookup_failed(
        rule.tenant,
        format!(
            "{:?} is not a UUID, so no marker can name it",
            rule.request.rule_id
        ),
    )
}

/// The run's listing is of another scope than the one deployed to: the
/// tenant's settings changed within the run.
#[verus_verify(external_body)]
fn elsewhere(rule: &Rule<'_>) -> DeployError {
    lookup_failed(
        rule.tenant,
        format!(
            "the SentinelOne STAR rules listed for tenant {:?} are another scope's",
            rule.tenant
        ),
    )
}

/// The compiled rule is not JSON.
// unproved(pending #5317)
#[verus_verify(external_body)]
fn not_json(rule: &Rule<'_>) -> DeployError {
    let why = serde_json::from_slice::<Json>(rule.ask.body)
        .err()
        .map_or_else(String::new, |error| format!(": {error}"));
    DeployError::from(ConnectorError::Setup {
        platform: PLATFORM.into(),
        tenant: rule.tenant.to_owned(),
        message: format!("the compiled rule is not JSON{why}"),
    })
}

/// *error* as *rule*'s failure.
#[verus_verify(external_body)]
fn failed(rule: &Rule<'_>, error: SentinelOneError) -> DeployError {
    error.into_deploy(rule.tenant)
}

/// *why* as *rule*'s failure.
#[verus_verify(external_body)]
fn untaken(rule: &Rule<'_>, why: Untaken) -> DeployError {
    SentinelOneError::from(why).into_deploy(rule.tenant)
}

impl From<Untaken> for SentinelOneError {
    // unproved(pending #5317)
    fn from(why: Untaken) -> Self {
        match why {
            Untaken::Failed(error) => Self::Connector(error),
            Untaken::NotFound(answer) | Untaken::Refused(answer) => http_error(&answer),
            Untaken::Unnamed(answer) => Self::Unreadable {
                detail: answer.text(),
            },
        }
    }
}

/// The id *text* is not a rule's.
#[verus_verify(external_body)]
fn bad_id(text: &str) -> SentinelOneError {
    SentinelOneError::BadId(text.to_owned())
}

/// The console could not be reached.
#[verus_verify(external_body)]
fn unreached(error: ConnectorError) -> SentinelOneError {
    SentinelOneError::Connector(error)
}

/// The console refused a call with *answer*.
#[verus_verify(external_body)]
fn refusal(answer: &Answer) -> SentinelOneError {
    http_error(answer)
}

/// Why a rule is not known to be deleted: the delete's *answer* (*taken* when
/// it matched the rule), and what the read after it, answered *status*,
/// showed.
// unproved(pending #5317)
#[verus_verify(external_body)]
fn not_removed(answer: &Answer, taken: bool, status: u16, there: Shown<'_>) -> SentinelOneError {
    let mut showed = NotGone::of(status, &there).to_string();
    if taken {
        if let Shown::Held(_) = there {
            showed.push_str(&format!(" after {DELETE_PASSES} deletes"));
        }
        return SentinelOneError::Unforeseen {
            status: 200,
            context: format!("the delete answered {}; {showed}", answer.text()),
        };
    }
    if answer.status == 200 {
        return SentinelOneError::Unforeseen {
            status: 200,
            context: format!("the delete matched no rule: {}", answer.text()),
        }
        .with_read(&showed);
    }
    http_error(answer).with_read(&showed)
}

// The contract: which request may leave. Ghost only, erased from a normal build.
verus! {

/// What a listing was read from.
#[cfg(verus_keep_ghost)]
pub(super) type Seen = crate::deploy::listed::Seen<Place>;

/// The create of `body` at `at`.
pub(super) open(super) spec fn post_of(at: At, body: Seq<u8>) -> Sent {
    Sent { verb: Verb::Post, url: rules_url(at), body: Some(body) }
}

/// The update of the rule `id` at `at` with `body`.
pub(super) open(super) spec fn put_of(at: At, id: Seq<char>, body: Seq<u8>) -> Sent {
    Sent { verb: Verb::Put, url: rule_url(at, id), body: Some(body) }
}

/// The filter that names the rule `id` alone.
pub(super) open(super) spec fn filter_of(id: Seq<char>) -> Seq<u8> {
    encode_utf8("{\"filter\":{\"ids\":["@ + id + "]}}"@)
}

/// The delete of the rule `id`, and of no other, at `at`.
pub(super) open(super) spec fn delete_of(at: At, id: Seq<char>) -> Sent {
    Sent { verb: Verb::Delete, url: rules_url(at), body: Some(filter_of(id)) }
}

/// The marker that names the rule of `ask`: an adoption names the rule by its
/// UUID; any other request by its recorded id, its UUID being its own.
pub(super) open(super) spec fn marker_of(ask: Ask<'_>) -> Seq<char> {
    if ask.adopt {
        ask.rule_id@
    } else {
        match ask.uuid {
            Some(uuid) => uuid@,
            None => Seq::empty(),
        }
    }
}

/// The rule `id` of `seen` is one of `ask`'s: it carries its marker, and no
/// other rule binds its id.
pub(super) open(super) spec fn is_ours(ask: Ask<'_>, seen: Seen, id: Seq<char>) -> bool {
    &&& id.len() > 0
    &&& !texts(ask.bound@).contains(id)
    &&& exists|held: Seq<char>| #[trigger]
        marks_one(seen.rules(), marker_of(ask), held) && trimmed(held) == id
}

/// `seen` is the whole listing of the tenant at `at`, and can tell which rules
/// are `ask`'s: the ids other rules bind are known, its marker is a UUID, and
/// the recorded id, if it has one, is not listed.
pub(super) open(super) spec fn tells(ask: Ask<'_>, at: At, seen: Seen) -> bool {
    &&& seen.sound()
    &&& seen.at == at
    &&& ask.bound_known
    &&& if ask.adopt {
        shaped(marker_of(ask), false)
    } else {
        !lists(seen.rules(), ask.rule_id@)
    }
}

/// `seen` shows that the tenant holds no rule of `ask`'s.
pub(super) open(super) spec fn none_ours(ask: Ask<'_>, at: At, seen: Seen) -> bool {
    tells(ask, at, seen) && forall|id: Seq<char>| !#[trigger] is_ours(ask, seen, id)
}

/// `seen` shows that the rule `id`, and no other, is `ask`'s.
pub(super) open(super) spec fn one_ours(ask: Ask<'_>, at: At, seen: Seen, id: Seq<char>) -> bool {
    tells(ask, at, seen) && is_ours(ask, seen, id) && forall|other: Seq<char>| #[trigger]
        is_ours(ask, seen, other) ==> other == id
}

/// `id` is the one deployment state records for `ask`'s rule.
pub(super) open(super) spec fn recorded(ask: Ask<'_>, id: Seq<char>) -> bool {
    !ask.adopt && !(ask.operation is Create) && id == ask.rule_id@
}

/// The console answered not found.
pub(super) open(super) spec fn missing(exchange: Exchange) -> bool {
    &&& happened(exchange)
    &&& exchange.reply matches Some(reply) && reply.status == 404
}

/// The console answered, in `log`, that it does not find the rule `id` an
/// update was sent to.
pub(super) open(super) spec fn answered_gone(at: At, id: Seq<char>, log: Seq<Exchange>) -> bool {
    exists|i: int|
        0 <= i < log.len() && missing(#[trigger] log[i]) && log[i].sent.verb is Put
            && log[i].sent.url == rule_url(at, id)
}

/// A create may be sent for `ask`.
pub(super) open(super) spec fn may_create(ask: Ask<'_>, at: At, log: Seq<Exchange>) -> bool {
    match ask.operation {
        Operation::Create => !ask.adopt || exists|seen: Seen| #[trigger] none_ours(ask, at, seen),
        Operation::Update => {
            &&& !ask.adopt
            &&& answered_gone(at, ask.rule_id@, log)
            &&& exists|seen: Seen| #[trigger] none_ours(ask, at, seen)
        },
        _ => false,
    }
}

/// The licence of a deploy: what may be sent for `ask` to the tenant at `at`,
/// after `log`.
pub(super) open(super) spec fn may_send(
    ask: Ask<'_>,
    at: At,
    log: Seq<Exchange>,
    sent: Sent,
) -> bool {
    match sent.verb {
        Verb::Get => true,
        Verb::Post => {
            &&& sent == post_of(at, ask.body@)
            &&& json_of(ask.body@) is Some
            &&& none_by(log, Verb::Post)
            &&& may_create(ask, at, log)
        },
        Verb::Put => !(ask.operation is Delete) && json_of(ask.body@) is Some && exists|
            id: Seq<char>,
        |
            sent == #[trigger] put_of(at, id, ask.body@) && (recorded(ask, id) || exists|seen: Seen|
             #[trigger]
                one_ours(ask, at, seen, id)),
        Verb::Delete => ask.operation is Delete && exists|id: Seq<char>|
            sent == #[trigger] delete_of(at, id) && ((recorded(ask, id) && may_delete(
                ask.clearance,
                id,
                Identity::Recorded,
            )) || (may_delete(ask.clearance, id, Identity::Proven) && exists|seen: Seen| #[trigger]
                one_ours(ask, at, seen, id))),
    }
}

/// `may_send`, as a licence.
spec fn deploys(ask: Ask<'_>, at: At) -> License {
    |log: Seq<Exchange>, sent: Sent| may_send(ask, at, log, sent)
}

/// A licence for `call`, once.
spec fn only(call: Sent) -> License {
    |log: Seq<Exchange>, sent: Sent| log.len() == 0 && sent == call
}

/// The read `by` showed the rule `id` in the scope of `at`, with the marker
/// `uuid`.
pub(super) open(super) spec fn showed(
    by: Exchange,
    at: At,
    id: Seq<char>,
    uuid: Seq<char>,
) -> bool {
    &&& happened(by)
    &&& by.sent == got(one_url(at, id))
    &&& match by.reply {
        Some(reply) => success(reply.status) && match json_of(reply.body) {
            Some(body) => exists|rule: Json| #[trigger]
                holds(body, id, rule) && scope_in(rule) == Some(Some(at.scope)) && marker_in(rule)
                    == Some(Some(uuid)),
            None => false,
        },
        None => false,
    }
}

/// The licence of a clean-up: what may be sent for the staging copy `copy`.
pub(super) open(super) spec fn may_retire(copy: Staged<'_>, at: At, sent: Sent) -> bool {
    match sent.verb {
        Verb::Get => true,
        Verb::Delete => {
            &&& sent == delete_of(at, copy.id@)
            &&& may_delete(copy.clearance, copy.id@, Identity::Proven)
            &&& copy.marked ==> exists|by: Exchange| #[trigger] showed(by, at, copy.id@, copy.uuid@)
        },
        _ => false,
    }
}

/// `may_retire`, as a licence.
spec fn retires(copy: Staged<'_>, at: At) -> License {
    |log: Seq<Exchange>, sent: Sent| may_retire(copy, at, sent)
}

/// The console's 200 names the rule `id`.
pub(super) open(super) spec fn took(exchange: Exchange, id: Seq<char>) -> bool {
    &&& happened(exchange)
    &&& match exchange.reply {
        Some(reply) => reply.status == 200 && match json_of(reply.body) {
            Some(body) => named(body) == Some(id),
            None => false,
        },
        None => false,
    }
}

/// The console took a delete of the rule `id`: a 200 that does not say it
/// matched none.
pub(super) open(super) spec fn matched(exchange: Exchange, at: At, id: Seq<char>) -> bool {
    &&& happened(exchange)
    &&& exchange.sent == delete_of(at, id)
    &&& match exchange.reply {
        Some(reply) => reply.status == 200 && (json_of(reply.body) matches Some(body)
            ==> !matched_none(body)),
        None => false,
    }
}

/// `change` says that the rule created carries the marker of `ask`, and no
/// other: none when that is no UUID, which no marker can name.
pub(super) open(super) spec fn marked_as(ask: Ask<'_>, change: Change) -> bool {
    change matches Change::Made { rule, .. } && rule.uuids == if shaped(marker_of(ask), false) {
        seq![marker_of(ask)]
    } else {
        Seq::empty()
    }
}

/// What the listing `held` was read from.
spec fn seen_of(held: Option<Arc<Held>>) -> Option<Seen> {
    match held {
        Some(held) => Some((*held).seen()),
        None => None,
    }
}

/// `ids` are the rules of `seen` that carry the marker `uuid`.
spec fn tied(seen: Seen, uuid: Seq<char>, ids: Seq<String>) -> bool {
    forall|id: Seq<char>| #[trigger]
        marks_one(seen.rules(), uuid, id) <==> exists|k: int|
            0 <= k < ids.len() && #[trigger] ids[k]@ == id
}

/// `stale` is the recorded id of a rule not found, or there is none and the
/// request adopts.
spec fn follows_gone(ask: Ask<'_>, at: At, stale: Option<Seq<char>>, log: Seq<Exchange>) -> bool {
    match stale {
        Some(id) => !ask.adopt && id == ask.rule_id@ && (ask.operation is Update ==> answered_gone(
            at,
            id,
            log,
        )) && (ask.operation is Delete ==> gone_in(at, id, log)),
        None => ask.adopt,
    }
}

/// A read in `log` shows that the console does not hold the rule `id`.
pub(super) open(super) spec fn gone_in(at: At, id: Seq<char>, log: Seq<Exchange>) -> bool {
    exists|i: int| 0 <= i < log.len() && shows_gone(at, #[trigger] log[i], id)
}

/// The rule `id` is `ask`'s: the recorded one, or the only one of the listing.
pub(super) open(super) spec fn theirs(ask: Ask<'_>, at: At, id: Seq<char>) -> bool {
    recorded(ask, id) || exists|seen: Seen| #[trigger] one_ours(ask, at, seen, id)
}

/// The console took `body`, as a create or as the update of a rule, and `id`
/// is the id it named, or the updated rule's.
pub(super) open(super) spec fn written(by: Exchange, at: At, body: Seq<u8>, id: Seq<char>) -> bool {
    ||| by.sent == post_of(at, body) && took(by, id)
    ||| exists|to: Seq<char>, named: Seq<char>|
        by.sent == #[trigger] put_of(at, to, body) && #[trigger] took(by, named) && (id == to || id
            == named)
}

/// What a deploy that did not fail says is what the console said. A delete:
/// the rule was left, and it says so, or a read shows the rule gone. Anything
/// else: the console took the compiled body, under the id it gives.
pub(super) open(super) spec fn reported(ask: Ask<'_>, at: At, done: DeployOutcome) -> bool {
    if ask.operation is Delete {
        left(done) || exists|by: Exchange, id: Seq<char>| #[trigger]
            shows_gone(at, by, id) && theirs(ask, at, id)
    } else {
        id_of(done) matches Some(id) && exists|by: Exchange| #[trigger]
            written(by, at, ask.body@, id)
    }
}

/// What the grounds of a step rest on here.
spec fn rests(
    ask: Ask<'_>,
    at: At,
    grounds: Grounds,
    seen: Option<Seen>,
    log: Seq<Exchange>,
) -> bool {
    match grounds {
        Grounds::Asked | Grounds::Recorded => true,
        // No connector's answer leads here: `send_to` never says that the rule
        // of a request with no marker is gone.
        Grounds::Unmarked => false,
        Grounds::Looked { stale, listed, .. } => {
            &&& follows_gone(ask, at, stale, log)
            &&& seen matches Some(seen) && {
                &&& seen.sound()
                &&& seen.at == at
                &&& tied(seen, marker_of(ask), listed)
                &&& ask.adopt ==> shaped(marker_of(ask), false)
                &&& stale matches Some(id) ==> !lists(seen.rules(), id)
            }
        },
    }
}

/// `license` allows what is sent to `target`.
spec fn targeted(
    license: License,
    log: Seq<Exchange>,
    ask: Ask<'_>,
    at: At,
    target: Target,
) -> bool {
    match target {
        Target::Create => json_of(ask.body@) is Some ==> license(log, post_of(at, ask.body@)),
        Target::Existing(to) => json_of(ask.body@) is Some ==> license(
            log,
            put_of(at, to@, ask.body@),
        ),
        Target::Delete(permit) => forall|log: Seq<Exchange>| #[trigger]
            license(log, delete_of(at, permit@)),
    }
}

/// The candidates of the listed ids are the rules that are `ask`'s.
proof fn lemma_candidates(ask: Ask<'_>, seen: Seen, listed: Seq<String>, id: Seq<char>)
    requires
        tied(seen, marker_of(ask), listed),
    ensures
        candidate(listed, ask.bound@, id) <==> is_ours(ask, seen, id),
{
    if candidate(listed, ask.bound@, id) {
        let k = choose|k: int| 0 <= k < listed.len() && trimmed(#[trigger] listed[k]@) == id;
        assert(marks_one(seen.rules(), marker_of(ask), listed[k]@));
    }
    if is_ours(ask, seen, id) {
        let held = choose|held: Seq<char>| #[trigger]
            marks_one(seen.rules(), marker_of(ask), held) && trimmed(held) == id;
        let k = choose|k: int| 0 <= k < listed.len() && #[trigger] listed[k]@ == held;
        assert(trimmed(listed[k]@) == id);
    }
}

/// A step with its grounds is one the licence allows.
proof fn lemma_licensed(
    ask: Ask<'_>,
    at: At,
    target: Target,
    grounds: Grounds,
    seen: Option<Seen>,
    log: Seq<Exchange>,
)
    requires
        grounded(ask, target, grounds),
        rests(ask, at, grounds, seen, log),
        none_by(log, Verb::Post),
    ensures
        targeted(deploys(ask, at), log, ask, at, target),
        target matches Target::Delete(permit) ==> theirs(ask, at, permit@),
{
    if let Grounds::Looked { stale, listed, ours } = grounds {
        let seen = seen->Some_0;
        assert forall|id: Seq<char>| #[trigger]
            candidate(listed, ask.bound@, id) <==> is_ours(ask, seen, id) by {
            lemma_candidates(ask, seen, listed, id);
        }
        assert forall|id: Seq<char>| #[trigger]
            is_ours(ask, seen, id) <==> candidate(listed, ask.bound@, id) by {
            lemma_candidates(ask, seen, listed, id);
        }
        match ours {
            None => assert(none_ours(ask, at, seen)),
            Some(id) => assert(one_ours(ask, at, seen, id)),
        }
    }
    match target {
        Target::Create => {},
        Target::Existing(to) => {
            if json_of(ask.body@) is Some {
                assert(may_send(ask, at, log, put_of(at, to@, ask.body@)));
            }
        },
        Target::Delete(permit) => {
            assert forall|log: Seq<Exchange>| #[trigger]
                deploys(ask, at)(log, delete_of(at, permit@)) by {
                assert(may_send(ask, at, log, delete_of(at, permit@)));
            }
        },
    }
}

/// What `send_to` ensures of its `answer`.
spec fn answers(
    ask: Ask<'_>,
    at: At,
    target: Target,
    answer: Result<Answered, DeployError>,
    log: Seq<Exchange>,
) -> bool {
    match answer {
        Ok(Answered::Gone(_)) => match target {
            Target::Create => false,
            Target::Existing(id) => answered_gone(at, id@, log) && (ask.adopt || ask.uuid is Some),
            Target::Delete(permit) => gone_in(at, permit@, log),
        },
        Ok(Answered::Done(done)) => match target {
            Target::Create => id_of(done) matches Some(id) && took(log.last(), id)
                && log.last().sent == post_of(at, ask.body@),
            Target::Existing(to) => id_of(done) matches Some(id) && took(log.last(), id)
                && log.last().sent == put_of(at, to@, ask.body@),
            Target::Delete(permit) => {
                &&& done.remote_id is None
                &&& gone_in(at, permit@, log)
                &&& exists|i: int| 0 <= i < log.len() && matched(#[trigger] log[i], at, permit@)
            },
        },
        Err(_) => true,
    }
}

/// An outcome that names the rule as the console's `answer` does reports what
/// the console said.
proof fn lemma_reported(
    ask: Ask<'_>,
    at: At,
    target: Target,
    grounds: Grounds,
    answer: Result<Answered, DeployError>,
    log: Seq<Exchange>,
)
    requires
        grounded(ask, target, grounds),
        answers(ask, at, target, answer, log),
        target matches Target::Delete(permit) ==> theirs(ask, at, permit@),
    ensures
        answer matches Ok(Answered::Done(sent)) ==> forall|done: DeployOutcome| #[trigger]
            names(grounds, sent, done) ==> reported(ask, at, done),
        answer is Ok && ask.operation is Delete ==> forall|done: DeployOutcome| #[trigger]
            reported(ask, at, done),
{
    if answer is Ok {
        if let Target::Delete(permit) = target {
            let i = choose|i: int| 0 <= i < log.len() && shows_gone(at, #[trigger] log[i], permit@);
            assert(shows_gone(at, log[i], permit@) && theirs(ask, at, permit@));
        }
    }
    if let Ok(Answered::Done(sent)) = answer {
        assert forall|done: DeployOutcome| #[trigger] names(grounds, sent, done) implies reported(
            ask,
            at,
            done,
        ) by {
            if !(target is Delete) {
                let id = id_of(done)->Some_0;
                let named = id_of(sent)->Some_0;
                assert(took(log.last(), named));
                if let Target::Existing(to) = target {
                    assert(log.last().sent == put_of(at, to@, ask.body@));
                }
                assert(written(log.last(), at, ask.body@, id));
            }
        }
    }
}

/// The connector: its listings are read by `listing`.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSentinelOne(SentinelOne);

/// The run's listings of `platform`.
pub(super) uninterp spec fn kept_by(platform: SentinelOne) -> Listings<Held>;

/// Why a call failed: carried, never read.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSentinelOneError(SentinelOneError);

} // verus!
