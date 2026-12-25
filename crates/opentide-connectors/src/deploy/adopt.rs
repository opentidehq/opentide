//! Verus: proved in #4597
//!
//! Find before create (#4228; deployment-state, "Deploy decisions" rows 3b,
//! 4 and 7, and "Adoption"): what a deployer does with a request on a
//! platform that adopts by marker, written once for every platform.
//!
//! A platform's connector implements two things: the lookup ("the ids of the
//! rules on this tenant that carry the rule's opentide marker", as a
//! [`Listing`] that says whether it read the whole tenant), and `apply`, which
//! sends the request to a [`Target`] and answers [`Sent::Gone`] when a rule it
//! was sent to by id is not on the tenant (rather than creating it again
//! itself). [`deploy`] does the rest:
//!
//! - a request with no recorded id ([`DeployRequest::adopt`]) is looked up.
//!   None found: a create goes ahead; a disable or a delete fails the rule
//!   with `external_id_missing`, the warning `opentide deploy` raises for a
//!   rule with no id ([`MISSING`]). One found: it is adopted (below). Several:
//!   the rule fails `<platform>_rule_duplicated` naming their ids, and
//!   nothing is written. The lookup failed (an error of the rule's, a
//!   listing stopped at its page cap, or fewer rules read than the tenant
//!   reported): the rule fails `<platform>_rule_lookup_failed`, and nothing
//!   is written: a failed lookup never falls through to a create;
//! - a request sent to its recorded id that the tenant answers not found
//!   (row 3b) is looked up the same way, the lookup told that id. A listing
//!   that still holds it, marked or not, contradicts the answer (a scope, a
//!   permission, a delay on the vendor's side): the rule fails
//!   `<platform>_rule_lookup_failed`, nothing is written and the id is kept
//!   (#4507). Otherwise the rule is gone: none found, an
//!   update creates the rule again, a disable fails [`MISSING`] (the stale id
//!   forgotten) and a delete reports the connector's own answer for a rule
//!   gone; one found is adopted. When state cannot record a new id
//!   ([`DeployRequest::recreate_refusal`]), the rule fails with that refusal
//!   instead, and a delete reports the rule gone. A request that names no
//!   marker ([`DeployRequest::uuid`]: an SDK caller's) is not looked up and
//!   is decided as one none carries: a gone rule is never a success with
//!   nothing done. Its disable is an `Err`, [`MISSING`], whose message says
//!   no lookup was made, with the stale id forgotten through the partial;
//! - an adopted rule has the request's operation applied to it (a create or
//!   an update updates it, a disable disables it, a delete deletes it), its
//!   id is recorded as a create's ([`IdChange::Record`]), and
//!   `<platform>_rule_adopted` is raised first among its events with the id
//!   (`rule_id`).
//!
//! A rule whose id is bound to another rule ([`DeployRequest::bound_elsewhere`])
//! is never a candidate, whatever marker it carries.
//!
//! A delete goes to `apply` as [`Target::Delete`], which holds the
//! [`DeletePermit`] for the id (#4756): [`deploy`] asks the request's clearance
//! for it, and where it is refused the rule is kept and nothing is sent.
//!
//! Proved with Verus (#4597, `.agents/skills/verus/SKILL.md`), for every
//! request, listing and list of bound ids: what [`deploy`] does next is
//! decided by three functions, and a create comes out of them only where
//! nothing of ours is on the tenant. `settle`, after a lookup: a create, a
//! delete done and [`MISSING`] exactly when the listing was read whole, the
//! bound ids are known, it does not hold the id answered not found and no
//! listed id is a candidate (`none_there`); an adoption exactly when one id
//! is; in every other case the rule fails, and several candidates are all
//! named. `first` and `after_gone`: the two creates no lookup precedes are a
//! create the caller asked for by itself, and an update that names no marker
//! whose rule is gone. That each request sent follows from what they answer is
//! proved in `steps`, which [`deploy`] only drives. That a
//! platform's [`Listing::Complete`] is the whole tenant, and that it sends what
//! its target says, is proved of the connectors that have a
//! `Wire` (SentinelOne, #5276), and held by tests of the
//! others (#5277). A normal build erases the specs and proofs.

use std::future::Future;

#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
use opentide_workspace::state::delete::{DeletePermit, Identity, Refusal};
use vstd::prelude::*;

use super::outcome::IdChange;
use super::steps::{Ask, Rule, Step, address};
use crate::connector::Operation;
use crate::connector::{
    DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, DeployScope,
    DeployWarning, RULE_GONE, kept_delete,
};

/// The code of a disable or a delete that found no rule carrying the marker:
/// the warning `opentide deploy` raises for a rule with no id
/// (`external_id_missing`), as planning raised it before platforms adopted.
pub const MISSING: &str = "external_id_missing";

/// A platform's codes for what adoption raises, as `<platform>_rule_adopted`,
/// `<platform>_rule_duplicated` and `<platform>_rule_lookup_failed`: each
/// connector declares its own as constants (`DeployFailure` codes are
/// static).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Codes {
    /// The product, as a message names it (`SentinelOne`).
    pub product: &'static str,
    /// The event of a rule adopted (`sentinel_one_rule_adopted`).
    pub adopted: &'static str,
    /// The failure of a marker several rules carry
    /// (`sentinel_one_rule_duplicated`).
    pub duplicated: &'static str,
    /// The failure of a lookup that could not say which rules carry the
    /// marker (`sentinel_one_rule_lookup_failed`).
    pub lookup_failed: &'static str,
}

/// What a platform's lookup by marker read of the tenant.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Listing {
    /// The whole listing was read, to the API's own end marker: the ids of
    /// the rules that carry the marker, in the order the tenant listed them
    /// (empty when none does).
    Complete(Vec<String>),
    /// The whole listing was read and still holds the recorded id the lookup
    /// was told the tenant answered not found, whatever marker it carries:
    /// the rule is not known to be gone.
    StillListed,
    /// The listing reached the platform's page cap with more to read, after
    /// `read` rules: it says nothing of the rules it did not read.
    Capped {
        /// The rules read before the cap.
        read: usize,
    },
    /// The listing ended with fewer rules read than the tenant reported.
    Short {
        /// The rules read.
        read: usize,
        /// The rules the tenant reported.
        total: usize,
    },
}

/// Where [`deploy`] sends a request.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// No rule carries the marker (or the recorded one is gone): create it.
    Create,
    /// The rule under this id: update it, or disable it, as the request says.
    Existing(String),
    /// The rule the permit is for: delete it. [`deploy`] asks the request's
    /// clearance for it, so no platform decides a delete itself (#4756).
    Delete(DeletePermit),
}

impl Target {
    /// The id of the rule it names; `None` for a create.
    #[must_use]
    pub fn id(&self) -> Option<&str> {
        match self {
            Self::Create => None,
            Self::Existing(id) => Some(id),
            Self::Delete(permit) => Some(permit.id()),
        }
    }

    /// The rule *id*, known to be the request's by *identity*: to delete when
    /// *request* deletes, else to write.
    ///
    /// # Errors
    ///
    /// The answer to a delete that has no permit ([`kept_delete`]): nothing
    /// is sent.
    // unproved(pending #5277)
    pub(crate) fn addressed(
        codes: &Codes,
        (tenant, request): (&str, &DeployRequest),
        id: &str,
        identity: Identity,
    ) -> Result<Self, Box<Result<DeployOutcome, DeployError>>> {
        address(request.operation, &request.cleared(), id, identity)
            .map_err(|why| Box::new(kept(codes, (tenant, request), id, why)))
    }
}

/// What `apply` answered for a [`Target`].
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq)]
pub enum Sent {
    /// The tenant took the request.
    Done(DeployOutcome),
    /// The rule the request was sent to by id is not on the tenant (the
    /// vendor answered not found), and nothing was written: the outcome the
    /// connector reports for a rule gone (its warning, a delete's forgotten
    /// id), which [`deploy`] reports when no other rule carries the marker
    /// and the request does not create it again. Never the answer to
    /// [`Target::Create`].
    Gone(DeployOutcome),
}

/// What [`deploy`] does with a request before anything was sent for it.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum First {
    /// The caller asked for a create, with no lookup: create it.
    Create,
    /// The rule has no recorded id: look it up by its marker.
    LookUp,
    /// Send the request to its recorded id.
    Send,
}

/// The first step of a request for *operation*, *adopt* when its rule has no
/// recorded id ([`DeployRequest::adopt`]). A rule to adopt is never created
/// before its lookup.
#[verus_spec(r =>
    ensures
        r is LookUp <==> adopt,
        r is Create <==> !adopt && operation is Create,
)]
pub(super) fn first(operation: Operation, adopt: bool) -> First {
    if adopt {
        First::LookUp
    } else if let Operation::Create = operation {
        First::Create
    } else {
        First::Send
    }
}

/// What [`deploy`] does once the tenant answered not found for the recorded
/// id.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum AfterGone {
    /// Look the rule up by its marker; the listing says whether it, the rule
    /// under this id, is gone.
    LookUp(String),
    /// The delete is done.
    Done,
    /// Fail with [`DeployRequest::recreate_refusal`].
    Refused,
    /// Create the rule again: it names no marker to look it up by.
    Create,
    /// Fail with [`MISSING`]: it names no marker to look it up by.
    Missing,
}

/// The step after a not-found answer to a request by its *recorded* id. *marked*
/// says whether it names its marker ([`DeployRequest::uuid`]), *refused*
/// whether state cannot record a new id ([`DeployRequest::recreate_refusal`]),
/// *no_gone_lookup* is [`DeployRequest::no_gone_lookup`].
///
/// A rule that names its marker is never created here, nor its disable
/// settled: the listing is read first.
#[verus_spec(r =>
    ensures
        r is LookUp <==> marked && !refused && !(no_gone_lookup && operation is Delete),
        // The listing is asked for the id answered not found, no other.
        r matches AfterGone::LookUp(stale) ==> stale@ == recorded@,
        r is Done <==> operation is Delete && (no_gone_lookup || refused || !marked),
        r is Refused <==> refused && !(operation is Delete),
        r is Create <==> !marked && !refused && operation is Update,
)]
pub(super) fn after_gone(
    operation: Operation,
    recorded: &str,
    marked: bool,
    refused: bool,
    no_gone_lookup: bool,
) -> AfterGone {
    let deletes = matches!(operation, Operation::Delete);
    if deletes && (no_gone_lookup || refused) {
        AfterGone::Done
    } else if refused {
        AfterGone::Refused
    } else if marked {
        AfterGone::LookUp(recorded.to_owned())
    } else {
        match operation {
            Operation::Update => AfterGone::Create,
            Operation::Delete => AfterGone::Done,
            Operation::Create | Operation::Disable => AfterGone::Missing,
        }
    }
}

/// Why a lookup says neither that no rule of ours is on the tenant nor which
/// one is. *E* is the error of a lookup that failed.
#[verus_verify]
#[derive(Debug)]
pub(crate) enum Unknown<E> {
    /// The ids other rules bind are not known to be whole.
    Bound,
    /// The lookup failed.
    Failed(E),
    /// [`Listing::Capped`].
    Capped {
        /// The rules read.
        read: usize,
    },
    /// [`Listing::Short`].
    Short {
        /// The rules read.
        read: usize,
        /// The rules the tenant reported.
        total: usize,
    },
    /// The listing still holds the recorded id answered not found.
    StillListed,
    /// Several rules carry the marker: their ids.
    Several(Vec<String>),
}

/// What a lookup by marker settles.
#[verus_verify]
#[derive(Debug)]
pub(crate) enum Settled<E> {
    /// No rule of ours is there: create it.
    Create,
    /// The one rule that carries the marker, by its id: apply the request to
    /// it.
    Adopt(String),
    /// No rule of ours is there any more: the delete is done.
    Done,
    /// No rule of ours is there: a disable or a delete has nothing to act on.
    Missing,
    /// Nothing is written.
    Unknown(Unknown<E>),
}

/// What the lookup by marker *found* settles for a request for *operation*.
///
/// *stale* is the recorded id the tenant answered not found, `None` for a
/// rule with no recorded id; *bound* the ids bound to other rules, and
/// *bound_known* whether they are all of them. A listed id counts trimmed, and
/// a blank one is not an id.
#[verus_spec(r =>
    ensures
        // Nothing of ours is there: the only way to a create.
        r is Create <==> none_there(bound_known, bound@, stale, found) && if stale is Some {
            operation is Update
        } else {
            operation is Create
        },
        r is Done <==> none_there(bound_known, bound@, stale, found) && stale is Some
            && operation is Delete,
        r is Create || r is Done || r is Missing <==> none_there(bound_known, bound@, stale, found),
        // One rule is ours: that one, never a pick.
        r matches Settled::Adopt(id) ==> one_there(bound_known, bound@, stale, found, id@),
        forall|id: Seq<char>| #[trigger] one_there(bound_known, bound@, stale, found, id)
            ==> r is Adopt,
        // Several: every one of them named, once, and nothing else.
        r matches Settled::Unknown(Unknown::Several(ids)) ==> {
            &&& read_whole(bound_known, stale, found)
            &&& ids@.len() >= 2
            &&& texts(ids@).no_duplicates()
            &&& forall|id: Seq<char>| #[trigger] texts(ids@).contains(id) <==> candidate(
                marked(found),
                bound@,
                id,
            )
        },
        // Why nothing is known, as the lookup said it.
        r matches Settled::Unknown(Unknown::Bound) <==> !bound_known,
        r matches Settled::Unknown(Unknown::Failed(_)) <==> bound_known && found is Err,
        r matches Settled::Unknown(Unknown::Failed(error)) ==> found == Err::<Listing, E>(error),
        r matches Settled::Unknown(Unknown::Capped { read }) ==> found == Ok::<Listing, E>(
            Listing::Capped { read },
        ),
        r matches Settled::Unknown(Unknown::Short { read, total }) ==> found == Ok::<Listing, E>(
            Listing::Short { read, total },
        ),
        r matches Settled::Unknown(Unknown::StillListed) <==> bound_known && still_there(
            stale,
            found,
        ),
)]
pub(super) fn settle<E>(
    operation: Operation,
    stale: Option<&str>,
    bound_known: bool,
    bound: &[String],
    found: Result<Listing, E>,
) -> Settled<E> {
    if !bound_known {
        return Settled::Unknown(Unknown::Bound);
    }
    let listed = match found {
        Ok(Listing::Complete(listed)) => listed,
        Ok(Listing::StillListed) => return Settled::Unknown(Unknown::StillListed),
        Ok(Listing::Capped { read }) => return Settled::Unknown(Unknown::Capped { read }),
        Ok(Listing::Short { read, total }) => {
            return Settled::Unknown(Unknown::Short { read, total });
        }
        Err(error) => return Settled::Unknown(Unknown::Failed(error)),
    };
    let still = match stale {
        Some(id) => names(&listed, id),
        None => false,
    };
    if still {
        return Settled::Unknown(Unknown::StillListed);
    }
    let mut ids = candidates(&listed, bound);
    proof! {
        lemma_counts(listed@, bound@, texts(ids@));
        assert(texts(ids@).len() == ids@.len());
        assert(marked(found) == listed@);
    }
    if ids.len() > 1 {
        return Settled::Unknown(Unknown::Several(ids));
    }
    match ids.pop() {
        Some(id) => Settled::Adopt(id),
        None => match (operation, stale) {
            (Operation::Create, None) | (Operation::Update, Some(_)) => Settled::Create,
            (Operation::Delete, Some(_)) => Settled::Done,
            _ => Settled::Missing,
        },
    }
}

/// Whether *listed* holds *id*, a listed id read trimmed.
#[verus_spec(r => ensures r == listed_as(listed@, id@))]
fn names(listed: &[String], id: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= listed@.len(),
            forall|k: int| 0 <= k < i ==> trimmed(#[trigger] listed@[k]@) != id@,
        decreases listed@.len() - i,
    ))]
    while i < listed.len() {
        if listed[i].as_str().trim() == id {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether *id* is one of *ids*, compared exactly.
#[verus_spec(r => ensures r == texts(ids@).contains(id@))]
fn holds(ids: &[String], id: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ids@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] ids@[k]@ != id@,
        decreases ids@.len() - i,
    ))]
    while i < ids.len() {
        if ids[i].as_str() == id {
            proof! { assert(texts(ids@)[i as int] == id@); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < texts(ids@).len() implies texts(ids@)[k] != id@ by {
            assert(texts(ids@)[k] == ids@[k]@);
        }
    }
    false
}

/// The ids of *listed* this rule may be under, trimmed, in listing order,
/// each once: not blank, and not one of *bound*, another rule's.
#[verus_spec(r =>
    ensures
        texts(r@).no_duplicates(),
        forall|id: Seq<char>| #[trigger] texts(r@).contains(id) <==> candidate(
            listed@,
            bound@,
            id,
        ),
)]
fn candidates(listed: &[String], bound: &[String]) -> Vec<String> {
    let mut ids: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= listed@.len(),
            texts(ids@).no_duplicates(),
            forall|id: Seq<char>| #[trigger] texts(ids@).contains(id) <==> candidate(
                listed@.take(i as int),
                bound@,
                id,
            ),
        decreases listed@.len() - i,
    ))]
    while i < listed.len() {
        let id = listed[i].as_str().trim();
        proof_decl! {
            let ghost before = ids@;
        }
        if !id.is_empty() && !holds(bound, id) && !holds(&ids, id) {
            ids.push(id.to_owned());
            proof! {
                assert(texts(ids@) =~= texts(before).push(id@));
            }
        }
        proof! {
            lemma_candidate_step(listed@, bound@, i as int, texts(before), texts(ids@));
        }
        i += 1;
    }
    proof! {
        assert(listed@.take(i as int) =~= listed@);
    }
    ids
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The texts of `ids`.
pub(crate) open(crate) spec fn texts(ids: Seq<String>) -> Seq<Seq<char>> {
    ids.map_values(|id: String| id@)
}

/// The ids a whole listing holds under the marker, none otherwise.
pub(crate) open(crate) spec fn marked<E>(found: Result<Listing, E>) -> Seq<String> {
    match found {
        Ok(Listing::Complete(listed)) => listed@,
        _ => Seq::empty(),
    }
}

/// Whether `listed` holds `id`, a listed id read trimmed.
pub(crate) open(crate) spec fn listed_as(listed: Seq<String>, id: Seq<char>) -> bool {
    exists|k: int| 0 <= k < listed.len() && trimmed(#[trigger] listed[k]@) == id
}

/// Whether this rule may be the one under `id`: a listed rule with its marker
/// has that id, it is not blank, and no other rule is bound to it.
pub(crate) open(crate) spec fn candidate(
    listed: Seq<String>,
    bound: Seq<String>,
    id: Seq<char>,
) -> bool {
    id.len() > 0 && listed_as(listed, id) && !texts(bound).contains(id)
}

/// Whether the tenant still lists the recorded id it answered not found: the
/// lookup says so, or a whole listing holds it.
pub(crate) open(crate) spec fn still_there<E>(
    stale: Option<&str>,
    found: Result<Listing, E>,
) -> bool {
    match found {
        Ok(Listing::StillListed) => true,
        Ok(Listing::Complete(listed)) => stale is Some && listed_as(listed@, stale->Some_0@),
        _ => false,
    }
}

/// Whether the lookup tells which rules are ours: no error, every rule of the
/// tenant read, every id bound elsewhere known, and the recorded id, if one
/// was answered not found, not among them.
pub(crate) open(crate) spec fn read_whole<E>(
    bound_known: bool,
    stale: Option<&str>,
    found: Result<Listing, E>,
) -> bool {
    bound_known && found is Ok && found->Ok_0 is Complete && !still_there(stale, found)
}

/// Whether the lookup shows that no rule of ours is on the tenant.
pub(crate) open(crate) spec fn none_there<E>(
    bound_known: bool,
    bound: Seq<String>,
    stale: Option<&str>,
    found: Result<Listing, E>,
) -> bool {
    read_whole(bound_known, stale, found) && forall|id: Seq<char>|
        !#[trigger] candidate(marked(found), bound, id)
}

/// Whether the lookup shows that the rule under `id`, and no other, is ours.
pub(crate) open(crate) spec fn one_there<E>(
    bound_known: bool,
    bound: Seq<String>,
    stale: Option<&str>,
    found: Result<Listing, E>,
    id: Seq<char>,
) -> bool {
    read_whole(bound_known, stale, found) && candidate(marked(found), bound, id) && forall|
        other: Seq<char>,
    | #[trigger]
        candidate(marked(found), bound, other) ==> other == id
}

/// One more listed id: a candidate is one of the ids before it, or it.
proof fn lemma_candidate_step(
    listed: Seq<String>,
    bound: Seq<String>,
    i: int,
    before: Seq<Seq<char>>,
    after: Seq<Seq<char>>,
)
    requires
        0 <= i < listed.len(),
        before.no_duplicates(),
        forall|id: Seq<char>| #[trigger]
            before.contains(id) <==> candidate(listed.take(i), bound, id),
        ({
            let id = trimmed(listed[i]@);
            if id.len() > 0 && !texts(bound).contains(id) && !before.contains(id) {
                after == before.push(id)
            } else {
                after == before
            }
        }),
    ensures
        after.no_duplicates(),
        forall|id: Seq<char>| #[trigger]
            after.contains(id) <==> candidate(listed.take(i + 1), bound, id),
{
    let new = trimmed(listed[i]@);
    assert forall|id: Seq<char>| #[trigger]
        after.contains(id) <==> candidate(listed.take(i + 1), bound, id) by {
        assert(before.contains(id) <==> candidate(listed.take(i), bound, id));
        assert(listed.take(i + 1)[i] == listed[i]);
        assert(listed_as(listed.take(i + 1), id) <==> listed_as(listed.take(i), id) || id == new)
            by {
            if listed_as(listed.take(i), id) {
                let k = choose|k: int| 0 <= k < i && trimmed(#[trigger] listed.take(i)[k]@) == id;
                assert(listed.take(i + 1)[k] == listed.take(i)[k]);
            }
            if listed_as(listed.take(i + 1), id) {
                let k = choose|k: int|
                    0 <= k < i + 1 && trimmed(#[trigger] listed.take(i + 1)[k]@) == id;
                if k < i {
                    assert(listed.take(i)[k] == listed.take(i + 1)[k]);
                }
            }
        }
        if after != before {
            assert(after.contains(id) <==> before.contains(id) || id == new) by {
                if before.contains(id) {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == id;
                    assert(after[k] == id);
                }
                assert(after[before.len() as int] == new);
            }
        }
    }
}

/// What the number of candidates says: none, the one, or more than one.
proof fn lemma_counts(listed: Seq<String>, bound: Seq<String>, ids: Seq<Seq<char>>)
    requires
        ids.no_duplicates(),
        forall|id: Seq<char>| #[trigger] ids.contains(id) <==> candidate(listed, bound, id),
    ensures
        ids.len() == 0 <==> forall|id: Seq<char>| !#[trigger] candidate(listed, bound, id),
        ids.len() == 1 ==> candidate(listed, bound, ids[0]) && forall|id: Seq<char>| #[trigger]
            candidate(listed, bound, id) ==> id == ids[0],
        ids.len() > 1 ==> candidate(listed, bound, ids[0]) && candidate(listed, bound, ids[1])
            && ids[0] != ids[1],
{
    if ids.len() > 0 {
        assert(ids.contains(ids[0]));
    }
    if ids.len() > 1 {
        assert(ids.contains(ids[1]));
    }
    assert forall|id: Seq<char>| #[trigger] candidate(listed, bound, id) implies ids.len() > 0 && (
    ids.len() == 1 ==> id == ids[0]) by {
        assert(ids.contains(id));
    }
}

/// The id `done` gives the rule.
pub open(crate) spec fn id_of(done: DeployOutcome) -> Option<Seq<char>> {
    match done.remote_id {
        Some(id) => Some(id@),
        None => None,
    }
}

/// `done` says that the rule was left as it is, and deployment state too.
pub(crate) open(crate) spec fn left(done: DeployOutcome) -> bool {
    done.id_change == Some(IdChange::Keep)
}

} // verus!

/// What the lookup by marker found for *request*: the id of the rule to apply
/// it to, `None` when it is to be created, or the rule's failure.
///
/// *found* is the lookup's answer ([`Listing`]). An id listed twice (a
/// listing that pages over a moving set) counts once; a blank one is not an
/// id; one in [`DeployRequest::bound_elsewhere`] is not a candidate.
///
/// # Errors
///
/// `codes.lookup_failed` when the lookup failed for the rule, or read only
/// part of the tenant; a tenant's failure and an interrupt as they are;
/// `codes.duplicated` when several rules carry the marker (its `ids` field
/// lists them, comma-separated); [`MISSING`] for a disable or a delete that
/// found none.
pub fn resolve(
    codes: &Codes,
    request: &DeployRequest,
    found: Result<Listing, DeployError>,
) -> Result<Option<String>, DeployError> {
    match settled(request, None, found) {
        Settled::Create => Ok(None),
        Settled::Adopt(id) => Ok(Some(id)),
        Settled::Done | Settled::Missing => Err(missing(codes, request, None)),
        Settled::Unknown(why) => Err(unknown(codes, request, None, why)),
    }
}

/// [`settle`] on *request*, *stale* its recorded id once the tenant answered
/// it not found.
fn settled(
    request: &DeployRequest,
    stale: Option<&str>,
    found: Result<Listing, DeployError>,
) -> Settled<DeployError> {
    settle(
        request.operation,
        stale,
        request.bound_unknown.is_none(),
        &request.bound_elsewhere,
        found,
    )
}

/// [`settle`] on a create the tenant did not confirm: *marked* are the ids a
/// listing begun after it failed, and read whole, holds under its marker.
pub(crate) fn settle_unconfirmed(marked: Vec<String>) -> Settled<std::convert::Infallible> {
    let found = Ok(Listing::Complete(marked));
    settle(Operation::Create, None, true, &[], found)
}

/// The rule's UUID, its marker: the request's own for a lookup, else the
/// one `opentide deploy` gave it ([`DeployRequest::uuid`]).
fn uuid(request: &DeployRequest) -> &str {
    if request.adopt {
        &request.rule_id
    } else {
        request.uuid.as_deref().unwrap_or(&request.rule_id)
    }
}

/// The failure of a lookup that says neither that no rule carries the marker
/// nor which one does, for *why*. *stale* is the recorded id the tenant
/// answered not found.
fn unknown(
    codes: &Codes,
    request: &DeployRequest,
    stale: Option<&str>,
    why: Unknown<DeployError>,
) -> DeployError {
    let uuid = uuid(request);
    match why {
        Unknown::Bound => DeployError::rule(lookup_failed(
            codes,
            format!(
                "the ids other rules bind on this tenant are not known ({}), so a {} rule \
                 carrying the opentide marker of rule {uuid} could be another rule's. Nothing \
                 was written.",
                request.bound_unknown.as_deref().unwrap_or_default(),
                codes.product
            ),
        )),
        Unknown::StillListed => still_listed(codes, uuid, stale),
        Unknown::Capped { read } => DeployError::rule(
            lookup_failed(
                codes,
                format!(
                    "the {} listing stopped at its page cap after {read} rules, with more to \
                     read, so whether a rule there carries the opentide marker of rule {uuid} is \
                     not known. Nothing was written.",
                    codes.product
                ),
            )
            .with_field("read", read.to_string()),
        ),
        Unknown::Short { read, total } => DeployError::rule(
            lookup_failed(
                codes,
                format!(
                    "the {} listing ended after {read} of the {total} rules the tenant reported, \
                     so whether a rule there carries the opentide marker of rule {uuid} is not \
                     known. Nothing was written.",
                    codes.product
                ),
            )
            .with_field("read", read.to_string())
            .with_field("total", total.to_string()),
        ),
        Unknown::Failed(error) if error.scope != DeployScope::Rule || error.is_interrupted() => {
            error
        }
        Unknown::Failed(mut error) => {
            let failure = std::mem::replace(
                &mut error.failure,
                DeployFailure::new(codes.lookup_failed, String::new()),
            );
            error.failure.message = format!(
                "the lookup of rule {uuid} by its opentide marker failed, so nothing was \
                 written: {}",
                failure.message
            );
            error.failure.status = failure.status;
            error.failure.fields = failure.fields;
            error
        }
        Unknown::Several(ids) => DeployError::rule(
            DeployFailure::new(
                codes.duplicated,
                format!(
                    "{} {} rules on this tenant carry the opentide marker of rule {uuid}: {}. \
                     Nothing was written. Delete all but one of them, or all of them, and \
                     deploy again.",
                    ids.len(),
                    codes.product,
                    ids.join(", ")
                ),
            )
            .with_field("ids", ids.join(",")),
        ),
    }
}

/// The failure of the rule *uuid* whose recorded rule *stale* the tenant
/// answered not found and lists all the same: were it read as gone, the rule
/// would be created or adopted a second time beside it.
fn still_listed(codes: &Codes, uuid: &str, stale: Option<&str>) -> DeployError {
    let id = stale.unwrap_or_default();
    let product = codes.product;
    DeployError::rule(
        lookup_failed(
            codes,
            format!(
                "the tenant answered not found for {product} rule {id}, the one recorded for rule \
                 {uuid}, but still lists it, so it is not known to be gone. Nothing more was \
                 written and the recorded id is kept: check that the tenant's credentials and \
                 scope can change that rule, then deploy again."
            ),
        )
        .with_field("rule_id", id),
    )
}

/// Whether [`deploy`] looks *request* up once the rule *id* answered
/// [`Sent::Gone`]: *id* is its recorded one, and it names its marker. The
/// lookup then says whether the rule is gone, so a connector does not take
/// *id* out of the run's listing before it.
#[must_use]
pub fn looks_up_gone(request: &DeployRequest, id: &str) -> bool {
    !request.adopt && request.rule_id == id && matches!(gone_step(request), AfterGone::LookUp(_))
}

/// [`after_gone`] on *request*.
fn gone_step(request: &DeployRequest) -> AfterGone {
    after_gone(
        request.operation,
        &request.rule_id,
        request.uuid.is_some(),
        request.recreate_refusal.is_some(),
        request.no_gone_lookup,
    )
}

/// The failure `codes.lookup_failed`, saying *message*.
fn lookup_failed(codes: &Codes, message: String) -> DeployFailure {
    DeployFailure::new(codes.lookup_failed, message)
}

/// [`MISSING`] for *request*, a disable or a delete that found nothing:
/// with no id recorded, or with *stale*, the recorded id the tenant answered
/// gone (row 3b; only a disable: a delete of it is done). A request that
/// names no marker was not looked up, and the message says so rather than
/// that no rule carries it.
fn missing(codes: &Codes, request: &DeployRequest, stale: Option<&str>) -> DeployError {
    let verb = if request.operation == Operation::Delete {
        "delete"
    } else {
        "disable"
    };
    let recorded = match stale {
        Some(id) => format!(
            "its recorded {} rule {id} is gone from this tenant",
            codes.product
        ),
        None => format!("it has no {} id recorded for this tenant", codes.product),
    };
    let found = if request.adopt || request.uuid.is_some() {
        "no rule there carries its opentide marker"
    } else {
        "the request names no opentide marker to look one up by"
    };
    DeployError::rule(DeployFailure::new(
        MISSING,
        format!(
            "rule {}: {recorded}, and {found}, so there is nothing to {verb}. If a remote copy \
             exists without the marker, it must be removed by hand.",
            uuid(request),
        ),
    ))
}

/// *done*, the outcome of a request applied to the rule adopted under *id*,
/// as an adoption reports it: the id recorded as a create's (unless the rule
/// was deleted, which forgets it, or the connector recorded another), and
/// `codes.adopted` first among its events with the id as `rule_id`.
///
/// A create applied to a rule found is an update, whatever the connector
/// answers: the row never says a rule was created that was there (#4838).
#[must_use]
#[verus_spec(r =>
    ensures
        id_of(r) == id_of(done) || id_of(r) == Some(id@),
        !(crate::connector::operation_of(r) is Create),
)]
pub fn adopted(codes: &Codes, id: &str, mut done: DeployOutcome) -> DeployOutcome {
    if let Operation::Create = done.operation {
        done.operation = Operation::Update;
    }
    let silent = matches!(done.id_change, None | Some(IdChange::Keep));
    if !matches!(done.operation, Operation::Delete) && silent {
        // A connector's `Keep` (the id it was given still names the rule), or
        // no word at all, is the id to record: whatever state holds for the
        // rule (nothing, or a stale id) is replaced by it.
        done.id_change = Some(IdChange::Record(id.to_owned()));
        done.remote_id = Some(id.to_owned());
    }
    let mut events = Vec::new();
    events.push(adopted_event(codes, id));
    events.append(&mut done.events);
    done.events = events;
    done
}

/// The event that says the rule *id* was adopted.
#[verus_verify(external_body)]
fn adopted_event(codes: &Codes, id: &str) -> DeployEvent {
    DeployEvent::new(codes.adopted).with_field("rule_id", id)
}

/// *done* after *gone*, the answer for the rule the request named: *gone*'s
/// warnings and events first, but for its [`RULE_GONE`], which says nothing
/// was deleted: *done* acted on another rule in its place.
#[verus_spec(r =>
    ensures
        r.warnings@ == gone.warnings@ + done.warnings@,
        r.remote_id == done.remote_id,
        r.id_change == done.id_change,
        r.operation == done.operation,
)]
pub(super) fn after(gone: DeployOutcome, mut done: DeployOutcome) -> DeployOutcome {
    let mut warnings = gone.warnings;
    warnings.append(&mut done.warnings);
    done.warnings = warnings;
    let mut events = but_gone(gone.events);
    events.append(&mut done.events);
    done.events = events;
    done
}

/// *events* but its [`RULE_GONE`].
// unproved(pending #5318)
#[verus_verify(external_body)]
fn but_gone(mut events: Vec<DeployEvent>) -> Vec<DeployEvent> {
    events.retain(|event| event.name != RULE_GONE);
    events
}

/// *request* applied as an adoption says (see the module): `find` is the
/// platform's lookup by marker, called at most once, and only when the
/// request has no recorded id or its recorded rule answered not found, whose
/// id it is then given: it answers [`Listing::StillListed`] when a listing
/// begun after that answer holds the id; `apply` sends the
/// request to a [`Target`], at most twice (the recorded id, then the rule the
/// lookup decided). A delete is sent only with the permit of the request's
/// clearance; without one the rule is kept on *tenant*, nothing sent.
///
/// # Errors
///
/// What [`resolve`] fails with, and `apply`'s own error. A failure of `apply`
/// on an adopted rule keeps the adoption event on its partial outcome, so
/// the log says which rule it was. A rule listed as carrying the marker that
/// the tenant then answers not found fails `codes.lookup_failed`.
// unproved(pending #5277)
pub async fn deploy<Find, Found, Apply, Applied>(
    codes: &Codes,
    (tenant, request): (&str, &DeployRequest),
    find: Find,
    mut apply: Apply,
) -> Result<DeployOutcome, DeployError>
where
    Find: FnOnce(Option<String>) -> Found,
    Found: Future<Output = Result<Listing, DeployError>>,
    Apply: FnMut(Target) -> Applied,
    Applied: Future<Output = Result<Sent, DeployError>>,
{
    let ask = Ask::of(request);
    let rule = Rule {
        codes,
        tenant,
        request,
        ask: &ask,
    };
    let mut find = Some(find);
    let mut step = rule.start();
    loop {
        step = match step {
            Step::LookUp(looking) => {
                // At most one step of a deploy is a lookup (`steps`).
                let Some(find) = find.take() else {
                    return Err(nothing_there(rule, None));
                };
                let found = find(looking.gone().map(str::to_owned)).await;
                looking.found(found)
            }
            Step::Send(target, sending) => sending.answered(apply(target).await),
            Step::End(end) => return *end,
        };
    }
}

/// The code of a create its connector answered [`Sent::Gone`]: a rule gone
/// is no answer to a create, so the connector broke its contract.
pub const CREATE_GONE: &str = "deploy_create_answered_gone";

/// The failure of a create answered *gone*, which is no answer to one: the
/// outcome is kept as its partial, never read as a success.
#[verus_verify(external_body)]
pub(super) fn create_gone(gone: DeployOutcome) -> DeployError {
    DeployError::rule(DeployFailure::new(
        CREATE_GONE,
        "the connector answered a create with \"rule gone\", which only a request by \
         id can be: nothing is known to have been created. This is a bug in the \
         connector; deploy again, and report it if it persists.",
    ))
    .with_partial(gone)
}

/// The answer to a delete of the rule *id* that has no permit
/// ([`kept_delete`]): nothing is sent.
// unproved(pending #5318)
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Ok(done) ==> left(done))]
pub(super) fn kept(
    codes: &Codes,
    (tenant, request): (&str, &DeployRequest),
    id: &str,
    why: Refusal,
) -> Result<DeployOutcome, DeployError> {
    let what = format!("{} rule", codes.product);
    kept_delete(&what, id, (tenant, request.bound_unknown.as_deref()), why)
}

/// [`MISSING`]: nothing on the tenant is the rule's. After *gone*, the answer
/// for the recorded rule, the stale binding is forgotten through the partial.
// unproved(pending #5318)
#[verus_verify(external_body)]
pub(super) fn nothing_there(rule: Rule<'_>, gone: Option<DeployOutcome>) -> DeployError {
    let Rule { codes, request, .. } = rule;
    let Some(mut gone) = gone else {
        return missing(codes, request, None);
    };
    let error = missing(codes, request, Some(&request.rule_id));
    gone.remote_id = None;
    gone.warnings
        .push(DeployWarning::new(MISSING, error.failure.message.clone()));
    error.with_partial(gone)
}

/// [`unknown`] for *rule*, *stale* the recorded id answered not found.
#[verus_verify(external_body)]
pub(super) fn not_known(
    rule: Rule<'_>,
    stale: Option<&str>,
    why: Unknown<DeployError>,
) -> DeployError {
    unknown(rule.codes, rule.request, stale, why)
}

/// The failure of an update whose rule is *gone* and whose new id state cannot
/// record ([`DeployRequest::recreate_refusal`]).
// unproved(pending #5318)
#[verus_verify(external_body)]
pub(super) fn not_recreated(rule: Rule<'_>, gone: DeployOutcome) -> DeployError {
    let Rule { codes, request, .. } = rule;
    match request.recreate_refusal.clone() {
        Some(refusal) => DeployError::rule(refusal),
        // The step comes only from a request with a refusal.
        None => missing(codes, request, Some(&request.rule_id)),
    }
    .with_partial(gone)
}

/// The failure of a rule listed under *id* that the tenant answered not found
/// when it was sent there.
// unproved(pending #5318)
#[verus_verify(external_body)]
pub(super) fn adopted_gone(rule: Rule<'_>, id: String) -> DeployError {
    let Rule { codes, request, .. } = rule;
    DeployError::rule(
        lookup_failed(
            codes,
            format!(
                "the {} rule {id} carries the opentide marker of rule {}, but the tenant \
                 answered not found when it was sent there. Nothing was written; deploy \
                 again.",
                codes.product,
                uuid(request)
            ),
        )
        .with_field("rule_id", id),
    )
}

/// *error*, of a request sent to the rule adopted under *id*: its partial says
/// which rule it was.
// unproved(pending #5318)
#[verus_verify(external_body)]
pub(super) fn adopted_failed(rule: Rule<'_>, id: String, mut error: DeployError) -> DeployError {
    let Rule { codes, request, .. } = rule;
    let mut partial = error
        .partial
        .take()
        .map_or_else(|| DeployOutcome::new(None, request.operation), |p| *p);
    if partial.operation == Operation::Create {
        partial.operation = Operation::Update;
    }
    partial.events.insert(
        0,
        DeployEvent::new(codes.adopted).with_field("rule_id", &id),
    );
    // The rule found is the rule's, whatever failed after the lookup: its id
    // is recorded, and the next run updates it by id rather than looking it up
    // again.
    if partial.remote_id.is_none() && request.operation != Operation::Delete {
        partial.remote_id = Some(id);
    }
    error.with_partial(partial)
}

#[cfg(test)]
#[path = "adopt_tests.rs"]
mod tests;
