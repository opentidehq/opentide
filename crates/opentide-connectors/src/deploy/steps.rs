//! Verus: proved in #5276
//!
//! One rule's deploy on a platform that adopts by marker, step by step
//! ([`adopt`](super::adopt) says what each case is). [`Step`] is what to do
//! next: look the rule up, send the request to a [`Target`], or end. A
//! connector does it and hands the answer back; nothing else decides.
//!
//! It is a value rather than a function that takes the lookup and the send as
//! closures so that a connector can be proved: its own `async` loop calls its
//! own proved functions, and what each step rests on (`Grounds`) is theirs to
//! use. [`adopt::deploy`](super::adopt::deploy) drives the same steps with
//! closures, for the connectors that are not proved yet (#5277).
//!
//! Proved with Verus, for every request and every answer: each target sent has
//! its grounds (`grounded`). A create is what the caller asked for with no
//! lookup, or follows a lookup of the whole listing that holds no rule of ours
//! and not the recorded id answered not found, or replaces a rule answered not
//! found that names no marker to look for. A rule is written by the recorded
//! id, or as the only one the listing holds under the marker. A delete has the
//! permit of the request's clearance for that very id. A deploy ends after at
//! most one lookup and two sends, and nothing follows a create or an adoption
//! (`left`). What the texts say, and how outcomes are joined, is held by
//! `adopt_tests.rs`. A normal build erases the specs and proofs.

#[cfg(verus_keep_ghost)]
use opentide_workspace::state::delete::may_delete;
use opentide_workspace::state::delete::{Clearance, Identity, Refusal};
use vstd::prelude::*;

use super::adopt::{
    self, AfterGone, Codes, First, Listing, Sent, Settled, Target, after_gone, first, settle,
};
#[cfg(verus_keep_ghost)]
use super::adopt::{candidate, id_of, left, listed_as};
#[cfg(verus_keep_ghost)]
use super::outcome::IdChange;
use crate::connector::{DeployError, DeployOutcome, DeployRequest, Operation};

/// What a request says that its deploy is decided on: the fields of a
/// [`DeployRequest`], each as it is.
#[verus_verify]
#[derive(Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is a fact of the request, under the name it has there"
)]
pub(crate) struct Ask<'r> {
    /// [`DeployRequest::operation`].
    pub(crate) operation: Operation,
    /// [`DeployRequest::adopt`].
    pub(crate) adopt: bool,
    /// [`DeployRequest::rule_id`].
    pub(crate) rule_id: &'r str,
    /// [`DeployRequest::uuid`].
    pub(crate) uuid: Option<&'r str>,
    /// [`DeployRequest::body`].
    pub(crate) body: &'r [u8],
    /// [`DeployRequest::bound_elsewhere`].
    pub(crate) bound: &'r [String],
    /// Whether `bound` is known to be whole: no [`DeployRequest::bound_unknown`].
    pub(crate) bound_known: bool,
    /// Whether there is a [`DeployRequest::recreate_refusal`].
    pub(crate) refused: bool,
    /// [`DeployRequest::no_gone_lookup`].
    pub(crate) no_gone_lookup: bool,
    /// What its deletes are decided on.
    pub(crate) clearance: Clearance,
}

impl<'r> Ask<'r> {
    /// What *request* asks.
    pub(crate) fn of(request: &'r DeployRequest) -> Self {
        Self {
            operation: request.operation,
            adopt: request.adopt,
            rule_id: &request.rule_id,
            uuid: request.uuid.as_deref(),
            body: &request.body,
            bound: &request.bound_elsewhere,
            bound_known: request.bound_unknown.is_none(),
            refused: request.recreate_refusal.is_some(),
            no_gone_lookup: request.no_gone_lookup,
            clearance: request.cleared(),
        }
    }
}

/// The rule being deployed: what its messages name, and what it asks.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Rule<'r> {
    /// The platform's codes.
    pub(crate) codes: &'r Codes,
    /// The tenant.
    pub(crate) tenant: &'r str,
    /// The request, for its messages alone.
    pub(crate) request: &'r DeployRequest,
    /// The request, for every decision.
    pub(crate) ask: &'r Ask<'r>,
}

/// What to do next.
#[verus_verify]
pub(crate) enum Step<'r> {
    /// Look the rule up by its marker, then [`Looking::found`].
    LookUp(Looking<'r>),
    /// Send the request to the target, then [`Sending::answered`].
    Send(Target, Sending<'r>),
    /// The deploy is over.
    End(Box<Result<DeployOutcome, DeployError>>),
}

/// A deploy that waits for its lookup.
#[verus_verify]
pub(crate) struct Looking<'r> {
    rule: Rule<'r>,
    /// The recorded id the tenant answered not found, and that answer.
    gone: Option<(String, DeployOutcome)>,
}

/// What a deploy sent.
#[verus_verify]
#[derive(Debug)]
enum What {
    /// A create.
    Create,
    /// The request, to its recorded id.
    Recorded,
    /// The request, to the rule found under this id.
    Adopted(String),
}

/// A deploy that waits for the answer to what it sent.
#[verus_verify]
pub(crate) struct Sending<'r> {
    rule: Rule<'r>,
    what: What,
    /// The answer that the recorded rule is gone, when there was one.
    gone: Option<DeployOutcome>,
    /// What the target rests on.
    #[cfg(verus_keep_ghost_body)]
    grounds: Ghost<Grounds>,
}

/// The rule *id*, known to be the request's by *identity*: to delete, with
/// the permit of *clearance*, when *operation* deletes, else to write.
///
/// # Errors
///
/// Why the rule may not be deleted.
#[verus_spec(r =>
    ensures
        r matches Ok(target) ==> addresses(operation, *clearance, target, id@, identity),
        r is Err <==> operation is Delete && !may_delete(*clearance, id@, identity),
)]
pub(super) fn address(
    operation: Operation,
    clearance: &Clearance,
    id: &str,
    identity: Identity,
) -> Result<Target, Refusal> {
    if let Operation::Delete = operation {
        match clearance.permit(id, identity) {
            Ok(permit) => Ok(Target::Delete(permit)),
            Err(why) => Err(why),
        }
    } else {
        Ok(Target::Existing(id.to_owned()))
    }
}

/// *done* after *gone*, the answer for the recorded rule, if there was one.
#[verus_spec(r =>
    ensures
        r.warnings@ == match gone {
            Some(gone) => gone.warnings@ + done.warnings@,
            None => done.warnings@,
        },
        r.remote_id == done.remote_id,
        r.id_change == done.id_change,
        r.operation == done.operation,
        r.released == done.released,
)]
fn joined(gone: Option<DeployOutcome>, done: DeployOutcome) -> DeployOutcome {
    match gone {
        Some(gone) => adopt::after(gone, done),
        None => done,
    }
}

#[verus_verify]
impl<'r> Rule<'r> {
    /// The answer to a delete of *id* refused for *why*.
    #[verus_spec(r => ensures r matches Ok(done) ==> left(done))]
    fn kept(self, id: &str, why: Refusal) -> Result<DeployOutcome, DeployError> {
        adopt::kept(self.codes, (self.tenant, self.request), id, why)
    }

    /// The first step.
    #[verus_spec(r =>
        ensures
            r.sound(*self.ask),
            r matches Step::End(end) ==> self.ask.operation is Delete && !may_delete(
                self.ask.clearance,
                self.ask.rule_id@,
                Identity::Recorded,
            ) && !self.ask.adopt && (*end matches Ok(done) ==> left(done)),
            r matches Step::LookUp(looking) ==> looking.stale() is None && looking.said() is None
                && self.ask.adopt,
            r matches Step::Send(_, sending) ==> sending.grounds() is Asked || sending.grounds()
                is Recorded,
    )]
    pub(crate) fn start(self) -> Step<'r> {
        match first(self.ask.operation, self.ask.adopt) {
            First::LookUp => Step::LookUp(Looking {
                rule: self,
                gone: None,
            }),
            First::Create => {
                proof_with! { grounds: Ghost(Grounds::Asked) }
                let sending = Sending {
                    rule: self,
                    what: What::Create,
                    gone: None,
                };
                Step::Send(Target::Create, sending)
            }
            First::Send => {
                let id = self.ask.rule_id;
                match address(
                    self.ask.operation,
                    &self.ask.clearance,
                    id,
                    Identity::Recorded,
                ) {
                    Ok(target) => {
                        proof_with! { grounds: Ghost(Grounds::Recorded) }
                        let sending = Sending {
                            rule: self,
                            what: What::Recorded,
                            gone: None,
                        };
                        Step::Send(target, sending)
                    }
                    Err(why) => Step::End(Box::new(self.kept(id, why))),
                }
            }
        }
    }
}

#[verus_verify]
impl<'r> Looking<'r> {
    /// The recorded id the tenant answered not found: the lookup has to say
    /// whether the rule is still there ([`Listing::StillListed`]). `None` for
    /// a rule with no recorded id.
    #[verus_spec(r =>
        ensures
            r is Some <==> self.stale() is Some,
            r matches Some(id) ==> self.stale() == Some(id@),
    )]
    pub(crate) fn gone(&self) -> Option<&str> {
        match &self.gone {
            Some((id, _)) => Some(id.as_str()),
            None => None,
        }
    }

    /// The next step, *found* being what the lookup read. Anything is sent
    /// only when it read the whole listing.
    #[verus_spec(r =>
        ensures
            r.sound(self.ask()),
            r.left() < 2,
            r matches Step::Send(_, sending) ==> found matches Ok(Listing::Complete(listed))
                && sending.grounds() matches Grounds::Looked { stale, listed: ids, .. } && stale
                == self.stale() && ids == listed@,
            // Done with nothing sent: a rule found that may not be deleted,
            // or one answered gone that the whole listing lacks.
            r matches Step::End(end) ==> (*end matches Ok(done) ==> {
                &&& self.ask().operation is Delete
                &&& found matches Ok(Listing::Complete(listed)) && {
                    ||| left(done) && exists|id: Seq<char>| #[trigger]
                        only_ours(self.ask(), self.stale(), listed@, id) && !may_delete(
                            self.ask().clearance,
                            id,
                            Identity::Proven,
                        )
                    ||| self.said() == Some(done)
                }
            }),
    )]
    #[expect(clippy::manual_map, reason = "Verus reasons about the `match`")]
    pub(crate) fn found(self, found: Result<Listing, DeployError>) -> Step<'r> {
        let ask = self.rule.ask;
        proof_decl! {
            let ghost ids = adopt::marked(found);
            let ghost before = self.stale();
        }
        let (stale, gone) = match self.gone {
            Some((id, gone)) => (Some(id), Some(gone)),
            None => (None, None),
        };
        let id = match &stale {
            Some(id) => Some(id.as_str()),
            None => None,
        };
        match settle(ask.operation, id, ask.bound_known, ask.bound, found) {
            Settled::Create => {
                proof_with! { grounds: Ghost(Grounds::Looked { stale: before, listed: ids, ours: None }) }
                let sending = Sending {
                    rule: self.rule,
                    what: What::Create,
                    gone,
                };
                Step::Send(Target::Create, sending)
            }
            Settled::Adopt(id) => {
                match address(ask.operation, &ask.clearance, id.as_str(), Identity::Proven) {
                    Ok(target) => {
                        proof_with! { grounds: Ghost(Grounds::Looked { stale: before, listed: ids, ours: Some(id@) }) }
                        let sending = Sending {
                            rule: self.rule,
                            what: What::Adopted(id),
                            gone,
                        };
                        Step::Send(target, sending)
                    }
                    Err(why) => {
                        proof! { assert(only_ours(*ask, before, ids, id@)); }
                        Step::End(Box::new(self.rule.kept(id.as_str(), why)))
                    }
                }
            }
            // A deletion whose rule is gone and found nowhere else is done:
            // the binding is forgotten.
            Settled::Done => match gone {
                Some(gone) => Step::End(Box::new(Ok(gone))),
                None => Step::End(Box::new(Err(adopt::nothing_there(self.rule, None)))),
            },
            Settled::Missing => Step::End(Box::new(Err(adopt::nothing_there(self.rule, gone)))),
            Settled::Unknown(why) => Step::End(Box::new(Err(adopt::not_known(self.rule, id, why)))),
        }
    }
}

#[verus_verify]
impl<'r> Sending<'r> {
    /// The next step, *answer* being what the connector answers for the
    /// target.
    #[verus_spec(r =>
        requires
            self.sound(),
        ensures
            r.sound(self.ask()),
            r.left() < self.left(),
            // Another step only once the recorded rule was answered gone.
            !(r is End) ==> self.grounds() is Recorded && answer matches Ok(Sent::Gone(_)),
            r matches Step::LookUp(looking) ==> (looking.stale() == Some(self.ask().rule_id@)
                && (answer matches Ok(Sent::Gone(gone)) && looking.said() == Some(gone))),
            r matches Step::Send(_, sending) ==> sending.grounds() is Unmarked,
            // What was taken is never told as a failure.
            answer matches Ok(Sent::Done(_)) ==> (r matches Step::End(end) && *end is Ok),
            r matches Step::End(end) ==> (*end matches Ok(done) ==> match answer {
                Ok(Sent::Done(sent)) => names(self.grounds(), sent, done),
                Ok(Sent::Gone(gone)) => self.grounds() is Recorded && self.ask().operation is Delete
                    && done == gone,
                Err(_) => false,
            }),
    )]
    pub(crate) fn answered(self, answer: Result<Sent, DeployError>) -> Step<'r> {
        let gone = match (self.what, answer) {
            (What::Create | What::Recorded, Err(error)) => return Step::End(Box::new(Err(error))),
            (What::Create, Ok(Sent::Gone(gone))) => {
                return Step::End(Box::new(Err(adopt::create_gone(gone))));
            }
            (What::Create, Ok(Sent::Done(done))) => {
                return Step::End(Box::new(Ok(joined(self.gone, done))));
            }
            (What::Adopted(id), Ok(Sent::Done(done))) => {
                let done = adopt::adopted(self.rule.codes, id.as_str(), done);
                return Step::End(Box::new(Ok(joined(self.gone, done))));
            }
            (What::Adopted(id), Ok(Sent::Gone(_))) => {
                return Step::End(Box::new(Err(adopt::adopted_gone(self.rule, id))));
            }
            (What::Adopted(id), Err(error)) => {
                return Step::End(Box::new(Err(adopt::adopted_failed(self.rule, id, error))));
            }
            (What::Recorded, Ok(Sent::Done(done))) => return Step::End(Box::new(Ok(done))),
            (What::Recorded, Ok(Sent::Gone(gone))) => gone,
        };
        // Row 3b (deployment-state 1.22): the recorded rule is gone, so the
        // rule has no binding.
        let ask = self.rule.ask;
        match after_gone(
            ask.operation,
            ask.rule_id,
            ask.uuid.is_some(),
            ask.refused,
            ask.no_gone_lookup,
        ) {
            AfterGone::LookUp(stale) => Step::LookUp(Looking {
                rule: self.rule,
                gone: Some((stale, gone)),
            }),
            // A request that names no marker (an SDK caller's, or a retirement
            // of a rule the workspace no longer has) is not looked up: no rule
            // can be found carrying it, so it is decided as one that none
            // carries. A gone rule is never an answer on its own: an update
            // creates the rule again, a disable is `MISSING`, and only a
            // delete is done.
            AfterGone::Create => {
                proof_with! { grounds: Ghost(Grounds::Unmarked) }
                let sending = Sending {
                    rule: self.rule,
                    what: What::Create,
                    gone: Some(gone),
                };
                Step::Send(Target::Create, sending)
            }
            AfterGone::Missing => {
                Step::End(Box::new(Err(adopt::nothing_there(self.rule, Some(gone)))))
            }
            // So is a delete that may not look an unbound rule up (deployment
            // 1.20), or whose rule state could not record again.
            AfterGone::Done => Step::End(Box::new(Ok(gone))),
            AfterGone::Refused => Step::End(Box::new(Err(adopt::not_recreated(self.rule, gone)))),
        }
    }
}

// The contract: what a step rests on. Ghost only, erased from a normal build.
verus! {

/// Why a request goes to its target.
#[cfg(verus_keep_ghost)]
pub(crate) ghost enum Grounds {
    /// The caller asked for a create, with no lookup.
    Asked,
    /// Deployment state records the rule's id.
    Recorded,
    /// The tenant's whole listing was read: `listed` are the ids under the
    /// rule's marker, `ours` the one that is the rule's. `stale` is the recorded
    /// id answered not found before.
    Looked { stale: Option<Seq<char>>, listed: Seq<String>, ours: Option<Seq<char>> },
    /// The recorded rule was answered not found, and the request names no
    /// marker to look for.
    Unmarked,
}

/// The lookup decides for `ask`: every id other rules bind is known, and the
/// recorded id answered not found is not listed.
pub(crate) open(crate) spec fn decides(
    ask: Ask<'_>,
    stale: Option<Seq<char>>,
    listed: Seq<String>,
) -> bool {
    ask.bound_known && (stale matches Some(id) ==> !listed_as(listed, id))
}

/// No rule of `ask`'s is on the tenant.
pub(crate) open(crate) spec fn nothing_ours(
    ask: Ask<'_>,
    stale: Option<Seq<char>>,
    listed: Seq<String>,
) -> bool {
    decides(ask, stale, listed) && forall|id: Seq<char>|
        !#[trigger] candidate(listed, ask.bound@, id)
}

/// The rule under `id`, and no other, is `ask`'s.
pub(crate) open(crate) spec fn only_ours(
    ask: Ask<'_>,
    stale: Option<Seq<char>>,
    listed: Seq<String>,
    id: Seq<char>,
) -> bool {
    decides(ask, stale, listed) && candidate(listed, ask.bound@, id) && forall|other: Seq<char>|
     #[trigger]
        candidate(listed, ask.bound@, other) ==> other == id
}

/// `target` is the rule `id`: to delete with a permit when `operation`
/// deletes, else to write.
pub(crate) open(crate) spec fn addresses(
    operation: Operation,
    clearance: Clearance,
    target: Target,
    id: Seq<char>,
    identity: Identity,
) -> bool {
    match target {
        Target::Create => false,
        Target::Existing(to) => !(operation is Delete) && to@ == id,
        Target::Delete(permit) => operation is Delete && permit@ == id && may_delete(
            clearance,
            id,
            identity,
        ),
    }
}

/// `done` says of the rule what the answer `sent` does. One that was found, and
/// that `sent` neither gives another id nor deletes, is recorded under the id
/// it was found under; a create of it was an update.
pub(crate) open(crate) spec fn names(
    grounds: Grounds,
    sent: DeployOutcome,
    done: DeployOutcome,
) -> bool {
    &&& done.released == sent.released
    &&& match grounds {
        Grounds::Looked { ours: Some(id), .. } => {
            &&& if sent.operation is Delete || sent.id_change is Some && !(
            sent.id_change->Some_0 is Keep) {
                done.id_change == sent.id_change && done.remote_id == sent.remote_id
            } else {
                &&& id_of(done) == Some(id)
                &&& done.id_change matches Some(IdChange::Record(recorded)) && recorded@ == id
            }
            &&& done.operation == if sent.operation is Create {
                Operation::Update
            } else {
                sent.operation
            }
        },
        _ => {
            &&& done.id_change == sent.id_change
            &&& done.remote_id == sent.remote_id
            &&& done.operation == sent.operation
        },
    }
}

/// `target` is right for `ask`, on `grounds`.
pub(crate) open(crate) spec fn grounded(ask: Ask<'_>, target: Target, grounds: Grounds) -> bool {
    match grounds {
        Grounds::Asked => target is Create && ask.operation is Create && !ask.adopt,
        Grounds::Unmarked => target is Create && ask.operation is Update && ask.uuid is None
            && !ask.refused,
        Grounds::Recorded => !ask.adopt && !(ask.operation is Create) && addresses(
            ask.operation,
            ask.clearance,
            target,
            ask.rule_id@,
            Identity::Recorded,
        ),
        Grounds::Looked { stale, listed, ours: None } => {
            &&& target is Create
            &&& nothing_ours(ask, stale, listed)
            &&& if stale is Some {
                ask.operation is Update
            } else {
                ask.operation is Create
            }
        },
        Grounds::Looked { stale, listed, ours: Some(id) } => {
            &&& only_ours(ask, stale, listed, id)
            &&& addresses(ask.operation, ask.clearance, target, id, Identity::Proven)
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), expect(clippy::elidable_lifetime_names, reason = "the contracts name it"))]
impl<'r> Step<'r> {
    /// The step is for `ask`, and what it sends has its grounds.
    pub(crate) open(crate) spec fn sound(&self, ask: Ask<'r>) -> bool {
        match *self {
            Step::LookUp(looking) => looking.ask() == ask,
            Step::Send(target, sending) => {
                &&& sending.ask() == ask
                &&& sending.sound()
                &&& grounded(ask, target, sending.grounds())
            },
            Step::End(_) => true,
        }
    }

    /// How many steps may still come.
    pub(crate) open(crate) spec fn left(&self) -> nat {
        match *self {
            Step::LookUp(_) => 2,
            Step::Send(_, sending) => sending.left(),
            Step::End(_) => 0,
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), expect(clippy::elidable_lifetime_names, reason = "the contracts name it"))]
impl<'r> Looking<'r> {
    /// What the request asks.
    pub(crate) closed spec fn ask(&self) -> Ask<'r> {
        *self.rule.ask
    }

    /// The recorded id the tenant answered not found.
    pub(crate) closed spec fn stale(&self) -> Option<Seq<char>> {
        match self.gone {
            Some((id, _)) => Some(id@),
            None => None,
        }
    }

    /// The answer that it is gone.
    pub(crate) closed spec fn said(&self) -> Option<DeployOutcome> {
        match self.gone {
            Some((_, gone)) => Some(gone),
            None => None,
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), expect(clippy::elidable_lifetime_names, reason = "the contracts name it"))]
impl<'r> Sending<'r> {
    /// What the request asks.
    pub(crate) closed spec fn ask(&self) -> Ask<'r> {
        *self.rule.ask
    }

    /// What its target rests on.
    pub(crate) closed spec fn grounds(&self) -> Grounds {
        self.grounds@
    }

    /// Only the recorded id has a step after it.
    pub(crate) closed spec fn sound(&self) -> bool {
        &&& self.what is Recorded <==> self.grounds@ is Recorded
        &&& self.what is Create ==> !(self.grounds@ matches Grounds::Looked { ours: Some(_), .. })
        &&& self.what matches What::Adopted(id) ==> self.grounds@ matches Grounds::Looked {
            ours: Some(ours),
            ..
        } && ours == id@
    }

    /// How many steps may still come.
    pub(crate) open(crate) spec fn left(&self) -> nat {
        if self.grounds() is Recorded {
            3
        } else {
            1
        }
    }
}

} // verus!
