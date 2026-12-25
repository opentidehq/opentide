//! The one decision that lets a rule be deleted from a tenant (#4756): what a
//! run knows of the rule there (a [`Clearance`]), and the [`DeletePermit`] a
//! connector has to hold to send a delete.
//!
//! A delete is not always asked for: a rename, a change of type or a moved
//! report deletes the old rule in the middle of an update, where no plan says
//! "delete". So the permit is an argument of the send itself, and only
//! [`Clearance::permit`] makes one. It is proved to refuse every rule that is,
//! or may be, production's to a run that does not write production's state,
//! whatever the delete is for, and to allow every other one: a copy that no
//! run may delete stays on the tenant for good.
//!
//! That the facts of a clearance are right is not proved here: one builder
//! reads them (`opentide_compile::delete_facts`), and tests hold it. Two
//! constructors make a clearance with none, [`Clearance::by_caller`] and
//! [`Clearance::decided_by_cleanup`]; a source test in `opentide-connectors`
//! holds who calls them.

use vstd::prelude::*;

/// What a delete is for.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The rule is to go: a `DELETION` status, a disable on a platform that
    /// deletes for it, `--prune`, or a definition that left its file.
    Asked,
    /// An update makes another rule in its place: a rename, a change of type,
    /// a rule created again, or a report the rule moved out of.
    Replaced,
    /// The change that made the copy closed (`opentide deploy retire-staging`).
    Cleanup,
}

/// Whether production deploys the rule to a tenant that no shard binds it on.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deploys {
    /// It does.
    Yes,
    /// It does not.
    No,
    /// The default branch, or the rule there, cannot be read.
    Unknown,
}

/// What production has of the rule on one tenant that accepts `RELEASE`: the
/// tenant itself, or another of the same backend.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    /// The id the shard binds there.
    pub bound: Option<String>,
    /// The rule that binding still replaces: production's run has not finished.
    pub replaces: Option<String>,
    /// Whether production deploys the rule there. Read when the shard binds
    /// none: its write-back may be lost, or on its way.
    pub deploys: Deploys,
}

/// How the rule on the tenant is known to be the one to delete.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Identity {
    /// The tenant's rule carries this rule's marker, has the address opentide
    /// derives for it, or was proved this rule's by the shard it was bound in.
    Proven,
    /// Deployment state names the id. The tenant was not asked.
    Recorded,
    /// Found by a name, which any rule could have.
    NameOnly,
    /// The vendor manages it.
    Managed,
    /// It carries another rule's marker, or is out of the tenant's scope.
    Foreign,
    /// It could not be read, or several rules could be the one.
    Unknown,
}

/// Why a delete is refused.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is not known to be this rule's, or is the vendor's.
    Unidentified,
    /// Another rule's deployment state binds it.
    OtherRule,
    /// A deployment state file that may bind it does not read.
    OthersUnread,
    /// It is production's, or may be.
    Production,
    /// Another change uses it too, and nothing takes its place.
    Shared,
}

/// What a run knows of a rule on one tenant, before it sends anything there.
/// It deletes nothing: [`Clearance::permit`] decides each id it is asked of.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clearance {
    /// What a delete would be for.
    pub reason: Reason,
    /// Whether the run writes production's state: a production run, or a local
    /// one.
    pub persists: bool,
    /// Every tenant of the backend that accepts `RELEASE`.
    pub production: Vec<Production>,
    /// The ids other rules bind there; `None` when that is not known.
    pub others: Option<Vec<String>>,
    /// The ids another change uses too: kept, unless the delete is one of a
    /// replacement ([`Reason::Replaced`]), whose new rule they all use then.
    pub shared: Vec<String>,
}

/// The right to delete one rule. Only a [`Clearance`] and
/// [`DeletePermit::of_created`] make one, and the send takes it for the id: the
/// id deleted is the one decided on. A copy is for the same id.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use = "a permit deletes nothing by itself"]
pub struct DeletePermit {
    id: String,
}

/// Whether *held* is *id*.
#[verus_spec(r => ensures r == (held matches Some(held) && held@ == id@))]
fn is(held: Option<&String>, id: &str) -> bool {
    match held {
        Some(held) => held.as_str() == id,
        None => false,
    }
}

/// Whether *list* has *id*.
#[verus_spec(r => ensures r == lists_id(list@, id@))]
fn holds(list: &[String], id: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= list@.len(),
            forall|i: int| 0 <= i < at ==> (#[trigger] list@[i])@ != id@,
        decreases list@.len() - at,
    ))]
    while at < list.len() {
        if list[at].as_str() == id {
            return true;
        }
        at += 1;
    }
    false
}

#[verus_verify]
impl Production {
    /// Whether *id* is production's on this tenant, or may be.
    #[verus_spec(r => ensures r == owns(*self, id@))]
    fn may_own(&self, id: &str) -> bool {
        match self.bound {
            Some(_) => is(self.bound.as_ref(), id) || is(self.replaces.as_ref(), id),
            None => !matches!(self.deploys, Deploys::No),
        }
    }
}

#[verus_verify]
impl Clearance {
    /// The same facts for a delete that is for *reason*: one request may
    /// remove a rule and replace another. One of a cleanup stays a cleanup's.
    #[verus_spec(r =>
        ensures
            r == (Clearance { reason: r.reason, ..self }),
            r.reason == (if self.reason is Cleanup { Reason::Cleanup } else { reason }),
    )]
    #[must_use]
    pub fn on_account_of(self, reason: Reason) -> Self {
        let reason = match self.reason {
            Reason::Cleanup => Reason::Cleanup,
            Reason::Asked | Reason::Replaced => reason,
        };
        Self {
            reason,
            persists: self.persists,
            production: self.production,
            others: self.others,
            shared: self.shared,
        }
    }

    /// The permit to delete the rule *id*, known by *identity* to be the one,
    /// or why it must stay.
    ///
    /// # Errors
    ///
    /// Why the rule must stay.
    #[verus_spec(r =>
        ensures
            r is Ok == may_delete(*self, id@, identity),
            r matches Ok(permit) ==> permit@ == id@,
            r matches Err(why) ==> refused(*self, id@, identity, why),
    )]
    pub fn permit(&self, id: &str, identity: Identity) -> Result<DeletePermit, Refusal> {
        let cleanup = matches!(self.reason, Reason::Cleanup);
        let known = match identity {
            Identity::Proven => true,
            // A cleanup deletes what a closed change left behind, with nobody
            // watching: a recorded id or a name is not enough.
            Identity::Recorded | Identity::NameOnly => !cleanup,
            Identity::Managed | Identity::Foreign | Identity::Unknown => false,
        };
        if !known {
            return Err(Refusal::Unidentified);
        }
        match &self.others {
            // Production deletes by the id its own state records: a file of
            // another rule that does not read is that rule's failure alone.
            None if !self.persists || cleanup => return Err(Refusal::OthersUnread),
            None => {}
            Some(others) if holds(others, id) => return Err(Refusal::OtherRule),
            Some(_) => {}
        }
        if !self.persists || cleanup {
            if self.may_be_productions(id) {
                return Err(Refusal::Production);
            }
            // A replacement is made for every change that uses the rule.
            if !matches!(self.reason, Reason::Replaced) && holds(&self.shared, id) {
                return Err(Refusal::Shared);
            }
        }
        Ok(DeletePermit { id: id.to_owned() })
    }

    /// [`permit`](Self::permit) for the rule the tenant holds under an id of
    /// its own, *id*, when deployment state knows it by *address*: a Carbon
    /// Black Cloud report, which state names by the id of its IOC. Both have
    /// to be free, and the permit is for *id*.
    ///
    /// # Errors
    ///
    /// Why the rule must stay.
    #[verus_spec(r =>
        ensures
            r is Ok == (may_delete(*self, address@, identity) && may_delete(*self, id@, identity)),
            r matches Ok(permit) ==> permit@ == id@,
            r matches Err(why) ==> refused(*self, address@, identity, why)
                || refused(*self, id@, identity, why),
    )]
    pub fn permit_addressed(
        &self,
        address: &str,
        id: &str,
        identity: Identity,
    ) -> Result<DeletePermit, Refusal> {
        match self.permit(address, identity) {
            Ok(_) => self.permit(id, identity),
            Err(why) => Err(why),
        }
    }

    /// The clearance of a request that comes with none: an SDK caller's
    /// `deploy(id, "delete")`, or a plugin's. There is no workspace to read
    /// production from, so the caller answers for what it asks, as before the
    /// permit existed: every rule goes but one that is not identified.
    #[verus_spec(r =>
        ensures
            forall|id: Seq<char>, identity: Identity| #[trigger]
                may_delete(r, id, identity) == identified(Reason::Asked, identity),
    )]
    pub fn by_caller() -> Self {
        Self {
            reason: Reason::Asked,
            persists: true,
            production: Vec::new(),
            others: Some(Vec::new()),
            shared: Vec::new(),
        }
    }

    /// The clearance of a closed change's copy whose facts
    /// `state::retire` has already decided (`Deployer::retire_staged`), so
    /// that only what the connector reads of the copy is left to decide: it
    /// goes when it is [`Identity::Proven`]. Temporary (#4756): it goes once
    /// `StagedDelete` carries the clearance that decision was made on.
    #[verus_spec(r =>
        ensures
            forall|id: Seq<char>, identity: Identity| #[trigger]
                may_delete(r, id, identity) == (identity is Proven),
    )]
    pub fn decided_by_cleanup() -> Self {
        Self {
            reason: Reason::Cleanup,
            persists: false,
            production: Vec::new(),
            others: Some(Vec::new()),
            shared: Vec::new(),
        }
    }

    /// Whether *id* is production's on any tenant of the backend, or may be.
    #[verus_spec(r => ensures r == productions(*self, id@))]
    pub fn may_be_productions(&self, id: &str) -> bool {
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= at <= self.production@.len(),
                forall|i: int| 0 <= i < at ==> !owns(#[trigger] self.production@[i], id@),
            decreases self.production@.len() - at,
        ))]
        while at < self.production.len() {
            if self.production[at].may_own(id) {
                return true;
            }
            at += 1;
        }
        false
    }
}

#[verus_verify]
impl DeletePermit {
    /// The permit to undo a create of this very run, *id* being what the
    /// tenant answered it: nothing else can hold the rule yet.
    #[verus_spec(r => ensures r@ == id@)]
    pub fn of_created(id: &str) -> Self {
        Self { id: id.to_owned() }
    }

    /// The rule it lets be deleted.
    #[verus_spec(r => ensures r@ == self@)]
    pub fn id(&self) -> &str {
        self.id.as_str()
    }

    /// The rule it lets be deleted, the permit spent.
    #[verus_spec(r => ensures r@ == self@)]
    pub fn spend(self) -> String {
        self.id
    }
}

verus! {

impl View for DeletePermit {
    type V = Seq<char>;

    closed spec fn view(&self) -> Seq<char> {
        self.id@
    }
}

/// *list* has *id*.
pub open spec fn lists_id(list: Seq<String>, id: Seq<char>) -> bool {
    exists|i: int| 0 <= i < list.len() && (#[trigger] list[i])@ == id
}

/// *id* is production's on this tenant, or may be: the shard names it, or
/// binds none while production deploys the rule there, or nobody can tell.
pub open spec fn owns(p: Production, id: Seq<char>) -> bool {
    match p.bound {
        Some(bound) => bound@ == id || (p.replaces matches Some(old) && old@ == id),
        None => !(p.deploys is No),
    }
}

/// *id* is production's on some tenant of the backend, or may be.
pub open spec fn productions(c: Clearance, id: Seq<char>) -> bool {
    exists|i: int| 0 <= i < c.production@.len() && owns(#[trigger] c.production@[i], id)
}

/// Deployment state and the tenant may name one rule by two ids: a permit for
/// the tenant's is never one for a rule that is production's by its address.
pub proof fn theorem_an_address_counts(
    c: Clearance,
    address: Seq<char>,
    id: Seq<char>,
    identity: Identity,
)
    requires
        !acts_for_production(c),
        productions(c, address),
    ensures
        !(may_delete(c, address, identity) && may_delete(c, id, identity)),
{
}

/// The rule is known to be the one to delete.
pub open spec fn identified(reason: Reason, identity: Identity) -> bool {
    identity is Proven || (!(reason is Cleanup) && (identity is Recorded || identity is NameOnly))
}

/// The run may do to production's rule what the default branch says.
pub open spec fn acts_for_production(c: Clearance) -> bool {
    c.persists && !(c.reason is Cleanup)
}

/// What `permit` lets go.
pub open spec fn may_delete(c: Clearance, id: Seq<char>, identity: Identity) -> bool {
    &&& identified(c.reason, identity)
    &&& c.others matches Some(others) ==> !lists_id(others@, id)
    &&& c.others is None ==> acts_for_production(c)
    &&& acts_for_production(c) || (!productions(c, id) && (c.reason is Replaced || !lists_id(
        c.shared@,
        id,
    )))
}

/// A refusal says what is so.
pub open spec fn refused(c: Clearance, id: Seq<char>, identity: Identity, why: Refusal) -> bool {
    match why {
        Refusal::Unidentified => !identified(c.reason, identity),
        Refusal::OthersUnread => c.others is None && !acts_for_production(c),
        Refusal::OtherRule => c.others matches Some(others) && lists_id(others@, id),
        Refusal::Production => !acts_for_production(c) && productions(c, id),
        Refusal::Shared => !acts_for_production(c) && !(c.reason is Replaced) && lists_id(
            c.shared@,
            id,
        ),
    }
}

/// The owner's rule: a run that does not act for production never deletes what
/// a shard of the backend names, whatever the delete is for and however sure
/// the rule's identity is.
pub proof fn theorem_never_productions(c: Clearance, id: Seq<char>, identity: Identity, at: int)
    requires
        !acts_for_production(c),
        0 <= at < c.production@.len(),
        c.production@[at].bound matches Some(bound) && bound@ == id
            || c.production@[at].bound is Some && (c.production@[at].replaces matches Some(old)
            && old@ == id),
    ensures
        !may_delete(c, id, identity),
{
    assert(owns(c.production@[at], id));
}

/// Nor any copy of the rule while production deploys it, or may, to a tenant
/// of the backend that no shard binds it on: its write-back may be missing.
pub proof fn theorem_never_unwritten(c: Clearance, id: Seq<char>, identity: Identity, at: int)
    requires
        !acts_for_production(c),
        0 <= at < c.production@.len(),
        c.production@[at].bound is None,
        !(c.production@[at].deploys is No),
    ensures
        !may_delete(c, id, identity),
{
    assert(owns(c.production@[at], id));
}

/// A delete inside an update is let go exactly when the same delete asked for
/// by itself is, but for a copy other changes use, which they get another for:
/// hiding a delete of production's rule in a rename buys nothing.
pub proof fn theorem_no_way_round(c: Clearance, id: Seq<char>, identity: Identity)
    requires
        c.reason is Replaced,
        !lists_id(c.shared@, id),
    ensures
        may_delete(c, id, identity) == may_delete(
            Clearance { reason: Reason::Asked, ..c },
            id,
            identity,
        ),
{
}

/// Knowing less never lets more go in a run that does not act for production: an answer that becomes unreadable, or
/// another tenant of the backend, never turns a refusal into a permit.
pub proof fn theorem_doubt_refuses(c: Clearance, less: Clearance, id: Seq<char>, identity: Identity)
    requires
        !acts_for_production(c),
        less.reason == c.reason,
        less.persists == c.persists,
        less.others is None || less.others == c.others,
        less.shared == c.shared,
        less.production@.len() >= c.production@.len(),
        forall|i: int|
            0 <= i < c.production@.len() ==> {
                let (was, now) = (c.production@[i], #[trigger] less.production@[i]);
                now == was || (now.bound is None && now.deploys is Unknown)
            },
        may_delete(less, id, identity),
    ensures
        may_delete(c, id, identity),
{
    if productions(c, id) {
        let i = choose|i: int|
            0 <= i < c.production@.len() && owns(#[trigger] c.production@[i], id);
        assert(owns(less.production@[i], id));
    }
}

/// A closed change's own copy always goes: proven to be the rule's, bound by no
/// other rule and used by no other change, beside shards that each bind another
/// id or none on a tenant production does not deploy the rule to.
pub proof fn theorem_copies_go(c: Clearance, id: Seq<char>)
    requires
        c.others matches Some(others) && !lists_id(others@, id),
        !lists_id(c.shared@, id),
        forall|i: int|
            0 <= i < c.production@.len() ==> {
                let p = #[trigger] c.production@[i];
                &&& p.bound matches Some(bound) ==> bound@ != id
                &&& p.replaces matches Some(old) ==> old@ != id
                &&& p.bound is None ==> p.deploys is No
            },
    ensures
        may_delete(c, id, Identity::Proven),
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// A cleanup's delete stays a cleanup's whatever the request is for, so a
    /// recorded id is still not enough. Another delete takes the reason given.
    #[test]
    fn a_cleanups_clearance_stays_a_cleanups() {
        let cleanup = Clearance::decided_by_cleanup();
        for reason in [Reason::Asked, Reason::Replaced] {
            let later = cleanup.clone().on_account_of(reason);
            assert_eq!(later.reason, Reason::Cleanup);
            assert_eq!(
                later.permit("7", Identity::Recorded),
                Err(Refusal::Unidentified)
            );
        }
        let replaced = Clearance::by_caller().on_account_of(Reason::Replaced);
        assert_eq!(replaced.reason, Reason::Replaced);
    }

    /// The vendor's rule, another rule's, and one that cannot be read are
    /// deleted by no caller.
    #[test]
    fn a_rule_that_is_not_identified_is_kept() {
        for identity in [Identity::Managed, Identity::Foreign, Identity::Unknown] {
            assert_eq!(
                Clearance::by_caller().permit("7", identity),
                Err(Refusal::Unidentified),
                "{identity:?}"
            );
        }
    }
}
