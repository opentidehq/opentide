//! Verus: proved in #5318
//!
//! One listing per tenant per run, shared by every rule an adopting connector
//! deploys (#4228, #4305; deployment-state, "The listing").
//!
//! [`adopt::deploy`](super::adopt::deploy) asks its `find` for the ids of the
//! rules carrying *one* rule's marker, once per rule, on platforms that can
//! only list the whole tenant. A connector holds a [`Listings`] for the run:
//! `find` calls [`Listings::get`] with a `load` that reads the tenant, and
//! looks its marker up in what it returns. `T` is what the connector keeps of
//! a tenant, usually a `Vec` of its rules ([`ListedRule`]).
//!
//! - **One load at a time per tenant.** Callers wait for the one running and
//!   read what it kept; a caller dropped mid-load hands the turn to the next.
//!   Tenants load at once.
//! - **A failed load keeps nothing**: its caller gets the error as `load`
//!   gave it, the listing kept before it (if any) stays, and the next caller,
//!   one that waited included, loads again: a rule must not inherit another's
//!   transient failure. A connector that keeps a failure for the run says so.
//!   Either it is part of what a listing is (`T` is a `Result`, which every
//!   caller of the run reads: `HarfangLab`'s failed, capped and short
//!   listings), or
//!   [`Listings::keep_failure`] holds it beside the listing (Datadog's
//!   refusals and rate limits: they fail the later lookups by marker, while a
//!   listing that settles a create or a `404` is still tried).
//! - **What the run writes is noted**: [`Listings::record`] adds a rule it
//!   created, [`Listings::forget`] drops one it deleted, or
//!   made again under a new id. A note
//!   made while a load runs is applied to its answer too, which may have been
//!   read before the write.
//! - **A rule the run created stays in its listing** when the tenant is listed
//!   again and a delayed answer lacks it (#4799), until the run deletes it, or
//!   the tenant answers not found for it and a listing begun after that lacks
//!   it too: a second lookup in the run must not create a second rule. One
//!   listed after such an answer is there, and the answer says no more.
//! - **A rule answered not found is not dropped** ([`Listings::doubt`],
//!   #4724): the answer alone does not say it is gone (a scope, a delay on the
//!   vendor's side), and a later lookup that no longer found it would create
//!   a second. The tenant is listed again instead.
//! - **[`Listings::after`]** is [`Listings::get`] for a caller that needs a
//!   listing begun after a [`Moment`] (a create failed, a `404` answered): the
//!   kept one when it was, else a new one, which replaces it.
//! - **[`Listings::proving`]** is [`Listings::get`] for the lookup of a rule
//!   whose recorded id the tenant answered not found (#4507): a kept listing
//!   that holds the id may predate its deletion, so the tenant is listed
//!   again, and the answer says whether the id is still there.
//! - **[`Listings::kept`]** reads the listing the run has, for a caller that
//!   already looked a rule up and wants more of it: it never loads.
//! - **[`Listings::invalidate`]** starts a run afresh. A load still running
//!   answers its own callers and is not kept; a failure its connector then
//!   keeps ([`Listings::keep_failure`]) is the new run's.
//!
//! Proved with Verus (#5318), over every order of the calls of a run: what a
//! caller is given is what one load of the tenant answered, corrected by what
//! the run had done to it since that load began, and nothing else
//! (`state::faithful`); [`Listings::after`]'s was begun after its moment;
//! [`Listings::proving`] and [`Listings::gone`] say gone of no rule the
//! listing holds, `gone` only on a load begun after the answer; and a rule
//! answered not found is settled by such a load alone, one already running
//! included.
//!
//! The parts: `clock` counts the loads of the run, `rules` is what a listing
//! is made of, `state` is all that is known of one tenant, a plain value whose
//! every step is proved, and `lock` takes those steps one at a time, which is
//! the one thing trusted beside the map of the tenants below. A normal build
//! erases the specs and proofs.

mod clock;
mod lock;
mod marked;
mod rules;
mod state;

use std::collections::BTreeMap;
use std::future::Future;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use vstd::prelude::*;

pub use clock::Moment;
use clock::{Begun, Loads, Since};
#[cfg(verus_keep_ghost)]
use clock::{count, lemma_later};
#[cfg(verus_keep_ghost)]
use lock::{History, axiom_ordered, was};
use lock::{Locked, Seen, Turns};
pub(crate) use rules::copied;
pub use rules::{Exact, Keyed, Listed, ListedRule, Named, Naming, Rules, Text};
#[cfg(verus_keep_ghost)]
pub(crate) use rules::{keys_of, listed, name_of, texts_of, without};

#[cfg(verus_keep_ghost)]
use state::Write;
#[cfg(verus_keep_ghost)]
use state::{
    Event, answered, begins, deferred, gave, given, loaded, missing, ran, refutes, rules_of,
    settled, since, taken,
};
use state::{Own, Served, State, Verdict};

/// What reading a tenant after it answered not found for a rule shows of it.
#[verus_verify]
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Shown<E> {
    /// Every rule was read, and it is not one of them.
    Gone,
    /// The tenant still lists it: its id is kept.
    Listed,
    /// The tenant could not be read, so nothing is known: its id is kept.
    Unread(E),
}

/// What *listed*, whether the tenant lists the rule, shows: it is gone only
/// when the tenant was read and does not list it. A failure is never an
/// answer.
#[verus_spec(r =>
    ensures
        r is Gone <==> listed == Ok::<bool, E>(false),
        r is Listed <==> listed == Ok::<bool, E>(true),
        r matches Shown::Unread(error) ==> listed == Err::<bool, E>(error),
)]
pub(crate) fn shown<E>(listed: Result<bool, E>) -> Shown<E> {
    match listed {
        Ok(true) => Shown::Listed,
        Ok(false) => Shown::Gone,
        Err(error) => Shown::Unread(error),
    }
}

/// One tenant's listing for the run.
#[verus_verify(reject_recursive_types(T))]
struct Slot<T: Listed> {
    turns: Turns<State<T>>,
    failure: Failure,
    /// What it began as.
    #[cfg(verus_keep_ghost_body)]
    start: Ghost<State<T>>,
}

/// Why a tenant's rules could not be listed, when the connector keeps it.
#[verus_verify(external_body)]
struct Failure(Mutex<Option<String>>);

/// The slot of each tenant anything asked for.
#[verus_verify(external_body, reject_recursive_types(T))]
struct Tenants<T: Listed>(Mutex<BTreeMap<String, Arc<Slot<T>>>>);

/// The listings of one run, by tenant key. Held by a connector and shared by
/// reference between its concurrent deploys; see the module.
#[verus_verify(reject_recursive_types(T))]
pub struct Listings<T: Listed> {
    /// How many loads have begun, whatever the tenant.
    begun: Locked<Loads>,
    tenants: Tenants<T>,
    /// The clock before any load.
    #[cfg(verus_keep_ghost_body)]
    start: Ghost<Loads>,
}

impl<T: Listed> Default for Listings<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// Names no tenant and none of its rules.
impl<T: Listed> std::fmt::Debug for Listings<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Listings").finish_non_exhaustive()
    }
}

/// `mutex`'s data, whether or not a holder panicked: the guarded values are
/// plain data that no panic leaves half written.
fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

#[verus_verify]
impl<T: Listed> Slot<T> {
    /// No listing yet.
    // unproved(no-decision): it puts a new `State` behind a new lock, and both are proved.
    fn new() -> Self {
        let state = State::new();
        proof_decl! { let ghost start = state; }
        proof_with! { start: Ghost(start) }
        Self {
            turns: Turns::new(state),
            failure: Failure::none(),
        }
    }
}

#[verus_verify]
impl Failure {
    /// None.
    #[verus_verify(external_body)]
    fn none() -> Self {
        Self(Mutex::new(None))
    }
}

#[verus_verify]
impl<T: Listed> Tenants<T> {
    /// None.
    #[verus_verify(external_body)]
    fn none() -> Self {
        Self(Mutex::default())
    }

    /// The slot of *tenant*, when anything asked for its listing this run.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Some(slot) ==> of(self, tenant@, *slot),
            r is None ==> unasked(self, tenant@),
    )]
    fn known(&self, tenant: &str) -> Option<Arc<Slot<T>>> {
        locked(&self.0).get(tenant).cloned()
    }

    /// The slot of *tenant*.
    // unproved(library): a map behind std's `Mutex`; its contract is trusted (docs/internal/proofs.md).
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures of(self, tenant@, *r))]
    fn slot(&self, tenant: &str) -> Arc<Slot<T>> {
        Arc::clone(
            locked(&self.0)
                .entry(tenant.to_owned())
                .or_insert_with(|| Arc::new(Slot::new())),
        )
    }
}

#[verus_verify]
impl<T: Listed> Listings<T> {
    /// None yet.
    // unproved(no-decision): it puts a new clock behind a new lock, and both are proved.
    fn new() -> Self {
        let loads = Loads::new();
        proof_decl! { let ghost start = loads; }
        proof_with! { start: Ghost(start) }
        Self {
            begun: Locked::new(loads),
            tenants: Tenants::none(),
        }
    }

    /// This moment: a listing begun [`after`](Self::after) it reads whatever
    /// the tenant did before it.
    #[verus_spec(r => ensures self.timed(r), self.took(r))]
    pub fn now(&self) -> Moment {
        proof! { use_type_invariant(self); }
        proof_with! { Ghost(self.start@) }
        let clock = Since::new(&self.begun);
        state::now(&clock)
    }

    /// *tenant*'s listing of the run: the kept one, else *load*'s.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept.
    #[verus_spec(r =>
        requires
            load.requires(()),
        ensures
            r matches Ok(listing) ==> self.gives(tenant@, *listing),
            // Whenever it was begun: the tenant is listed only when it has to be.
            r matches Ok(listing) ==> exists|start: Moment| start.count() == 0
                && #[trigger] self.gives_after(tenant@, load, start, *listing),
    )]
    pub async fn get<E, Loaded>(
        &self,
        tenant: &str,
        load: impl FnOnce() -> Loaded,
    ) -> Result<Arc<T>, E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        self.after(tenant, Moment::start(), load).await
    }

    /// *tenant*'s listing begun after *moment*: the kept one when it was,
    /// else *load*'s, which replaces it.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept; the listing kept before it stays.
    #[verus_spec(r =>
        requires
            load.requires(()),
        ensures
            r matches Ok(listing) ==> self.gives_after(tenant@, load, moment, *listing),
    )]
    pub async fn after<E, Loaded>(
        &self,
        tenant: &str,
        moment: Moment,
        load: impl FnOnce() -> Loaded,
    ) -> Result<Arc<T>, E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        let slot = self.tenants.slot(tenant);
        proof! { use_type_invariant(&*slot); }
        proof_with! { Ghost(slot.start@) }
        let seen = Seen::new(slot.turns.state());
        match self.read(&slot, &seen, moment, load).await {
            Ok(read) => {
                proof! {
                    assert(self.gives_of(tenant@, read.0, *read.1));
                    assert(self.serves(tenant@, load, moment, read.0, *read.1));
                }
                Ok(read.1)
            }
            Err(error) => Err(error),
        }
    }

    /// [`Listings::after`] on *slot*, a tenant's, with which load the listing
    /// is.
    #[verus_spec(r =>
        requires
            seen.at() == slot.turns.at(),
            load.requires(()),
        ensures
            r matches Ok(read) ==> slot.serves(seen.past(), load, moment, read.0, *read.1) && slot.gives(read.0, *read.1) && (self.timed(moment)
                ==> read.0.later(moment)),
    )]
    async fn read<E, Loaded>(
        &self,
        slot: &Slot<T>,
        seen: &Seen<'_, State<T>>,
        moment: Moment,
        load: impl FnOnce() -> Loaded,
    ) -> Result<(Begun, Arc<T>), E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        proof! { use_type_invariant(self); }
        proof_decl! { let ghost before = self.at(moment); }
        proof_decl! { let ghost past = seen.past(); }
        let mut turn = slot.turns.take(seen).await;
        proof_decl! { let ghost left = turn.left(); }
        proof_with! { Ghost(before) }
        let clock = Since::new(&self.begun);
        let served = turn.run(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires
                    old(state).wf(),
                ensures
                    final(state).wf(),
                    old(state).grew(*final(state)),
                    r matches Served::Kept(begun, listing) ==> begun.count() > moment.count() && given(final(state).log(), begun, *listing) && settled(final(state).log(), begun, *listing),
                    r matches Served::Load(begun) ==> final(state).loading() == Some(begun) && since(old(state).log(), final(state).log(), begun) && (final(state).served() matches Some(kept) ==> final(state).stale() || kept.0.count() <= moment.count()) && begins(clock.at(), clock.past(), begun),
            ))]
            |state: &mut State<T>| -> Served<T> {
                let served = state.serve(moment, &clock);
                proof! {
                    if let Served::Load(begun) = &served {
                        assert(state.log()[state.log().len() - 1] == Event::<T>::Began(*begun));
                    }
                }
                served
            },
        );
        let begun = match served {
            Served::Kept(begun, listing) => {
                proof! { assert(slot.gives(begun, *listing)); }
                return Ok((begun, listing));
            }
            Served::Load(begun) => begun,
        };
        proof! {
            if self.timed(moment) {
                let then = choose|now: Loads| #[trigger] was(clock.at(), now) && before.grew(now) && now.log().len() > before.log().len() && now.log().last() is Load && begun.count() == count(now.log());
                lemma_later(before, then);
            }
        }
        proof_decl! { let ghost asked = turn.left(); }
        proof! { lemma_since(past.log(), left.log(), asked.log(), begun); }
        match state::ask(begun, load).await {
            Ok(answer) => {
                let listing = turn.run(
                    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                        requires
                            old(state).wf(),
                            old(state).loading() == Some(begun),
                            loaded(begun, answer),
                        ensures
                            final(state).wf(),
                            old(state).grew(*final(state)),
                            given(final(state).log(), begun, *r),
                            final(state).log().last() matches Event::Read(read, _, _) && read == begun,
                            answered(final(state).log(), begun, rules_of(answer)),
                    ))]
                    move |state: &mut State<T>| -> Arc<T> { state.finish(begun, answer) },
                );
                proof! {
                    lemma_since(past.log(), asked.log(), turn.left().log(), begun);
                    assert(slot.gives(begun, *listing));
                }
                Ok((begun, listing))
            }
            Err(error) => {
                turn.run(
                    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                        requires
                            old(state).wf(),
                        ensures
                            final(state).wf(),
                            old(state).grew(*final(state)),
                            final(state).loading() is None,
                    ))]
                    |state: &mut State<T>| -> () { state.failed() },
                );
                Err(error)
            }
        }
    }

    /// *tenant*'s listing as the run has it now, `None` when none was read:
    /// it neither loads one nor waits for a load now running.
    #[verus_spec(r =>
        ensures
            r matches Some(listing) ==> self.gives(tenant@, *listing),
            r is None ==> self.unread(tenant@),
    )]
    pub fn kept(&self, tenant: &str) -> Option<Arc<T>> {
        let slot = self.tenants.known(tenant)?;
        proof! { use_type_invariant(&*slot); }
        proof_with! { Ghost(slot.start@) }
        let kept = slot.turns.state().run(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires
                    old(state).wf(),
                ensures
                    *final(state) == *old(state),
                    r matches Some(listing) ==> exists|begun: Begun| #[trigger]
                        given(final(state).log(), begun, *listing),
                    r is None ==> final(state).served() is None,
            ))]
            |state: &mut State<T>| -> Option<Arc<T>> { state.kept() },
        );
        proof! {
            if let Some(listing) = &kept {
                let (state, begun) = choose|state: State<T>, begun: Begun| #[trigger] was(slot.turns.at(), state) && #[trigger] given(state.log(), begun, **listing);
                assert(slot.gives(begun, **listing));
                assert(self.gives_of(tenant@, begun, **listing));
            }
        }
        kept
    }

    /// *tenant*'s listing of the run, for the lookup of a rule whose recorded
    /// id *gone* the tenant answered not found: `None` when a listing begun
    /// after such an answer holds that id, so the rule is not known to be
    /// gone. A listing that lacks the id serves whenever it was begun, before
    /// the answer too (deployment-state, "Adoption"). Without *gone*,
    /// [`Listings::get`]'s.
    ///
    /// A listing that contradicted one answer this way serves the others of
    /// the run: credentials that reach none of a tenant's rules must not list
    /// it again for each. A rule another process deletes after it fails this
    /// run and is found gone by the next.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept.
    #[verus_spec(r =>
        requires
            load.requires(()),
        ensures
            r matches Ok(Some(listing)) ==> self.gives(tenant@, *listing),
            r matches Ok(Some(listing)) ==> self.gives_by(tenant@, load, *listing),
            r matches Ok(Some(listing)) ==> (gone matches Some(id) ==> !listed(*listing, name_of::<T>(id@))),
            r matches Ok(None) ==> (gone matches Some(id) && self.contradicts(tenant@, id@)),
    )]
    pub async fn proving<E, Loaded>(
        &self,
        tenant: &str,
        gone: Option<&str>,
        load: impl Fn() -> Loaded,
    ) -> Result<Option<Arc<T>>, E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        let slot = self.tenants.slot(tenant);
        let Some(gone) = gone else {
            proof! { use_type_invariant(&*slot); }
            proof_with! { Ghost(slot.start@) }
            let seen = Seen::new(slot.turns.state());
            let moment = Moment::start();
            return match self.read(&slot, &seen, moment, &load).await {
                Ok(read) => {
                    proof! {
                                           assert(self.gives_of(tenant@, read.0, *read.1));
                                           assert(self.serves(tenant@, &load, moment, read.0, *read.1));
                                           assert(self.gives_after(tenant@, &load, moment, *read.1));
                    assert(self.gives_by(tenant@, load, *read.1));
                                       }
                    Ok(Some(read.1))
                }
                Err(error) => Err(error),
            };
        };
        let answered = self.answered(&slot, gone);
        proof_decl! { let ghost missed = slot.when_missed(name_of::<T>(gone@), answered); }
        proof_with! { Ghost(missed) }
        let seen = Seen::new(slot.turns.state());
        let start = Moment::start();
        proof_decl! { let ghost mut from = start; }
        let mut read = match self.read(&slot, &seen, start, &load).await {
            Ok(read) => read,
            Err(error) => return Err(error),
        };
        let mut verdict = self.judge(&slot, &read, gone, answered);
        if let Verdict::ListAgain(moment) = verdict {
            proof! { from = moment; }
            read = match self.read(&slot, &seen, moment, &load).await {
                Ok(read) => read,
                Err(error) => return Err(error),
            };
            verdict = self.judge(&slot, &read, gone, moment);
        }
        proof! {
                   use_type_invariant(&*slot);
                   assert(self.gives_of(tenant@, read.0, *read.1));
                   lemma_from(&*slot, missed, &load, from, read.0, &*read.1);
                   assert(self.serves(tenant@, &load, from, read.0, *read.1));
                   assert(self.gives_after(tenant@, &load, from, *read.1));
        assert(self.gives_by(tenant@, load, *read.1));
               }
        match verdict {
            Verdict::Gone => Ok(Some(read.1)),
            Verdict::Listed | Verdict::ListAgain(_) => Ok(None),
        }
    }

    /// Whether the rule *id*, which *tenant* answered not found just now, is
    /// gone: a listing begun after this call lacks it. [`Listings::proving`]
    /// for a caller that takes no listing read before the answer.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept: nothing is known of the rule.
    #[verus_spec(r =>
        requires
            load.requires(()),
        ensures
            r matches Ok(true) ==> self.confirms(tenant@, id@),
            r matches Ok(false) ==> self.contradicts(tenant@, id@),
    )]
    pub async fn gone<E, Loaded>(
        &self,
        tenant: &str,
        id: &str,
        load: impl FnOnce() -> Loaded,
    ) -> Result<bool, E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        let slot = self.tenants.slot(tenant);
        let answered = self.answered(&slot, id);
        proof_with! { Ghost(slot.when_missed(name_of::<T>(id@), answered)) }
        let seen = Seen::new(slot.turns.state());
        match self.read(&slot, &seen, answered, load).await {
            Ok(read) => {
                let verdict = self.judge(&slot, &read, id, answered);
                proof! {
                    assert(slot.missed(name_of::<T>(id@), answered));
                    if verdict is Gone {
                        assert(slot.confirms(id@, read.0, *read.1));
                    }
                }
                Ok(matches!(verdict, Verdict::Gone))
            }
            Err(error) => Err(error),
        }
    }

    /// [`State::answered`] on *slot*.
    #[verus_spec(r =>
        ensures
            slot.missed(name_of::<T>(id@), r),
            self.timed(r),
    )]
    fn answered(&self, slot: &Slot<T>, id: &str) -> Moment {
        proof! {
            use_type_invariant(self);
            use_type_invariant(slot);
        }
        proof_with! { Ghost(self.start@) }
        let clock = Since::new(&self.begun);
        proof_with! { Ghost(slot.start@) }
        slot.turns.state().run(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires
                    old(state).wf(),
                ensures
                    final(state).wf(),
                    old(state).grew(*final(state)),
                    old(state).still(*final(state)),
                    missing(final(state).log(), name_of::<T>(id@), r),
                    taken(clock.at(), clock.past(), r),
            ))]
            |state: &mut State<T>| -> Moment {
                let now = state.answered(id, &clock);
                proof! {
                    let log = state.log();
                    assert(log[log.len() - 1] == Event::<T>::Missing(name_of::<T>(id@), now));
                }
                now
            },
        )
    }

    /// [`State::judge`] on *slot*: what *read* says of the rule *id*, answered
    /// not found at the moment *answered*.
    #[verus_spec(r =>
        requires
            slot.gives(read.0, *read.1),
            slot.missed(name_of::<T>(id@), answered),
        ensures
            r is Gone <==> !listed(*read.1, name_of::<T>(id@)),
            r is Listed || r is ListAgain && read.0.later(answered) ==> slot.contradicts(id@, read.0, *read.1),
            r matches Verdict::ListAgain(moment) ==> moment == answered && read.0.count() <= answered.count(),
    )]
    fn judge(&self, slot: &Slot<T>, read: &(Begun, Arc<T>), id: &str, answered: Moment) -> Verdict {
        proof_decl! {
            let ghost gave_it = slot.when_given(read.0, &*read.1);
            let ghost missed_it = slot.when_missed(name_of::<T>(id@), answered);
            let ghost past = if gave_it.grew(missed_it) { missed_it } else { gave_it };
        }
        proof! {
            axiom_ordered(slot.turns.at(), gave_it, missed_it);
            lemma_gave(gave_it.log(), past.log(), read.0, &*read.1);
        }
        let (begun, listing) = (read.0, &read.1);
        proof_with! { Ghost(past) }
        slot.turns.state().run(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires
                    old(state).wf(),
                    past.grew(*old(state)),
                ensures
                    final(state).wf(),
                    old(state).grew(*final(state)),
                    old(state).still(*final(state)),
                    gave(final(state).log(), begun, **listing),
                    missing(final(state).log(), name_of::<T>(id@), answered),
                    r is Gone <==> !listed(**listing, name_of::<T>(id@)),
                    r is Listed ==> begun.count() > answered.count() || refutes(final(state).log(), begun),
                    r matches Verdict::ListAgain(moment) ==> moment == answered && begun.count() <= answered.count(),
            ))]
            |state: &mut State<T>| -> Verdict {
                proof! {
                    lemma_gave(past.log(), state.log(), begun, &**listing);
                    lemma_missing(past.log(), state.log(), name_of::<T>(id@), answered);
                }
                state.judge(begun, listing.as_ref(), id, answered)
            },
        )
    }

    /// *made*, created on *tenant* by this run under *id*: a later lookup of
    /// its marker finds it, once, rather than create a second.
    ///
    /// It stays in the listing when the tenant is listed again and a delayed
    /// answer lacks it, until the run deletes it ([`Listings::forget`]), or
    /// the tenant answers not found for it and a listing begun after that
    /// lacks it too.
    #[verus_spec(
        requires
            made.key() == Some(name_of::<T>(id@)),
        ensures
            self.created(tenant@, id@, made),
    )]
    pub fn record(&self, tenant: &str, id: &str, made: T::Made) {
        let own = Arc::new(Own {
            id: id.to_owned(),
            made,
        });
        let slot = self.tenants.slot(tenant);
        proof! { use_type_invariant(&*slot); }
        proof_with! { Ghost(slot.start@) }
        slot.turns.state().run(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires
                    old(state).wf(),
                ensures
                    final(state).wf(),
                    old(state).grew(*final(state)),
                    old(state).still(*final(state)),
                    final(state).log().last() == Event::Wrote(Write::Made(own)),
                    final(state).log().len() > 0,
            ))]
            |state: &mut State<T>| -> () { state.record(Arc::clone(&own)) },
        );
        proof! { assert(self.wrote(tenant@, Write::Made(own))); }
    }

    /// The rule *gone*, deleted on *tenant* by this run, or made again under a
    /// new id ([`Listings::record`] notes that one): no listing begun before
    /// holds it any more. One the tenant only answered not found is
    /// [`Listings::doubt`]'s.
    #[verus_spec(
        ensures
            exists|rule: T::Gone| #[trigger] self.deleted(tenant@, rule) || self.unlisted(tenant@),
    )]
    pub fn forget(&self, tenant: &str, gone: impl Into<T::Gone>) {
        self.forget_rule(tenant, gone.into());
    }

    /// [`Listings::forget`]. A tenant nothing was asked of has no listing to
    /// change, and the first is begun after this.
    #[verus_spec(
        ensures
            self.deleted(tenant@, gone) || self.unlisted(tenant@),
    )]
    pub(crate) fn forget_rule(&self, tenant: &str, gone: T::Gone) {
        if let Some(slot) = self.tenants.known(tenant) {
            proof! { use_type_invariant(&*slot); }
            proof_with! { Ghost(slot.start@) }
            slot.turns.state().run(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    requires
                        old(state).wf(),
                    ensures
                        final(state).wf(),
                        old(state).grew(*final(state)),
                        old(state).still(*final(state)),
                        final(state).log().last() == Event::Wrote(Write::<T>::Gone(gone)),
                        final(state).log().len() > 0,
                ))]
                move |state: &mut State<T>| -> () { state.forget(gone) },
            );
        }
    }

    /// The rule *id*, which *tenant* answered not found and no listing has
    /// confirmed gone: when the kept listing holds it, or that of a load now
    /// running will, the next lookup lists the tenant again, and finds the
    /// rule or not as the tenant then lists it (#4724).
    ///
    /// A listing begun after such an answer that still holds the rule serves
    /// the rest of the run, as [`Listings::proving`]'s does: credentials that
    /// reach none of a tenant's rules must not list it again for each.
    #[verus_spec(
        ensures
            self.doubts(tenant@, id@) || self.unlisted(tenant@),
    )]
    pub fn doubt(&self, tenant: &str, id: &str) {
        if let Some(slot) = self.tenants.known(tenant) {
            proof! {
                use_type_invariant(self);
                use_type_invariant(&*slot);
            }
            proof_with! { Ghost(self.start@) }
            let clock = Since::new(&self.begun);
            proof_with! { Ghost(slot.start@) }
            slot.turns.state().run(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    requires
                        old(state).wf(),
                    ensures
                        final(state).wf(),
                        old(state).grew(*final(state)),
                        old(state).still(*final(state)),
                        exists|now: Moment| #[trigger] deferred(final(state).log(), name_of::<T>(id@), now) && taken(clock.at(), clock.past(), now),
                ))]
                |state: &mut State<T>| -> () {
                    state.doubt(id, &clock);
                    proof! {
                        let now = state.log().last()->Doubted_1;
                        assert(state.log()[state.log().len() - 1] == Event::<T>::Doubted(name_of::<T>(id@), now));
                        assert(deferred(state.log(), name_of::<T>(id@), now));
                    }
                },
            );
            proof! {
                let (state, now) = choose|state: State<T>, now: Moment| #[trigger] was(slot.turns.at(), state) && #[trigger] deferred(state.log(), name_of::<T>(id@), now) && taken(clock.at(), clock.past(), now);
                assert(slot.defers(name_of::<T>(id@), now));
            }
        }
    }

    /// Keeps *why* the tenant's rules could not be listed until
    /// [`Listings::invalidate`], for the connector to read
    /// ([`Listings::failure`]) before it asks for the listing: neither
    /// [`Listings::get`] nor [`Listings::after`] reads it (see the module).
    #[verus_verify(external_body)]
    pub fn keep_failure(&self, tenant: &str, why: String) {
        *locked(&self.tenants.slot(tenant).failure.0) = Some(why);
    }

    /// The failure [`Listings::keep_failure`] kept for *tenant*.
    #[verus_verify(external_body)]
    pub fn failure(&self, tenant: &str) -> Option<String> {
        locked(&self.tenants.known(tenant)?.failure.0).clone()
    }

    /// Forgets *tenant*'s listing and its kept failure: a run reads the
    /// tenant as this run finds it
    /// ([`Deployer::begin`](crate::connector::Deployer::begin)).
    #[verus_verify(external_body)]
    pub fn invalidate(&self, tenant: &str) {
        locked(&self.tenants.0).remove(tenant);
    }

    /// [`Listings::invalidate`] for every tenant.
    #[verus_verify(external_body)]
    pub fn clear(&self) {
        locked(&self.tenants.0).clear();
    }
}

// The contract: what a run is promised. Ghost only, erased from a normal build.
verus! {

/// `slot` is the slot of `tenant`.
uninterp spec fn of<T: Listed>(tenants: &Tenants<T>, tenant: Seq<char>, slot: Slot<T>) -> bool;

/// Nothing had asked for the listing of `tenant`.
uninterp spec fn unasked<T: Listed>(tenants: &Tenants<T>, tenant: Seq<char>) -> bool;

impl<T: Listed> Slot<T> {
    #[verifier::type_invariant]
    spec fn started(self) -> bool {
        &&& was(self.turns.at(), self.start@)
        &&& self.start@.log().len() == 0
    }

    /// [`Slot::gives`], in a turn taken after `past`, which its caller knew:
    /// `listing` holds no rule doubted after its load, unless it contradicts
    /// such answers; or it is what `load`, which began after all of `past`, has
    /// just answered, because the kept one would not do for `moment`.
    spec fn serves<F>(
        &self,
        past: State<T>,
        load: F,
        moment: Moment,
        begun: Begun,
        listing: T,
    ) -> bool {
        exists|state: State<T>|
            {
                &&& #[trigger] was(self.turns.at(), state)
                &&& past.grew(state)
                &&& given(state.log(), begun, listing)
                &&& {
                    ||| settled(state.log(), begun, listing)
                    ||| {
                        &&& state.log().last() matches Event::Read(read, _, _) && read == begun
                        &&& since(past.log(), state.log(), begun)
                        &&& ran(load, begun)
                        &&& self.needed(moment)
                    }
                }
            }
    }

    /// The tenant had to be listed for a caller that needs a listing begun after
    /// `moment`.
    spec fn needed(&self, moment: Moment) -> bool {
        exists|state: State<T>| #[trigger]
            was(self.turns.at(), state) && (state.served() matches Some(kept) ==> state.stale()
                || kept.0.count() <= moment.count())
    }

    /// `listing` is what the load `begun` says, corrected by what the run had
    /// done to the tenant when it was given (`state::faithful`).
    spec fn gives(&self, begun: Begun, listing: T) -> bool {
        exists|state: State<T>| #[trigger]
            was(self.turns.at(), state) && given(state.log(), begun, listing)
    }

    spec fn when_given(&self, begun: Begun, listing: &T) -> State<T> {
        choose|state: State<T>| #[trigger]
            was(self.turns.at(), state) && given(state.log(), begun, *listing)
    }

    /// The tenant answered not found for the rule `name` at `moment`.
    spec fn missed(&self, name: Seq<char>, moment: Moment) -> bool {
        exists|state: State<T>| #[trigger]
            was(self.turns.at(), state) && missing(state.log(), name, moment)
    }

    /// And that was left to a later caller.
    spec fn defers(&self, name: Seq<char>, moment: Moment) -> bool {
        exists|state: State<T>| #[trigger]
            was(self.turns.at(), state) && deferred(state.log(), name, moment)
    }

    spec fn when_missed(&self, name: Seq<char>, moment: Moment) -> State<T> {
        choose|state: State<T>| #[trigger]
            was(self.turns.at(), state) && missing(state.log(), name, moment)
    }

    /// `listing`, the load `begun`'s, holds the rule `id` the tenant answered
    /// not found for: it was begun after that answer, or after another for a
    /// rule it held.
    spec fn contradicts(&self, id: Seq<char>, begun: Begun, listing: T) -> bool {
        &&& listed(listing, name_of::<T>(id))
        &&& exists|state: State<T>, moment: Moment|
            {
                &&& #[trigger] was(self.turns.at(), state)
                &&& gave(state.log(), begun, listing)
                &&& #[trigger] missing(state.log(), name_of::<T>(id), moment)
                &&& begun.later(moment) || refutes(state.log(), begun)
            }
    }

    /// `listing`, the load `begun`'s, lacks the rule `id`, and was begun after
    /// the tenant answered not found for it.
    spec fn confirms(&self, id: Seq<char>, begun: Begun, listing: T) -> bool {
        &&& !listed(listing, name_of::<T>(id))
        &&& self.gives(begun, listing)
        &&& exists|moment: Moment| #[trigger]
            self.missed(name_of::<T>(id), moment) && begun.later(moment)
    }
}

impl<T: Listed> Listings<T> {
    #[verifier::type_invariant]
    spec fn started(self) -> bool {
        &&& was(&self.begun, self.start@)
        &&& self.start@.log().len() == 0
    }

    /// `moment` was taken in this run ([`Listings::now`]), or is its start.
    pub closed spec fn timed(&self, moment: Moment) -> bool {
        exists|then: Loads| #[trigger] was(&self.begun, then) && count(then.log()) == moment.count()
    }

    /// The clock at `moment`.
    closed spec fn at(&self, moment: Moment) -> Loads {
        if self.timed(moment) {
            choose|then: Loads| #[trigger]
                was(&self.begun, then) && count(then.log()) == moment.count()
        } else {
            self.start@
        }
    }

    /// `listing` is what the load `begun` of `tenant` says, corrected by what the
    /// run had done to the tenant when it was given (`state::faithful`).
    closed spec fn gives_of(&self, tenant: Seq<char>, begun: Begun, listing: T) -> bool {
        exists|slot: Slot<T>| #[trigger]
            of(&self.tenants, tenant, slot) && slot.gives(begun, listing)
    }

    /// It is, for some load.
    pub closed spec fn gives(&self, tenant: Seq<char>, listing: T) -> bool {
        exists|begun: Begun| #[trigger] self.gives_of(tenant, begun, listing)
    }

    /// It is, for a load begun after `moment`, when that is one of this run; and
    /// it was served in a turn of its own (`Slot::serves`), `load` asked only
    /// when it had to be.
    pub closed spec fn gives_after<F>(
        &self,
        tenant: Seq<char>,
        load: F,
        moment: Moment,
        listing: T,
    ) -> bool {
        exists|begun: Begun| #[trigger]
            self.gives_of(tenant, begun, listing) && (self.timed(moment) ==> begun.later(moment))
                && self.serves(tenant, load, moment, begun, listing)
    }

    /// [`Listings::gives_after`] some moment, for a `load` that may be asked
    /// again.
    pub closed spec fn gives_by<F>(&self, tenant: Seq<char>, load: F, listing: T) -> bool {
        exists|moment: Moment| #[trigger] self.gives_after(tenant, &load, moment, listing)
    }

    closed spec fn serves<F>(
        &self,
        tenant: Seq<char>,
        load: F,
        moment: Moment,
        begun: Begun,
        listing: T,
    ) -> bool {
        exists|slot: Slot<T>| #[trigger]
            of(&self.tenants, tenant, slot) && slot.serves(
                slot.start@,
                load,
                moment,
                begun,
                listing,
            )
    }

    /// `moment` was taken by a call of [`Listings::now`]: the clock had moved on
    /// from its start.
    pub closed spec fn took(&self, moment: Moment) -> bool {
        taken(&self.begun, self.start@, moment)
    }

    /// Nothing had asked for the listing of `tenant` when the call began.
    pub closed spec fn unlisted(&self, tenant: Seq<char>) -> bool {
        unasked(&self.tenants, tenant)
    }

    /// No listing of `tenant` was kept.
    pub closed spec fn unread(&self, tenant: Seq<char>) -> bool {
        self.unlisted(tenant) || exists|slot: Slot<T>, state: State<T>| #[trigger]
            of(&self.tenants, tenant, slot) && #[trigger] was(slot.turns.at(), state)
                && state.served() is None
    }

    /// The run created `made` on `tenant`, under `id`: the last thing in what it
    /// then knew of the tenant.
    pub closed spec fn created(&self, tenant: Seq<char>, id: Seq<char>, made: T::Made) -> bool {
        exists|own: Arc<Own<T>>|
            own.id@ == id && own.made == made && #[trigger] self.wrote(tenant, Write::Made(own))
    }

    /// The run deleted `gone` on `tenant`: the last thing in what it then knew
    /// of the tenant.
    pub closed spec fn deleted(&self, tenant: Seq<char>, gone: T::Gone) -> bool {
        self.wrote(tenant, Write::Gone(gone))
    }

    /// A listing of `tenant` holds the rule `id` it answered not found for,
    /// though begun after such an answer: it is not known to be gone.
    pub closed spec fn contradicts(&self, tenant: Seq<char>, id: Seq<char>) -> bool {
        exists|slot: Slot<T>, begun: Begun, listing: T|
            of(&self.tenants, tenant, slot) && #[trigger] slot.contradicts(id, begun, listing)
    }

    /// A listing of `tenant` lacks the rule `id`, and was begun after the tenant
    /// answered not found for it.
    pub closed spec fn confirms(&self, tenant: Seq<char>, id: Seq<char>) -> bool {
        exists|slot: Slot<T>, begun: Begun, listing: T|
            of(&self.tenants, tenant, slot) && #[trigger] slot.confirms(id, begun, listing)
    }

    /// The run's change is the last thing in what it then knew of `tenant`.
    closed spec fn wrote(&self, tenant: Seq<char>, write: Write<T>) -> bool {
        exists|slot: Slot<T>, state: State<T>| #[trigger]
            of(&self.tenants, tenant, slot) && #[trigger] was(slot.turns.at(), state)
                && state.log().len() > 0 && state.log().last() == Event::Wrote(write)
    }

    /// The not-found answer for the rule `id` is in what the run knows of
    /// `tenant`, with a moment of this run.
    pub closed spec fn doubts(&self, tenant: Seq<char>, id: Seq<char>) -> bool {
        exists|slot: Slot<T>, moment: Moment| #[trigger]
            of(&self.tenants, tenant, slot) && #[trigger] slot.defers(name_of::<T>(id), moment)
                && self.timed(moment)
    }
}

/// What was given stays given.
proof fn lemma_gave<T: Listed>(log: Seq<Event<T>>, later: Seq<Event<T>>, begun: Begun, listing: &T)
    requires
        log.is_prefix_of(later),
        given(log, begun, *listing) || gave(log, begun, *listing),
    ensures
        gave(later, begun, *listing),
{
    if given(log, begun, *listing) {
        assert(log.take(log.len() as int) =~= log);
        assert(gave(log, begun, *listing));
    }
    let n = choose|n: int| 0 <= n <= log.len() && #[trigger] given(log.take(n), begun, *listing);
    assert(later.take(n) =~= log.take(n));
}

/// What was served after `past` was served in the slot's life.
proof fn lemma_from<T: Listed, F>(
    slot: &Slot<T>,
    past: State<T>,
    load: F,
    moment: Moment,
    begun: Begun,
    listing: &T,
)
    requires
        slot.serves(past, load, moment, begun, *listing),
        slot.start@.log().len() == 0,
    ensures
        slot.serves(slot.start@, load, moment, begun, *listing),
{
    let state = choose|state: State<T>|
        {
            &&& #[trigger] was(slot.turns.at(), state)
            &&& past.grew(state)
            &&& given(state.log(), begun, *listing)
            &&& {
                ||| settled(state.log(), begun, *listing)
                ||| {
                    &&& state.log().last() matches Event::Read(read, _, _) && read == begun
                    &&& since(past.log(), state.log(), begun)
                    &&& ran(load, begun)
                    &&& slot.needed(moment)
                }
            }
        };
    if since(past.log(), state.log(), begun) {
        let i = choose|i: int|
            past.log().len() <= i < state.log().len() && #[trigger] state.log()[i] == Event::<
                T,
            >::Began(begun);
        assert(since(slot.start@.log(), state.log(), begun));
    }
}

/// A load begun since stays so.
proof fn lemma_since<T: Listed>(
    past: Seq<Event<T>>,
    log: Seq<Event<T>>,
    later: Seq<Event<T>>,
    begun: Begun,
)
    requires
        past.is_prefix_of(log),
        log.is_prefix_of(later),
    ensures
        since(log, later, begun) ==> since(past, later, begun),
        since(past, log, begun) ==> since(past, later, begun),
{
    if since(past, log, begun) {
        let i = choose|i: int|
            past.len() <= i < log.len() && #[trigger] log[i] == Event::<T>::Began(begun);
        assert(later[i] == log[i]);
    }
}

/// What was answered stays answered.
proof fn lemma_missing<T: Listed>(
    log: Seq<Event<T>>,
    later: Seq<Event<T>>,
    name: Seq<char>,
    moment: Moment,
)
    requires
        log.is_prefix_of(later),
        missing(log, name, moment),
    ensures
        missing(later, name, moment),
{
    let i = choose|i: int| 0 <= i < log.len() && log[i] == Event::<T>::Missing(name, moment);
    assert(later[i] == log[i]);
}

impl Begun {
    /// Counted later than `moment`, unless the run has begun as many loads as a
    /// `u64` counts.
    spec fn later(self, moment: Moment) -> bool {
        self.count() > moment.count() || self.count() == u64::MAX
    }
}

} // verus!

/// Whether *rules* holds the rule *is* tells: the one reading of a listing
/// that a rule is taken as gone on.
#[verus_spec(r =>
    requires
        forall|rule: &R| #[trigger] is.requires((rule,)),
    ensures
        r ==> has(rules@, is),
        !r ==> lacks(rules@, is),
)]
pub(crate) fn lists<R, F: Fn(&R) -> bool>(rules: &[R], is: F) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rules@.len(),
            forall|rule: &R| #[trigger] is.requires((rule,)),
            forall|k: int| 0 <= k < i ==> is.ensures((#[trigger] &rules@[k],), false),
        decreases rules@.len() - i,
    ))]
    while i < rules.len() {
        if is(&rules[i]) {
            proof! { assert(is.ensures((&rules@[i as int],), true)); }
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether one of `rules` is the one `is` tells.
#[verifier::prophetic]
pub closed spec fn has<R, F: Fn(&R) -> bool>(rules: Seq<R>, is: F) -> bool {
    exists|k: int| 0 <= k < rules.len() && is.ensures((#[trigger] &rules[k],), true)
}

/// Whether none of `rules` is the one `is` tells.
#[verifier::prophetic]
pub closed spec fn lacks<R, F: Fn(&R) -> bool>(rules: Seq<R>, is: F) -> bool {
    forall|k: int| 0 <= k < rules.len() ==> is.ensures((#[trigger] &rules[k],), false)
}

} // verus!

#[cfg(test)]
#[path = "listing_tests.rs"]
mod tests;
