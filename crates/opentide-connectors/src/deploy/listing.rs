//! Verus: proved in #4597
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
//! Proved with Verus (#4597, `.agents/skills/verus/SKILL.md`): over any
//! sequence of moments and loads of a run, a load counted later than a moment
//! began after it (`theorem_begun_after`); and every decision on a tenant's
//! listing, in `Kept`: which listing serves a caller (`serve`), what a new one
//! settles (`keep`), what a not-found answer changes (`doubt`: no rule leaves
//! the listing), what a listing says of a rule so answered (`judge`: gone
//! exactly when it lacks the id, read before the answer or after), and which
//! rules the run created are put back into it (`owed`). `lists` and `shown`
//! are the same reading for a connector that confirms an answer by itself.
//! The async loads, the locks and the notes are not proved: tests hold them
//! (`docs/internal/proofs.md` names them). A normal build erases the specs
//! and proofs.

use std::collections::BTreeMap;
use std::future::Future;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use vstd::prelude::*;

/// A rule of a listing, told by its id on the tenant.
pub trait ListedRule: Clone + Send + Sync + 'static {
    /// Whether this is the rule *id*.
    fn is(&self, id: &str) -> bool;
}

impl ListedRule for opentide_compile::marker::Marked {
    fn is(&self, id: &str) -> bool {
        self.id == id
    }
}

/// What a run keeps of a tenant's rules: a plain `Vec` of them, or a type of
/// the connector's own that carries what it was read from, so that the
/// connector's proof can use it (`sentinel_one::listed::Held`).
pub trait Listed: Clone + Send + Sync + 'static {
    /// A rule of it.
    type Rule: ListedRule;
    /// A rule the run created, with what shows that it did.
    type Made: ListedRule;
    /// A rule the run deleted, with what shows that it is gone.
    type Gone: AsRef<str> + Send + 'static;

    /// The rules, in the order the tenant listed them.
    fn rules(&self) -> &[Self::Rule];
    /// *made* is on the tenant under *id*: it takes the place of the rule held
    /// under that id, if any.
    fn add(&mut self, id: &str, made: Self::Made);
    /// *gone* is not on the tenant any more.
    fn remove(&mut self, gone: &Self::Gone);
}

impl<R: ListedRule> Listed for Vec<R> {
    type Rule = R;
    type Made = R;
    type Gone = String;

    fn rules(&self) -> &[R] {
        self
    }

    // unproved(pending #5318)
    fn add(&mut self, id: &str, made: R) {
        self.retain(|rule| !rule.is(id));
        self.push(made);
    }

    // unproved(pending #5318)
    fn remove(&mut self, gone: &String) {
        self.retain(|rule| !rule.is(gone));
    }
}

/// A point of the run, in loads begun before it ([`Listings::now`]).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moment(u64);

#[verus_verify]
impl Moment {
    /// Before every load of the run: any listing is begun after it.
    #[verus_spec(r => ensures r.count() == 0)]
    fn start() -> Self {
        Self(0)
    }
}

/// Which load of the run a listing is ([`Loads::begin`]). Only a load that
/// begins makes one, so no other number passes for it.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Begun(u64);

#[verus_verify]
impl Begun {
    /// Whether this load is counted later than *moment*, so began after it.
    #[verus_spec(r => ensures r == (self.count() > moment.count()))]
    fn after(self, moment: Moment) -> bool {
        self.0 > moment.0
    }
}

/// How many loads have begun in the run, whatever the tenant: the clock of
/// its moments.
#[verus_verify]
struct Loads {
    begun: u64,
    /// What the run did, in order.
    #[cfg(verus_keep_ghost_body)]
    log: Ghost<Seq<Step>>,
}

#[verus_verify]
impl Loads {
    /// No load yet.
    #[verus_spec(r => ensures r.wf(), r.log() == Seq::<Step>::empty())]
    fn new() -> Self {
        proof_with! { log: Ghost(Seq::empty()) }
        Self { begun: 0 }
    }

    /// This moment, after every load begun so far.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(Step::Moment),
            r.count() == count(final(self).log()),
    )]
    fn now(&mut self) -> Moment {
        proof! {
            assert(self.log@.push(Step::Moment).drop_last() =~= self.log@);
            self.log = Ghost(self.log@.push(Step::Moment));
        }
        Moment(self.begun)
    }

    /// One more load begins: its count, this one included. A count that no
    /// longer fits stays at the maximum, after which no kept listing is begun
    /// after a moment, and every one is read again.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(Step::Load),
            r.count() == count(final(self).log()),
            r.count() > 0,
    )]
    fn begin(&mut self) -> Begun {
        proof! {
            assert(self.log@.push(Step::Load).drop_last() =~= self.log@);
            self.log = Ghost(self.log@.push(Step::Load));
        }
        self.begun = self.begun.saturating_add(1);
        Begun(self.begun)
    }
}

/// The listing a run keeps of one tenant, and what the run knows that a
/// listing may not say. *C* is a rule the run created.
#[verus_verify]
struct Kept<L, C> {
    /// The listing, and which load it is.
    listing: Option<(Begun, L)>,
    /// When the tenant last answered not found for a rule the kept listing
    /// holds ([`Listings::doubt`]): callers load again until a listing begun
    /// after it is kept.
    stale: Option<Moment>,
    /// The ids the tenant answered not found this run, each with when.
    doubted: Vec<(String, Moment)>,
    /// The load whose listing held a rule the tenant had answered not found
    /// before it began.
    contradicted: Option<Begun>,
    /// The rules this run created and did not delete.
    made: Vec<C>,
}

/// What [`Kept::serve`] answers a caller that asks for a listing.
#[verus_verify]
enum Served<'k, L> {
    /// The kept one, and which load it is.
    Kept(Begun, &'k L),
    /// The tenant is to be listed: this load of it begins.
    Load(Begun),
}

#[verus_verify]
impl<L, C> Kept<L, C> {
    /// None yet.
    #[verus_spec(r =>
        ensures
            r.listing is None,
            r.stale is None,
            r.contradicted is None,
            r.doubted@.len() == 0,
            r.made@.len() == 0,
    )]
    fn new() -> Self {
        Self {
            listing: None,
            stale: None,
            doubted: Vec::new(),
            contradicted: None,
            made: Vec::new(),
        }
    }

    /// The listing for a caller that needs one begun after *moment*: the kept
    /// one exactly when nothing makes it stale and its load is counted later,
    /// else a load, which begins now.
    #[verus_spec(r =>
        requires
            old(loads).wf(),
        ensures
            final(loads).wf(),
            r is Kept <==> self.listing is Some && self.stale is None
                && self.listing->Some_0.0.count() > moment.count(),
            r matches Served::Kept(begun, listing) ==> self.listing == Some((begun, *listing))
                && final(loads).log() == old(loads).log(),
            r matches Served::Load(begun) ==> final(loads).log() == old(loads).log().push(
                Step::Load,
            ) && begun.count() == count(final(loads).log()),
    )]
    fn serve(&self, moment: Moment, loads: &mut Loads) -> Served<'_, L> {
        match (&self.listing, self.stale) {
            (Some((begun, listing)), None) if begun.after(moment) => Served::Kept(*begun, listing),
            _ => Served::Load(loads.begin()),
        }
    }

    /// Keeps *listing*, the load *begun*'s, in place of the one before. It is
    /// stale only when it was, and was not begun after the answer that made
    /// it so; it has contradicted nothing.
    #[verus_spec(
        ensures
            final(self).listing == Some((begun, listing)),
            final(self).stale == match old(self).stale {
                Some(doubted) if begun.count() > doubted.count() => None,
                stale => stale,
            },
            final(self).contradicted is None,
            final(self).doubted == old(self).doubted,
            final(self).made == old(self).made,
    )]
    fn keep(&mut self, begun: Begun, listing: L) {
        self.listing = Some((begun, listing));
        self.contradicted = None;
        self.stale = match self.stale {
            Some(doubted) if begun.after(doubted) => None,
            stale => stale,
        };
    }

    /// The tenant answered not found for the rule *id* now: noted, with this
    /// moment. Nothing else changes, whatever the listing holds: the answer
    /// alone removes no rule.
    #[verus_spec(r =>
        requires
            old(loads).wf(),
        ensures
            final(loads).wf(),
            final(loads).log() == old(loads).log().push(Step::Moment),
            r.count() == count(final(loads).log()),
            final(self).listing == old(self).listing,
            final(self).stale == old(self).stale,
            final(self).contradicted == old(self).contradicted,
            final(self).made == old(self).made,
            noted(old(self).doubted@, final(self).doubted@, id@, r),
    )]
    fn answered(&mut self, id: &str, loads: &mut Loads) -> Moment {
        let now = loads.now();
        self.doubted.push((id.to_owned(), now));
        proof! { assert(self.doubted@.drop_last() =~= old(self).doubted@); }
        now
    }

    /// The tenant answered not found for the rule *id* now, and no listing
    /// confirms it gone. *holds* says whether a listing holds a rule, by its
    /// id.
    ///
    /// No rule leaves the listing. Its next caller lists the tenant again
    /// (it is stale) unless it does not hold the rule, or it contradicts such
    /// answers: it was begun after one, for a rule it still holds.
    #[verus_spec(
        requires
            old(loads).wf(),
            forall|listing: &L, id: &String| #[trigger] holds.requires((listing, id)),
        ensures
            final(loads).wf(),
            final(loads).log() == old(loads).log().push(Step::Moment),
            final(self).listing == old(self).listing,
            final(self).made == old(self).made,
            exists|now: Moment| {
                &&& now.count() == count(final(loads).log())
                &&& #[trigger] noted(old(self).doubted@, final(self).doubted@, id@, now)
                &&& final(self).stale == old(self).stale || final(self).stale == Some(now)
                // A load now running began before this answer, and lifts nothing.
                &&& old(self).stale is Some ==> final(self).stale == Some(now)
                // A rule the listing holds is not served from it again, unless
                // the listing contradicts such answers.
                &&& old(self).listing is Some && !final(self).settled() && final(self).stale
                    != Some(now) ==> exists|text: String| #[trigger]
                    text@ == id@ && holds.ensures((&old(self).listing->Some_0.1, &text), false)
                // The tenant is not listed again for each rule: not once the listing
                // contradicts such answers.
                &&& old(self).stale is None && final(self).stale is Some ==> !old(self).settled()
                    && forall|k: int|
                    0 <= k < old(self).doubted@.len() && old(self).listing->Some_0.0.count() > (
                    #[trigger] old(self).doubted@[k]).1.count() ==> holds.ensures(
                        (&old(self).listing->Some_0.1, &old(self).doubted@[k].0),
                        false,
                    )
            },
            // It contradicts only when begun after an answer for a rule it holds.
            final(self).settled() && !old(self).settled() ==> exists|k: int|
                0 <= k < old(self).doubted@.len() && old(self).listing->Some_0.0.count() > (
                #[trigger] old(self).doubted@[k]).1.count() && holds.ensures(
                    (&old(self).listing->Some_0.1, &old(self).doubted@[k].0),
                    true,
                ),
            old(self).settled() ==> final(self).settled(),
    )]
    fn doubt<F: Fn(&L, &String) -> bool>(&mut self, id: &str, loads: &mut Loads, holds: F) {
        let again = self.stale.is_none() && !self.contradicts() && self.holds_doubted(&holds);
        let now = self.answered(id, loads);
        if again {
            self.contradict();
        } else if self.stale.is_some() {
            // A load now running began before this answer.
            self.stale = Some(now);
            proof! { assert(noted(old(self).doubted@, self.doubted@, id@, now)); }
        } else if !self.contradicts() {
            let text = id.to_owned();
            let held = match &self.listing {
                Some((_, listing)) => holds(listing, &text),
                None => false,
            };
            if held {
                self.stale = Some(now);
            }
            proof! {
                assert(text@ == id@);
                assert(!held && self.listing is Some ==> holds.ensures(
                    (&self.listing->Some_0.1, &text), false));
                assert(noted(old(self).doubted@, self.doubted@, id@, now));
            }
        }
    }

    /// Whether the kept listing holds a rule the tenant had answered not
    /// found before the listing was begun.
    #[verus_spec(r =>
        requires
            forall|listing: &L, id: &String| #[trigger] holds.requires((listing, id)),
        ensures
            r ==> self.listing is Some && exists|k: int|
                0 <= k < self.doubted@.len() && self.listing->Some_0.0.count() > (
                #[trigger] self.doubted@[k]).1.count() && holds.ensures(
                    (&self.listing->Some_0.1, &self.doubted@[k].0),
                    true,
                ),
            !r && self.listing is Some ==> forall|k: int|
                0 <= k < self.doubted@.len() && self.listing->Some_0.0.count() > (
                #[trigger] self.doubted@[k]).1.count() ==> holds.ensures(
                    (&self.listing->Some_0.1, &self.doubted@[k].0),
                    false,
                ),
    )]
    fn holds_doubted<F: Fn(&L, &String) -> bool>(&self, holds: &F) -> bool {
        let Some((begun, listing)) = &self.listing else {
            return false;
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.doubted@.len(),
                self.listing == Some((*begun, *listing)),
                forall|listing: &L, id: &String| #[trigger] holds.requires((listing, id)),
                forall|k: int|
                    0 <= k < i && begun.count() > (#[trigger] self.doubted@[k]).1.count()
                        ==> holds.ensures((listing, &self.doubted@[k].0), false),
            decreases self.doubted@.len() - i,
        ))]
        while i < self.doubted.len() {
            let doubted = &self.doubted[i];
            if begun.after(doubted.1) && holds(listing, &doubted.0) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// What the listing *rules*, the load *begun*'s, says of a rule the tenant
    /// answered not found at the moment *answered*; *is* tells it.
    ///
    /// It is gone exactly when the listing lacks it, a listing read before
    /// the answer too: deployment-state ("Adoption") lets a cached listing
    /// that does not hold the id serve. One the listing holds is still there
    /// when the listing was begun after the answer, or after an earlier
    /// one of the run it contradicted; else the tenant is to be listed again,
    /// from the moment of the answer on. The kept listing contradicts such
    /// answers from then on when it is the one that held the rule.
    #[verus_spec(r =>
        requires
            forall|rule: &R| #[trigger] is.requires((rule,)),
        ensures
            r is Gone ==> lacks(rules@, is),
            !(r is Gone) ==> has(rules@, is),
            r is Listed ==> begun.count() > answered.count() || old(self).contradicted == Some(
                begun,
            ),
            r matches Verdict::ListAgain(moment) ==> moment == answered && begun.count()
                <= answered.count() && old(self).contradicted != Some(begun),
            final(self).listing == old(self).listing,
            final(self).stale == old(self).stale,
            final(self).doubted == old(self).doubted,
            final(self).made == old(self).made,
            final(self).settled() <==> old(self).settled() || r is Listed && old(self).listing
                is Some && old(self).listing->Some_0.0 == begun,
    )]
    fn judge<R, F: Fn(&R) -> bool>(
        &mut self,
        (begun, rules): (Begun, &[R]),
        is: F,
        answered: Moment,
    ) -> Verdict {
        if !lists(rules, is) {
            return Verdict::Gone;
        }
        let contradicts = match self.contradicted {
            Some(contradicted) => contradicted.0 == begun.0,
            None => false,
        };
        if !begun.after(answered) && !contradicts {
            return Verdict::ListAgain(answered);
        }
        match &self.listing {
            Some((kept, _)) if kept.0 == begun.0 => self.contradict(),
            _ => {}
        }
        Verdict::Listed
    }

    /// The rules this run created that a listing now read, the load *begun*'s,
    /// lacks though they are not known to be gone, so it is to be corrected by
    /// them: a vendor's list may show a rule late, and a lookup that missed it
    /// would create a second. *holds* says whether the listing holds a rule
    /// the run created, *names* whether an id is one's.
    ///
    /// One is left out only when the listing holds it, or when the tenant
    /// answered not found for it before the listing was begun.
    #[verus_spec(r =>
        requires
            forall|rule: &C| #[trigger] holds.requires((rule,)),
            forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
        ensures
            forall|i: int| 0 <= i < self.made@.len() ==> {
                ||| r@.contains(#[trigger] &self.made@[i])
                ||| holds.ensures((&self.made@[i],), true)
                ||| denied(self.doubted@, &self.made@[i], names, begun)
            },
            forall|j: int| 0 <= j < r@.len() ==> self.made@.contains(*#[trigger] r@[j])
                && holds.ensures((r@[j],), false) && spared(self.doubted@, r@[j], names, begun),
    )]
    fn owed<G, N>(&self, begun: Begun, holds: G, names: N) -> Vec<&C>
    where
        G: Fn(&C) -> bool,
        N: Fn(&C, &String) -> bool,
    {
        let mut owed: Vec<&C> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.made@.len(),
                forall|rule: &C| #[trigger] holds.requires((rule,)),
                forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
                forall|k: int| 0 <= k < i ==> {
                    ||| owed@.contains(#[trigger] &self.made@[k])
                    ||| holds.ensures((&self.made@[k],), true)
                    ||| denied(self.doubted@, &self.made@[k], names, begun)
                },
                forall|j: int| 0 <= j < owed@.len() ==> self.made@.contains(*#[trigger] owed@[j])
                    && holds.ensures((owed@[j],), false) && spared(
                    self.doubted@,
                    owed@[j],
                    names,
                    begun,
                ),
            decreases self.made@.len() - i,
        ))]
        while i < self.made.len() {
            let rule = &self.made[i];
            proof_decl! {
                let ghost before = owed@;
            }
            if !holds(rule) && !self.denied(rule, &names, begun) {
                owed.push(rule);
                proof! {
                    assert(owed@[before.len() as int] == rule);
                    assert(self.made@[i as int] == *rule);
                }
            }
            proof! {
                assert forall|k: int| 0 <= k < i && before.contains(&self.made@[k])
                    implies owed@.contains(#[trigger] &self.made@[k]) by {
                    let j = choose|j: int| 0 <= j < before.len() && before[j] == &self.made@[k];
                    assert(owed@[j] == before[j]);
                }
            }
            i += 1;
        }
        owed
    }

    /// Whether the tenant answered not found for *rule*, which the run
    /// created, before the load *begun*.
    #[verus_spec(r =>
        requires
            forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
        ensures
            r ==> denied(self.doubted@, rule, *names, begun),
            !r ==> spared(self.doubted@, rule, *names, begun),
    )]
    fn denied<N: Fn(&C, &String) -> bool>(&self, rule: &C, names: &N, begun: Begun) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.doubted@.len(),
                forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
                forall|k: int|
                    0 <= k < i && begun.count() > (#[trigger] self.doubted@[k]).1.count()
                        ==> names.ensures((rule, &self.doubted@[k].0), false),
            decreases self.doubted@.len() - i,
        ))]
        while i < self.doubted.len() {
            let doubted = &self.doubted[i];
            if begun.after(doubted.1) && names(rule, &doubted.0) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether a listing, the load *begun*'s, refutes the answer noted at *i*:
    /// not found, before the listing was begun, for a rule the run created
    /// that the listing holds.
    #[verus_spec(r =>
        requires
            i < self.doubted@.len(),
            forall|rule: &C| #[trigger] holds.requires((rule,)),
            forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
        ensures
            r ==> refuted(self.made@, self.doubted@[i as int], *holds, *names, begun),
            !r ==> stands(self.made@, self.doubted@[i as int], *holds, *names, begun),
    )]
    fn refutes<G, N>(&self, i: usize, begun: Begun, holds: &G, names: &N) -> bool
    where
        G: Fn(&C) -> bool,
        N: Fn(&C, &String) -> bool,
    {
        let doubted = &self.doubted[i];
        if !begun.after(doubted.1) {
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= self.made@.len(),
                i < self.doubted@.len(),
                *doubted == self.doubted@[i as int],
                begun.count() > doubted.1.count(),
                forall|rule: &C| #[trigger] holds.requires((rule,)),
                forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
                forall|k: int| 0 <= k < j ==> holds.ensures((#[trigger] &self.made@[k],), false)
                    || names.ensures((&self.made@[k], &doubted.0), false),
            decreases self.made@.len() - j,
        ))]
        while j < self.made.len() {
            let rule = &self.made[j];
            proof! { assert(*rule == self.made@[j as int]); }
            if holds(rule) && names(rule, &doubted.0) {
                return true;
            }
            j += 1;
        }
        false
    }

    /// Drops the not-found answers a listing, the load *begun*'s, refutes, and
    /// no other: a rule the run created that is listed after its answer is
    /// there, so a later listing that lacks it is late again, not proof that
    /// the rule is gone.
    #[verus_spec(
        requires
            forall|rule: &C| #[trigger] holds.requires((rule,)),
            forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
        ensures
            final(self).listing == old(self).listing,
            final(self).stale == old(self).stale,
            final(self).contradicted == old(self).contradicted,
            final(self).made == old(self).made,
            forall|one: (String, Moment)| #[trigger]
                final(self).doubted@.contains(one) ==> old(self).doubted@.contains(one)
                    && stands(old(self).made@, one, holds, names, begun),
            forall|one: (String, Moment)| #[trigger]
                old(self).doubted@.contains(one) ==> final(self).doubted@.contains(one)
                    || refuted(old(self).made@, one, holds, names, begun),
    )]
    fn relist<G, N>(&mut self, begun: Begun, holds: G, names: N)
    where
        G: Fn(&C) -> bool,
        N: Fn(&C, &String) -> bool,
    {
        proof_decl! {
            let ghost all = self.doubted@;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.doubted@.len(),
                all == old(self).doubted@,
                forall|rule: &C| #[trigger] holds.requires((rule,)),
                forall|rule: &C, id: &String| #[trigger] names.requires((rule, id)),
                self.listing == old(self).listing,
                self.stale == old(self).stale,
                self.contradicted == old(self).contradicted,
                self.made == old(self).made,
                forall|k: int|
                    0 <= k < i ==> stands(self.made@, #[trigger] self.doubted@[k], holds, names, begun),
                forall|one: (String, Moment)| #[trigger]
                    self.doubted@.contains(one) ==> all.contains(one),
                forall|one: (String, Moment)| #[trigger]
                    all.contains(one) ==> self.doubted@.contains(one) || refuted(
                        self.made@,
                        one,
                        holds,
                        names,
                        begun,
                    ),
            decreases self.doubted@.len() - i,
        ))]
        while i < self.doubted.len() {
            if self.refutes(i, begun, &holds, &names) {
                proof_decl! {
                    let ghost before = self.doubted@;
                }
                self.doubted.remove(i);
                proof! { lemma_removed(before, i as int); }
            } else {
                i += 1;
            }
        }
    }

    /// The run created *rule*: held from now on, once, whatever the tenant
    /// answered for its id before. *same* tells it by its id, as *names* does
    /// an id noted.
    #[verus_spec(
        requires
            forall|rule: &C| #[trigger] same.requires((rule,)),
            forall|doubted: &(String, Moment)| #[trigger] names.requires((doubted,)),
        ensures
            final(self).listing == old(self).listing,
            final(self).stale == old(self).stale,
            final(self).contradicted == old(self).contradicted,
            final(self).made@.len() > 0 && final(self).made@.last() == rule,
            // Once: no other rule held is the one it tells.
            forall|k: int|
                0 <= k < final(self).made@.len() - 1 ==> same.ensures(
                    (#[trigger] &final(self).made@[k],),
                    false,
                ) && old(self).made@.contains(final(self).made@[k]),
            forall|other: C| #[trigger]
                old(self).made@.contains(other) ==> final(self).made@.contains(other)
                    || same.ensures((&other,), true),
            forall|one: (String, Moment)| #[trigger]
                final(self).doubted@.contains(one) ==> names.ensures((&one,), false),
            forall|one: (String, Moment)| #[trigger]
                old(self).doubted@.contains(one) ==> final(self).doubted@.contains(one)
                    || names.ensures((&one,), true),
    )]
    fn create<S, N>(&mut self, rule: C, same: S, names: N)
    where
        S: Fn(&C) -> bool,
        N: Fn(&(String, Moment)) -> bool,
    {
        drop_each(&mut self.made, same);
        drop_each(&mut self.doubted, names);
        proof_decl! {
            let ghost before = self.made@;
        }
        self.made.push(rule);
        proof! {
            assert(self.made@[before.len() as int] == rule);
            assert forall|k: int| 0 <= k < before.len() implies same.ensures(
                (#[trigger] &self.made@[k],),
                false,
            ) && old(self).made@.contains(self.made@[k]) by {
                assert(before.contains(before[k]));
            }
            assert forall|other: C| before.contains(other) implies #[trigger]
                self.made@.contains(other) by {
                let j = choose|j: int| 0 <= j < before.len() && before[j] == other;
                assert(self.made@[j] == other);
            }
        }
    }

    /// The run deleted the rule *same* tells: no later listing is corrected
    /// by it. No other rule is dropped.
    #[verus_spec(
        requires
            forall|rule: &C| #[trigger] same.requires((rule,)),
        ensures
            final(self).listing == old(self).listing,
            final(self).stale == old(self).stale,
            final(self).contradicted == old(self).contradicted,
            final(self).doubted == old(self).doubted,
            forall|rule: C| #[trigger]
                final(self).made@.contains(rule) ==> old(self).made@.contains(rule)
                    && same.ensures((&rule,), false),
            forall|rule: C| #[trigger]
                old(self).made@.contains(rule) ==> final(self).made@.contains(rule)
                    || same.ensures((&rule,), true),
    )]
    fn delete<S: Fn(&C) -> bool>(&mut self, same: S) {
        drop_each(&mut self.made, same);
    }

    /// Whether the listing kept now contradicted a not-found answer.
    #[verus_spec(r => ensures r == self.settled())]
    fn contradicts(&self) -> bool {
        match (&self.listing, self.contradicted) {
            (Some((begun, _)), Some(contradicted)) => begun.0 == contradicted.0,
            _ => false,
        }
    }

    /// The listing kept now contradicted a not-found answer.
    #[verus_spec(
        ensures
            final(self).listing == old(self).listing,
            final(self).stale == old(self).stale,
            final(self).doubted == old(self).doubted,
            final(self).made == old(self).made,
            final(self).settled() == (old(self).listing is Some),
    )]
    fn contradict(&mut self) {
        if let Some((begun, _)) = &self.listing {
            self.contradicted = Some(*begun);
        } else {
            self.contradicted = None;
        }
    }
}

/// Drops from *items* those *drop* names, and no other.
#[verus_spec(
    requires
        forall|item: &X| #[trigger] drop.requires((item,)),
    ensures
        forall|item: X| #[trigger]
            final(items)@.contains(item) ==> old(items)@.contains(item) && drop.ensures(
                (&item,),
                false,
            ),
        forall|item: X| #[trigger]
            old(items)@.contains(item) ==> final(items)@.contains(item) || drop.ensures(
                (&item,),
                true,
            ),
)]
fn drop_each<X, F: Fn(&X) -> bool>(items: &mut Vec<X>, drop: F) {
    proof_decl! {
        let ghost all = items@;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            forall|item: &X| #[trigger] drop.requires((item,)),
            forall|k: int| 0 <= k < i ==> drop.ensures((#[trigger] &items@[k],), false),
            forall|item: X| #[trigger] items@.contains(item) ==> all.contains(item),
            forall|item: X| #[trigger]
                all.contains(item) ==> items@.contains(item) || drop.ensures((&item,), true),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        if drop(&items[i]) {
            proof_decl! {
                let ghost before = items@;
            }
            items.remove(i);
            proof! { lemma_removed(before, i as int); }
        } else {
            i += 1;
        }
    }
}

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

/// What a listing says of a rule the tenant answered not found.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    /// The listing lacks it: the rule is gone.
    Gone,
    /// The rule is still listed: it is not known to be gone.
    Listed,
    /// The listing may predate the rule's deletion: list the tenant again,
    /// after this moment.
    ListAgain(Moment),
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// One thing a run does that its clock sees.
#[cfg(verus_keep_ghost)]
ghost enum Step {
    /// A moment is taken ([`Listings::now`]).
    Moment,
    /// A load of a tenant begins.
    Load,
}

/// How many loads `log` begins.
spec fn loads(log: Seq<Step>) -> nat
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        loads(log.drop_last()) + if log.last() is Load {
            1nat
        } else {
            0nat
        }
    }
}

/// `loads`, as far as a `u64` counts.
spec fn count(log: Seq<Step>) -> u64 {
    if loads(log) <= u64::MAX {
        loads(log) as u64
    } else {
        u64::MAX
    }
}

impl Loads {
    /// What the run did, in order.
    closed spec fn log(self) -> Seq<Step> {
        self.log@
    }

    /// The count is the run's loads.
    closed spec fn wf(self) -> bool {
        self.begun == count(self.log@)
    }
}

impl Moment {
    /// The loads begun before it.
    closed spec fn count(self) -> u64 {
        self.0
    }
}

impl Begun {
    /// How many loads had begun, this one included.
    closed spec fn count(self) -> u64 {
        self.0
    }
}

impl<L, C> Kept<L, C> {
    /// Whether the listing kept now contradicted a not-found answer.
    spec fn settled(self) -> bool {
        self.listing is Some && self.contradicted == Some(self.listing->Some_0.0)
    }
}

/// Whether `after` is `before` and one more answer: not found for `id`, `now`.
spec fn noted(
    before: Seq<(String, Moment)>,
    after: Seq<(String, Moment)>,
    id: Seq<char>,
    now: Moment,
) -> bool {
    after.len() == before.len() + 1 && after.drop_last() == before && after.last().0@ == id
        && after.last().1 == now
}

/// Whether the tenant answered not found for `rule` before the load `begun`.
#[verifier::prophetic]
spec fn denied<C, N: Fn(&C, &String) -> bool>(
    doubted: Seq<(String, Moment)>,
    rule: &C,
    names: N,
    begun: Begun,
) -> bool {
    exists|k: int|
        0 <= k < doubted.len() && begun.count() > (#[trigger] doubted[k]).1.count()
            && names.ensures((rule, &doubted[k].0), true)
}

/// Whether no answer before the load `begun` was a not-found for `rule`.
#[verifier::prophetic]
spec fn spared<C, N: Fn(&C, &String) -> bool>(
    doubted: Seq<(String, Moment)>,
    rule: &C,
    names: N,
    begun: Begun,
) -> bool {
    forall|k: int|
        0 <= k < doubted.len() && begun.count() > (#[trigger] doubted[k]).1.count()
            ==> names.ensures((rule, &doubted[k].0), false)
}

/// Whether a listing, the load `begun`'s, holds a rule of `made` that the
/// not-found answer `one` was for, given before the listing was begun.
#[verifier::prophetic]
spec fn refuted<C, G: Fn(&C) -> bool, N: Fn(&C, &String) -> bool>(
    made: Seq<C>,
    one: (String, Moment),
    holds: G,
    names: N,
    begun: Begun,
) -> bool {
    begun.count() > one.1.count() && exists|j: int|
        0 <= j < made.len() && holds.ensures((#[trigger] &made[j],), true) && names.ensures(
            (&made[j], &one.0),
            true,
        )
}

/// Whether the not-found answer `one` still says what it did after a listing,
/// the load `begun`'s: given since, or for no rule of `made` it holds.
#[verifier::prophetic]
spec fn stands<C, G: Fn(&C) -> bool, N: Fn(&C, &String) -> bool>(
    made: Seq<C>,
    one: (String, Moment),
    holds: G,
    names: N,
    begun: Begun,
) -> bool {
    begun.count() <= one.1.count() || forall|j: int|
        0 <= j < made.len() ==> holds.ensures((#[trigger] &made[j],), false) || names.ensures(
            (&made[j], &one.0),
            false,
        )
}

/// Taking the item at `i` out leaves every other.
proof fn lemma_removed<X>(items: Seq<X>, i: int)
    requires
        0 <= i < items.len(),
    ensures
        forall|item: X| #[trigger] items.remove(i).contains(item) ==> items.contains(item),
        forall|item: X| #[trigger]
            items.contains(item) ==> items.remove(i).contains(item) || item == items[i],
{
    let left = items.remove(i);
    assert forall|item: X| #[trigger] left.contains(item) implies items.contains(item) by {
        let j = choose|j: int| 0 <= j < left.len() && left[j] == item;
        assert(items[if j < i {
            j
        } else {
            j + 1
        }] == item);
    }
    assert forall|item: X| #[trigger] items.contains(item) implies left.contains(item) || item
        == items[i] by {
        let j = choose|j: int| 0 <= j < items.len() && items[j] == item;
        if j < i {
            assert(left[j] == item);
        } else if j > i {
            assert(left[j - 1] == item);
        }
    }
}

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

/// A longer log begins at least as many loads.
proof fn lemma_loads_grow(log: Seq<Step>, i: int, j: int)
    requires
        0 <= i <= j <= log.len(),
    ensures
        loads(log.take(i)) <= loads(log.take(j)),
    decreases j - i,
{
    if i < j {
        assert(log.take(j).drop_last() =~= log.take(j - 1));
        lemma_loads_grow(log, i, j - 1);
    }
}

/// Over any run: a load is counted later than a moment only when it began
/// after it, and always then while the count fits a `u64`. So a listing
/// served as begun after a not-found answer was never read before it.
proof fn theorem_begun_after(log: Seq<Step>, moment: int, load: int)
    requires
        0 <= moment < log.len(),
        0 <= load < log.len(),
        log[moment] is Moment,
        log[load] is Load,
    ensures
        count(log.take(load + 1)) > count(log.take(moment + 1)) ==> load > moment,
        load > moment && loads(log) <= u64::MAX ==> count(log.take(load + 1)) > count(
            log.take(moment + 1),
        ),
{
    assert(log.take(load + 1).drop_last() =~= log.take(load));
    if load < moment {
        lemma_loads_grow(log, load + 1, moment + 1);
    } else {
        lemma_loads_grow(log, moment + 1, load);
        lemma_loads_grow(log, load + 1, log.len() as int);
        assert(log.take(log.len() as int) =~= log);
    }
}

} // verus!

/// A change to a tenant's listing, applied to the kept one and again to the
/// answer of a load it was made during.
type Note<T> = Box<dyn Fn(&mut T) + Send>;

/// A rule this run created, as a listing holds it.
struct Own<T> {
    /// Whether the rule is the one under an id.
    is: Box<dyn Fn(&str) -> bool + Send>,
    /// Whether a listing holds it.
    held: Box<dyn Fn(&T) -> bool + Send>,
    /// Adds it to a listing.
    add: Note<T>,
}

/// One tenant's listing for the run.
struct Slot<T> {
    /// Held by the caller that loads.
    turn: tokio::sync::Mutex<()>,
    state: Mutex<State<T>>,
}

struct State<T> {
    kept: Kept<Arc<T>, Own<T>>,
    /// Whether a load runs. One whose caller was dropped still reads as
    /// running, until the next begins.
    loading: bool,
    /// What was noted since the load now running began.
    notes: Vec<Note<T>>,
    failure: Option<String>,
}

/// The listings of one run, by tenant key. Held by a connector and shared by
/// reference between its concurrent deploys; see the module.
pub struct Listings<T> {
    /// How many loads have begun, whatever the tenant.
    begun: Mutex<Loads>,
    tenants: Mutex<BTreeMap<String, Arc<Slot<T>>>>,
}

impl<T> Default for Listings<T> {
    fn default() -> Self {
        Self {
            begun: Mutex::new(Loads::new()),
            tenants: Mutex::default(),
        }
    }
}

/// Names no tenant and none of its rules.
impl<T> std::fmt::Debug for Listings<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Listings").finish_non_exhaustive()
    }
}

/// `mutex`'s data, whether or not a holder panicked: the guarded values are
/// plain data that no panic leaves half written.
fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl<T: Clone> Listings<T> {
    /// The slot of *tenant*, when anything asked for its listing this run.
    fn known(&self, tenant: &str) -> Option<Arc<Slot<T>>> {
        locked(&self.tenants).get(tenant).cloned()
    }

    fn slot(&self, tenant: &str) -> Arc<Slot<T>> {
        let new = || {
            Arc::new(Slot {
                turn: tokio::sync::Mutex::new(()),
                state: Mutex::new(State {
                    kept: Kept::new(),
                    loading: false,
                    notes: Vec::new(),
                    failure: None,
                }),
            })
        };
        Arc::clone(
            locked(&self.tenants)
                .entry(tenant.to_owned())
                .or_insert_with(new),
        )
    }

    /// This moment: a listing begun [`after`](Self::after) it reads whatever
    /// the tenant did before it.
    pub fn now(&self) -> Moment {
        locked(&self.begun).now()
    }

    /// *tenant*'s listing of the run: the kept one, else *load*'s.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept.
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
    pub async fn after<E, Loaded>(
        &self,
        tenant: &str,
        moment: Moment,
        load: impl FnOnce() -> Loaded,
    ) -> Result<Arc<T>, E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        Ok(self.read(tenant, moment, load).await?.1)
    }

    /// [`Listings::after`], with which load the listing is. What it serves,
    /// what makes it load, and what it corrects are [`Kept::serve`]'s and
    /// [`Kept::owed`]'s to say.
    async fn read<E, Loaded>(
        &self,
        tenant: &str,
        moment: Moment,
        load: impl FnOnce() -> Loaded,
    ) -> Result<(Begun, Arc<T>), E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        let slot = self.slot(tenant);
        let _turn = slot.turn.lock().await;
        let begun = {
            let mut state = locked(&slot.state);
            let begun = match state.kept.serve(moment, &mut locked(&self.begun)) {
                Served::Kept(begun, listing) => return Ok((begun, Arc::clone(listing))),
                Served::Load(begun) => begun,
            };
            // Those of an earlier load, which failed or was dropped, are on
            // the tenant by now.
            state.notes.clear();
            state.loading = true;
            begun
        };
        let answer = load().await;
        let mut state = locked(&slot.state);
        state.loading = false;
        let mut listing = answer?;
        for note in state.notes.drain(..) {
            note(&mut listing);
        }
        // Listed after a not-found answer: the answer says no more.
        state
            .kept
            .relist(begun, |own| (own.held)(&listing), |own, id| (own.is)(id));
        let owed = state
            .kept
            .owed(begun, |own| (own.held)(&listing), |own, id| (own.is)(id));
        for own in owed {
            (own.add)(&mut listing);
        }
        let listing = Arc::new(listing);
        state.kept.keep(begun, Arc::clone(&listing));
        Ok((begun, listing))
    }

    /// *tenant*'s listing as the run has it now, `None` when none was read:
    /// it neither loads one nor waits for a load now running.
    pub fn kept(&self, tenant: &str) -> Option<Arc<T>> {
        let slot = self.known(tenant)?;
        let state = locked(&slot.state);
        state
            .kept
            .listing
            .as_ref()
            .map(|(_, listing)| Arc::clone(listing))
    }

    /// Applies *note* to *tenant*'s listing: the kept one, and that of a
    /// load now running.
    pub(crate) fn note(&self, tenant: &str, note: impl Fn(&mut T) + Send + 'static) {
        let Some(slot) = self.known(tenant) else {
            return;
        };
        let mut state = locked(&slot.state);
        if let Some((_, listing)) = &mut state.kept.listing {
            note(Arc::make_mut(listing));
        }
        if state.loading {
            state.notes.push(Box::new(note));
        }
    }

    /// Keeps *why* the tenant's rules could not be listed until
    /// [`Listings::invalidate`], for the connector to read
    /// ([`Listings::failure`]) before it asks for the listing: neither
    /// [`Listings::get`] nor [`Listings::after`] reads it (see the module).
    pub fn keep_failure(&self, tenant: &str, why: String) {
        locked(&self.slot(tenant).state).failure = Some(why);
    }

    /// The failure [`Listings::keep_failure`] kept for *tenant*.
    pub fn failure(&self, tenant: &str) -> Option<String> {
        locked(&self.known(tenant)?.state).failure.clone()
    }

    /// Forgets *tenant*'s listing and its kept failure: a run reads the
    /// tenant as this run finds it
    /// ([`Deployer::begin`](crate::connector::Deployer::begin)).
    pub fn invalidate(&self, tenant: &str) {
        locked(&self.tenants).remove(tenant);
    }
}

impl<T> Listings<T> {
    /// [`Listings::invalidate`] for every tenant.
    pub fn clear(&self) {
        locked(&self.tenants).clear();
    }
}

impl<T: Listed> Listings<T> {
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
    // unproved(pending #5318)
    pub async fn proving<E, Loaded>(
        &self,
        tenant: &str,
        gone: Option<&str>,
        load: impl Fn() -> Loaded,
    ) -> Result<Option<Arc<T>>, E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        let Some(gone) = gone else {
            return self.get(tenant, &load).await.map(Some);
        };
        let answered = self.answered(tenant, gone);
        let mut read = self.read(tenant, Moment::start(), &load).await?;
        let mut verdict = self.judge(tenant, &read, gone, answered);
        if let Verdict::ListAgain(moment) = verdict {
            read = self.read(tenant, moment, &load).await?;
            verdict = self.judge(tenant, &read, gone, moment);
        }
        Ok((verdict == Verdict::Gone).then_some(read.1))
    }

    /// Whether the rule *id*, which *tenant* answered not found just now, is
    /// gone: a listing begun after this call lacks it. [`Listings::proving`]
    /// for a caller that takes no listing read before the answer.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept: nothing is known of the rule.
    // unproved(pending #5318)
    pub async fn gone<E, Loaded>(
        &self,
        tenant: &str,
        id: &str,
        load: impl FnOnce() -> Loaded,
    ) -> Result<bool, E>
    where
        Loaded: Future<Output = Result<T, E>>,
    {
        let answered = self.answered(tenant, id);
        let read = self.read(tenant, answered, load).await?;
        Ok(self.judge(tenant, &read, id, answered) == Verdict::Gone)
    }

    /// [`Kept::answered`] on *tenant*'s listing.
    fn answered(&self, tenant: &str, id: &str) -> Moment {
        let slot = self.slot(tenant);
        let mut state = locked(&slot.state);
        state.kept.answered(id, &mut locked(&self.begun))
    }

    /// [`Kept::judge`] on *tenant*'s listing: what *read* says of the rule
    /// *id*, answered not found at the moment *answered*.
    // unproved(pending #5318)
    fn judge(
        &self,
        tenant: &str,
        (begun, listing): &(Begun, Arc<T>),
        id: &str,
        answered: Moment,
    ) -> Verdict {
        let slot = self.slot(tenant);
        let mut state = locked(&slot.state);
        state.kept.judge(
            (*begun, listing.rules()),
            |rule: &T::Rule| rule.is(id),
            answered,
        )
    }

    /// *rule*, created on *tenant* by this run under *id*: a later lookup of
    /// its marker finds it, once, rather than create a second.
    ///
    /// It stays in the listing when the tenant is listed again and a delayed
    /// answer lacks it, until the run deletes it ([`Listings::forget`]), or
    /// the tenant answers not found for it and a listing begun after that
    /// lacks it too.
    // unproved(pending #5318)
    pub fn record(&self, tenant: &str, id: &str, made: T::Made) {
        let own = Own {
            is: Box::new({
                let made = made.clone();
                move |id| made.is(id)
            }),
            held: Box::new({
                let id = id.to_owned();
                move |listing: &T| lists(listing.rules(), |rule: &T::Rule| rule.is(&id))
            }),
            add: Box::new({
                let (id, made) = (id.to_owned(), made.clone());
                move |listing: &mut T| listing.add(&id, made.clone())
            }),
        };
        locked(&self.slot(tenant).state).kept.create(
            own,
            |own| (own.is)(id),
            |(doubted, _)| made.is(doubted),
        );
        let id = id.to_owned();
        self.note(tenant, move |listing| listing.add(&id, made.clone()));
    }

    /// The rule *id*, deleted on *tenant* by this run, or made again under a
    /// new id ([`Listings::record`] notes that one): a later lookup does not
    /// find it. One the tenant only answered not
    /// found is [`Listings::doubt`]'s.
    // unproved(pending #5318)
    pub fn forget(&self, tenant: &str, gone: impl Into<T::Gone>) {
        let gone = gone.into();
        if let Some(slot) = self.known(tenant) {
            locked(&slot.state)
                .kept
                .delete(|own| (own.is)(gone.as_ref()));
        }
        self.note(tenant, move |listing| listing.remove(&gone));
    }

    /// The rule *id*, which *tenant* answered not found and no listing has
    /// confirmed gone: when the kept listing holds it, the next lookup lists
    /// the tenant again, and finds the rule or not as the tenant then lists
    /// it (#4724).
    ///
    /// A listing begun after such an answer that still holds the rule serves
    /// the rest of the run, as [`Listings::proving`]'s does: credentials that
    /// reach none of a tenant's rules must not list it again for each.
    // unproved(pending #5318)
    pub fn doubt(&self, tenant: &str, id: &str) {
        if let Some(slot) = self.known(tenant) {
            locked(&slot.state).kept.doubt(
                id,
                &mut locked(&self.begun),
                |listing: &Arc<T>, id: &String| {
                    lists(listing.rules(), |rule: &T::Rule| rule.is(id))
                },
            );
        }
    }
}

#[cfg(test)]
#[path = "listing_tests.rs"]
mod tests;
