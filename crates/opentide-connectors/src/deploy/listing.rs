//! Verus: out of scope (rule 3): caching and coalescing glue over an async load, no arithmetic or invariant a proof would state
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
//! - **A rule the run created outlives a listing that lacks it** (#4799): a
//!   tenant may list a rule late, and a later lookup that did not find it
//!   would create a second. It leaves when the run deletes it, or when the
//!   tenant answers not found for it: a listing begun after that answer says
//!   whether it is there.
//! - **A rule answered not found is not dropped** ([`Listings::doubt`],
//!   #4724): the answer alone does not say it is gone (a scope, a delay on the
//!   vendor's side), and a later lookup that no longer found it would create
//!   a second. The tenant is listed again instead.
//! - **[`Listings::after`]** is [`Listings::get`] for a caller that needs a
//!   listing begun after a [`Moment`] (a create sent, a `404` answered): the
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

use std::collections::BTreeMap;
use std::future::Future;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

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

/// A point of the run, in loads begun before it ([`Listings::now`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moment(u64);

/// A change to a tenant's listing, applied to the kept one and again to the
/// answer of a load it was made during.
type Note<T> = Box<dyn Fn(&mut T) + Send>;

/// A rule the run created, until a listing says what became of it.
struct Created<T> {
    id: String,
    /// Whether a listing holds the rule.
    held: Box<dyn Fn(&T) -> bool + Send>,
    /// Adds the rule to a listing.
    add: Box<dyn Fn(&mut T) + Send>,
    /// How many loads had begun when the tenant answered not found for it.
    gone: Option<u64>,
}

/// One tenant's listing for the run.
struct Slot<T> {
    /// Held by the caller that loads.
    turn: tokio::sync::Mutex<()>,
    state: Mutex<State<T>>,
}

struct State<T> {
    /// The listing, and which load it is ([`Listings::begun`]).
    kept: Option<(u64, Arc<T>)>,
    /// Whether a load runs. One whose caller was dropped still reads as
    /// running, until the next begins.
    loading: bool,
    /// What was noted since the load now running began.
    notes: Vec<Note<T>>,
    /// The rules the run created, in the order it created them.
    created: Vec<Created<T>>,
    failure: Option<String>,
    /// How many loads had begun when the tenant last answered not found for a
    /// rule the kept listing holds ([`Listings::doubt`]): callers load again until
    /// a listing begun after it is kept.
    stale: Option<u64>,
    /// The ids so answered this run, each with how many loads had begun.
    doubted: Vec<(String, u64)>,
    /// The load whose listing held a rule the tenant had answered not found
    /// ([`Listings::proving`]).
    contradicted: Option<u64>,
}

/// The listings of one run, by tenant key. Held by a connector and shared by
/// reference between its concurrent deploys; see the module.
pub struct Listings<T> {
    /// How many loads have begun, whatever the tenant.
    begun: AtomicU64,
    tenants: Mutex<BTreeMap<String, Arc<Slot<T>>>>,
}

impl<T> Default for Listings<T> {
    fn default() -> Self {
        Self {
            begun: AtomicU64::new(0),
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
                    kept: None,
                    loading: false,
                    notes: Vec::new(),
                    created: Vec::new(),
                    failure: None,
                    stale: None,
                    doubted: Vec::new(),
                    contradicted: None,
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
        Moment(self.begun.load(Ordering::SeqCst))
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
        self.after(tenant, Moment(0), load).await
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
        let slot = self.slot(tenant);
        let _turn = slot.turn.lock().await;
        let begun = {
            let mut state = locked(&slot.state);
            if let Some((begun, listing)) = &state.kept
                && state.stale.is_none()
                && *begun > moment.0
            {
                return Ok(Arc::clone(listing));
            }
            // Those of an earlier load, which failed or was dropped, are on
            // the tenant by now.
            state.notes.clear();
            state.loading = true;
            self.begun.fetch_add(1, Ordering::SeqCst) + 1
        };
        let answer = load().await;
        let mut state = locked(&slot.state);
        state.loading = false;
        let mut listing = answer?;
        for note in state.notes.drain(..) {
            note(&mut listing);
        }
        state.created.retain_mut(|rule| {
            if (rule.held)(&listing) {
                // Listed after a not-found answer: it is there, whatever the
                // tenant said.
                rule.gone = rule.gone.filter(|answered| begun <= *answered);
                return true;
            }
            // Gone: answered not found, and lacking from a listing begun after.
            if rule.gone.is_some_and(|answered| begun > answered) {
                return false;
            }
            (rule.add)(&mut listing);
            true
        });
        let listing = Arc::new(listing);
        state.kept = Some((begun, Arc::clone(&listing)));
        // One begun before the answer it is to settle does not settle it.
        if state.stale.is_some_and(|doubted| begun > doubted) {
            state.stale = None;
        }
        Ok(listing)
    }

    /// *tenant*'s listing as the run has it now, `None` when none was read:
    /// it neither loads one nor waits for a load now running.
    pub fn kept(&self, tenant: &str) -> Option<Arc<T>> {
        let slot = self.known(tenant)?;
        let state = locked(&slot.state);
        state.kept.as_ref().map(|(_, listing)| Arc::clone(listing))
    }

    /// Applies *note* to *tenant*'s listing: the kept one, and that of a
    /// load now running.
    pub(crate) fn note(&self, tenant: &str, note: impl Fn(&mut T) + Send + 'static) {
        let Some(slot) = self.known(tenant) else {
            return;
        };
        let mut state = locked(&slot.state);
        if let Some((_, listing)) = &mut state.kept {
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

impl<R: ListedRule> Listings<Vec<R>> {
    /// *tenant*'s listing of the run, for the lookup of a rule whose recorded
    /// id *gone* the tenant answered not found: `None` when a listing begun
    /// after such an answer holds that id, so the rule is not known to be
    /// gone. Without *gone*, [`Listings::get`]'s.
    ///
    /// A listing that contradicted one answer this way serves the others of
    /// the run: credentials that reach none of a tenant's rules must not list
    /// it again for each. A rule another process deletes after it fails this
    /// run and is found gone by the next.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept.
    pub async fn proving<E, Loaded>(
        &self,
        tenant: &str,
        gone: Option<&str>,
        load: impl Fn() -> Loaded,
    ) -> Result<Option<Arc<Vec<R>>>, E>
    where
        Loaded: Future<Output = Result<Vec<R>, E>>,
    {
        let holds = |listing: &[R]| gone.is_some_and(|id| listing.iter().any(|rule| rule.is(id)));
        let answered = self.now();
        if let Some(id) = gone {
            self.answered_gone(tenant, id, answered);
        }
        let listing = self.get(tenant, &load).await?;
        if !holds(&listing) {
            return Ok(Some(listing));
        }
        if self.contradicts(tenant) {
            return Ok(None);
        }
        let listing = self.after(tenant, answered, &load).await?;
        if !holds(&listing) {
            return Ok(Some(listing));
        }
        self.contradicted(tenant);
        Ok(None)
    }

    /// Whether *tenant*'s listing lacks the rule *id*, which it just answered
    /// not found: a listing begun after that answer.
    ///
    /// # Errors
    ///
    /// *load*'s, which is not kept.
    pub async fn gone<E, Loaded>(
        &self,
        tenant: &str,
        id: &str,
        load: impl FnOnce() -> Loaded,
    ) -> Result<bool, E>
    where
        Loaded: Future<Output = Result<Vec<R>, E>>,
    {
        let answered = self.now();
        self.answered_gone(tenant, id, answered);
        let listing = self.after(tenant, answered, load).await?;
        Ok(!listing.iter().any(|rule| rule.is(id)))
    }

    /// *tenant* answered not found for the rule *id* at *answered*: when the
    /// run created it, a listing begun after that decides whether it is there.
    fn answered_gone(&self, tenant: &str, id: &str, Moment(answered): Moment) {
        if let Some(slot) = self.known(tenant) {
            let mut state = locked(&slot.state);
            for rule in state.created.iter_mut().filter(|rule| rule.id == id) {
                rule.gone = Some(answered);
            }
        }
    }

    /// Whether *tenant*'s kept listing contradicted a not-found answer.
    fn contradicts(&self, tenant: &str) -> bool {
        self.known(tenant).is_some_and(|slot| {
            let state = locked(&slot.state);
            state.contradicted.is_some()
                && state.contradicted == state.kept.as_ref().map(|(begun, _)| *begun)
        })
    }

    /// *tenant*'s kept listing contradicted a not-found answer.
    fn contradicted(&self, tenant: &str) {
        if let Some(slot) = self.known(tenant) {
            let mut state = locked(&slot.state);
            state.contradicted = state.kept.as_ref().map(|(begun, _)| *begun);
        }
    }

    /// *rule*, created on *tenant* by this run under *id*: a later lookup of
    /// its marker finds it, once, rather than create a second, whether or not
    /// the tenant lists it yet.
    pub fn record(&self, tenant: &str, id: &str, rule: R) {
        let id = id.to_owned();
        {
            let slot = self.slot(tenant);
            let mut state = locked(&slot.state);
            state.created.retain(|created| created.id != id);
            let (held, created) = (id.clone(), rule.clone());
            state.created.push(Created {
                id: id.clone(),
                held: Box::new(move |rules| rules.iter().any(|listed| listed.is(&held))),
                add: Box::new(move |rules| rules.push(created.clone())),
                gone: None,
            });
        }
        self.note(tenant, move |rules| {
            rules.retain(|listed| !listed.is(&id));
            rules.push(rule.clone());
        });
    }

    /// The rule *id*, deleted on *tenant* by this run, or made again under a
    /// new id ([`Listings::record`] notes that one): a later lookup does not
    /// find it. One the tenant only answered not
    /// found is [`Listings::doubt`]'s.
    pub fn forget(&self, tenant: &str, id: &str) {
        let id = id.to_owned();
        if let Some(slot) = self.known(tenant) {
            locked(&slot.state).created.retain(|rule| rule.id != id);
        }
        self.note(tenant, move |rules| rules.retain(|listed| !listed.is(&id)));
    }

    /// The rule *id*, which *tenant* answered not found and no listing has
    /// confirmed gone: when the kept listing holds it, the next lookup lists
    /// the tenant again, and finds the rule or not as the tenant then lists
    /// it (#4724).
    ///
    /// A listing begun after such an answer that still holds the rule serves
    /// the rest of the run, as [`Listings::proving`]'s does: credentials that
    /// reach none of a tenant's rules must not list it again for each.
    pub fn doubt(&self, tenant: &str, id: &str) {
        let Some(slot) = self.known(tenant) else {
            return;
        };
        let answered = self.now();
        self.answered_gone(tenant, id, answered);
        let Moment(now) = answered;
        let mut state = locked(&slot.state);
        let state = &mut *state;
        let Some((begun, listing)) = &state.kept else {
            return;
        };
        let holds = |id: &str| listing.iter().any(|rule| rule.is(id));
        if state.stale.is_some() {
            // A load now running began before this answer: not settled by it.
            state.stale = Some(now);
            state.doubted.push((id.to_owned(), now));
        } else if state
            .doubted
            .iter()
            .any(|(doubted, at)| begun > at && holds(doubted))
        {
            state.contradicted = Some(*begun);
        } else if holds(id) && state.contradicted != Some(*begun) {
            state.doubted.push((id.to_owned(), now));
            state.stale = Some(now);
        }
    }
}

#[cfg(test)]
#[path = "listing_tests.rs"]
mod tests;
