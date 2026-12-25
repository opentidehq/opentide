//! Verus: proved in #5318
//!
//! The one lock of the listing cache, and all that is trusted of it: a step
//! given to [`Locked::run`] is taken on the state the last one left, alone.
//!
//! The state under a lock is a plain value whose steps are proved
//! (`super::state`, `super::clock`). It keeps, in its ghost log, everything
//! that was done to it, and no step may take back what the log says
//! (`History`). So a caller that has seen a state (`was`) knows that every
//! later step finds that log, or a longer one: that is what "after" means in
//! the promises of [`Listings`](super::Listings). A normal build erases the
//! specs.

use std::sync::{Mutex, PoisonError};

use vstd::prelude::*;

/// A state a [`Locked`] may hold.
#[verus_verify]
pub(super) trait Guarded: History + Sized {}

/// A state behind a lock.
#[verus_verify(external_body, reject_recursive_types(S))]
pub(super) struct Locked<S>(Mutex<S>);

#[verus_verify]
impl<S: Guarded> Locked<S> {
    /// *state*, from now on reached by [`Locked::run`] alone.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires state.wf(), ensures was(&r, state))]
    pub(super) fn new(state: S) -> Self {
        Self(Mutex::new(state))
    }

    /// Takes *step* on the state, with nothing else in between. A holder that
    /// panicked is passed over: no step leaves the state half written.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        with
            Ghost(past): Ghost<S>,
        requires
            was(self, past),
            forall|s: &mut S| (*s).wf() && past.grew(*s) ==> #[trigger] step.requires((s,)),
            forall|s: &mut S, r: R| (*s).wf() && past.grew(*s) && #[trigger] step.ensures((s,), r)
                ==> (*final(s)).wf() && (*s).grew(*final(s)) && (*s).still(*final(s)),
        ensures
            exists|s: &mut S| #[trigger] step.ensures((s,), r) && (*s).wf() && past.grew(*s) && was(self, *final(s)),
    )]
    pub(super) fn run<R, F: FnOnce(&mut S) -> R>(&self, step: F) -> R {
        step(&mut self.0.lock().unwrap_or_else(PoisonError::into_inner))
    }
}

/// A lock, and a state it is known to have held: how a caller that can't pass a
/// ghost argument, an `async` one or one of several locks, says what came
/// before.
#[verus_verify(reject_recursive_types(S))]
pub(super) struct Seen<'l, S> {
    lock: &'l Locked<S>,
    #[cfg(verus_keep_ghost_body)]
    past: Ghost<S>,
}

#[verus_verify]
impl<'l, S> Seen<'l, S> {
    /// *lock*, known to have held `past`.
    #[verus_spec(r =>
        with
            Ghost(past): Ghost<S>,
        requires
            was(lock, past),
        ensures
            r.at() == lock,
            r.past() == past,
    )]
    pub(super) fn new(lock: &'l Locked<S>) -> Self {
        proof_with! { past: Ghost(past) }
        Self { lock }
    }

    /// The lock.
    #[verus_spec(r => ensures r == self.at(), was(r, self.past()))]
    pub(super) fn lock(&self) -> &'l Locked<S> {
        proof! { use_type_invariant(self); }
        self.lock
    }
}

/// A state behind a lock, and the turn its holders take for work that is longer
/// than a step.
#[verus_verify(external_body, reject_recursive_types(S))]
pub(super) struct Turns<S> {
    state: Locked<S>,
    turn: tokio::sync::Mutex<()>,
}

/// The turn, until it is dropped. What only its holder changes
/// (`History::still`) is as its holder left it.
#[verus_verify(external_body, reject_recursive_types(S))]
pub(super) struct Turn<'s, S> {
    at: &'s Locked<S>,
    _held: tokio::sync::MutexGuard<'s, ()>,
}

#[verus_verify]
impl<S: Guarded> Turns<S> {
    /// *state*, and nobody's turn.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires state.wf(), ensures was(r.at(), state))]
    pub(super) fn new(state: S) -> Self {
        Self {
            state: Locked::new(state),
            turn: tokio::sync::Mutex::new(()),
        }
    }

    /// The state, for a step of a caller that holds no turn.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == self.at())]
    pub(super) fn state(&self) -> &Locked<S> {
        &self.state
    }

    /// The turn, once nobody else has it, and after all that was *seen*. A
    /// holder that was dropped has given it back.
    // unproved(library): it waits on tokio's `Mutex`; its contract is trusted (docs/internal/proofs.md).
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            seen.at() == self.at(),
        ensures
            r.at() == self.at(),
            r.left().wf(),
            seen.past().grew(r.left()),
            was(self.at(), r.left()),
    )]
    pub(super) async fn take(&self, seen: &Seen<'_, S>) -> Turn<'_, S> {
        let _ = seen;
        Turn {
            at: &self.state,
            _held: self.turn.lock().await,
        }
    }
}

#[verus_verify]
impl<S: Guarded> Turn<'_, S> {
    /// Takes *step* on the state, as [`Locked::run`], knowing what the holder
    /// of the turn left there.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            forall|s: &mut S| (*s).wf() && old(self).left().grew(*s) && old(self).left().still(*s)
                ==> #[trigger] step.requires((s,)),
            forall|s: &mut S, r: R| (*s).wf() && #[trigger] step.ensures((s,), r)
                ==> (*final(s)).wf() && (*s).grew(*final(s)),
        ensures
            final(self).at() == old(self).at(),
            exists|s: &mut S| #[trigger] step.ensures((s,), r) && (*s).wf() && old(self).left().grew(*s)
                && old(self).left().still(*s) && final(self).left() == *final(s) && was(final(self).at(), *final(s)),
    )]
    pub(super) fn run<R, F: FnOnce(&mut S) -> R>(&mut self, step: F) -> R {
        step(&mut self.at.0.lock().unwrap_or_else(PoisonError::into_inner))
    }
}

// The contract. Ghost only, erased from a normal build.
verus! {

/// What the proof knows of a state that changes under a lock.
pub(super) trait History: Sized {
    /// What every step keeps.
    spec fn wf(self) -> bool;

    /// Whether `later` still says all that this state's log says.
    spec fn grew(self, later: Self) -> bool;

    /// Whether `later` leaves alone what only the holder of a turn changes.
    spec fn still(self, later: Self) -> bool;

    /// Both hold from a state to itself, and over the states between: a step at
    /// a time is enough.
    proof fn over_time(a: Self, b: Self, c: Self)
        ensures
            a.grew(a),
            a.still(a),
            a.grew(b) && b.grew(c) ==> a.grew(c),
            a.still(b) && b.still(c) ==> a.still(c),
    ;
}

/// `state` was behind the lock `at`, before now.
pub(super) uninterp spec fn was<S>(at: &Locked<S>, state: S) -> bool;

/// The states behind a lock came one after the other, each grown from the last
/// (`Locked::run` and `Turn::run` require it of every step).
#[verifier::external_body]
pub(super) proof fn axiom_ordered<S: History>(at: &Locked<S>, a: S, b: S)
    requires
        was(at, a),
        was(at, b),
    ensures
        a.grew(b) || b.grew(a),
{
}

#[cfg_attr(not(verus_keep_ghost), expect(clippy::elidable_lifetime_names, reason = "a type invariant names it"))]
impl<'l, S> Seen<'l, S> {
    #[verifier::type_invariant]
    spec fn held(self) -> bool {
        was(self.lock, self.past@)
    }

    /// The lock.
    pub(super) closed spec fn at(&self) -> &Locked<S> {
        self.lock
    }

    /// The state it held.
    pub(super) closed spec fn past(&self) -> S {
        self.past@
    }
}

impl<S> Turns<S> {
    /// The lock of its state.
    pub(super) uninterp spec fn at(&self) -> &Locked<S>;
}

impl<S> Turn<'_, S> {
    /// The lock of the state it is a turn of.
    pub(super) uninterp spec fn at(&self) -> &Locked<S>;

    /// The state as its holder left it.
    pub(super) uninterp spec fn left(&self) -> S;
}

} // verus!
