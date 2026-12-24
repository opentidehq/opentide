//! Process-wide state a target changes, and the targets that must not see it
//! change (#2781).
//!
//! `cargo test` runs a binary's tests on threads of one process, so a target
//! that installs catalogs for the whole process would show them to another
//! target running at the same time, and one that breaks a grammar on purpose
//! would move the count of repairs a language target holds still (#4294). A target that installs a
//! transport for every tenant client of the process would answer another target's requests, or leave
//! them unanswered (#4973). [`Target::call`](crate::Target::call), the
//! one path the replay and the random runs take, holds [`GLOBAL_STATE`] shared
//! around every target, and exclusively around a target in [`WRITERS`]: it runs
//! alone, and puts back what it installed before it lets go (the count only grows).
//!
//! The code that installs a transport says that it must run alone ([`assert_alone`]), so a target that
//! is missing from [`WRITERS`] fails at the first input that gets there, in a process of its own too.

use std::cell::Cell;
use std::sync::{PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard};

/// Shared by every target while it runs; exclusive for a [`WRITERS`] target.
pub static GLOBAL_STATE: RwLock<()> = RwLock::new(());

/// The targets that change process-wide state.
pub const WRITERS: &[&str] = &[
    #[cfg(feature = "paused-clock")]
    "answers",
    "catalogs",
    "serve",
    "toolkit",
];

thread_local! {
    /// Whether this thread holds [`GLOBAL_STATE`] exclusively.
    static ALONE: Cell<bool> = const { Cell::new(false) };
}

/// Held while a target runs.
pub enum Held {
    /// A target that leaves the process as it found it.
    Shared(RwLockReadGuard<'static, ()>),
    /// A target in [`WRITERS`].
    Exclusive(Alone),
}

/// [`GLOBAL_STATE`] held exclusively by this thread, which [`assert_alone`]
/// sees until it is dropped.
pub struct Alone {
    _guard: RwLockWriteGuard<'static, ()>,
}

impl Drop for Alone {
    fn drop(&mut self) {
        ALONE.set(false);
    }
}

/// The lock a target named `name` takes. A target must not call
/// [`Target::call`](crate::Target::call) itself: a write lock taken twice on
/// one thread deadlocks.
///
/// A poisoned lock is taken as it is (a panic is a target's verdict, not
/// damage to the lock).
pub fn hold(name: &str) -> Held {
    if WRITERS.contains(&name) {
        let guard = GLOBAL_STATE.write().unwrap_or_else(PoisonError::into_inner);
        ALONE.set(true);
        Held::Exclusive(Alone { _guard: guard })
    } else {
        Held::Shared(GLOBAL_STATE.read().unwrap_or_else(PoisonError::into_inner))
    }
}

/// Fails unless this thread holds [`GLOBAL_STATE`] exclusively: called by the
/// code that installs a transport, before it does.
///
/// # Panics
/// When a target missing from [`WRITERS`], or a test that took no lock, runs it.
pub fn assert_alone() {
    assert!(
        ALONE.get(),
        "this changes the state of the whole process: name its target in `global::WRITERS` and \
         run it through `Target::call`, or take `global::hold` in a test that calls it directly"
    );
}
