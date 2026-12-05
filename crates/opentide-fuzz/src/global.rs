//! Process-wide state a target changes, and the targets that must not see it
//! change (#2781).
//!
//! `cargo test` runs a binary's tests on threads of one process, so a target
//! that installs catalogs for the whole process would show them to another
//! target running at the same time. [`Target::call`](crate::Target::call), the
//! one path the replay and the random runs take, holds [`GLOBAL_STATE`] shared
//! around every target, and exclusively around a target in [`WRITERS`]: it runs
//! alone, and puts the state back before it lets go.

use std::sync::{RwLock, RwLockReadGuard, RwLockWriteGuard};

/// Shared by every target while it runs; exclusive for a [`WRITERS`] target.
pub static GLOBAL_STATE: RwLock<()> = RwLock::new(());

/// The targets that change process-wide state.
pub const WRITERS: &[&str] = &["catalogs"];

/// Held while a target runs.
pub enum Held {
    /// A target that leaves the process as it found it.
    Shared(RwLockReadGuard<'static, ()>),
    /// A target in [`WRITERS`].
    Exclusive(RwLockWriteGuard<'static, ()>),
}

/// The lock a target named `name` takes. A target must not call
/// [`Target::call`](crate::Target::call) itself: a write lock taken twice on
/// one thread deadlocks.
///
/// A poisoned lock is taken as it is (a panic is a target's verdict, not
/// damage to the lock).
pub fn hold(name: &str) -> Held {
    if WRITERS.contains(&name) {
        Held::Exclusive(
            GLOBAL_STATE
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner),
        )
    } else {
        Held::Shared(
            GLOBAL_STATE
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner),
        )
    }
}
