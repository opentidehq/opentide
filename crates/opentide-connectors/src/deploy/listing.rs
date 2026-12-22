//! Verus: out of scope (rule 3): caching and coalescing glue over an async load, no arithmetic or invariant a proof would state
//!
//! One marker listing per tenant per run, shared by every rule an adopting
//! connector deploys (#4228).
//!
//! [`adopt::deploy`](super::adopt::deploy) asks its `find` for the ids of the
//! rules carrying *one* rule's marker, once per rule. A platform that can only
//! list the whole tenant would then read the tenant once per rule. A connector
//! holds a [`Listings`] for the run instead: its `find` calls [`Listings::get`]
//! with the tenant's name and a `load` that reads the tenant once and returns
//! every marker found ([`Marked`]); [`Marked::for_marker`] then answers for the
//! rule's [`Listing`].
//!
//! - Callers for one tenant coalesce on one load: the first runs `load`, the
//!   others wait for its answer (a caller dropped mid-load hands the load to the
//!   next waiter). Tenants load independently and concurrently.
//! - A failed load is cached for the run, as the failure it was: every later
//!   rule of the tenant fails the same way without reading the tenant again.
//!   [`DeployError`] is not `Clone` (it can hold the connector's error), so the
//!   cache keeps its scope, failure and further failures, and rebuilds an
//!   equivalent [`DeployError`] for each caller; an interrupt is kept as an
//!   interrupt, but the connector's own error and the partial outcome are
//!   not kept (a listing has none to keep). [`Listings::invalidate`] forgets a
//!   failure too.
//! - [`Listings::record`] adds a rule the run created, so a later rule with
//!   the same marker finds it, and [`Listings::invalidate`] drops a tenant's
//!   listing so that the next [`Listings::get`] reads it afresh, a read that
//!   begins after the call (a create whose outcome is unknown, then looked up).

use std::collections::HashMap;
use std::future::Future;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use tokio::sync::OnceCell;

use super::adopt::Listing;
use crate::ConnectorError;
use crate::connector::{DeployError, DeployFailure, DeployScope};

/// What one read of a tenant found: the rules carrying an opentide marker,
/// by marker, or why the read cannot say. The tenant-wide counterpart of
/// [`Listing`], which is one rule's slice of it ([`Marked::for_marker`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Marked {
    /// The whole listing was read: the ids of the rules that carry each
    /// marker (the rule's UUID), in the order the tenant listed them. A
    /// marker no rule carries is absent.
    Complete(HashMap<String, Vec<String>>),
    /// The listing reached the platform's page cap with more to read, after
    /// `read` rules (as [`Listing::Capped`]).
    Capped {
        /// The rules read before the cap.
        read: usize,
    },
    /// The listing ended with fewer rules read than the tenant reported (as
    /// [`Listing::Short`]).
    Short {
        /// The rules read.
        read: usize,
        /// The rules the tenant reported.
        total: usize,
    },
}

impl Marked {
    /// The slice of this listing for the rule whose marker is `uuid`: the ids
    /// carrying it (none: an empty [`Listing::Complete`]), or the capped and
    /// short shapes as they are, which say nothing of any marker.
    #[must_use]
    pub fn for_marker(&self, uuid: &str) -> Listing {
        match self {
            Self::Complete(by_marker) => {
                Listing::Complete(by_marker.get(uuid).cloned().unwrap_or_default())
            }
            Self::Capped { read } => Listing::Capped { read: *read },
            Self::Short { read, total } => Listing::Short {
                read: *read,
                total: *total,
            },
        }
    }

    /// `id` as a rule carrying `uuid`, once: only on a complete listing.
    fn add(&mut self, uuid: &str, id: &str) {
        if let Self::Complete(by_marker) = self {
            let ids = by_marker.entry(uuid.to_owned()).or_default();
            if !ids.iter().any(|seen| seen == id) {
                ids.push(id.to_owned());
            }
        }
    }
}

/// A failed load, as much of it as can be reproduced for every caller.
#[derive(Debug)]
struct Failed {
    scope: DeployScope,
    failure: DeployFailure,
    more: Vec<DeployFailure>,
    interrupted: bool,
}

impl Failed {
    fn of(error: &DeployError) -> Self {
        Self {
            scope: error.scope,
            failure: error.failure.clone(),
            more: error.more.clone(),
            interrupted: error.is_interrupted(),
        }
    }

    fn rebuild(&self) -> DeployError {
        let mut error = match self.scope {
            DeployScope::Tenant => DeployError::tenant(self.failure.clone()),
            _ => DeployError::rule(self.failure.clone()),
        }
        .with_more(self.more.clone());
        if self.interrupted {
            error.connector = Some(Box::new(ConnectorError::Cancelled));
        }
        error
    }
}

/// One tenant's slot: the load, run once, and what it holds now.
#[derive(Default)]
struct Slot {
    /// Set when the load finished: `Ok` when `state.marked` holds the listing.
    loaded: OnceCell<Result<(), Failed>>,
    state: Mutex<State>,
}

#[derive(Default)]
struct State {
    marked: Option<Arc<Marked>>,
    /// Rules recorded before the load finished, applied to it when it does:
    /// the load may have read the tenant before the create.
    pending: Vec<(String, String)>,
}

/// The listings of one run, by tenant name. Held by a connector and shared by
/// reference between its concurrent deploys; see the module.
#[derive(Default)]
pub struct Listings {
    tenants: Mutex<HashMap<String, Arc<Slot>>>,
}

/// `mutex`'s data, whether or not a holder panicked: the guarded values are
/// plain data that no panic leaves half written.
fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Listings {
    /// No tenant read yet.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    fn slot(&self, tenant: &str) -> Arc<Slot> {
        Arc::clone(locked(&self.tenants).entry(tenant.to_owned()).or_default())
    }

    /// The listing of `tenant`, read by `load` if no caller has read it yet
    /// this run (callers meanwhile wait for that read rather than start their
    /// own): the listing the tenant held when the read ran, plus the rules
    /// [`Listings::record`]ed since.
    ///
    /// # Errors
    ///
    /// What `load` failed with, for this caller and for every later one this
    /// run, until [`Listings::invalidate`] (see the module for what of the
    /// error is kept).
    pub async fn get<Load, Loaded>(
        &self,
        tenant: &str,
        load: Load,
    ) -> Result<Arc<Marked>, DeployError>
    where
        Load: FnOnce() -> Loaded,
        Loaded: Future<Output = Result<Marked, DeployError>>,
    {
        let slot = self.slot(tenant);
        let loaded = slot
            .loaded
            .get_or_init(|| async {
                match load().await {
                    Ok(mut marked) => {
                        let mut state = locked(&slot.state);
                        for (uuid, id) in state.pending.drain(..) {
                            marked.add(&uuid, &id);
                        }
                        state.marked = Some(Arc::new(marked));
                        Ok(())
                    }
                    Err(error) => Err(Failed::of(&error)),
                }
            })
            .await;
        match loaded {
            Ok(()) => locked(&slot.state)
                .marked
                .clone()
                .ok_or_else(|| unreachable_state(tenant)),
            Err(failed) => Err(failed.rebuild()),
        }
    }

    /// `id` as a rule of `tenant` carrying the marker `uuid`, a rule this run
    /// created: later [`Listings::get`]s include it, so the same marker looked
    /// up again this run finds the rule instead of creating it twice. A
    /// listing not read yet gets it when it is; one that is capped, short or
    /// failed is unchanged (it says nothing of any marker). Recording the same
    /// id twice is one record.
    pub fn record(&self, tenant: &str, uuid: &str, id: &str) {
        let slot = self.slot(tenant);
        let mut state = locked(&slot.state);
        if let Some(marked) = state.marked.as_mut() {
            Arc::make_mut(marked).add(uuid, id);
        } else if slot.loaded.get().is_none() {
            state.pending.push((uuid.to_owned(), id.to_owned()));
        }
    }

    /// Forget `tenant`'s listing, and its failure if it failed: the next
    /// [`Listings::get`] runs its `load` afresh. A caller that created a rule
    /// and needs a listing that includes it calls this after the create, then
    /// gets. A load already running is not interrupted and its waiters get its
    /// answer, which may predate the create: only a [`Listings::get`] begun
    /// after this call is promised a read begun after it.
    pub fn invalidate(&self, tenant: &str) {
        locked(&self.tenants).remove(tenant);
    }
}

/// The error for a loaded slot with no listing, which `get` cannot reach:
/// a failure of the tenant's lookup rather than a panic.
fn unreachable_state(tenant: &str) -> DeployError {
    DeployError::rule(DeployFailure::new(
        "lookup_failed",
        format!("the marker listing of tenant {tenant} is not available"),
    ))
}

#[cfg(test)]
#[path = "listing_tests.rs"]
mod tests;
