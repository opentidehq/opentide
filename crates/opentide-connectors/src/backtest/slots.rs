//! How fast a backtest may query a tenant: queries in flight and requests per
//! window, shared by the backtesters that send one query per request
//! (Sentinel's, Microsoft Defender's).

use std::collections::HashMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash as _, Hasher as _};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use tokio::sync::Semaphore;

use crate::pace::Pacer;
use crate::tenant::TenantLabel;

/// How fast a backtest may query: queries in flight, and requests per window.
#[derive(Debug)]
pub struct Pace {
    pub(crate) pacer: Pacer,
    pub(crate) slots: Semaphore,
}

impl Pace {
    /// `requests` per `window` and `slots` at once, on the system clock.
    pub fn new(requests: usize, window: Duration, slots: usize) -> Self {
        Self::on(Pacer::new(requests, window), slots)
    }

    /// The pacer that counts the requests.
    pub fn pacer(&self) -> &Pacer {
        &self.pacer
    }

    /// `slots` at once and the requests of `pacer`.
    pub fn on(pacer: Pacer, slots: usize) -> Self {
        Self {
            pacer,
            slots: Semaphore::new(slots),
        }
    }
}

/// The paces of a platform's tenants, one each, shared by every backtest of the
/// process: a vendor's limit is the tenant's, not an instance's. A platform
/// keeps one in a `static` (`LazyLock`).
#[derive(Debug, Default)]
pub struct SharedPaces(Mutex<HashMap<TenantLabel, Arc<Pace>>>);

impl SharedPaces {
    /// The pace of `tenant`, made by `make` the first time it is asked for.
    pub fn of(&self, tenant: &TenantLabel, make: impl FnOnce() -> Pace) -> Arc<Pace> {
        Arc::clone(
            self.0
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .entry(tenant.clone())
                .or_insert_with(|| Arc::new(make())),
        )
    }
}

/// The pacer's key for a tenant: a digest, so the pacer holds no name.
pub fn key_of(tenant: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    tenant.hash(&mut hasher);
    hasher.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tenant_has_one_pace_and_two_tenants_have_two() {
        let paces = SharedPaces::default();
        let a = TenantLabel::new("p", "a");
        let b = TenantLabel::new("p", "b");
        let first = paces.of(&a, || Pace::new(3, Duration::from_secs(1), 2));
        // the second asker gets the first's, whatever it would make
        let again = paces.of(&a, || Pace::new(9, Duration::from_secs(1), 9));
        assert!(Arc::ptr_eq(&first, &again));
        assert_eq!(again.pacer().limit(), 3);
        let other = paces.of(&b, || Pace::new(9, Duration::from_secs(1), 9));
        assert!(!Arc::ptr_eq(&first, &other));
        assert_eq!(other.pacer().limit(), 9);
    }

    #[test]
    fn the_pacer_key_is_a_stable_digest_of_the_tenant() {
        assert_eq!(key_of("soc"), key_of("soc"));
        assert_ne!(key_of("soc"), key_of("soc-2"));
    }

    #[test]
    fn a_pace_holds_its_slots_and_its_rate() {
        let pace = Pace::new(7, Duration::from_secs(30), 3);
        assert_eq!(pace.slots.available_permits(), 3);
        assert_eq!(pace.pacer.limit(), 7);
        assert_eq!(pace.pacer.window(), Duration::from_secs(30));
    }
}
