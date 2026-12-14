//! How fast a backtest may query a tenant: queries in flight and requests per
//! window, shared by the backtesters that send one query per request
//! (Sentinel's, Microsoft Defender's).

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash as _, Hasher as _};
use std::time::Duration;

use tokio::sync::Semaphore;

use crate::pace::Pacer;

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
