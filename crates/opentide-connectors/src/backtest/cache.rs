//! The cache of measurements, keyed on the compiled rule, the alert model, the
//! tenant and the window (`specs/backtest.md`, Usage). The trait and the key
//! are here; the local directory (`.opentide/cache/backtest/`) and the CI
//! cache are issue 08's.

use opentide_compile::Json;
use opentide_compile::backtest::{AlertModel, Measurement, NotModelled, Window};

/// What a measurement is keyed on. Two backtests with one key see the same
/// data: a window is whole UTC days, so every run within a day agrees.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CacheKey(pub String);

impl CacheKey {
    /// The key of the compiled rule `compiled` and `model` on `tenant` over
    /// `window`.
    ///
    /// Not modelled yet: issue 08 fills it (a digest of the four).
    pub fn of(
        compiled: &Json,
        model: &AlertModel,
        tenant: &str,
        window: &Window,
    ) -> Result<Self, NotModelled> {
        let _ = (compiled, model, tenant, window);
        Err(NotModelled::new("backtest::cache_key"))
    }
}

/// A store of measurements.
pub trait Cache: Send + Sync {
    /// The measurement kept under `key`, if any.
    fn get(&self, key: &CacheKey) -> Option<Measurement>;

    /// Keeps `measurement` under `key`.
    fn put(&self, key: CacheKey, measurement: &Measurement);
}

/// A cache that keeps nothing: every `get` misses (`--no-cache`, a read-only
/// checkout).
#[derive(Debug, Clone, Copy, Default)]
pub struct NoCache;

impl Cache for NoCache {
    fn get(&self, key: &CacheKey) -> Option<Measurement> {
        let _ = key;
        None
    }

    fn put(&self, key: CacheKey, measurement: &Measurement) {
        let _ = (key, measurement);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn window() -> Window {
        Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 14)
    }

    #[test]
    fn the_key_is_not_modelled_yet() {
        assert_eq!(
            CacheKey::of(&Json::Null, &AlertModel::default(), "t", &window()),
            Err(NotModelled::new("backtest::cache_key"))
        );
    }

    #[test]
    fn no_cache_keeps_nothing() {
        let cache = NoCache;
        let key = CacheKey("k".into());
        let measurement = Measurement::empty(window());
        cache.put(key.clone(), &measurement);
        assert_eq!(cache.get(&key), None);
    }
}
