//! The cache of measurements, keyed on the compiled rule, the alert model, the
//! tenant and the window (`specs/backtest.md`, Usage). The trait and the key
//! are here; the local directory (`.opentide/cache/backtest/`) and the CI
//! cache are issue 08's.

use std::collections::HashMap;
use std::sync::Mutex;

use opentide_compile::Json;
use opentide_compile::backtest::{AlertModel, Measurement, Window};

/// What a measurement is keyed on. Two backtests with one key see the same
/// data: a window is whole UTC days, so every run within a day agrees.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CacheKey(pub String);

impl CacheKey {
    /// The key of the compiled rule `compiled` and `model` on `tenant` over
    /// `window`: the SHA-256 (hex) of the four, each length-prefixed so that
    /// no two quadruples share a text. A change to any one, by a single
    /// byte, is another key.
    pub fn of(compiled: &Json, model: &AlertModel, tenant: &str, window: &Window) -> Self {
        // The model is serialised as the cache keeps it (`Serialize` is its
        // lossless form); a value that cannot be written (never, for this
        // type) is keyed on its `Debug` text instead, which still differs
        // when the model does.
        let model = serde_json::to_string(model).unwrap_or_else(|_| format!("{model:?}"));
        let window = format!("{}/{}", window.from, window.to);
        let mut text = String::new();
        for part in [compiled.to_text().as_str(), &model, tenant, &window] {
            text.push_str(&part.len().to_string());
            text.push(':');
            text.push_str(part);
            text.push('\n');
        }
        Self(opentide_core::text::sha256_hex(text.as_bytes()))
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

/// A cache in memory, for one process: what a run shares between its rules
/// and tenants. The directory the CLI keeps (`.opentide/cache/backtest/`) is
/// issue 10a's.
#[derive(Debug, Default)]
pub struct MemoryCache {
    kept: Mutex<HashMap<CacheKey, Measurement>>,
}

impl MemoryCache {
    /// An empty cache.
    pub fn new() -> Self {
        Self::default()
    }

    /// How many measurements it keeps.
    pub fn len(&self) -> usize {
        self.entries().len()
    }

    /// Whether it keeps none.
    pub fn is_empty(&self) -> bool {
        self.entries().is_empty()
    }

    fn entries(&self) -> std::sync::MutexGuard<'_, HashMap<CacheKey, Measurement>> {
        self.kept
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

impl Cache for MemoryCache {
    fn get(&self, key: &CacheKey) -> Option<Measurement> {
        self.entries().get(key).cloned()
    }

    fn put(&self, key: CacheKey, measurement: &Measurement) {
        self.entries().insert(key, measurement.clone());
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use opentide_compile::backtest::Suppression;

    use super::*;

    fn window() -> Window {
        Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 14)
    }

    fn key(compiled: &str, tenant: &str, window: &Window) -> CacheKey {
        CacheKey::of(
            &Json::Str(compiled.into()),
            &AlertModel::default(),
            tenant,
            window,
        )
    }

    #[test]
    fn the_key_is_a_sha256_in_hex_and_the_same_inputs_give_it_again() {
        let first = key("T | where X", "prod", &window());
        assert_eq!(first.0.len(), 64);
        assert!(first.0.bytes().all(|b| b.is_ascii_hexdigit()));
        assert_eq!(first, key("T | where X", "prod", &window()));
    }

    #[test]
    fn one_changed_byte_of_the_compiled_text_is_another_key() {
        assert_ne!(
            key("T | where X", "prod", &window()),
            key("T | where Y", "prod", &window())
        );
    }

    #[test]
    fn another_tenant_is_another_key() {
        assert_ne!(
            key("T | where X", "prod", &window()),
            key("T | where X", "prod2", &window())
        );
    }

    #[test]
    fn another_window_is_another_key_whether_it_moves_the_start_or_the_end() {
        let base = key("T | where X", "prod", &window());
        let shorter = Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 13);
        let later = Window::ending_before("2026-12-05T01:00:00Z".parse().unwrap(), 14);
        assert_ne!(base, key("T | where X", "prod", &shorter));
        assert_ne!(base, key("T | where X", "prod", &later));
        assert_ne!(
            key("T | where X", "prod", &shorter),
            key("T | where X", "prod", &later)
        );
    }

    #[test]
    fn a_changed_alert_model_is_another_key() {
        let mut model = AlertModel::default();
        let json = Json::Str("T | where X".into());
        let base = CacheKey::of(&json, &model, "prod", &window());
        assert_eq!(base, CacheKey::of(&json, &model.clone(), "prod", &window()));
        model.group_by = vec!["Account".into()];
        let grouped = CacheKey::of(&json, &model, "prod", &window());
        assert_ne!(base, grouped);
        model.suppression = Some(Suppression {
            duration: Duration::from_mins(5),
            group_by: Vec::new(),
        });
        let suppressed = CacheKey::of(&json, &model, "prod", &window());
        assert_ne!(grouped, suppressed);
    }

    /// `("ab", "c")` and `("a", "bc")` concatenate alike: the lengths keep
    /// them apart.
    #[test]
    fn the_parts_cannot_slide_into_one_another() {
        assert_ne!(key("ab", "c", &window()), key("a", "bc", &window()));
    }

    #[test]
    fn a_memory_cache_returns_what_it_was_given_and_misses_otherwise() {
        let cache = MemoryCache::new();
        assert!(cache.is_empty());
        let hit = key("a", "t", &window());
        let miss = key("b", "t", &window());
        let mut measurement = Measurement::empty(window());
        measurement.alerts = 7;
        cache.put(hit.clone(), &measurement);
        assert_eq!(cache.get(&hit), Some(measurement.clone()));
        assert_eq!(cache.get(&miss), None);
        assert_eq!(cache.len(), 1);
        let mut newer = measurement;
        newer.alerts = 9;
        cache.put(hit.clone(), &newer);
        assert_eq!(cache.get(&hit).map(|m| m.alerts), Some(9));
        assert_eq!(cache.len(), 1);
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
