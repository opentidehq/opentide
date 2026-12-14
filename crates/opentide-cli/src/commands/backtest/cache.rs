//! The local cache of measurements: `.opentide/cache/backtest/`, one JSON file
//! per key (`specs/backtest.md`, Usage). The key is the executor's
//! ([`CacheKey`]): the compiled rule, the alert model, the tenant and the
//! window, so a re-run of the same day on the same rule reads what the first
//! run measured and sends no query. The folder holds a `.gitignore` of `*`, so
//! no checkout commits it whatever the repository's own ignore file says.
//!
//! A file that is missing, cannot be read or is not a measurement is a miss, and
//! a write that fails loses the cache, never the run.

use std::path::{Path, PathBuf};

use opentide_compile::backtest::Measurement;
use opentide_connectors::backtest::cache::{Cache, CacheKey};

/// Where the cache lives in a workspace.
pub const DIRECTORY: &str = ".opentide/cache/backtest";

/// A cache in a folder.
#[derive(Debug, Clone)]
pub struct DirCache {
    dir: PathBuf,
}

impl DirCache {
    /// The cache of the workspace at `root`.
    pub fn of(root: &Path) -> Self {
        Self {
            dir: root.join(DIRECTORY),
        }
    }

    /// The file of `key`; `None` for a key that is not a SHA-256 in hex, which
    /// no executor writes, so that a key never names a path outside the folder.
    fn file(&self, key: &CacheKey) -> Option<PathBuf> {
        let text = key.0.as_str();
        (text.len() == 64 && text.bytes().all(|byte| byte.is_ascii_hexdigit()))
            .then(|| self.dir.join(format!("{text}.json")))
    }
}

impl DirCache {
    /// The file that keeps what the tenant `identity` said about its
    /// retention on `day`.
    fn retention_file(&self, identity: &str, day: jiff::civil::Date) -> PathBuf {
        let digest = opentide_core::text::sha256_hex(format!("{identity}|{day}").as_bytes());
        self.dir.join(format!("retention-{digest}.json"))
    }

    /// What the tenant said about how long it keeps its data, if a run kept
    /// it on `day` or in the six days before: a retention changes rarely, and
    /// reading the last one keeps a run whose measurements are all cached (a
    /// fixed `--from`/`--to` window, on a later day) from sending any request.
    /// `Some(None)` is a tenant that cannot say.
    pub fn retention(
        &self,
        identity: &str,
        day: jiff::civil::Date,
    ) -> Option<Option<std::time::Duration>> {
        (0..7).find_map(|back| {
            let day = day.checked_sub(jiff::Span::new().days(back)).ok()?;
            let bytes = std::fs::read(self.retention_file(identity, day)).ok()?;
            let kept: Option<u64> = serde_json::from_slice(&bytes).ok()?;
            Some(kept.map(std::time::Duration::from_secs))
        })
    }

    /// Keeps what the tenant said on `day`, for a week.
    pub fn keep_retention(
        &self,
        identity: &str,
        day: jiff::civil::Date,
        retention: Option<std::time::Duration>,
    ) {
        let Ok(text) = serde_json::to_vec(&retention.map(|kept| kept.as_secs())) else {
            return;
        };
        if std::fs::create_dir_all(&self.dir).is_err() {
            return;
        }
        let ignore = self.dir.join(".gitignore");
        if !ignore.exists() {
            let _ = opentide_workspace::fs::write_atomically(&ignore, b"*\n");
        }
        let _ =
            opentide_workspace::fs::write_atomically(&self.retention_file(identity, day), &text);
    }
}

impl Cache for DirCache {
    fn get(&self, key: &CacheKey) -> Option<Measurement> {
        let bytes = std::fs::read(self.file(key)?).ok()?;
        serde_json::from_slice(&bytes).ok()
    }

    fn put(&self, key: CacheKey, measurement: &Measurement) {
        let Some(file) = self.file(&key) else {
            return;
        };
        let Ok(text) = serde_json::to_vec(measurement) else {
            return;
        };
        if std::fs::create_dir_all(&self.dir).is_err() {
            return;
        }
        let ignore = self.dir.join(".gitignore");
        if !ignore.exists() {
            let _ = opentide_workspace::fs::write_atomically(&ignore, b"*\n");
        }
        let _ = opentide_workspace::fs::write_atomically(&file, &text);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_compile::backtest::Window;

    fn measurement(alerts: u64) -> Measurement {
        let window = Window::ending_before("2026-12-04T05:00:00Z".parse().unwrap(), 14);
        Measurement {
            alerts,
            ..Measurement::empty(window)
        }
    }

    fn key(digit: char) -> CacheKey {
        CacheKey(digit.to_string().repeat(64))
    }

    #[test]
    fn a_measurement_comes_back_as_it_was_kept() {
        let dir = tempfile::tempdir().unwrap();
        let cache = DirCache::of(dir.path());
        assert_eq!(cache.get(&key('a')), None);
        cache.put(key('a'), &measurement(7));
        cache.put(key('b'), &measurement(9));
        assert_eq!(cache.get(&key('a')), Some(measurement(7)));
        assert_eq!(cache.get(&key('b')), Some(measurement(9)));
        assert_eq!(cache.get(&key('c')), None);
    }

    #[test]
    fn the_folder_ignores_itself() {
        let dir = tempfile::tempdir().unwrap();
        DirCache::of(dir.path()).put(key('a'), &measurement(1));
        let folder = dir.path().join(DIRECTORY);
        assert_eq!(
            std::fs::read_to_string(folder.join(".gitignore")).unwrap(),
            "*\n"
        );
        assert!(folder.join(format!("{}.json", "a".repeat(64))).is_file());
    }

    #[test]
    fn a_file_that_is_not_a_measurement_is_a_miss() {
        let dir = tempfile::tempdir().unwrap();
        let cache = DirCache::of(dir.path());
        cache.put(key('a'), &measurement(1));
        let file = dir
            .path()
            .join(DIRECTORY)
            .join(format!("{}.json", "a".repeat(64)));
        std::fs::write(&file, b"{\"alerts\": \"many\"}").unwrap();
        assert_eq!(cache.get(&key('a')), None);
        std::fs::write(&file, b"").unwrap();
        assert_eq!(cache.get(&key('a')), None);
    }

    /// A key that is not a digest names no file, however it is spelt.
    #[test]
    fn a_key_that_is_not_a_digest_names_no_file() {
        let dir = tempfile::tempdir().unwrap();
        let cache = DirCache::of(dir.path());
        for bad in [
            "../../etc/passwd",
            "a",
            &"g".repeat(64),
            &"a".repeat(63),
            &"a".repeat(65),
        ] {
            let key = CacheKey(bad.to_owned());
            cache.put(key.clone(), &measurement(1));
            assert_eq!(cache.get(&key), None, "{bad}");
        }
        assert!(!dir.path().join(DIRECTORY).exists());
    }

    /// A retention kept on a day is read for the six days after it, and not on
    /// the seventh; the nearest day wins.
    #[test]
    fn a_retention_is_read_for_a_week() {
        use std::time::Duration;
        let dir = tempfile::tempdir().unwrap();
        let cache = DirCache::of(dir.path());
        let day = jiff::civil::date(2026, 12, 1);
        cache.keep_retention("t", day, Some(Duration::from_secs(60)));
        assert_eq!(
            cache.retention("t", jiff::civil::date(2026, 12, 7)),
            Some(Some(Duration::from_secs(60)))
        );
        assert_eq!(cache.retention("t", jiff::civil::date(2026, 12, 8)), None);
        cache.keep_retention("t", jiff::civil::date(2026, 12, 5), None);
        assert_eq!(
            cache.retention("t", jiff::civil::date(2026, 12, 7)),
            Some(None)
        );
        assert_eq!(cache.retention("other", day), None);
    }
}
