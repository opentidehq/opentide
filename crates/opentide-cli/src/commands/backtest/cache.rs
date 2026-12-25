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
        let _ = write_private(&self.dir, &file, &text);
    }
}

/// `bytes` in `file` through a temporary file in `dir`, which only the owner
/// can read (a measurement keeps the grouping values `--samples` asked for):
/// a temporary file is created 0600 on Unix, and the rename keeps that.
fn write_private(
    dir: &std::path::Path,
    file: &std::path::Path,
    bytes: &[u8],
) -> std::io::Result<()> {
    use std::io::Write as _;
    let mut temporary = tempfile::Builder::new()
        .prefix(".backtest.")
        .suffix(".tmp")
        .tempfile_in(dir)?;
    temporary.write_all(bytes)?;
    temporary.as_file().sync_all()?;
    temporary.persist(file).map_err(|error| error.error)?;
    Ok(())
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

    #[cfg(unix)]
    #[test]
    fn a_cache_file_is_readable_by_its_owner_only() {
        use std::os::unix::fs::PermissionsExt as _;
        let dir = tempfile::tempdir().unwrap();
        let cache = DirCache {
            dir: dir.path().join("cache"),
        };
        let mut kept = measurement(3);
        kept.samples = vec![opentide_compile::backtest::Sample {
            key: vec!["host-1".into()],
            alerts: 3,
        }];
        cache.put(key('d'), &kept);
        let file = dir
            .path()
            .join("cache")
            .join(format!("{}.json", "d".repeat(64)));
        assert_eq!(
            std::fs::metadata(&file).unwrap().permissions().mode() & 0o777,
            0o600
        );
        assert_eq!(cache.get(&key('d')).unwrap().samples, kept.samples);
        // A second write replaces the file and keeps it private.
        cache.put(key('d'), &measurement(4));
        assert_eq!(
            std::fs::metadata(&file).unwrap().permissions().mode() & 0o777,
            0o600
        );
        assert_eq!(cache.get(&key('d')).unwrap().alerts, 4);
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

    #[test]
    fn a_cache_whose_folder_cannot_be_made_keeps_nothing() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("taken"), "x").unwrap();
        let cache = DirCache {
            dir: dir.path().join("taken/cache"),
        };
        cache.put(key('d'), &measurement(3));
        assert!(cache.get(&key('d')).is_none());
        assert_eq!(
            std::fs::read_to_string(dir.path().join("taken")).unwrap(),
            "x"
        );
    }
}
