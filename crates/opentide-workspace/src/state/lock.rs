//! The lock a run that sends holds on the workspace's deployment state.
//!
//! Two `opentide deploy` runs of one workspace that overlap each read the
//! state before either has written it, so both see a new rule as new and both
//! create it (#4023): on a platform that keeps no id (Elastic) the tenant ends
//! with the rule twice, on one that does (Graylog) it holds a rule no shard
//! names. The run therefore takes an exclusive advisory lock on the
//! workspace for the whole of its plan and its sends; a second run waits for
//! the first to end. The lock is the operating system's (`flock`,
//! `LockFileEx`) on a file of the workspace's cache folder, so it is released
//! when the holder ends, however it ends: a killed run leaves no stale lock.
//!
//! One lock for the whole workspace, not one per platform or tenant: a shard
//! is one rule's file and binds it on every platform and tenant at once, so a
//! run on another tenant still rewrites the shards this run reads.

use std::fs::{File, OpenOptions, TryLockError};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The lock file, relative to the workspace. `.opentide/cache/` is the
/// folder `opentide setup` ignores and a run may delete: the file holds
/// nothing, only the lock.
pub const LOCK_FILE: &str = ".opentide/cache/deploy.lock";

/// How often a waiting run tries again.
const POLL: Duration = Duration::from_millis(100);

/// The lock file of the workspace at `workspace`.
pub fn lock_path(workspace: &Path) -> PathBuf {
    workspace.join(LOCK_FILE)
}

/// Why the lock was not taken.
#[derive(Debug, thiserror::Error)]
pub enum LockError {
    /// The run was interrupted while it waited.
    #[error("interrupted while waiting for another deploy of this workspace")]
    Interrupted,
    /// The lock file could not be created or locked (a read-only folder, a
    /// file system with no locks): the run goes on without it.
    #[error("cannot lock {}: {source}", path.display())]
    Unavailable {
        /// The lock file.
        path: PathBuf,
        /// What the system answered.
        source: std::io::Error,
    },
}

/// The lock, held until it is dropped.
#[derive(Debug)]
pub struct DeployLock {
    // Closing the file releases the lock.
    _file: File,
    waited: bool,
}

impl DeployLock {
    /// Whether the run waited for another to end before it got the lock.
    pub fn waited(&self) -> bool {
        self.waited
    }
}

/// Takes the lock of the workspace at `workspace`, waiting while another run
/// holds it. `on_wait` is called once, with the lock file, when this run
/// starts to wait; `interrupted` is asked between tries.
///
/// # Errors
///
/// [`LockError::Interrupted`] when `interrupted` answered while waiting;
/// [`LockError::Unavailable`] when the file cannot be locked at all.
pub fn acquire(
    workspace: &Path,
    interrupted: &dyn Fn() -> bool,
    on_wait: &mut dyn FnMut(&Path),
) -> Result<DeployLock, LockError> {
    let path = lock_path(workspace);
    let unavailable = |source| LockError::Unavailable {
        path: path.clone(),
        source,
    };
    if let Some(folder) = path.parent() {
        std::fs::create_dir_all(folder).map_err(unavailable)?;
    }
    let file = OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
        .map_err(unavailable)?;
    let mut waited = false;
    loop {
        match file.try_lock() {
            Ok(()) => {
                return Ok(DeployLock {
                    _file: file,
                    waited,
                });
            }
            Err(TryLockError::WouldBlock) => {
                if !waited {
                    waited = true;
                    on_wait(&path);
                }
                if interrupted() {
                    return Err(LockError::Interrupted);
                }
                std::thread::sleep(POLL);
            }
            Err(TryLockError::Error(source)) => return Err(unavailable(source)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, Ordering};

    fn workspace() -> tempfile::TempDir {
        tempfile::tempdir().expect("a temporary workspace")
    }

    #[test]
    fn the_lock_is_a_file_of_the_cache_folder() {
        assert_eq!(
            lock_path(Path::new("/w")),
            Path::new("/w/.opentide/cache/deploy.lock")
        );
    }

    #[test]
    fn a_free_lock_is_taken_without_waiting() {
        let dir = workspace();
        let mut asked = false;
        let held = acquire(dir.path(), &|| false, &mut |_| asked = true).expect("the lock");
        assert!(!held.waited());
        assert!(!asked);
        assert!(lock_path(dir.path()).is_file());
    }

    #[test]
    fn a_second_run_waits_until_the_first_drops_its_lock() {
        let dir = workspace();
        let first = acquire(dir.path(), &|| false, &mut |_| {}).expect("the first lock");
        let released = AtomicBool::new(false);
        std::thread::scope(|scope| {
            let waiting = scope.spawn(|| {
                let mut told = 0;
                let second =
                    acquire(dir.path(), &|| false, &mut |_| told += 1).expect("the second");
                // It got the lock only after the first was dropped.
                assert!(
                    released.load(Ordering::SeqCst),
                    "the lock was taken while held"
                );
                assert!(second.waited());
                assert_eq!(told, 1, "the wait is announced once");
            });
            std::thread::sleep(Duration::from_millis(400));
            released.store(true, Ordering::SeqCst);
            drop(first);
            waiting.join().expect("the waiting thread");
        });
    }

    #[test]
    fn a_run_interrupted_while_it_waits_gives_up() {
        let dir = workspace();
        let _first = acquire(dir.path(), &|| false, &mut |_| {}).expect("the first lock");
        let stop = AtomicBool::new(false);
        let outcome = std::thread::scope(|scope| {
            let waiting =
                scope.spawn(|| acquire(dir.path(), &|| stop.load(Ordering::SeqCst), &mut |_| {}));
            std::thread::sleep(Duration::from_millis(250));
            stop.store(true, Ordering::SeqCst);
            waiting.join().expect("the waiting thread")
        });
        assert!(
            matches!(outcome, Err(LockError::Interrupted)),
            "{outcome:?}"
        );
    }

    #[test]
    fn the_lock_is_free_again_once_dropped() {
        let dir = workspace();
        drop(acquire(dir.path(), &|| false, &mut |_| {}).expect("the first lock"));
        let again = acquire(dir.path(), &|| false, &mut |_| {}).expect("the lock again");
        assert!(!again.waited());
    }

    #[test]
    fn a_workspace_that_cannot_hold_the_file_is_unavailable() {
        let dir = workspace();
        // `.opentide` is a file: the cache folder cannot be made.
        std::fs::write(dir.path().join(".opentide"), "").expect("a file");
        let outcome = acquire(dir.path(), &|| false, &mut |_| {});
        assert!(
            matches!(outcome, Err(LockError::Unavailable { .. })),
            "{outcome:?}"
        );
    }
}
