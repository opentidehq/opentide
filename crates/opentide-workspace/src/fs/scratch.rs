//! Verus: out of scope (rule 4): a map of paths to bytes held in memory over another filesystem; held by tests.
//!
//! A filesystem that writes to memory over another: what a run that must
//! not write reads its own writes back from. `deploy --dry-run` folds the
//! inflight records through one, so it plans as the deploy will after its
//! fold, and the disk is left as it was.

use std::collections::HashMap;
use std::ffi::OsString;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use super::{DirEntry, EntryKind, FileSystem, Stamp, WriteError, WriteFs};

/// *base*, with every write and removal kept in memory: a file written is
/// read back with its new bytes and listed in its folder, a file removed is
/// gone, and *base* itself is never written.
pub struct Scratch {
    base: Arc<dyn FileSystem>,
    /// Each path written or removed, by the path *base* resolves it to.
    changed: Mutex<HashMap<PathBuf, Held>>,
}

/// What a [`Scratch`] holds for a path.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Held {
    /// Written, with these bytes.
    Written(Vec<u8>),
    /// Removed.
    Removed,
}

impl std::fmt::Debug for Scratch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Scratch")
            .field("changed", &self.changed().len())
            .finish_non_exhaustive()
    }
}

impl Scratch {
    /// *base* with nothing written yet.
    #[must_use]
    pub fn new(base: Arc<dyn FileSystem>) -> Self {
        Self {
            base,
            changed: Mutex::default(),
        }
    }

    /// Whether nothing was written or removed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.changed().is_empty()
    }

    /// The same writes and removals over *base* instead: what a run that
    /// read the disk and then reopened its workspace on another filesystem
    /// (an overlay of its own) reads them over.
    #[must_use]
    pub fn rebase(self, base: Arc<dyn FileSystem>) -> Self {
        let changed = self
            .changed
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner);
        Self {
            base,
            changed: Mutex::new(changed),
        }
    }

    fn changed(&self) -> MutexGuard<'_, HashMap<PathBuf, Held>> {
        // A panic while the map was held cannot leave it half written: every
        // change is one insert.
        self.changed.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// What the scratch holds for *path*; `None` as *base* has it.
    fn held(&self, path: &Path) -> Option<Held> {
        self.changed().get(&self.base.resolve(path)).cloned()
    }

    fn put(&self, path: &Path, bytes: Held) {
        let key = self.base.resolve(path);
        self.changed().insert(key, bytes);
    }

    /// Whether a file written here lies under the folder *folder* (already
    /// resolved), at any depth.
    fn holds_under(&self, folder: &Path) -> bool {
        self.changed().iter().any(|(path, held)| {
            matches!(held, Held::Written(_)) && path.starts_with(folder) && path != folder
        })
    }
}

fn not_found(path: &Path) -> io::Error {
    io::Error::new(
        io::ErrorKind::NotFound,
        format!("{} was removed", path.display()),
    )
}

impl FileSystem for Scratch {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        match self.held(path) {
            Some(Held::Written(bytes)) => Ok(bytes),
            Some(Held::Removed) => Err(not_found(path)),
            None => self.base.read(path),
        }
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        match self.held(path) {
            Some(Held::Written(_)) => Ok(EntryKind::File),
            Some(Held::Removed) => Err(not_found(path)),
            None => match self.base.kind(path) {
                // A folder only this scratch's files are in.
                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                    if self.holds_under(&self.base.resolve(path)) {
                        Ok(EntryKind::Dir)
                    } else {
                        Err(error)
                    }
                }
                other => other,
            },
        }
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        let folder = self.base.resolve(path);
        let listed = self.base.read_dir(path);
        let mut entries = match &listed {
            Ok(entries) => entries.clone(),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Vec::new(),
            Err(_) => return listed,
        };
        let changed = self.changed();
        // What was removed here is gone from the listing. The keys are
        // resolved paths: an entry that is a link is keyed by its target.
        entries.retain(|entry| {
            changed.get(&self.base.resolve(&path.join(&entry.file_name))) != Some(&Held::Removed)
        });
        // What was written here, or in a folder under it, is listed.
        for (written, held) in changed.iter() {
            if *held == Held::Removed {
                continue;
            }
            let Ok(rest) = written.strip_prefix(&folder) else {
                continue;
            };
            let mut parts = rest.components();
            let Some(first) = parts.next() else {
                continue;
            };
            let name: OsString = first.as_os_str().to_owned();
            if entries.iter().any(|entry| entry.file_name == name) {
                continue;
            }
            let kind = if parts.next().is_some() {
                EntryKind::Dir
            } else {
                EntryKind::File
            };
            entries.push(DirEntry {
                name: name.to_string_lossy().into_owned(),
                file_name: name,
                kind,
                symlink: false,
            });
        }
        if entries.is_empty()
            && let Err(error) = listed
        {
            return Err(error);
        }
        Ok(entries)
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        self.base.resolve(path)
    }

    fn stamp(&self, path: &Path) -> io::Result<Stamp> {
        match self.held(path) {
            Some(Held::Written(bytes)) => Ok(Stamp::of_bytes(&bytes)),
            Some(Held::Removed) => Err(not_found(path)),
            None => self.base.stamp(path),
        }
    }
}

impl WriteFs for Scratch {
    fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
        let current = self.read(path).map_err(WriteError::Io)?;
        if current != before {
            return Err(WriteError::Changed);
        }
        self.put(path, Held::Written(after.to_vec()));
        Ok(())
    }

    fn rename_file(&self, from: &Path, to: &Path) -> io::Result<()> {
        let bytes = self.read(from)?;
        if !self.same_file(from, to) {
            self.put(from, Held::Removed);
        }
        self.put(to, Held::Written(bytes));
        Ok(())
    }

    fn same_file(&self, a: &Path, b: &Path) -> bool {
        self.base.resolve(a) == self.base.resolve(b) && self.kind(a).is_ok()
    }

    fn write_durable(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.put(path, Held::Written(bytes.to_vec()));
        Ok(())
    }

    fn remove_durable(&self, path: &Path) -> io::Result<()> {
        self.put(path, Held::Removed);
        Ok(())
    }
}

#[cfg(test)]
#[path = "scratch_tests.rs"]
mod tests;
