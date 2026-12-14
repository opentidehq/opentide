//! The trusted configuration (`specs/backtest.md`, Layers and trust): with
//! `--changed`, the whole `.opentide/configurations` folder is read from the
//! **base** of the change, `backtest.toml` and the platforms' files included, so
//! a pull request can raise neither its own budget nor its own tenants'
//! settings, and an exception it adds never applies to itself. The command
//! reads the base with git; it does not rely on a CI step having restored the
//! folder.
//!
//! [`Trusted`] is a view of the disk in which that folder is the base's: a file
//! the base has is read from the base, and one it lacks is not there, whatever
//! the working tree holds. Everything else is the disk.

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use opentide_workspace::fs::{DirEntry, EntryKind, FileSystem, OsFs};

/// The folder that is trusted, relative to the workspace.
pub const FOLDER: &str = ".opentide/configurations";

/// The disk, with [`FOLDER`] as the base held it.
#[derive(Debug)]
pub struct Trusted {
    disk: OsFs,
    /// The trusted folder, resolved.
    zone: PathBuf,
    /// Each file the base holds in it, by absolute path.
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Trusted {
    /// The workspace at `root` with the base's `files` (paths relative to
    /// `root`, as git lists them) in [`FOLDER`].
    pub fn new(root: &Path, files: Vec<(String, Vec<u8>)>) -> Self {
        let disk = OsFs;
        let zone = disk.resolve(&root.join(FOLDER));
        let files = files
            .into_iter()
            .map(|(path, bytes)| (disk.resolve(&root.join(path)), bytes))
            .collect();
        Self { disk, zone, files }
    }

    fn inside(&self, path: &Path) -> Option<PathBuf> {
        let path = self.disk.resolve(path);
        path.starts_with(&self.zone).then_some(path)
    }
}

impl FileSystem for Trusted {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        match self.inside(path) {
            Some(path) => self
                .files
                .get(&path)
                .cloned()
                .ok_or_else(|| io::ErrorKind::NotFound.into()),
            None => self.disk.read(path),
        }
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        let Some(path) = self.inside(path) else {
            return self.disk.kind(path);
        };
        if self.files.contains_key(&path) {
            Ok(EntryKind::File)
        } else if self.files.keys().any(|file| file.starts_with(&path)) {
            Ok(EntryKind::Dir)
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        let Some(path) = self.inside(path) else {
            return self.disk.read_dir(path);
        };
        let mut entries: BTreeMap<std::ffi::OsString, EntryKind> = BTreeMap::new();
        for file in self.files.keys() {
            let Ok(rest) = file.strip_prefix(&path) else {
                continue;
            };
            let mut parts = rest.components();
            let Some(first) = parts.next() else {
                continue;
            };
            let kind = if parts.next().is_some() {
                EntryKind::Dir
            } else {
                EntryKind::File
            };
            entries.insert(first.as_os_str().to_owned(), kind);
        }
        if entries.is_empty() {
            return Err(io::ErrorKind::NotFound.into());
        }
        Ok(entries
            .into_iter()
            .map(|(file_name, kind)| DirEntry {
                name: file_name.to_string_lossy().into_owned(),
                file_name,
                kind,
                symlink: false,
            })
            .collect())
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        self.disk.resolve(path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn trusted(dir: &Path) -> Trusted {
        Trusted::new(
            dir,
            vec![
                (
                    ".opentide/configurations/backtest.toml".to_owned(),
                    b"[budget]\ndaily_mean = 1\n".to_vec(),
                ),
                (
                    ".opentide/configurations/platforms/sentinel.toml".to_owned(),
                    b"[platform]\n".to_vec(),
                ),
            ],
        )
    }

    /// A file the base holds is read from the base whatever the working tree
    /// holds; a file only the working tree has is not there; a file outside
    /// the folder is the disk's.
    #[test]
    fn the_folder_is_the_bases_and_the_rest_is_the_disk() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        std::fs::write(
            root.join(".opentide/configurations/backtest.toml"),
            "[budget]\ndaily_mean = 99\n",
        )
        .unwrap();
        std::fs::write(
            root.join(".opentide/configurations/lint.toml"),
            "head only\n",
        )
        .unwrap();
        std::fs::write(root.join("README.md"), "disk\n").unwrap();
        let fs = trusted(root);
        assert_eq!(
            fs.read(&root.join(".opentide/configurations/backtest.toml"))
                .unwrap(),
            b"[budget]\ndaily_mean = 1\n"
        );
        assert_eq!(
            fs.read(&root.join(".opentide/configurations/lint.toml"))
                .unwrap_err()
                .kind(),
            io::ErrorKind::NotFound
        );
        assert_eq!(fs.read(&root.join("README.md")).unwrap(), b"disk\n");
    }

    #[test]
    fn the_folder_lists_what_the_base_holds() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        std::fs::write(
            root.join(".opentide/configurations/lint.toml"),
            "head only\n",
        )
        .unwrap();
        let fs = trusted(root);
        let zone = root.join(".opentide/configurations");
        let mut names: Vec<(String, EntryKind)> = fs
            .read_dir(&zone)
            .unwrap()
            .into_iter()
            .map(|entry| (entry.name, entry.kind))
            .collect();
        names.sort_by(|a, b| a.0.cmp(&b.0));
        assert_eq!(
            names,
            vec![
                ("backtest.toml".to_owned(), EntryKind::File),
                ("platforms".to_owned(), EntryKind::Dir),
            ]
        );
        assert_eq!(fs.kind(&zone).unwrap(), EntryKind::Dir);
        assert_eq!(fs.kind(&zone.join("platforms")).unwrap(), EntryKind::Dir);
        assert_eq!(
            fs.kind(&zone.join("lint.toml")).unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
    }

    /// A base with nothing in the folder has no folder: nothing is trusted,
    /// whatever the working tree holds.
    #[test]
    fn a_base_without_the_folder_has_none() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        std::fs::write(root.join(".opentide/configurations/backtest.toml"), "x\n").unwrap();
        let fs = Trusted::new(root, Vec::new());
        let zone = root.join(".opentide/configurations");
        assert_eq!(fs.kind(&zone).unwrap_err().kind(), io::ErrorKind::NotFound);
        assert!(fs.read_dir(&zone).is_err());
    }
}
