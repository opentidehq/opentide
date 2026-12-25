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
use std::path::{Component, Path, PathBuf};

use opentide_workspace::fs::{DirEntry, EntryKind, FileSystem, OsFs};

/// The folder that is trusted, relative to the workspace.
pub const FOLDER: &str = ".opentide/configurations";

/// The disk, with [`FOLDER`] as the base held it.
///
/// Whether a path is in the folder is decided from the path's words alone
/// (`.` and `..` folded, no link followed): a link the change commits there is
/// a changed entry, never a way out of the folder, and nothing under it is
/// ever read from the disk.
#[derive(Debug)]
pub struct Trusted {
    disk: OsFs,
    /// The trusted folder, as the workspace root is spelled and as it resolves.
    zones: Vec<PathBuf>,
    /// Each file the base holds in it, by path relative to the folder.
    files: BTreeMap<PathBuf, Vec<u8>>,
}

/// `path` with `.` and `..` folded, following nothing on the disk.
fn lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

impl Trusted {
    /// The workspace at `root` with the base's `files` (paths relative to
    /// `root`, as git lists them) in [`FOLDER`].
    pub fn new(root: &Path, files: Vec<(String, Vec<u8>)>) -> Self {
        let disk = OsFs;
        // The root itself is the user's (it may be reached through a link);
        // what is under it is not.
        let mut zones = vec![
            lexical(&root.join(FOLDER)),
            lexical(&disk.resolve(root).join(FOLDER)),
        ];
        zones.dedup();
        let files = files
            .into_iter()
            .filter_map(|(path, bytes)| {
                let rest = lexical(Path::new(&path))
                    .strip_prefix(FOLDER)
                    .ok()?
                    .to_path_buf();
                Some((rest, bytes))
            })
            .collect();
        Self { disk, zones, files }
    }

    /// The path under the folder, when `path` is in it.
    fn inside(&self, path: &Path) -> Option<PathBuf> {
        let path = lexical(path);
        self.zones
            .iter()
            .find_map(|zone| path.strip_prefix(zone).ok().map(Path::to_path_buf))
    }
}

impl FileSystem for Trusted {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        match self.inside(path) {
            Some(rest) => self
                .files
                .get(&rest)
                .cloned()
                .ok_or_else(|| io::ErrorKind::NotFound.into()),
            None => self.disk.read(path),
        }
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        let Some(rest) = self.inside(path) else {
            return self.disk.kind(path);
        };
        if self.files.contains_key(&rest) {
            Ok(EntryKind::File)
        } else if self.files.keys().any(|file| file.starts_with(&rest)) {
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
        if self.inside(path).is_some() {
            return lexical(path);
        }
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

    /// A link in the working tree, in the folder, never leads out of it: the
    /// folder is the base's whatever the disk holds, a link to a file, to a
    /// sub-folder or to the whole folder alike.
    #[cfg(unix)]
    #[test]
    fn a_link_in_the_folder_is_not_followed() {
        use std::os::unix::fs::symlink;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("objects/evil")).unwrap();
        std::fs::write(
            root.join("objects/loose.toml"),
            "[budget]\ndaily_mean = 100\n",
        )
        .unwrap();
        std::fs::write(
            root.join("objects/evil/sentinel.toml"),
            "[platform]\nevil\n",
        )
        .unwrap();
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        symlink(
            "../../objects/loose.toml",
            root.join(".opentide/configurations/backtest.toml"),
        )
        .unwrap();
        symlink(
            "../../objects/evil",
            root.join(".opentide/configurations/platforms"),
        )
        .unwrap();
        let fs = trusted(root);
        let zone = root.join(".opentide/configurations");
        assert_eq!(
            fs.read(&zone.join("backtest.toml")).unwrap(),
            b"[budget]\ndaily_mean = 1\n"
        );
        assert_eq!(
            fs.read(&zone.join("platforms/sentinel.toml")).unwrap(),
            b"[platform]\n"
        );
        assert_eq!(fs.kind(&zone.join("platforms")).unwrap(), EntryKind::Dir);
        // A path that climbs out and back in is the same path.
        assert_eq!(
            fs.read(&zone.join("platforms/../backtest.toml")).unwrap(),
            b"[budget]\ndaily_mean = 1\n"
        );
    }

    #[test]
    fn a_base_file_named_with_a_leading_dot_is_held() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let fs = Trusted::new(
            root,
            vec![(
                "./.opentide/configurations/lint.toml".to_owned(),
                b"base\n".to_vec(),
            )],
        );
        let file = root.join(".opentide/configurations/lint.toml");
        assert_eq!(fs.read(&file).unwrap(), b"base\n");
        assert_eq!(
            fs.read_dir(&file).unwrap_err().kind(),
            io::ErrorKind::NotFound,
            "a file is no folder"
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_path_in_the_folder_resolves_without_following_a_link() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
        std::fs::write(root.join("elsewhere.toml"), "x\n").unwrap();
        let linked = root.join(".opentide/configurations/backtest.toml");
        std::os::unix::fs::symlink("../../elsewhere.toml", &linked).unwrap();
        let fs = trusted(root);
        assert_eq!(
            fs.resolve(&root.join(".opentide/configurations/platforms/../backtest.toml")),
            linked
        );
    }
}
