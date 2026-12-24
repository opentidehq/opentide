//! Which files are objects (workspace 1.3, #584).
//!
//! An object is a YAML file directly in its family's folder. A YAML file in a
//! subfolder is listed as nested and never read. Names are matched
//! case-sensitively: `.yaml` and `.yml`, but not `.debug.yaml` or
//! `.debug.yml`, which are scratch output.
//!
//! What is there and cannot be read is never taken for absent: a symbolic
//! link to nothing under an object name is listed (and fails to read, a load
//! error), and a folder that cannot be listed is a load error.

use std::io;
use std::path::{Path, PathBuf};

use crate::fs::{EntryKind, FileSystem};

/// Suffixes an object file may carry.
pub const OBJECT_SUFFIXES: [&str; 2] = [".yaml", ".yml"];
/// Scratch output some tools write next to objects; never an object.
pub const DEBUG_SUFFIXES: [&str; 2] = [".debug.yaml", ".debug.yml"];
/// How deep a walk under an object folder goes: a bound that only keeps a
/// pathological tree from exhausting memory.
pub const MAX_DEPTH: usize = 64;

/// Whether `name` is an object file name: `*.yaml` or `*.yml`, not
/// `*.debug.yaml` or `*.debug.yml`.
pub fn is_object_file_name(name: &str) -> bool {
    OBJECT_SUFFIXES.iter().any(|suffix| name.ends_with(suffix))
        && !DEBUG_SUFFIXES.iter().any(|suffix| name.ends_with(suffix))
}

/// The object files directly in a folder, and those in its subfolders, each
/// sorted component by component.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Scan {
    /// Objects.
    pub files: Vec<PathBuf>,
    /// YAML files in subfolders: not objects.
    pub nested: Vec<PathBuf>,
    /// The objects that are symbolic links: a change to what one points at
    /// changes the object.
    pub links: Vec<PathBuf>,
    /// Subfolders that could not be listed, and why.
    pub unreadable: Vec<(PathBuf, String)>,
}

/// Why an object folder was not scanned.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FolderProblem {
    /// It does not exist: normal before the first `generate`.
    Missing,
    /// It is a file, or something else that is not a folder.
    NotADirectory,
    /// It cannot be read.
    Unreadable(String),
}

/// Scans the object folder `dir`. A subfolder that cannot be listed is named
/// in [`Scan::unreadable`] (a hidden one is skipped); a linked subfolder is
/// not entered.
///
/// # Errors
///
/// A [`FolderProblem`]: the folder is missing, not a folder, or unreadable.
pub fn scan(fs: &dyn FileSystem, dir: &Path) -> Result<Scan, FolderProblem> {
    scan_with(fs, dir, is_object_file_name)
}

/// [`scan`], with debug output (`*.debug.yaml`) among the files: `lint`
/// names it, so `lint --fix` keeps its `.debug` suffix
/// (`scan_object_dir(include_debug=True)`).
///
/// # Errors
///
/// As [`scan`].
pub fn scan_including_debug(fs: &dyn FileSystem, dir: &Path) -> Result<Scan, FolderProblem> {
    scan_with(fs, dir, |name| {
        OBJECT_SUFFIXES.iter().any(|suffix| name.ends_with(suffix))
    })
}

fn scan_with(
    fs: &dyn FileSystem,
    dir: &Path,
    is_object: fn(&str) -> bool,
) -> Result<Scan, FolderProblem> {
    match fs.kind_if_present(dir) {
        Ok(Some(EntryKind::Dir)) => {}
        Ok(Some(_)) => return Err(FolderProblem::NotADirectory),
        Ok(None) => return Err(FolderProblem::Missing),
        Err(error) => return Err(FolderProblem::Unreadable(error.to_string())),
    }
    let top = fs
        .read_dir(dir)
        .map_err(|error| FolderProblem::Unreadable(error.to_string()))?;
    let mut scan = Scan::default();
    let mut stack = vec![(dir.to_path_buf(), top, 0usize)];
    while let Some((folder, entries, depth)) = stack.pop() {
        for entry in entries {
            let path = folder.join(&entry.file_name);
            if entry.kind == EntryKind::Dir && !entry.symlink && depth < MAX_DEPTH {
                match fs.read_dir(&path) {
                    Ok(children) => stack.push((path.clone(), children, depth + 1)),
                    // Removed since it was listed.
                    Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                    Err(_) if entry.name.starts_with('.') => {}
                    Err(error) => scan.unreadable.push((path.clone(), error.to_string())),
                }
            }
            // A link to nothing, or a file that cannot be examined, directly
            // in the folder: listed, so that reading it says why it cannot
            // be. `.#name` is an editor's lock, a link to nothing by design.
            let broken = entry.kind == EntryKind::Other
                && depth == 0
                && !entry.name.starts_with(".#")
                && fs.kind(&path).is_err();
            if !(entry.kind == EntryKind::File || broken) || !is_object(&entry.name) {
                continue;
            }
            if depth == 0 {
                if entry.symlink {
                    scan.links.push(path.clone());
                }
                scan.files.push(path);
            } else {
                scan.nested.push(path);
            }
        }
    }
    scan.files.sort();
    scan.nested.sort();
    scan.links.sort();
    scan.unreadable.sort();
    Ok(scan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::MemoryFs;

    #[test]
    fn object_names_are_case_sensitive_and_skip_debug_output() {
        for name in ["r.yaml", "r.yml", "a.b.yaml", ".hidden.yaml"] {
            assert!(is_object_file_name(name), "{name}");
        }
        for name in ["r.YAML", "r.json", "r.debug.yaml", "r.debug.yml", "yaml"] {
            assert!(!is_object_file_name(name), "{name}");
        }
    }

    #[test]
    fn direct_children_are_objects_and_deeper_files_are_nested() {
        let fs = MemoryFs::new();
        fs.write("/w/rules/b.yaml", "");
        fs.write("/w/rules/a.yml", "");
        fs.write("/w/rules/x.debug.yaml", "");
        fs.write("/w/rules/notes.md", "");
        fs.write("/w/rules/team/c.yaml", "");
        fs.write("/w/rules/team/deep/d.yaml", "");
        fs.create_dir("/w/rules/dir.yaml");
        let found = scan(&fs, Path::new("/w/rules")).unwrap();
        assert_eq!(
            found.files,
            [
                PathBuf::from("/w/rules/a.yml"),
                PathBuf::from("/w/rules/b.yaml")
            ]
        );
        assert_eq!(
            found.nested,
            [
                PathBuf::from("/w/rules/team/c.yaml"),
                PathBuf::from("/w/rules/team/deep/d.yaml")
            ]
        );
    }

    #[test]
    fn lint_scans_debug_output_too() {
        let fs = MemoryFs::new();
        fs.write("/w/rules/b.yaml", "");
        fs.write("/w/rules/x.debug.yaml", "");
        fs.write("/w/rules/team/y.debug.yml", "");
        let found = scan_including_debug(&fs, Path::new("/w/rules")).unwrap();
        assert_eq!(
            found.files,
            [
                PathBuf::from("/w/rules/b.yaml"),
                PathBuf::from("/w/rules/x.debug.yaml")
            ]
        );
        assert_eq!(found.nested, [PathBuf::from("/w/rules/team/y.debug.yml")]);
    }

    #[test]
    fn a_folder_that_is_missing_or_a_file_is_a_problem() {
        let fs = MemoryFs::new();
        fs.write("/w/file", "");
        assert_eq!(scan(&fs, Path::new("/w/none")), Err(FolderProblem::Missing));
        assert_eq!(
            scan(&fs, Path::new("/w/file")),
            Err(FolderProblem::NotADirectory)
        );
    }

    /// A folder whose kind cannot be read: permission denied.
    struct Denied;

    impl FileSystem for Denied {
        fn read(&self, _: &Path) -> io::Result<Vec<u8>> {
            Err(io::ErrorKind::PermissionDenied.into())
        }
        fn kind(&self, _: &Path) -> io::Result<EntryKind> {
            Err(io::Error::new(io::ErrorKind::PermissionDenied, "denied"))
        }
        fn read_dir(&self, _: &Path) -> io::Result<Vec<crate::fs::DirEntry>> {
            Err(io::ErrorKind::PermissionDenied.into())
        }
        fn resolve(&self, path: &Path) -> PathBuf {
            path.to_path_buf()
        }
    }

    #[test]
    fn a_folder_that_cannot_be_looked_at_is_unreadable_not_missing() {
        // #1614: only "not found" is missing.
        assert_eq!(
            scan(&Denied, Path::new("/w/rules")),
            Err(FolderProblem::Unreadable("denied".to_owned()))
        );
    }

    #[test]
    fn the_walk_stops_at_the_depth_bound() {
        // #1614: a folder `MAX_DEPTH` deep is read; one deeper is not.
        let fs = MemoryFs::new();
        let mut folder = PathBuf::from("/w/rules");
        for level in 1..=MAX_DEPTH + 1 {
            folder.push(format!("d{level}"));
            fs.write(folder.join(format!("at{level}.yaml")), "");
        }
        let found = scan(&fs, Path::new("/w/rules")).unwrap();
        assert_eq!(found.nested.len(), MAX_DEPTH);
        assert!(
            found
                .nested
                .iter()
                .any(|path| path.ends_with(format!("at{MAX_DEPTH}.yaml")))
        );
        let deeper = format!("at{}.yaml", MAX_DEPTH + 1);
        assert!(!found.nested.iter().any(|path| path.ends_with(&deeper)));
    }
}
