//! Which objects a run validates: every object, or
//! the ones `--file`, `--uuid` and `--type` select.

use std::collections::{BTreeSet, HashSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};

use crate::fs::FileSystem;

/// One `--file` target: as given, its file name, and the absolute paths it
/// may mean (none for a bare file name, which matches by name anywhere).
#[derive(Debug, Clone, PartialEq, Eq)]
struct FileTarget {
    raw: String,
    name: String,
    paths: BTreeSet<PathBuf>,
}

/// What a run selects.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Scope {
    narrow: bool,
    /// Every `--file` target (stripped) and `--uuid`.
    targets: BTreeSet<String>,
    /// `targets` as a UUID is compared (RFC 0011): the argument without the blanks around it
    /// (it is typed), ASCII letters folded. The UUID of an object is compared as written.
    folded_targets: BTreeSet<String>,
    /// `--type`.
    object_types: BTreeSet<String>,
    file_names: BTreeSet<String>,
    file_paths: BTreeSet<PathBuf>,
    /// The file name of each of `file_paths`, when every one has one: a path
    /// that resolves to a target ends with one of them.
    file_path_names: Option<HashSet<OsString>>,
    file_targets: Vec<FileTarget>,
}

/// `--file`, `--uuid` and `--type`, as given.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Selection {
    /// `--file`, repeatable.
    pub files: Vec<String>,
    /// `--uuid`, repeatable.
    pub uuids: Vec<String>,
    /// `--type`, repeatable.
    pub types: Vec<String>,
}

impl Selection {
    /// Whether nothing narrows the run.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty() && self.uuids.is_empty() && self.types.is_empty()
    }
}

impl Scope {
    /// Every object.
    pub fn full() -> Self {
        Self::default()
    }

    /// The objects `selection` names. A relative `--file` is resolved
    /// against each of `roots` (the workspace and the working directory),
    /// since `--repo` lets the two differ.
    pub fn narrow(fs: &dyn FileSystem, selection: &Selection, roots: &[PathBuf]) -> Self {
        if selection.is_empty() {
            return Self::full();
        }
        let mut scope = Self {
            narrow: true,
            object_types: selection.types.iter().cloned().collect(),
            ..Self::default()
        };
        let files: BTreeSet<&String> = selection.files.iter().collect();
        for raw in files {
            scope.targets.insert(raw.trim().to_owned());
            let (name, paths) = variants(fs, raw, roots);
            if paths.is_empty() {
                scope.file_names.insert(name.clone());
            } else {
                scope.file_paths.extend(paths.iter().cloned());
            }
            scope.file_targets.push(FileTarget {
                raw: raw.clone(),
                name,
                paths,
            });
        }
        scope.targets.extend(selection.uuids.iter().cloned());
        scope.folded_targets = scope
            .targets
            .iter()
            .map(|target| opentide_core::ids::fold_case(target.trim()).into_owned())
            .collect();
        scope.file_path_names = scope
            .file_paths
            .iter()
            .map(|path| path.file_name().map(OsString::from))
            .collect();
        scope
    }

    /// Whether every object is selected.
    pub fn is_full(&self) -> bool {
        !self.narrow
    }

    /// Whether `--file`, `--uuid` or `--type` narrows the run.
    pub fn has_filter(&self) -> bool {
        self.narrow && !(self.targets.is_empty() && self.object_types.is_empty())
    }

    /// Whether `--file` was given.
    pub fn has_file_targets(&self) -> bool {
        !self.file_targets.is_empty()
    }

    /// Whether `--file` or `--uuid` was given.
    pub fn has_targets(&self) -> bool {
        !self.targets.is_empty()
    }

    /// `--file` and `--uuid`, sorted.
    pub fn targets(&self) -> Vec<String> {
        self.targets.iter().cloned().collect()
    }

    /// `--type`, sorted.
    pub fn object_types(&self) -> Vec<String> {
        self.object_types.iter().cloned().collect()
    }

    /// Whether `--type` leaves out `family`.
    pub fn excludes_type(&self, family: &str) -> bool {
        !self.object_types.is_empty() && !self.object_types.contains(family)
    }

    /// Whether a `--file` target selects the file at `path`.
    pub fn matches_file(&self, fs: &dyn FileSystem, path: &Path) -> bool {
        self.matches_file_with(path, || fs.resolve(path))
    }

    /// [`matches_file`](Self::matches_file), with `resolve` giving `path`
    /// resolved, called only when a `--file` target names a path.
    pub fn matches_file_with(&self, path: &Path, resolve: impl FnOnce() -> PathBuf) -> bool {
        self.matches_file_keeping(path, false, resolve)
    }

    /// [`matches_file_with`](Self::matches_file_with); `name_kept` says that
    /// `resolve` gives a path with the file name `path` has (a folder of it
    /// resolved, but not a link to another file), so a file that no target's
    /// path ends with is not resolved at all.
    fn matches_file_keeping(
        &self,
        path: &Path,
        name_kept: bool,
        resolve: impl FnOnce() -> PathBuf,
    ) -> bool {
        if !self.file_paths.is_empty()
            && (!name_kept || self.may_name(path))
            && self.names_path(&resolve())
        {
            return true;
        }
        !self.file_names.is_empty()
            && file_name(path).is_some_and(|name| self.file_names.contains(&name))
    }

    /// Whether a target's path ends with `path`'s file name: the one thing a
    /// path that resolves to a target has in common with it.
    fn may_name(&self, path: &Path) -> bool {
        match (&self.file_path_names, path.file_name()) {
            (Some(names), Some(name)) => names.contains(name),
            _ => true,
        }
    }

    /// Whether a `--file` target names `path` (resolved). A run asks it for
    /// each object, and a few targets are compared one by one: a path's
    /// order compares it from its first component, and every object's
    /// shares a long prefix with the target (#2122). The answer is the
    /// set's either way.
    fn names_path(&self, path: &Path) -> bool {
        const COMPARED: usize = 16;
        if self.file_paths.len() <= COMPARED {
            self.file_paths.iter().any(|named| named == path)
        } else {
            self.file_paths.contains(path)
        }
    }

    /// Whether the object `uuid` of `family` in `path` is selected.
    pub fn includes_object(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        family: &str,
        path: &Path,
    ) -> bool {
        self.includes_object_with(uuid, family, path, || fs.resolve(path))
    }

    /// [`includes_object`](Self::includes_object), with `resolve` giving
    /// `path` resolved, called only when a `--file` target names a path.
    pub fn includes_object_with(
        &self,
        uuid: &str,
        family: &str,
        path: &Path,
        resolve: impl FnOnce() -> PathBuf,
    ) -> bool {
        self.includes_object_keeping(uuid, family, path, false, resolve)
    }

    /// [`includes_object_with`](Self::includes_object_with) for a listed
    /// object file whose resolved path keeps its file name
    /// ([`matches_file_keeping`](Self::matches_file_keeping)).
    pub(crate) fn includes_listed_object_with(
        &self,
        uuid: &str,
        family: &str,
        path: &Path,
        resolve: impl FnOnce() -> PathBuf,
    ) -> bool {
        self.includes_object_keeping(uuid, family, path, true, resolve)
    }

    fn includes_object_keeping(
        &self,
        uuid: &str,
        family: &str,
        path: &Path,
        name_kept: bool,
        resolve: impl FnOnce() -> PathBuf,
    ) -> bool {
        if !self.narrow {
            return true;
        }
        if self.excludes_type(family) {
            return false;
        }
        if self.targets.is_empty() {
            return !self.object_types.is_empty();
        }
        // A `--uuid` names an object in any ASCII case, and the object's own UUID is as written:
        // blanks around it are part of it (RFC 0011), as in `dry-run`.
        self.folded_targets
            .contains(opentide_core::ids::fold_case(uuid).as_ref())
            || self.matches_file_keeping(path, name_kept, resolve)
    }

    /// The `--file` targets, as given, that name a path (not a bare file name)
    /// where nothing exists on disk.
    pub fn missing_file_targets(&self, fs: &dyn FileSystem) -> Vec<String> {
        self.file_targets
            .iter()
            .filter(|target| {
                !target.paths.is_empty() && target.paths.iter().all(|path| {
                        matches!(fs.kind(path), Err(error) if error.kind() == std::io::ErrorKind::NotFound)
                    })
            })
            .map(|target| target.raw.clone())
            .collect()
    }

    /// Whether the run selects by anything other than the `--file` targets
    /// in `missing`: a `--uuid`, a `--type`, or another `--file`.
    pub fn selects_beyond(&self, missing: &[String]) -> bool {
        !self.object_types.is_empty()
            || self
                .targets
                .iter()
                .any(|target| !self.file_targets.iter().any(|f| f.raw.trim() == target))
            || self
                .file_targets
                .iter()
                .any(|target| !missing.contains(&target.raw))
    }

    /// The `--file` targets, as given, that select none of `files`.
    pub fn unmatched_file_targets(&self, fs: &dyn FileSystem, files: &[&Path]) -> Vec<String> {
        self.file_targets
            .iter()
            .filter(|target| {
                !files.iter().any(|path| {
                    if target.paths.is_empty() {
                        file_name(path).as_deref() == Some(target.name.as_str())
                    } else {
                        target.paths.contains(&fs.resolve(path))
                    }
                })
            })
            .map(|target| target.raw.clone())
            .collect()
    }
}

fn file_name(path: &Path) -> Option<String> {
    path.file_name()
        .map(|name| name.to_string_lossy().into_owned())
}

/// `(file name, absolute candidates)` of a `--file` target; no candidates
/// for a bare file name.
fn variants(fs: &dyn FileSystem, target: &str, roots: &[PathBuf]) -> (String, BTreeSet<PathBuf>) {
    let raw = target.trim();
    let path = Path::new(raw);
    let name = file_name(path).unwrap_or_default();
    if raw.is_empty() || raw == "." || (name == raw && !path.is_absolute()) {
        return (raw.to_owned(), BTreeSet::new());
    }
    if path.is_absolute() {
        return (name, BTreeSet::from([fs.resolve(path)]));
    }
    let paths = roots
        .iter()
        .map(|root| fs.resolve(&root.join(path)))
        .collect();
    (name, paths)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::MemoryFs;

    fn scope(files: &[&str], uuids: &[&str], types: &[&str]) -> Scope {
        let own = |items: &[&str]| items.iter().map(|s| (*s).to_owned()).collect();
        Scope::narrow(
            &MemoryFs::new(),
            &Selection {
                files: own(files),
                uuids: own(uuids),
                types: own(types),
            },
            &[PathBuf::from("/w")],
        )
    }

    #[test]
    fn nothing_selected_is_the_full_scope() {
        let full = scope(&[], &[], &[]);
        assert!(full.is_full());
        assert!(full.includes_object(&MemoryFs::new(), "u", "rule", Path::new("/w/x.yaml")));
    }

    #[test]
    fn a_bare_name_matches_by_name_and_a_path_only_that_path() {
        let fs = MemoryFs::new();
        let bare = scope(&["x.yaml"], &[], &[]);
        assert!(bare.includes_object(&fs, "u", "rule", Path::new("/w/rules/x.yaml")));
        assert!(bare.includes_object(&fs, "u", "rule", Path::new("/w/other/x.yaml")));
        let path = scope(&["rules/x.yaml"], &[], &[]);
        assert!(path.includes_object(&fs, "u", "rule", Path::new("/w/rules/x.yaml")));
        assert!(!path.includes_object(&fs, "u", "rule", Path::new("/w/rules/team/x.yaml")));
        assert_eq!(
            path.unmatched_file_targets(&fs, &[Path::new("/w/rules/y.yaml")]),
            vec!["rules/x.yaml".to_owned()]
        );
    }

    /// #2122: a listed file whose resolved path keeps its file name is not
    /// resolved when no target ends with that name, and is selected as the
    /// resolving selects it otherwise.
    #[test]
    fn a_listed_file_is_resolved_only_when_a_target_ends_with_its_name() {
        let fs = MemoryFs::new();
        // Each listed file, whether a scope with these targets resolves it.
        let cases = [
            (scope(&["rules/x.yaml"], &[], &[]), "/w/rules/x.yaml", true),
            (scope(&["rules/x.yaml"], &[], &[]), "/w/rules/y.yaml", false),
            (scope(&["rules/x.yaml"], &[], &[]), "/w/rules/z.yaml", false),
            (
                scope(&["rules/x.yaml"], &[], &[]),
                "/w/team/rules/x.yaml",
                true,
            ),
            (
                scope(&["rules/x.yaml", "other/y.yaml"], &[], &[]),
                "/w/other/y.yaml",
                true,
            ),
            (
                scope(&["rules/x.yaml", "other/y.yaml"], &[], &[]),
                "/w/rules/y.yaml",
                true,
            ),
            (
                scope(&["rules/x.yaml", "other/y.yaml"], &[], &[]),
                "/w/rules/z.yaml",
                false,
            ),
        ];
        for (scope, listed, resolves) in cases {
            let path = Path::new(listed);
            let resolved = std::cell::Cell::new(0);
            let by_name = scope.includes_listed_object_with("u", "rule", path, || {
                resolved.set(resolved.get() + 1);
                fs.resolve(path)
            });
            assert_eq!(
                by_name,
                scope.includes_object(&fs, "u", "rule", path),
                "{listed}"
            );
            assert_eq!(resolved.get(), usize::from(resolves), "{listed}");
        }
        // A target with no file name leaves every file to the resolving.
        let root = scope(&["/"], &[], &[]);
        let resolved = std::cell::Cell::new(0);
        root.includes_listed_object_with("u", "rule", Path::new("/w/a.yaml"), || {
            resolved.set(resolved.get() + 1);
            PathBuf::from("/w/a.yaml")
        });
        assert_eq!(resolved.get(), 1);
    }

    #[test]
    fn types_and_uuids_combine() {
        let fs = MemoryFs::new();
        let types = scope(&[], &[], &["rule"]);
        assert!(types.includes_object(&fs, "u", "rule", Path::new("/w/a.yaml")));
        assert!(!types.includes_object(&fs, "u", "threat", Path::new("/w/a.yaml")));
        let uuid = scope(&[], &["u"], &["rule"]);
        assert!(uuid.includes_object(&fs, "u", "rule", Path::new("/w/a.yaml")));
        assert!(!uuid.includes_object(&fs, "v", "rule", Path::new("/w/a.yaml")));
        assert!(!uuid.includes_object(&fs, "u", "threat", Path::new("/w/a.yaml")));
        assert_eq!(uuid.targets(), vec!["u".to_owned()]);
    }

    /// A `--uuid` is typed: its blanks go, and its ASCII letters compare without regard to case
    /// (RFC 0011). The UUID of an object is as written: blanks around it are part of it, and a
    /// letter beyond ASCII is its own.
    #[test]
    fn a_uuid_argument_selects_by_ascii_fold_and_the_objects_uuid_is_not_trimmed() {
        let fs = MemoryFs::new();
        let path = Path::new("/w/a.yaml");
        let selects = |argument: &str, uuid: &str| {
            scope(&[], &[argument], &[]).includes_object(&fs, uuid, "rule", path)
        };
        assert!(selects("abc-1", "abc-1"));
        assert!(selects("ABC-1", "abc-1"));
        assert!(selects("abc-1", "ABC-1"));
        assert!(selects(" abc-1\t", "abc-1"));
        assert!(!selects("abc-2", "abc-1"));
        // The object's UUID with blanks around it is no argument's.
        assert!(!selects("abc-1", " abc-1 "));
        assert!(!selects(" abc-1 ", "abc-1 "));
        assert!(selects(" abc-1 ", "abc-1"));
        // `X-\u{c9}` and `x-\u{e9}` are two UUIDs.
        assert!(selects("x-\u{c9}", "X-\u{c9}"));
        assert!(!selects("x-\u{e9}", "X-\u{c9}"));
        assert!(!selects("X-\u{c9}", "x-\u{e9}"));
        // A `--file` that is a UUID selects as it always did.
        let file = scope(&["ABC-1 "], &[], &[]);
        assert!(file.includes_object(&fs, "abc-1", "rule", path));
    }

    #[test]
    fn the_filter_questions_tell_a_full_scope_from_each_narrowing() {
        let full = Scope::full();
        assert!(full.is_full());
        assert!(!full.has_filter());
        assert!(!full.has_file_targets());
        assert!(!full.has_targets());
        let by_file = scope(&["a.yaml"], &[], &[]);
        assert!(by_file.has_filter() && by_file.has_file_targets() && by_file.has_targets());
        let by_uuid = scope(&[], &["u"], &[]);
        assert!(by_uuid.has_filter() && by_uuid.has_targets());
        assert!(!by_uuid.has_file_targets());
        let by_type = scope(&[], &[], &["rule"]);
        assert!(by_type.has_filter());
        assert!(!by_type.has_targets() && !by_type.has_file_targets());
        assert_eq!(by_type.object_types(), vec!["rule".to_owned()]);
    }

    #[test]
    fn a_bare_name_selects_only_files_of_that_name() {
        let fs = MemoryFs::new();
        let bare = scope(&["x.yaml"], &[], &[]);
        assert!(!bare.includes_object(&fs, "u", "rule", Path::new("/w/rules/y.yaml")));
        assert!(!bare.matches_file(&fs, Path::new("/w/rules/y.yaml")));
        assert!(bare.matches_file(&fs, Path::new("/w/rules/x.yaml")));
        // A path with no file name (a root) is selected by no bare name.
        assert!(!bare.matches_file(&fs, Path::new("/")));
    }

    /// `.` and an empty target name no path: they select nothing, and they
    /// are not reported as a path that is missing on disk.
    #[test]
    fn a_dot_or_an_empty_target_is_no_path() {
        let fs = MemoryFs::new();
        for target in [".", "", "  "] {
            let dot = scope(&[target], &[], &[]);
            assert!(dot.missing_file_targets(&fs).is_empty(), "{target:?}");
            assert!(!dot.matches_file(&fs, Path::new("/w")), "{target:?}");
        }
        // A path that is not there is missing, and a bare name is not.
        let gone = scope(&["rules/x.yaml", "x.yaml"], &[], &[]);
        assert_eq!(
            gone.missing_file_targets(&fs),
            vec!["rules/x.yaml".to_owned()]
        );
    }
}
