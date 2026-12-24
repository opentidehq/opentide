//! Where the workspace is.
//!
//! The order: `--repo`, else `OPENTIDE_REPO_ROOT`, else the nearest
//! ancestor of the working directory holding `.opentide/` or an `objects/`
//! catalogue, stopping at the git top level, else the git top level, else the
//! working directory. `OPENTIDE_TIDE_WORKSPACE` names the workspace itself
//! and wins over all of them.
//!
//! The search never goes up into a `GIT_CEILING_DIRECTORIES` entry above the
//! working directory, as git's own discovery does not: a folder with no
//! workspace of its own never finds one above the ceiling.

use std::path::{Path, PathBuf};

use crate::fs::FileSystem;

/// The `.opentide` folder's name.
pub const OPENTIDE_DIR: &str = ".opentide";

/// What the host knows about where it runs: the flags and environment
/// variables that place the workspace, and the working directory. The crate
/// reads no environment of its own; [`RootOptions::from_env`] is the
/// process's.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RootOptions {
    /// `--repo`, which wins over [`Self::repo_root_env`].
    pub repo: Option<PathBuf>,
    /// `OPENTIDE_REPO_ROOT`.
    pub repo_root_env: Option<PathBuf>,
    /// `OPENTIDE_TIDE_WORKSPACE`: the workspace itself. Generation sets it;
    /// it also makes the configuration skip the parent instance.
    pub tide_workspace_env: Option<PathBuf>,
    /// The working directory: where relative paths start and the search for a
    /// workspace begins.
    pub cwd: PathBuf,
    /// The folders the search for a workspace does not go up into: the
    /// entries of `GIT_CEILING_DIRECTORIES` ([`ceiling_directories`]).
    pub ceilings: Vec<PathBuf>,
}

#[expect(
    clippy::disallowed_methods,
    reason = "reads for `RootOptions::from_env`"
)]
fn env_path(name: &str) -> Option<PathBuf> {
    std::env::var_os(name)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

impl RootOptions {
    /// The options of this process: `repo` (a `--repo` flag), its
    /// `OPENTIDE_REPO_ROOT` and `OPENTIDE_TIDE_WORKSPACE` (a variable set to
    /// the empty string counts as unset: it names no folder), its
    /// `GIT_CEILING_DIRECTORIES` and its working directory.
    ///
    /// # Errors
    ///
    /// The working directory cannot be read.
    #[expect(
        clippy::disallowed_methods,
        reason = "the caller asks for the process's options"
    )]
    pub fn from_env(repo: Option<PathBuf>) -> std::io::Result<Self> {
        let fs = crate::fs::OsFs;
        Ok(Self {
            repo,
            repo_root_env: env_path("OPENTIDE_REPO_ROOT"),
            tide_workspace_env: env_path("OPENTIDE_TIDE_WORKSPACE"),
            cwd: std::env::current_dir()?,
            ceilings: std::env::var_os(CEILING_VARIABLE)
                .map(|value| ceiling_directories(&fs, &value))
                .unwrap_or_default(),
        })
    }

    /// `path` taken from the working directory when it is relative.
    pub fn absolute(&self, path: &Path) -> PathBuf {
        if path.is_absolute() {
            path.to_path_buf()
        } else {
            self.cwd.join(path)
        }
    }
}

/// Where a run's workspace is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Roots {
    /// The repository root: `--repo` or
    /// `OPENTIDE_REPO_ROOT` as given (made absolute), else the nearest
    /// workspace root.
    pub repo: PathBuf,
    /// The detection workspace, resolved.
    pub workspace: PathBuf,
    /// Whether `OPENTIDE_TIDE_WORKSPACE` placed it.
    pub tide_workspace: bool,
    /// The folders the search did not go up into
    /// ([`RootOptions::ceilings`]): the configuration of a parent instance
    /// that is one of them is not read either.
    pub ceilings: Vec<PathBuf>,
}

/// The variable that lists the folders a search does not go up into.
pub const CEILING_VARIABLE: &str = "GIT_CEILING_DIRECTORIES";

/// `GIT_CEILING_DIRECTORIES` as git reads it: absolute paths separated as in
/// `PATH`, relative ones skipped; those before an empty entry have their
/// symbolic links resolved, those after it are taken as written.
pub fn ceiling_directories(fs: &dyn FileSystem, value: &std::ffi::OsStr) -> Vec<PathBuf> {
    let mut resolve = true;
    let mut dirs = Vec::new();
    for dir in std::env::split_paths(value) {
        if dir.as_os_str().is_empty() {
            resolve = false;
        } else if dir.is_absolute() {
            dirs.push(if resolve { fs.resolve(&dir) } else { dir });
        }
    }
    dirs
}

/// The folders from `path` up to, and not into, the first of `ceilings`
/// above it, nearest first: git does not go up into a ceiling directory,
/// but a ceiling that is `path` itself is searched, as git searches it.
fn searched<'a>(path: &'a Path, ceilings: &'a [PathBuf]) -> impl Iterator<Item = &'a Path> {
    path.ancestors().take_while(move |candidate| {
        *candidate == path || !ceilings.iter().any(|ceiling| ceiling == candidate)
    })
}

/// The git work tree root at or above `path`, below the first of `ceilings`:
/// the first that holds `.git` (a folder, or a file in a linked worktree).
pub fn git_root(fs: &dyn FileSystem, path: &Path, ceilings: &[PathBuf]) -> Option<PathBuf> {
    searched(path, ceilings)
        .find(|candidate| {
            fs.kind(&candidate.join(".git"))
                .is_ok_and(|kind| kind != crate::fs::EntryKind::Other)
        })
        .map(Path::to_path_buf)
}

/// Whether `path` holds one of opentide's markers: a `.opentide/` or an
/// `objects/` folder. Nothing inside `.git` counts: `.git/objects` is git's
/// object store.
pub fn is_workspace_root(fs: &dyn FileSystem, path: &Path) -> bool {
    if path
        .components()
        .any(|component| component.as_os_str() == ".git")
    {
        return false;
    }
    fs.is_dir(&path.join(OPENTIDE_DIR)) || fs.is_dir(&path.join("objects"))
}

/// The nearest ancestor of `start` that is a workspace root, not looking above
/// the enclosing git work tree nor into the first of `ceilings` above `start`;
/// without one, the git root, or `start` outside git.
pub fn find_workspace_root(fs: &dyn FileSystem, start: &Path, ceilings: &[PathBuf]) -> PathBuf {
    let path = fs.resolve(start);
    let git = git_root(fs, &path, ceilings);
    for candidate in searched(&path, ceilings) {
        if is_workspace_root(fs, candidate) {
            return candidate.to_path_buf();
        }
        if git.as_deref() == Some(candidate) {
            break;
        }
    }
    git.unwrap_or(path)
}

/// Resolves the repository root and the workspace from `options`.
pub fn resolve(fs: &dyn FileSystem, options: &RootOptions) -> Roots {
    let repo = match options.repo.as_ref().or(options.repo_root_env.as_ref()) {
        Some(repo) => options.absolute(repo),
        None => find_workspace_root(fs, &options.cwd, &options.ceilings),
    };
    if let Some(workspace) = &options.tide_workspace_env {
        return Roots {
            workspace: fs.resolve(&options.absolute(workspace)),
            repo,
            tide_workspace: true,
            ceilings: options.ceilings.clone(),
        };
    }
    Roots {
        workspace: fs.resolve(&repo),
        repo,
        tide_workspace: false,
        ceilings: options.ceilings.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::MemoryFs;

    fn options(cwd: &str) -> RootOptions {
        RootOptions {
            cwd: PathBuf::from(cwd),
            ..RootOptions::default()
        }
    }

    #[test]
    fn the_nearest_marker_wins_and_the_walk_stops_at_git() {
        let fs = MemoryFs::new();
        fs.create_dir("/repo/.git");
        fs.create_dir("/repo/team/.opentide");
        fs.create_dir("/repo/team/sub/deeper");
        fs.create_dir("/.opentide");
        assert_eq!(
            find_workspace_root(&fs, Path::new("/repo/team/sub/deeper"), &[]),
            PathBuf::from("/repo/team")
        );
        // Above the git root nothing counts, even a marker.
        fs.create_dir("/repo/other");
        assert_eq!(
            find_workspace_root(&fs, Path::new("/repo/other"), &[]),
            PathBuf::from("/repo")
        );
        // Outside git the walk goes to the top: the marker at `/` counts.
        fs.create_dir("/loose/dir");
        assert_eq!(
            find_workspace_root(&fs, Path::new("/loose/dir"), &[]),
            PathBuf::from("/")
        );
        // Outside git and without a marker, the start itself.
        let bare = MemoryFs::new();
        bare.create_dir("/loose/dir");
        assert_eq!(
            find_workspace_root(&bare, Path::new("/loose/dir"), &[]),
            PathBuf::from("/loose/dir")
        );
    }

    /// Only opentide's markers count, whatever else a folder holds: an
    /// `objects/` with source code in it is still a catalogue.
    #[test]
    fn git_objects_are_not_a_catalogue_and_any_objects_folder_is() {
        let fs = MemoryFs::new();
        fs.create_dir("/r/.git/objects");
        fs.write("/py/objects/mod.rs", "");
        fs.create_dir("/cat/objects");
        assert!(!is_workspace_root(&fs, Path::new("/r/.git")));
        assert!(is_workspace_root(&fs, Path::new("/py")));
        assert!(is_workspace_root(&fs, Path::new("/cat")));
        fs.create_dir("/py/objects/rules");
        assert_eq!(
            find_workspace_root(&fs, Path::new("/py/objects/rules"), &[]),
            PathBuf::from("/py")
        );
        fs.write("/wt/.git", "gitdir: elsewhere\n");
        assert_eq!(
            git_root(&fs, Path::new("/wt/a/b"), &[]),
            Some(PathBuf::from("/wt"))
        );
    }

    /// An outer workspace above a ceiling is not found, whatever it holds
    /// (#2279): the search goes up as far as git's discovery would, not into
    /// the ceiling.
    #[test]
    fn the_search_does_not_go_up_into_a_ceiling() {
        let fs = MemoryFs::new();
        fs.create_dir("/outer/.opentide");
        fs.create_dir("/outer/tmp/run/deeper");
        let ceilings = [PathBuf::from("/outer/tmp")];
        // Without a ceiling the outer workspace is found, outside git.
        assert_eq!(
            find_workspace_root(&fs, Path::new("/outer/tmp/run/deeper"), &[]),
            PathBuf::from("/outer")
        );
        // With one the walk stops below it and falls back to the start.
        assert_eq!(
            find_workspace_root(&fs, Path::new("/outer/tmp/run/deeper"), &ceilings),
            PathBuf::from("/outer/tmp/run/deeper")
        );
        // A workspace below the ceiling is still found.
        fs.create_dir("/outer/tmp/run/.opentide");
        assert_eq!(
            find_workspace_root(&fs, Path::new("/outer/tmp/run/deeper"), &ceilings),
            PathBuf::from("/outer/tmp/run")
        );
        // The ceiling itself is not searched when it is above the start...
        let fs2 = MemoryFs::new();
        fs2.create_dir("/outer/tmp/.opentide");
        fs2.create_dir("/outer/tmp/run");
        assert_eq!(
            find_workspace_root(&fs2, Path::new("/outer/tmp/run"), &ceilings),
            PathBuf::from("/outer/tmp/run")
        );
        // ...but is, as git searches it, when the search starts there.
        assert_eq!(
            find_workspace_root(&fs2, Path::new("/outer/tmp"), &ceilings),
            PathBuf::from("/outer/tmp")
        );
    }

    /// An outer checkout above a ceiling is not the git root, so a run in a
    /// folder of its own neither stops at it nor falls back to it.
    #[test]
    fn an_outer_checkout_above_a_ceiling_is_not_the_git_root() {
        let fs = MemoryFs::new();
        fs.create_dir("/outer/.git");
        fs.create_dir("/outer/tmp/run");
        let ceilings = [PathBuf::from("/outer/tmp")];
        assert_eq!(
            git_root(&fs, Path::new("/outer/tmp/run"), &[]),
            Some(PathBuf::from("/outer"))
        );
        assert_eq!(git_root(&fs, Path::new("/outer/tmp/run"), &ceilings), None);
        assert_eq!(
            find_workspace_root(&fs, Path::new("/outer/tmp/run"), &[]),
            PathBuf::from("/outer")
        );
        assert_eq!(
            find_workspace_root(&fs, Path::new("/outer/tmp/run"), &ceilings),
            PathBuf::from("/outer/tmp/run")
        );
        // Through `resolve`, which is what a run calls.
        let mut opts = options("/outer/tmp/run");
        opts.ceilings = ceilings.to_vec();
        assert_eq!(resolve(&fs, &opts).repo, PathBuf::from("/outer/tmp/run"));
        assert_eq!(
            resolve(&fs, &options("/outer/tmp/run")).repo,
            PathBuf::from("/outer")
        );
    }

    /// `GIT_CEILING_DIRECTORIES` is read as git reads it: relative entries
    /// are skipped.
    #[test]
    fn ceiling_directories_skip_relative_entries() {
        let fs = MemoryFs::new();
        // A path with no drive letter is not absolute on Windows.
        let drive = if cfg!(windows) { "C:" } else { "" };
        let (ab, c) = (format!("{drive}/a/b"), format!("{drive}/c"));
        let value = std::env::join_paths([ab.as_str(), "relative", "", c.as_str()]).unwrap();
        assert_eq!(
            ceiling_directories(&fs, &value),
            [PathBuf::from(&ab), PathBuf::from(&c)]
        );
        assert!(ceiling_directories(&fs, std::ffi::OsStr::new("")).is_empty());
    }

    #[test]
    fn repo_flag_beats_the_environment_and_tide_workspace_beats_both() {
        let fs = MemoryFs::new();
        fs.create_dir("/flag/objects");
        fs.create_dir("/env/objects");
        fs.create_dir("/tide");
        let mut opts = options("/cwd");
        opts.repo = Some(PathBuf::from("/flag"));
        opts.repo_root_env = Some(PathBuf::from("/env"));
        assert_eq!(resolve(&fs, &opts).workspace, PathBuf::from("/flag"));
        opts.repo = None;
        assert_eq!(resolve(&fs, &opts).workspace, PathBuf::from("/env"));
        opts.tide_workspace_env = Some(PathBuf::from("../tide"));
        let roots = resolve(&fs, &opts);
        assert_eq!(roots.workspace, PathBuf::from("/tide"));
        assert_eq!(roots.repo, PathBuf::from("/env"));
        assert!(roots.tide_workspace);
    }

    /// The workspace is the repository root, whatever it holds: a repository
    /// that happens to hold `tests/fixtures/generation/tide_workspace` does not
    /// make that folder its workspace.
    #[test]
    fn a_generation_fixture_in_the_repo_is_not_the_workspace() {
        let fs = MemoryFs::new();
        fs.create_dir("/checkout/.git");
        fs.create_dir("/checkout/src");
        fs.create_dir("/checkout/tests/fixtures/generation/tide_workspace/objects");
        let roots = resolve(&fs, &options("/checkout/src"));
        assert_eq!(roots.repo, PathBuf::from("/checkout"));
        assert_eq!(roots.workspace, PathBuf::from("/checkout"));
        let mut opts = options("/elsewhere");
        opts.repo = Some(PathBuf::from("/checkout"));
        assert_eq!(resolve(&fs, &opts).workspace, PathBuf::from("/checkout"));
        let fs = MemoryFs::new();
        fs.create_dir("/plain/.git");
        assert_eq!(
            resolve(&fs, &options("/plain")).workspace,
            PathBuf::from("/plain")
        );
    }

    #[test]
    fn relative_paths_start_at_the_working_directory() {
        let opts = options("/here");
        assert_eq!(opts.absolute(Path::new("ws")), PathBuf::from("/here/ws"));
        assert_eq!(opts.absolute(Path::new("/abs")), PathBuf::from("/abs"));
        let fs = MemoryFs::new();
        fs.create_dir("/here/ws/objects");
        let mut opts = opts;
        opts.repo = Some(PathBuf::from("ws"));
        assert_eq!(resolve(&fs, &opts).workspace, PathBuf::from("/here/ws"));
    }

    #[test]
    fn a_variable_names_a_path_when_it_is_set() {
        // #1614: the test runner sets `CARGO_MANIFEST_DIR`; nothing sets the
        // second. (No test sets a variable: `set_var` needs `unsafe`.)
        assert_eq!(
            env_path("CARGO_MANIFEST_DIR"),
            Some(PathBuf::from(env!("CARGO_MANIFEST_DIR")))
        );
        assert_eq!(env_path("OPENTIDE_TEST_1614_NEVER_SET"), None);
    }
}
