//! Git for the tests that lay out repositories of their own. One file, which
//! the crates' tests include (`#[path]`; `opentide-cli`'s through
//! `tests/common/isolate.rs`).
//!
//! It keeps git, whether a test runs it or the binary or an in-process run
//! does, to the test's own scratch folders, against two hazards:
//!
//! - **A repository above them.** A test lays its workspaces and repositories
//!   out under the temporary directory (or a case root,
//!   `opentide-cli/tests/common/replay.rs`). When that folder is inside a
//!   checkout (`TMPDIR` set under a worktree), a case with no repository of
//!   its own, or one that removed its `.git`, finds that checkout instead:
//!   `setup hooks` then installed a pre-commit hook into its `.git/hooks`,
//!   which every worktree of the clone shares. `GIT_CEILING_DIRECTORIES` at
//!   those folders stops git's search, and `opentide_compile::git`'s, below
//!   them. A ceiling counts only above where a search starts (git's rule), so
//!   it is the folder the scratch folders are made in, never one of them.
//! - **A repository the environment names** ([`ELSEWHERE`]). A git hook and
//!   `git rebase --exec` export `GIT_DIR`, which takes precedence over the
//!   folder git runs in: a fixture's `git commit` then lands in the checkout
//!   the tests were started from.

#![allow(dead_code, reason = "each test binary uses part of the helpers")]
#![allow(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The variables that point git at another repository than the one of the
/// folder it runs in: what `scripts/ci-local.sh` and `tests/conftest.py`
/// unset, but the ceilings, which [`env_at`] sets.
const ELSEWHERE: [&str; 8] = [
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_COMMON_DIR",
    "GIT_NAMESPACE",
    "GIT_PREFIX",
];

/// The folders no search for a repository goes above, canonical (macOS's
/// `/var` is `/private/var`) and joined as `GIT_CEILING_DIRECTORIES` lists
/// them: the temporary directory, and the folder the snapshot cases' roots
/// are made in (`OPENTIDE_CASE_ROOT`, else `/tmp`).
pub fn ceilings() -> String {
    let mut dirs = vec![std::env::temp_dir()];
    match std::env::var_os("OPENTIDE_CASE_ROOT").filter(|dir| !dir.is_empty()) {
        Some(dir) => dirs.push(PathBuf::from(dir)),
        None if Path::new("/tmp").is_dir() => dirs.push(PathBuf::from("/tmp")),
        None => {}
    }
    let dirs = dirs
        .into_iter()
        .map(|dir| dunce::canonicalize(&dir).unwrap_or(dir));
    std::env::join_paths(dirs)
        .map(|joined| joined.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// Keeps `command` (git, or the binary) below the scratch folders: see
/// [`command_at`].
pub fn command(command: &mut Command) -> &mut Command {
    command_at(command, &ceilings())
}

/// Keeps `command` below `ceilings`: no repository above them, no system or
/// global configuration (a person's `core.hooksPath` or `init.templateDir`
/// would change what a commit runs), and none of the variables that point
/// git at another repository ([`ELSEWHERE`]).
pub fn command_at<'a>(command: &'a mut Command, ceilings: &str) -> &'a mut Command {
    for (name, value) in env_at(ceilings) {
        command.env(name, value);
    }
    for name in ELSEWHERE {
        command.env_remove(name);
    }
    command
}

/// The variables an in-process run's environment holds to stay below the
/// scratch folders: see [`env_at`]. An in-process run inherits nothing, so
/// there is no `GIT_DIR` to remove.
pub fn env() -> [(String, String); 3] {
    env_at(&ceilings())
}

/// The variables that keep git and the binary below `ceilings` and off the
/// host's configuration.
pub fn env_at(ceilings: &str) -> [(String, String); 3] {
    [
        ("GIT_CEILING_DIRECTORIES".to_owned(), ceilings.to_owned()),
        ("GIT_CONFIG_NOSYSTEM".to_owned(), "1".to_owned()),
        ("GIT_CONFIG_GLOBAL".to_owned(), "/dev/null".to_owned()),
    ]
}

/// `git <args>` in `dir`, which must succeed: its stdout, without the
/// whitespace around it. It obeys no configuration but the repository's, a
/// fixed identity writes its commits, a new repository's branch is `main`,
/// and no maintenance runs behind the test's back: it would work in `.git`
/// after a commit, while the test reads or copies the repository (#934,
/// #4622).
pub fn git(dir: &Path, args: &[&str]) -> String {
    git_dated(dir, args, None)
}

/// [`git`], a commit it makes dated `date` (RFC 3339).
pub fn git_dated(dir: &Path, args: &[&str], date: Option<&str>) -> String {
    let output = git_output(dir, args, date);
    assert!(output.status.success(), "git {args:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

/// [`git_dated`]'s run, whether it succeeded or not.
pub fn git_output(dir: &Path, args: &[&str], date: Option<&str>) -> Output {
    let mut git = Command::new("git");
    command(&mut git)
        .args(["-c", "init.defaultBranch=main"])
        .args(["-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"])
        .args(["-c", "maintenance.auto=false", "-c", "gc.auto=0"])
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.invalid")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.invalid");
    if let Some(date) = date {
        git.env("GIT_AUTHOR_DATE", date)
            .env("GIT_COMMITTER_DATE", date);
    }
    git.output().unwrap()
}
