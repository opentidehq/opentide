//! Keeps git, whether a test runs it or the binary or an in-process run
//! does, to the test's own scratch folders.
//!
//! A test lays its workspaces and repositories out under the temporary
//! directory (or a case root, `common/replay.rs`). When that folder is inside
//! a checkout (`TMPDIR` set under a worktree), a case with no repository of
//! its own, or one that removed its `.git`, finds that checkout instead:
//! `setup hooks` then installed a pre-commit hook into its `.git/hooks`,
//! which every worktree of the clone shares. `GIT_CEILING_DIRECTORIES` at
//! those folders stops git's search, and `opentide_compile::git`'s, below
//! them. A ceiling counts only above where a search starts (git's rule), so
//! it is the folder the scratch folders are made in, never one of them.

#![allow(dead_code, reason = "each test binary uses part of the helpers")]

use std::path::{Path, PathBuf};
use std::process::Command;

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
/// git at another repository (a hook running the tests sets them).
pub fn command_at<'a>(command: &'a mut Command, ceilings: &str) -> &'a mut Command {
    for (name, value) in env_at(ceilings) {
        command.env(name, value);
    }
    for name in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"] {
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
