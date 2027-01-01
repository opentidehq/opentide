//! The git baseline: the rule files a run changed, read with gitoxide's
//! crates (`gix-discover`, `gix-ref`, `gix-odb`, `gix-diff`,
//! `gix-revision`), the git implementation in Rust, without the `git` program.
//! `gix-discover` finds the checkout and its git directory (linked worktrees
//! included); `gix-revision`'s rev-spec parser reads the revisions a run
//! names, resolved against the reference store and the object database.
//!
//! The diff is the run's commits: a pull or merge request against its target
//! branch, a push against the branch's previous tip, outside CI the last
//! commit against its first parent. A repository's first commit, which has no
//! parent, added every file it holds. Added, renamed and modified files count;
//! deleted ones do not (there is nothing left to deploy), but
//! [`changed_rules`] lists them with their old content, for retirement (#1713).
//! Paths are relative to the git top level, as git writes them, non-ASCII paths
//! included.
//!
//! This module and [`crate::plan::state_id`] are the crate's only reads: the
//! repository's objects, through gix, and the CI event file.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock};

use gix_error::ErrorExt as _;
use gix_error::bstr::{BStr, ByteSlice as _};
use gix_hash::ObjectId;
use gix_object::{Find as _, FindExt as _};
use gix_ref::file::ReferenceExt as _;
use gix_revision::spec::parse::delegate;
use opentide_workspace::validate::{BaseRevision, Committed};
use opentide_workspace::{FileSystem as _, OsFs};

/// Which commits the changed files come from (`DiffSource`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiffSource {
    /// The pull or merge request, against its target branch.
    ChangeRequest,
    /// The pushed commits, against the branch's previous tip.
    Push,
    /// The last commit, against its first parent.
    LastCommit,
}

/// The CI platform a run is on (`CIEnvironment`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ci {
    /// Azure Pipelines (`TF_BUILD`).
    Azure,
    /// GitHub Actions (`GITHUB_ACTIONS`).
    GitHub,
    /// GitLab CI (`CI`).
    GitLab,
    /// Not CI.
    Local,
}

/// The variables a CI platform names its checkout and triggering commit by.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CiVariables {
    /// The checkout's folder (`GITHUB_WORKSPACE`, `CI_PROJECT_DIR`,
    /// `BUILD_SOURCESDIRECTORY`).
    checkout: &'static str,
    /// The commit that triggered the run.
    trigger: &'static str,
}

/// The variables `ci` names its checkout and triggering commit by; `None`
/// outside CI, which has neither.
fn ci_variables(ci: Ci) -> Option<CiVariables> {
    let (checkout, trigger) = match ci {
        Ci::GitHub => ("GITHUB_WORKSPACE", "GITHUB_SHA"),
        Ci::GitLab => ("CI_PROJECT_DIR", "CI_COMMIT_SHA"),
        Ci::Azure => ("BUILD_SOURCESDIRECTORY", "BUILD_SOURCEVERSION"),
        Ci::Local => return None,
    };
    Some(CiVariables { checkout, trigger })
}

/// The environment, as the baseline reads it.
pub type Env<'a> = &'a dyn Fn(&str) -> Option<String>;

fn set(env: Env<'_>, name: &str) -> Option<String> {
    env(name).filter(|value| !value.is_empty())
}

/// The CI platform `env` describes.
pub fn ci(env: Env<'_>) -> Ci {
    if set(env, "TF_BUILD").is_some() {
        Ci::Azure
    } else if set(env, "GITHUB_ACTIONS").is_some() {
        Ci::GitHub
    } else if set(env, "CI").is_some() {
        Ci::GitLab
    } else {
        Ci::Local
    }
}

/// Whether the run is for a pull or merge request (`is_change_request`).
pub fn is_change_request(ci: Ci, env: Env<'_>) -> bool {
    let (name, values): (&str, &[&str]) = match ci {
        Ci::Azure => ("BUILD_REASON", &["PullRequest"]),
        Ci::GitHub => (
            "GITHUB_EVENT_NAME",
            &["pull_request", "pull_request_target"],
        ),
        Ci::GitLab => ("CI_PIPELINE_SOURCE", &["merge_request_event"]),
        Ci::Local => return false,
    };
    env(name).is_some_and(|value| values.contains(&value.as_str()))
}

/// The variable that names the default branch on every CI platform, and
/// the only source on Azure Pipelines, which has no predefined one.
pub const DEFAULT_BRANCH_ENV: &str = "OPENTIDE_DEFAULT_BRANCH";

/// The branch a ref names: `refs/heads/<name>`, or a bare name.
fn branch_name(reference: &str) -> &str {
    reference.strip_prefix("refs/heads/").unwrap_or(reference)
}

/// The branch a push is to: `Some(Some(name))`, `Some(None)` for a ref that
/// is not a branch (a tag), `None` when the environment does not say.
pub fn pushed_branch(ci: Ci, env: Env<'_>) -> Option<Option<String>> {
    match ci {
        Ci::GitHub => set(env, "GITHUB_REF")
            .map(|reference| reference.strip_prefix("refs/heads/").map(str::to_owned)),
        Ci::GitLab => match set(env, "CI_COMMIT_BRANCH") {
            Some(branch) => Some(Some(branch)),
            None => set(env, "CI_COMMIT_TAG").map(|_| None),
        },
        Ci::Azure => set(env, "BUILD_SOURCEBRANCH")
            .map(|reference| reference.strip_prefix("refs/heads/").map(str::to_owned)),
        Ci::Local => None,
    }
}

/// Whether the run is a push to the repository's default branch, which is
/// when a `RELEASE` run promotes statuses.
///
/// `Some(false)` is a push to another branch or a tag, `None` a run whose
/// default branch (or pushed ref) the environment does not say. The default
/// branch is `OPENTIDE_DEFAULT_BRANCH` when set, on every platform; else
/// GitHub's event payload (`repository.default_branch`) and GitLab's
/// `CI_DEFAULT_BRANCH`. Azure Pipelines has no predefined variable.
pub fn default_branch_push(ci: Ci, env: Env<'_>) -> Option<bool> {
    let pushed = pushed_branch(ci, env)?;
    let Some(pushed) = pushed else {
        return Some(false);
    };
    let default = default_branch(ci, env)?;
    Some(pushed == default)
}

/// The variable that names the pushed ref on `ci`.
pub fn pushed_branch_variable(ci: Ci) -> &'static str {
    match ci {
        Ci::GitHub => "GITHUB_REF",
        Ci::GitLab | Ci::Local => "CI_COMMIT_BRANCH",
        Ci::Azure => "BUILD_SOURCEBRANCH",
    }
}

/// The repository's default branch: `OPENTIDE_DEFAULT_BRANCH` when set, else
/// the platform's own (GitHub's event payload, GitLab's `CI_DEFAULT_BRANCH`).
pub fn default_branch(ci: Ci, env: Env<'_>) -> Option<String> {
    set(env, DEFAULT_BRANCH_ENV)
        .or_else(|| platform_default_branch(ci, env))
        .map(|name| branch_name(&name).to_owned())
}

/// The default branch the CI platform itself names, whatever
/// `OPENTIDE_DEFAULT_BRANCH` says.
pub fn platform_default_branch(ci: Ci, env: Env<'_>) -> Option<String> {
    match ci {
        Ci::GitHub => event(env)?
            .get("repository")?
            .get("default_branch")?
            .as_str()
            .filter(|name| !name.is_empty())
            .map(str::to_owned),
        Ci::GitLab => set(env, "CI_DEFAULT_BRANCH"),
        Ci::Azure | Ci::Local => None,
    }
}

/// The run's diff source.
pub fn diff_source(env: Env<'_>) -> DiffSource {
    let ci = ci(env);
    if ci == Ci::Local {
        DiffSource::LastCommit
    } else if is_change_request(ci, env) {
        DiffSource::ChangeRequest
    } else {
        DiffSource::Push
    }
}

/// Why the changed files could not be read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GitError {
    /// No checkout holds the workspace: the run must pass `--all`.
    MissingCheckout(PathBuf),
    /// Any other failure, with the message the run reports.
    Failed(String),
    /// `OPENTIDE_PUSH_BASE` names no usable commit: a usage error (exit 2).
    PushBase(String),
    /// The base holds something the run does not read (a link, a submodule
    /// in a trusted folder): a usage error (exit 2).
    Refused(String),
}

impl GitError {
    /// The message the run reports.
    pub fn message(&self) -> String {
        match self {
            Self::MissingCheckout(searched) => format!(
                "deploy reads the rule files the last commit, push or pull request changed, \
                 which needs a git checkout; no .git was found from {}. Run inside the \
                 repository, or pass --all to read every rule file.",
                dunce::simplified(searched).display()
            ),
            Self::Failed(message) | Self::PushBase(message) | Self::Refused(message) => {
                message.clone()
            }
        }
    }

    /// The exit code of a run this failure stops: `2` for a wrong
    /// `OPENTIDE_PUSH_BASE`, else `1`.
    #[must_use]
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::PushBase(_) | Self::Refused(_) => 2,
            Self::MissingCheckout(_) | Self::Failed(_) => 1,
        }
    }
}

/// The environment every lookup of a checkout reads: a variable's raw value,
/// which a path need not spell in UTF-8. It is the run's own (the command
/// line's, which a test injects), never the process's: no lookup here reads
/// `std::env` (#2279).
///
/// The environment steers discovery as it steers git (#2049): `GIT_DIR`,
/// `GIT_WORK_TREE` and `GIT_CEILING_DIRECTORIES`, a relative path read
/// against `start`, the directory opentide ran git in.
pub type OsEnv<'a> = &'a dyn Fn(&str) -> Option<std::ffi::OsString>;

/// A variable git reads as a path, made absolute against `start`; unset and
/// empty are the same.
fn env_path(env: OsEnv<'_>, name: &str, start: &Path) -> Option<PathBuf> {
    let value = env(name).filter(|value| !value.is_empty())?;
    Some(absolute(&start.join(value)))
}

/// `path` without Windows' verbatim prefix, where it has a plain spelling.
fn simple(path: PathBuf) -> PathBuf {
    dunce::simplified(&path).to_path_buf()
}

/// `path`, absolute against the working directory (as written when that
/// cannot be read).
fn absolute(path: &Path) -> PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

/// The checkout at or above `start`, reading `GIT_DIR`, `GIT_WORK_TREE` and
/// `GIT_CEILING_DIRECTORIES` from `env`: its work tree and its git directory
/// (for a linked worktree, the worktree's own one). A bare repository is no
/// checkout. Discovery crosses file systems (`cross_fs`), so a checkout
/// above a mount point is still found. `None` when there is no checkout.
#[must_use]
pub fn discover_with(start: &Path, env: OsEnv<'_>) -> Option<(PathBuf, PathBuf)> {
    // Both paths without Windows' verbatim prefix (`\\?\C:\...`), whichever
    // spelling `start` and the environment came in: git does not read it
    // (`fatal: not in a git directory`), and two spellings of one directory
    // never compare equal.
    let (top, git_dir) = discover_raw(start, env)?;
    Some((
        dunce::simplified(&top).to_path_buf(),
        dunce::simplified(&git_dir).to_path_buf(),
    ))
}

fn discover_raw(start: &Path, env: OsEnv<'_>) -> Option<(PathBuf, PathBuf)> {
    let work_tree = env_path(env, "GIT_WORK_TREE", start);
    if let Some(git_dir) = env_path(env, "GIT_DIR", start) {
        return named_repository(start, git_dir, work_tree);
    }
    let ceilings = env("GIT_CEILING_DIRECTORIES")
        .map(|dirs| ceiling_dirs(&dirs))
        .unwrap_or_default();
    let options = gix_discover::upwards::Options {
        cross_fs: true,
        dot_git_only: true,
        ceiling_dirs: ceilings.clone(),
        // git ignores the ceilings that are not above `start` rather than
        // failing.
        match_ceiling_dir_or_error: false,
        ..Default::default()
    };
    let (path, _trust) = gix_discover::upwards_opts(start, options).ok()?;
    let (git_dir, work_dir) = path.into_repository_and_work_tree_directories();
    // gix stops at a ceiling after looking in it; git stops below it, unless
    // the ceiling is `start` itself.
    if !ceilings.is_empty() {
        let found = work_dir
            .as_deref()
            .or_else(|| git_dir.parent())
            .and_then(|dir| gix_path::realpath(dir).ok().map(simple));
        let start = gix_path::realpath(start).ok().map(simple);
        if found.is_some_and(|found| Some(&found) != start.as_ref() && ceilings.contains(&found)) {
            return None;
        }
    }
    // `GIT_WORK_TREE` names the work tree of the repository found.
    Some((work_tree.or(work_dir)?, git_dir))
}

/// The repository `GIT_DIR` names, without a search: a file there is a
/// gitfile (`gitdir: <path>`). Its work tree is `GIT_WORK_TREE`, else none
/// in a bare repository (`core.bare`), else `core.worktree`, else `start`,
/// the directory git runs in. `core.worktree` is read only here: git also
/// applies it to a git directory found by the search (run inside the git
/// directory, say), a layout opentide does not follow.
fn named_repository(
    start: &Path,
    git_dir: PathBuf,
    work_tree: Option<PathBuf>,
) -> Option<(PathBuf, PathBuf)> {
    let git_dir = if git_dir.is_file() {
        gix_discover::path::from_gitdir_file(&git_dir).ok()?
    } else {
        git_dir
    };
    gix_discover::is_git(&git_dir).ok()?;
    if let Some(work_tree) = work_tree {
        return Some((work_tree, git_dir));
    }
    let config = config(&git_dir);
    // git reads `core.bare` first: a bare repository has no work tree, even
    // with `core.worktree` set.
    let bare = config
        .as_ref()
        .and_then(|config| config.boolean("core.bare").ok().flatten())
        .unwrap_or(false);
    if bare {
        return None;
    }
    if let Some(configured) = config
        .as_ref()
        .and_then(|config| config.path("core.worktree"))
    {
        let configured = gix_path::from_bstr(configured.value.as_bstr()).ok()?;
        return Some((absolute(&git_dir.join(configured)), git_dir));
    }
    Some((absolute(start), git_dir))
}

/// `GIT_CEILING_DIRECTORIES` as git reads it: absolute paths separated as in
/// `PATH`, relative ones skipped; those before an empty entry have their
/// symbolic links resolved, those after it are taken as written.
fn ceiling_dirs(value: &std::ffi::OsStr) -> Vec<PathBuf> {
    let mut resolve = true;
    let mut dirs = Vec::new();
    for dir in std::env::split_paths(value) {
        if dir.as_os_str().is_empty() {
            resolve = false;
        } else if dir.is_absolute() {
            let resolved = resolve
                .then(|| gix_path::realpath(&dir).ok().map(simple))
                .flatten();
            dirs.push(resolved.unwrap_or(dir));
        }
    }
    dirs
}

/// The work tree of the checkout at or above `start`, found through `env`
/// (see [`discover_with`]).
#[must_use]
pub fn worktree(start: &Path, env: OsEnv<'_>) -> Option<PathBuf> {
    discover_with(start, env).map(|(work_dir, _)| work_dir)
}

fn failed(message: impl Into<String>) -> GitError {
    GitError::Failed(message.into())
}

/// A repository: its references and its objects.
struct Repo {
    /// The git directory (for a linked worktree, the worktree's own one),
    /// whose configuration names a branch's upstream.
    git_dir: PathBuf,
    refs: gix_ref::file::Store,
    odb: gix_odb::Handle,
    /// Whether the clone is shallow (git's `shallow` file): it then names
    /// parents it does not hold.
    shallow: bool,
}

/// Opens the checkout at or above `start`, discovering it with the
/// environment `env`.
fn open_with(start: &Path, env: OsEnv<'_>) -> Result<Repo, GitError> {
    let (top, git_dir) =
        discover_with(start, env).ok_or_else(|| GitError::MissingCheckout(start.to_path_buf()))?;
    open_at(&top, git_dir)
}

/// Opens the checkout at `top` whose git directory is `git_dir`, refusing a
/// repository in a format that is not read.
fn open_at(top: &Path, git_dir: PathBuf) -> Result<Repo, GitError> {
    if let Some(format) = unread_format(&git_dir) {
        return Err(failed(format!(
            "The git repository at {} uses {format}, which opentide cannot read: run in a clone \
             that uses SHA-1 and the files reference format, or, on a command that takes --all, \
             pass it to read every file without git",
            dunce::simplified(top).display()
        )));
    }
    open_any(top, git_dir)
}

/// The format of the repository `git_dir` belongs to that is not read: its
/// references and objects would read as missing.
fn unread_format(git_dir: &Path) -> Option<&'static str> {
    let config = config(git_dir)?;
    let is = |key: &str, value: &str| {
        config
            .string(key)
            .is_some_and(|set| set.eq_ignore_ascii_case(value.as_bytes()))
    };
    if is("extensions.objectFormat", "sha256") {
        Some("SHA-256 object names")
    } else if is("extensions.refStorage", "reftable") {
        Some("the reftable reference format")
    } else {
        None
    }
}

/// [`open_at`] whatever the format: enough for what the checkout's symbolic
/// references alone say.
fn open_any(top: &Path, git_dir: PathBuf) -> Result<Repo, GitError> {
    // A linked worktree's git directory names the repository it shares.
    let common =
        match gix_discover::path::from_plain_file_relative_to_file(&git_dir.join("commondir")) {
            Some(Ok(common)) => common,
            Some(Err(error)) => {
                return Err(failed(format!(
                    "Could not open the git repository at {}: {error}",
                    top.display()
                )));
            }
            None => git_dir.clone(),
        };
    let kind = gix_hash::Kind::Sha1;
    let refs = if common == git_dir {
        gix_ref::file::Store::at(git_dir.clone(), kind)
    } else {
        gix_ref::file::Store::for_linked_worktree(git_dir.clone(), common.clone(), kind)
    };
    let odb = gix_odb::at(common.join("objects"), kind).map_err(|error| {
        failed(format!(
            "Could not open the git repository at {}: {error}",
            top.display()
        ))
    })?;
    let shallow = common.join("shallow").is_file();
    Ok(Repo {
        git_dir,
        refs,
        odb,
        shallow,
    })
}

/// A commit's tree and parents.
struct Commit {
    tree: ObjectId,
    parents: Vec<ObjectId>,
}

impl Repo {
    /// The committer time of `id`, in seconds since the epoch (0 when it
    /// cannot be read).
    fn seconds(&self, id: ObjectId) -> i64 {
        let mut buf = Vec::new();
        self.odb
            .find_commit(&id, &mut buf)
            .ok()
            .and_then(|commit| commit.time().ok())
            .map_or(0, |time| time.seconds)
    }

    fn commit(&self, id: ObjectId) -> Option<Commit> {
        let mut buf = Vec::new();
        let commit = self.odb.find_commit(&id, &mut buf).ok()?;
        Some(Commit {
            tree: commit.tree(),
            parents: commit.parents().collect(),
        })
    }

    /// The commit `name` (a reference) points at, symbolic references
    /// followed and annotated tags peeled.
    fn reference(&self, name: &str) -> Option<ObjectId> {
        let mut reference = self.refs.try_find(name).ok()??;
        let id = reference.peel_to_id(&self.refs, &self.odb).ok()?;
        self.commit(id).map(|_| id)
    }
}

/// An error for the rev-spec parser.
fn refused(message: String) -> gix_error::Error {
    gix_error::Message::new(message).raise()
}

/// Why a reflog revision (`@{n}`, `@{<date>}`, `@{-n}`) names no commit:
/// the refusal `git rev-parse` gives, in opentide's words.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
enum ReflogError {
    /// The reflog file could not be read.
    #[error("could not read the reflog of {name}: {reason}")]
    Unreadable { name: String, reason: String },
    /// The reference has no reflog.
    #[error("{name} has no reflog")]
    Missing { name: String },
    /// `@{n}` past the oldest entry.
    #[error("the reflog of {name} has only {entries} entries")]
    TooShort { name: String, entries: usize },
    /// `@{<date>}` on a reflog with no entry.
    #[error("the reflog of {name} is empty")]
    Empty { name: String },
    /// `HEAD` does not parse as a reference name.
    #[error("HEAD is not a reference name: {0}")]
    Head(String),
    /// `@{-n}` past the checkouts the reflog records.
    #[error("HEAD's reflog names fewer than {0} checked-out branches")]
    FewCheckouts(usize),
}

/// Resolves the revisions `gix_revision::spec::parse` reads, as git does:
/// references (partial names searched as git does: `refs/`, tags, heads,
/// remotes), object ids and their prefixes, parent and ancestor steps,
/// reflog entries (`HEAD@{1}`, `main@{yesterday}`), the branches checked out
/// before (`@{-1}`), a branch's upstream (`@{u}`) and message searches
/// (`:/fix`, `HEAD^{/fix}`). What names no single commit is refused: ranges,
/// paths (`HEAD:file`, `:file`), trees and blobs; and `@{push}`, whose
/// branch depends on the push configuration. Without `every_form`, the
/// forms that name no commit a CI run diffs (reflogs, earlier branches,
/// upstreams, message searches) are refused as well.
struct Resolve<'r> {
    repo: &'r Repo,
    /// Whether reflogs, earlier branches, upstreams and message searches
    /// are read (`deploy replay-state`'s commit, which a person may type).
    every_form: bool,
    current: Option<ObjectId>,
    /// The reference the revision named last (`HEAD`, `refs/heads/main`),
    /// whose reflog and upstream `@{...}` reads.
    current_ref: Option<gix_ref::FullName>,
    /// Why the revision was refused, in words a person reads.
    refusal: Option<String>,
}

impl Resolve<'_> {
    /// `id` with its annotated tags peeled, when that is a commit.
    fn peel_to_commit(&self, mut id: ObjectId) -> Option<ObjectId> {
        let mut buf = Vec::new();
        loop {
            let data = self.repo.odb.try_find(&id, &mut buf).ok()??;
            match data.kind {
                gix_object::Kind::Commit => return Some(id),
                gix_object::Kind::Tag => {
                    id = gix_object::TagRefIter::from_bytes(data.data, gix_hash::Kind::Sha1)
                        .target_id()
                        .ok()?;
                }
                _ => return None,
            }
        }
    }

    fn current(&self) -> Result<ObjectId, gix_error::Error> {
        self.current
            .ok_or_else(|| refused("no revision to start from".to_owned()))
    }

    /// Refuses the revision, remembering `message` for the person.
    fn refuse(&mut self, message: String) -> gix_error::Error {
        self.refusal = Some(message.clone());
        refused(message)
    }

    fn unsupported(&mut self, what: &str) -> Result<(), gix_error::Error> {
        Err(self.refuse(what.to_owned()))
    }

    /// Refuses `what` unless every form is read.
    fn every_form(&mut self, what: &str) -> Result<(), gix_error::Error> {
        if self.every_form {
            Ok(())
        } else {
            self.unsupported(&format!("{what} names no commit a run diffs"))
        }
    }

    /// The reference `@{...}` applies to: the one named last, else the
    /// branch `HEAD` is on (`HEAD` itself when detached).
    fn anchor_ref(&self) -> Option<gix_ref::FullName> {
        if let Some(name) = &self.current_ref {
            return Some(name.clone());
        }
        let head = self.repo.refs.try_find("HEAD").ok()??;
        Some(match head.target {
            gix_ref::Target::Symbolic(name) => name,
            gix_ref::Target::Object(_) => head.name,
        })
    }

    /// The reflog of `name`, newest entry first. The file is read whole, so
    /// a line of any length (a long commit subject) is read.
    fn reflog_lines(
        &self,
        name: &gix_ref::FullName,
    ) -> Result<Vec<gix_ref::log::Line>, ReflogError> {
        let unreadable = |error: &dyn std::fmt::Display| ReflogError::Unreadable {
            name: name.to_string(),
            reason: error.to_string(),
        };
        let mut buf = Vec::new();
        let lines = self
            .repo
            .refs
            .reflog_iter(name.as_ref(), &mut buf)
            .map_err(|error| unreadable(&error))?
            .ok_or_else(|| ReflogError::Missing {
                name: name.to_string(),
            })?;
        let mut lines = lines
            .map(|line| line.map(gix_ref::log::Line::from))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|error| unreadable(&error))?;
        lines.reverse();
        Ok(lines)
    }

    /// The commit `@{n}` or `@{<date>}` names in `lines` (newest first), as
    /// git reads it: the n-th entry's new value; for a date, the newest
    /// entry at or before it, else the oldest entry's previous value.
    fn reflog_entry(
        lines: &[gix_ref::log::Line],
        name: &gix_ref::FullName,
        query: delegate::ReflogLookup,
    ) -> Result<ObjectId, ReflogError> {
        match query {
            delegate::ReflogLookup::Entry(n) => {
                if let Some(line) = lines.get(n) {
                    return Ok(line.new_oid);
                }
                // One past the oldest entry is the value before it.
                match lines.last() {
                    Some(oldest) if n == lines.len() && !oldest.previous_oid.is_null() => {
                        Ok(oldest.previous_oid)
                    }
                    _ => Err(ReflogError::TooShort {
                        name: name.to_string(),
                        entries: lines.len(),
                    }),
                }
            }
            delegate::ReflogLookup::Date(time) => {
                if let Some(line) = lines
                    .iter()
                    .find(|line| line.signature.time.seconds <= time.seconds)
                {
                    return Ok(line.new_oid);
                }
                let oldest = lines.last().ok_or_else(|| ReflogError::Empty {
                    name: name.to_string(),
                })?;
                Ok(if oldest.previous_oid.is_null() {
                    oldest.new_oid
                } else {
                    oldest.previous_oid
                })
            }
        }
    }

    /// The `n`-th branch (or commit) `HEAD` was checked out from, newest
    /// first, as `checkout: moving from <from> to <to>` reflog lines name it.
    fn checked_out_before(&self, n: usize) -> Result<String, ReflogError> {
        let head = gix_ref::FullName::try_from("HEAD")
            .map_err(|error| ReflogError::Head(error.to_string()))?;
        let lines = self.reflog_lines(&head)?;
        lines
            .iter()
            .filter_map(|line| {
                let rest = line.message.strip_prefix(b"checkout: moving from ")?;
                let to = rest.rfind(b" to ")?;
                rest.get(..to)?.to_str().ok().map(str::to_owned)
            })
            .nth(n.saturating_sub(1))
            .ok_or(ReflogError::FewCheckouts(n))
    }

    /// The commits reachable from `tips`, newest committer date first
    /// (git's order for `:/`), the first whose message `regex` matches (or,
    /// `negated`, does not match).
    fn search_messages(
        &self,
        tips: Vec<ObjectId>,
        regex: &regex::bytes::Regex,
        negated: bool,
    ) -> Option<ObjectId> {
        let mut seen: std::collections::HashSet<ObjectId> = tips.iter().copied().collect();
        let mut queue = std::collections::BinaryHeap::new();
        let mut buf = Vec::new();
        for tip in tips {
            if let Ok(commit) = self.repo.odb.find_commit(&tip, &mut buf) {
                queue.push((commit.time().map_or(0, |time| time.seconds), tip));
            }
        }
        while let Some((_, id)) = queue.pop() {
            let Ok(commit) = self.repo.odb.find_commit(&id, &mut buf) else {
                continue;
            };
            if regex.is_match(commit.message) != negated {
                return Some(id);
            }
            let parents: Vec<ObjectId> = commit.parents().collect();
            for parent in parents {
                if seen.insert(parent) {
                    let mut parent_buf = Vec::new();
                    // A shallow clone names parents it does not hold.
                    if let Ok(found) = self.repo.odb.find_commit(&parent, &mut parent_buf) {
                        queue.push((found.time().map_or(0, |time| time.seconds), parent));
                    }
                }
            }
        }
        None
    }

    /// Every commit a reference or `HEAD` points at, `:/`'s starting points.
    fn every_tip(&self) -> Vec<ObjectId> {
        let mut tips = Vec::new();
        let mut add = |mut reference: gix_ref::Reference| {
            if let Ok(id) = reference.peel_to_id(&self.repo.refs, &self.repo.odb)
                && let Some(commit) = self.peel_to_commit(id)
            {
                tips.push(commit);
            }
        };
        if let Ok(Some(head)) = self.repo.refs.try_find("HEAD") {
            add(head);
        }
        if let Ok(platform) = self.repo.refs.iter()
            && let Ok(all) = platform.all()
        {
            for reference in all.flatten() {
                add(reference);
            }
        }
        tips.sort();
        tips.dedup();
        tips
    }
}

impl delegate::Revision for Resolve<'_> {
    fn find_ref(&mut self, name: &BStr) -> Result<(), gix_error::Error> {
        let found = self
            .repo
            .refs
            .try_find(name)
            .map_err(|error| refused(format!("reference {name}: {error}")))?
            .ok_or_else(|| refused(format!("no reference {name}")))?;
        let mut found = found;
        let full_name = found.name.clone();
        let id = found
            .peel_to_id(&self.repo.refs, &self.repo.odb)
            .map_err(|error| refused(format!("reference {name}: {error}")))?;
        self.current = Some(id);
        self.current_ref = Some(full_name);
        Ok(())
    }

    fn disambiguate_prefix(
        &mut self,
        prefix: gix_hash::Prefix,
        _hint: Option<delegate::PrefixHint<'_>>,
    ) -> Result<(), gix_error::Error> {
        match self.repo.odb.lookup_prefix(prefix, None) {
            Ok(Some(Ok(id))) => {
                self.current = Some(id);
                self.current_ref = None;
                Ok(())
            }
            Ok(Some(Err(()))) => Err(refused(format!("{prefix} is ambiguous"))),
            Ok(None) => Err(refused(format!("no object {prefix}"))),
            Err(error) => Err(refused(format!("{prefix}: {error}"))),
        }
    }

    fn reflog(&mut self, query: delegate::ReflogLookup) -> Result<(), gix_error::Error> {
        self.every_form("a reflog entry")?;
        let name = self
            .anchor_ref()
            .ok_or_else(|| self.refuse("HEAD names no reference".to_owned()))?;
        let found = self
            .reflog_lines(&name)
            .and_then(|lines| Self::reflog_entry(&lines, &name, query));
        match found {
            Ok(id) => {
                self.current = Some(id);
                self.current_ref = None;
                Ok(())
            }
            Err(error) => Err(self.refuse(error.to_string())),
        }
    }

    fn nth_checked_out_branch(&mut self, branch_no: usize) -> Result<(), gix_error::Error> {
        self.every_form("a checked-out branch")?;
        let before = self
            .checked_out_before(branch_no)
            .map_err(|error| self.refuse(error.to_string()))?;
        // A detached checkout is named by its commit id.
        if let Ok(id) = ObjectId::from_hex(before.as_bytes()) {
            self.current = Some(id);
            self.current_ref = None;
            return Ok(());
        }
        let branch = format!("refs/heads/{before}");
        self.find_ref(branch.as_bytes().as_bstr())
            .or_else(|_| self.find_ref(before.as_bytes().as_bstr()))
            .map_err(|_| {
                self.refuse(format!(
                    "the branch checked out before, {before}, no longer exists"
                ))
            })
    }

    fn sibling_branch(&mut self, kind: delegate::SiblingBranch) -> Result<(), gix_error::Error> {
        self.every_form("an upstream branch")?;
        if matches!(kind, delegate::SiblingBranch::Push) {
            return self.unsupported(
                "@{push} is not supported: the branch a push goes to depends on the push \
                 configuration; name the remote branch instead (origin/<branch>)",
            );
        }
        let branch = self
            .anchor_ref()
            .and_then(|name| {
                // `HEAD@{u}` is the upstream of the branch HEAD is on.
                if name.as_bstr() == "HEAD" {
                    return current_branch(self.repo);
                }
                name.as_bstr()
                    .to_str()
                    .ok()?
                    .strip_prefix("refs/heads/")
                    .map(str::to_owned)
            })
            .ok_or_else(|| self.refuse("@{upstream} needs a branch".to_owned()))?;
        let upstream = upstream_ref(&self.repo.git_dir, &branch)
            .ok_or_else(|| self.refuse(format!("branch {branch} has no upstream")))?;
        let upstream = match upstream {
            Upstream::Mapped(reference) => reference,
            Upstream::Unfetched { merge } => {
                return Err(self.refuse(format!(
                    "the upstream of {branch}, {merge}, is fetched by none of its remote's refspecs"
                )));
            }
        };
        self.find_ref(upstream.as_bytes().as_bstr()).map_err(|_| {
            self.refuse(format!(
                "the upstream of {branch}, {upstream}, is not in the checkout"
            ))
        })
    }
}

impl delegate::Navigate for Resolve<'_> {
    fn traverse(&mut self, kind: delegate::Traversal) -> Result<(), gix_error::Error> {
        let mut id = self.current()?;
        let (steps, parent) = match kind {
            delegate::Traversal::NthParent(n) => (1, n.saturating_sub(1)),
            delegate::Traversal::NthAncestor(n) => (n, 0),
        };
        for _ in 0..steps {
            let commit = self
                .peel_to_commit(id)
                .and_then(|commit| self.repo.commit(commit))
                .ok_or_else(|| refused(format!("no commit {id}")))?;
            id = *commit
                .parents
                .get(parent)
                .ok_or_else(|| refused(format!("commit {id} has no such parent")))?;
        }
        self.current = Some(id);
        Ok(())
    }

    fn peel_until(&mut self, kind: delegate::PeelTo<'_>) -> Result<(), gix_error::Error> {
        let id = self.current()?;
        match kind {
            delegate::PeelTo::ObjectKind(gix_object::Kind::Commit)
            | delegate::PeelTo::RecursiveTagObject => {
                self.current = Some(
                    self.peel_to_commit(id)
                        .ok_or_else(|| refused(format!("{id} is not a commit")))?,
                );
                Ok(())
            }
            delegate::PeelTo::ValidObject => {
                let mut buf = Vec::new();
                match self.repo.odb.try_find(&id, &mut buf) {
                    Ok(Some(_)) => Ok(()),
                    _ => Err(refused(format!("no object {id}"))),
                }
            }
            delegate::PeelTo::Path(_) => {
                self.unsupported("a file in a commit (<rev>:<path>) is not a commit")
            }
            delegate::PeelTo::ObjectKind(_) => {
                self.unsupported("a tree, blob or tag object is not a commit")
            }
        }
    }

    fn find(&mut self, regex: &BStr, negated: bool) -> Result<(), gix_error::Error> {
        self.every_form("a message search")?;
        let pattern = regex
            .to_str()
            .map_err(|_| self.refuse(format!("the message search {regex} is not UTF-8")))?;
        let compiled = regex::bytes::Regex::new(pattern).map_err(|error| {
            self.refuse(format!(
                "the message search {pattern} is not a regular expression: {error}"
            ))
        })?;
        // `<rev>^{/text}` searches from `<rev>`; `:/text` from every reference.
        let tips = match self.current {
            Some(id) => self.peel_to_commit(id).into_iter().collect(),
            None => self.every_tip(),
        };
        match self.search_messages(tips, &compiled, negated) {
            Some(id) => {
                self.current = Some(id);
                self.current_ref = None;
                Ok(())
            }
            None => Err(self.refuse(format!("no commit's message matches {pattern}"))),
        }
    }

    fn index_lookup(&mut self, _path: &BStr, _stage: u8) -> Result<(), gix_error::Error> {
        self.unsupported("a file in the index (:<path>) is not a commit")
    }
}

impl delegate::Kind for Resolve<'_> {
    fn kind(&mut self, _kind: gix_revision::spec::Kind) -> Result<(), gix_error::Error> {
        self.unsupported("a range (a..b, a...b, ^a) names more than one commit")
    }
}

impl gix_revision::spec::parse::Delegate for Resolve<'_> {
    fn done(&mut self) -> Result<(), gix_error::Error> {
        Ok(())
    }
}

/// The commit `rev` names, as `git rev-parse` reads it (see [`Resolve`]);
/// an annotated tag peeled.
fn commit_id(repo: &Repo, rev: &str) -> Option<ObjectId> {
    resolve_commit(repo, rev, false).ok()
}

/// [`commit_id`], reading every form when `every_form`, or why `rev` names
/// no commit, when opentide knows (`None` for a revision that names
/// nothing).
fn resolve_commit(repo: &Repo, rev: &str, every_form: bool) -> Result<ObjectId, Option<String>> {
    let mut resolve = Resolve {
        repo,
        every_form,
        current: None,
        current_ref: None,
        refusal: None,
    };
    if gix_revision::spec::parse(rev.as_bytes().as_bstr(), &mut resolve).is_err() {
        return Err(resolve.refusal);
    }
    let id = resolve.current.ok_or(None)?;
    resolve
        .peel_to_commit(id)
        .ok_or_else(|| Some(format!("{id} is not a commit")))
}

fn has_commit(repo: &Repo, id: &str) -> bool {
    ObjectId::from_hex(id.as_bytes()).is_ok_and(|id| repo.commit(id).is_some())
}

fn parents(repo: &Repo, id: ObjectId) -> Option<Vec<ObjectId>> {
    repo.commit(id).map(|commit| commit.parents)
}

/// HEAD's first parent when the checkout holds it:
/// `None` for the first commit; an error when a shallow clone names a parent
/// it does not hold, which must not read as an empty diff.
fn production_base(repo: &Repo, head: ObjectId) -> Result<Option<ObjectId>, GitError> {
    let parents =
        parents(repo, head).ok_or_else(|| failed(format!("Could not find git commit {head}")))?;
    let Some(parent) = parents.first().copied() else {
        return Ok(None);
    };
    if repo.commit(parent).is_none() {
        return Err(missing_parent(repo, parent));
    }
    Ok(Some(parent))
}

/// The failure of a parent the checkout names but does not hold: in a
/// shallow clone, what to fetch.
fn missing_parent(repo: &Repo, parent: ObjectId) -> GitError {
    if repo.shallow {
        failed(format!(
            "Could not find git commit {parent}: {SHALLOW_HINT}"
        ))
    } else {
        failed(format!("Could not find git commit {parent}"))
    }
}

/// Why a shallow clone cannot compute a diff, and what to fetch.
const SHALLOW_HINT: &str = "the checkout is shallow, so it does not hold the commits the diff \
                            needs. Check out the full history (`fetch-depth: 0` in GitHub \
                            Actions, `GIT_DEPTH: \"0\"` on GitLab, `fetchDepth: 0` on Azure \
                            Pipelines)";

/// The first parent of the merge commit a request run builds, when `merge`
/// has two parents, the first is in the checkout, and the second is `head`
/// when given.
fn merge_first_parent(repo: &Repo, merge: Option<&str>, head: Option<&str>) -> Option<ObjectId> {
    let merge = ObjectId::from_hex(merge?.as_bytes()).ok()?;
    let found = parents(repo, merge)?;
    let [first, second] = found.as_slice() else {
        return None;
    };
    if head.is_some_and(|head| ObjectId::from_hex(head.as_bytes()).ok() != Some(*second)) {
        return None;
    }
    repo.commit(*first).map(|_| *first)
}

fn event(env: Env<'_>) -> Option<serde_json::Value> {
    let path = set(env, "GITHUB_EVENT_PATH")?;
    let text = std::fs::read_to_string(path).ok()?;
    serde_json::from_str(&text).ok()
}

/// Where a push's diff starts, from what the CI platform says the branch
/// held before the push (#1683).
enum PushBefore {
    /// The branch's tip before the push, a commit the checkout holds.
    Commit(String),
    /// All zeros: the push created the branch, so every file it holds is new.
    Created,
    /// Nothing usable: the run reads its last commit, and says why.
    Unknown(String),
}

/// Whether a commit id is all zeros, as a push that created its branch
/// names the commit before it.
fn all_zeros(sha: &str) -> bool {
    sha.trim_matches('0').is_empty()
}

/// The branch tip before a GitHub push: the push
/// event's `before`.
fn github_push_before(repo: &Repo, env: Env<'_>) -> PushBefore {
    let Some(before) = event(env).and_then(|event| {
        event
            .get("before")
            .and_then(serde_json::Value::as_str)
            .map(str::to_owned)
    }) else {
        return PushBefore::Unknown("the run names no push event with a `before` commit".into());
    };
    if all_zeros(&before) {
        PushBefore::Created
    } else if has_commit(repo, &before) {
        PushBefore::Commit(before)
    } else {
        PushBefore::Unknown(format!(
            "the push event's `before` commit {before} is not in this checkout"
        ))
    }
}

/// The branch tip before a GitLab push: `CI_COMMIT_BEFORE_SHA`. GitLab
/// sets it to all zeros on a branch's first push, and also on a pipeline no
/// push started (`CI_PIPELINE_SOURCE` `web`, `schedule`, `api`, ...), which
/// is not a new branch. A commit the checkout does not hold (a force push
/// replaced it) is no base either.
fn gitlab_push_before(repo: &Repo, env: Env<'_>) -> PushBefore {
    match set(env, "CI_COMMIT_BEFORE_SHA") {
        Some(before) if all_zeros(&before) => match set(env, "CI_PIPELINE_SOURCE") {
            None => PushBefore::Created,
            Some(source) if source == "push" => PushBefore::Created,
            Some(source) => PushBefore::Unknown(format!(
                "a `{source}` pipeline names no commit before it (CI_COMMIT_BEFORE_SHA is all zeros)"
            )),
        },
        Some(before) if commit_id(repo, &before).is_some() => PushBefore::Commit(before),
        Some(before) => PushBefore::Unknown(format!(
            "CI_COMMIT_BEFORE_SHA {before} is not in this checkout"
        )),
        None => PushBefore::Unknown("CI_COMMIT_BEFORE_SHA is not set".into()),
    }
}

/// The variable that names the commit a push's diff starts at, on any
/// provider (#1683): for Azure Pipelines, which names none itself.
pub const PUSH_BASE_VARIABLE: &str = "OPENTIDE_PUSH_BASE";

/// How the note of a push that read only its last commit begins, for a host
/// that shows it as the CI run's warning.
pub const LAST_COMMIT_ONLY_PREFIX: &str = "This push's diff starts at its last commit's parent";

/// The commit `OPENTIDE_PUSH_BASE` names, when it is set: a commit of the
/// checkout that is an ancestor of HEAD, else an error.
fn push_base_override(repo: &Repo, env: Env<'_>) -> Result<Option<ObjectId>, GitError> {
    let Some(value) = set(env, PUSH_BASE_VARIABLE) else {
        return Ok(None);
    };
    let base = commit_id(repo, &value).ok_or_else(|| {
        GitError::PushBase(if repo.shallow {
            format!(
                "{PUSH_BASE_VARIABLE}={value} is not a commit of this checkout: the checkout is \
                 shallow, so it does not hold it. Check out the full history (`fetchDepth: 0` on \
                 Azure Pipelines, `fetch-depth: 0` in GitHub Actions, `GIT_DEPTH: \"0\"` on GitLab)"
            )
        } else {
            format!(
                "{PUSH_BASE_VARIABLE}={value} is not a commit of this checkout: name a commit id \
                 the checkout holds"
            )
        })
    })?;
    let head = head_or_unborn(repo)?
        .ok_or_else(|| failed("The git repository has no commits yet".to_owned()))?;
    if merge_base(repo, base, head) != Some(base) {
        return Err(GitError::PushBase(format!(
            "{PUSH_BASE_VARIABLE}={value} is not an ancestor of HEAD ({head}): name a commit \
             the checked-out commit descends from"
        )));
    }
    Ok(Some(base))
}

/// What a push run that read only its last commit says: the commits before
/// it in the same push are not in the diff.
fn last_commit_only(why: &str) -> String {
    format!(
        "{LAST_COMMIT_ONLY_PREFIX}: {why}. Rules that earlier \
         commits of the same push changed are not in it; pass --all to deploy every rule file"
    )
}

/// A pull request's base and head commits from the event.
fn github_request_shas(repo: &Repo, env: Env<'_>) -> Option<(String, String)> {
    let event = event(env)?;
    let request = event.get("pull_request")?;
    let base = request.get("base")?.get("sha")?.as_str()?.to_owned();
    let head = request.get("head")?.get("sha")?.as_str()?.to_owned();
    (has_commit(repo, &base) && has_commit(repo, &head)).then_some((base, head))
}

fn merge_base(repo: &Repo, a: ObjectId, b: ObjectId) -> Option<ObjectId> {
    let mut graph = gix_revwalk::Graph::new(&repo.odb, None);
    let bases = gix_revision::merge_base(a, &[b], &mut graph).ok()??;
    Some(*bases.first())
}

/// The request's base and head from `origin/<target>` and `origin/<source>`,
/// as the checkout holds them. Nothing is fetched (this crate reads no
/// network), so the checkout must already hold both branches.
fn origin_request(
    repo: &Repo,
    source: &str,
    target: &str,
) -> Result<(ObjectId, ObjectId), GitError> {
    let source = format!("origin/{}", source.trim_start_matches("refs/heads/"));
    let target = format!("origin/{target}");
    let target_id = commit_id(repo, &target)
        .ok_or_else(|| failed(format!("Could not find git ref {target}")))?;
    let source_id = commit_id(repo, &source)
        .ok_or_else(|| failed(format!("Could not find git ref {source}")))?;
    let base = merge_base(repo, target_id, source_id).ok_or_else(|| {
        failed(
            "You may not have a sufficient Checkout Depth configuration | If you run very old Pull \
             Requests, this setting may need to be increased, or reopen a PR",
        )
    })?;
    Ok((base, source_id))
}

/// The paths added, renamed or modified from `base` to `head`, relative to
/// the git top level, sorted. With no `base` (`head` is a root commit, the
/// first of a repository), every file of `head` is added.
fn changed_between(
    repo: &Repo,
    base: Option<ObjectId>,
    head: ObjectId,
) -> Result<Vec<String>, GitError> {
    let mut paths: Vec<String> = tree_changes(repo, base, head)?
        .into_iter()
        .filter_map(|change| match change {
            gix_diff::tree::recorder::Change::Addition {
                entry_mode, path, ..
            }
            | gix_diff::tree::recorder::Change::Modification {
                entry_mode, path, ..
            } if !entry_mode.is_tree() => Some(String::from_utf8_lossy(&path).into_owned()),
            _ => None,
        })
        .collect();
    paths.sort();
    paths.dedup();
    Ok(paths)
}

/// A file a commit changed against its first parent, with its content on
/// each side.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitChange {
    /// Its path, relative to the git top level.
    pub path: String,
    /// What the parent held; `None` when the commit added it.
    pub before: Option<Vec<u8>>,
    /// What the commit holds; `None` when the commit deleted it.
    pub after: Option<Vec<u8>>,
}

/// The files under `folder` (relative to `start`) that the commit `rev`
/// changed against its first parent, sorted by path, as `git diff
/// --no-renames <rev>^ <rev> -- <folder>` lists them, each with what `git
/// show` prints of it on either side. `rev` is read as `git rev-parse` reads
/// it, except what names no single commit (a range, a path, `@{push}`). The
/// checkout is found with `env` (`GIT_DIR`, `GIT_WORK_TREE`,
/// `GIT_CEILING_DIRECTORIES`; see [`discover_with`]). A root commit has no
/// parent to compare with, and an object the checkout cannot read is an
/// error, not an empty side.
pub fn commit_changes(
    start: &Path,
    env: OsEnv<'_>,
    rev: &str,
    folder: &str,
) -> Result<Vec<CommitChange>, GitError> {
    let (top, _) =
        discover_with(start, env).ok_or_else(|| GitError::MissingCheckout(start.to_path_buf()))?;
    let repo = open_with(start, env)?;
    let head = resolve_commit(&repo, rev, true).map_err(|reason| {
        failed(match reason {
            Some(reason) => format!("Could not find git commit {rev}: {reason}"),
            None => format!("Could not find git commit {rev}"),
        })
    })?;
    let parents = parents(&repo, head).ok_or_else(|| missing_parent(&repo, head))?;
    let Some(parent) = parents.first().copied() else {
        return Err(failed(format!(
            "Commit {rev} has no parent to compare with"
        )));
    };
    if repo.commit(parent).is_none() {
        return Err(missing_parent(&repo, parent));
    }
    let scope = pathspec_scope(start, &top, folder);
    let within = |path: &str| {
        scope.is_empty()
            || path
                .strip_prefix(scope.as_str())
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
    };
    let blob = |oid: ObjectId| -> Result<Vec<u8>, GitError> {
        let mut buf = Vec::new();
        repo.odb
            .find_blob(&oid, &mut buf)
            .map(|blob| blob.data.to_vec())
            .map_err(|error| failed(format!("Could not find git object {oid}: {error}")))
    };
    let mut changes: std::collections::BTreeMap<String, CommitChange> =
        std::collections::BTreeMap::new();
    for change in tree_changes(&repo, Some(parent), head)? {
        use gix_diff::tree::recorder::Change;
        // A file's side, or none where the entry is a folder (a file that
        // became a folder, or the reverse, is a deletion and an addition).
        let side = |mode: gix_object::tree::EntryMode, oid: ObjectId| {
            if mode.is_tree() || mode.is_commit() {
                Ok(None)
            } else {
                blob(oid).map(Some)
            }
        };
        let (path, before, after) = match change {
            Change::Addition {
                entry_mode,
                oid,
                path,
                ..
            } => (path, None, side(entry_mode, oid)?),
            Change::Deletion {
                entry_mode,
                oid,
                path,
                ..
            } => (path, side(entry_mode, oid)?, None),
            Change::Modification {
                previous_entry_mode,
                previous_oid,
                entry_mode,
                oid,
                path,
            } => (
                path,
                side(previous_entry_mode, previous_oid)?,
                side(entry_mode, oid)?,
            ),
        };
        if before.is_none() && after.is_none() {
            continue;
        }
        let path = String::from_utf8_lossy(&path).into_owned();
        if !within(&path) {
            continue;
        }
        let entry = changes.entry(path.clone()).or_insert(CommitChange {
            path,
            before: None,
            after: None,
        });
        if before.is_some() {
            entry.before = before;
        }
        if after.is_some() {
            entry.after = after;
        }
    }
    Ok(changes.into_values().collect())
}

/// `folder`, a pathspec relative to `start`, as a path from the top level
/// `top` (`/`-separated, empty for the whole tree).
fn pathspec_scope(start: &Path, top: &Path, folder: &str) -> String {
    let below = match (gix_path::realpath(start), gix_path::realpath(top)) {
        (Ok(start), Ok(top)) => dunce::simplified(&start)
            .strip_prefix(dunce::simplified(&top))
            .ok()
            .map(|relative| {
                relative
                    .components()
                    .map(|part| part.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default(),
        _ => Vec::new(),
    };
    let parts: Vec<&str> = below
        .iter()
        .map(String::as_str)
        .chain(folder.split('/'))
        .filter(|part| !part.is_empty() && *part != ".")
        .collect();
    parts.join("/")
}

/// Every change of a file or folder from `base` to `head`, as gix records
/// them (no rename tracking: a rename is a deletion and an addition).
fn tree_changes(
    repo: &Repo,
    base: Option<ObjectId>,
    head: ObjectId,
) -> Result<Vec<gix_diff::tree::recorder::Change>, GitError> {
    let tree = |id: ObjectId| -> Result<Vec<u8>, GitError> {
        let commit = repo
            .commit(id)
            .ok_or_else(|| failed(format!("Could not find git commit {id}")))?;
        let mut buf = Vec::new();
        repo.odb
            .find_tree_iter(&commit.tree, &mut buf)
            .map_err(|error| {
                failed(format!(
                    "Could not find git object {}: {error}",
                    commit.tree
                ))
            })?;
        Ok(buf)
    };
    // The empty tree: no entry, so each of `head`'s files is an addition.
    let old = match base {
        Some(base) => tree(base)?,
        None => Vec::new(),
    };
    let new = tree(head)?;
    let mut recorder = gix_diff::tree::Recorder::default();
    gix_diff::tree(
        gix_object::TreeRefIter::from_bytes(&old, gix_hash::Kind::Sha1),
        gix_object::TreeRefIter::from_bytes(&new, gix_hash::Kind::Sha1),
        gix_diff::tree::State::default(),
        &repo.odb,
        &mut recorder,
    )
    .map_err(|error| failed(format!("Could not find git object: {error}")))?;
    Ok(recorder.records)
}

/// The commits a run's diff spans: `base` (none for a root commit or a
/// push that created its branch) to `head`.
struct Range {
    repo: Repo,
    base: Option<ObjectId>,
    head: ObjectId,
    note: Option<String>,
}

/// The commit HEAD names, if any.
fn head_commit(repo: &Repo) -> Option<ObjectId> {
    repo.reference("HEAD")
}

/// The files the run's commits changed, from the git
/// top level. `workspace` is the detection workspace; `cwd` the working
/// directory a CI run without its checkout variable searches from.
pub fn changed_paths(
    workspace: &Path,
    cwd: &Path,
    env: Env<'_>,
    source: DiffSource,
) -> Result<Vec<String>, GitError> {
    changed_paths_noted(workspace, cwd, env, source).map(|(paths, _)| paths)
}

/// [`changed_paths`], with what the run should say when a push's diff could
/// start only at its last commit's parent (#1683): the platform named no
/// commit the branch held before the push (Azure Pipelines never does), or
/// the checkout does not hold it, so earlier commits of the same push are
/// not in the diff. A push that created its branch (an all-zero `before`)
/// reads every file of the run's commit.
pub fn changed_paths_noted(
    workspace: &Path,
    cwd: &Path,
    env: Env<'_>,
    source: DiffSource,
) -> Result<(Vec<String>, Option<String>), GitError> {
    match diff_range(workspace, cwd, env, source)? {
        Some(range) => Ok((
            changed_between(&range.repo, range.base, range.head)?,
            range.note,
        )),
        None => Ok((Vec::new(), None)),
    }
}

/// How the run's diff changed a file (`opentide backtest --changed`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChangeState {
    /// The base has no such file.
    Added,
    /// Both sides have it, with different content.
    Modified,
    /// The head has no such file.
    Deleted,
}

/// A file the run's diff changed, with what its base held.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChangedRule {
    /// Its path, relative to the git top level.
    pub path: String,
    /// How the diff changed it.
    pub state: ChangeState,
    /// What the base held (read as UTF-8, invalid bytes replaced): `None` for
    /// a file the diff added, or when the diff has no base (a root commit, a
    /// push that created its branch).
    pub base: Option<String>,
    /// What the head holds (read as UTF-8, invalid bytes replaced): `None` for
    /// a file the diff deleted. A checkout whose files were restored from the
    /// base (`opentide setup ci` restores the trusted configuration) has the
    /// head's content only here.
    pub head: Option<String>,
}

/// The files [`changed_paths_noted`]'s diff changed, each with its state and
/// the content its base held, sorted by path: what a backtest needs to find
/// the base version of a changed rule and to retire a deleted one. `keep`
/// says which paths to return (a rule file), so no other blob is read. The
/// diff is the same one, so a base it cannot find is the same error; the
/// note is [`changed_paths_noted`]'s.
///
/// # Errors
///
/// [`GitError`]: the checkout cannot be found or read, or the diff's base
/// cannot be found.
pub fn changed_rules(
    workspace: &Path,
    cwd: &Path,
    env: Env<'_>,
    source: DiffSource,
    keep: &dyn Fn(&str) -> bool,
) -> Result<(Vec<ChangedRule>, Option<String>), GitError> {
    let Some(range) = diff_range(workspace, cwd, env, source)? else {
        return Ok((Vec::new(), None));
    };
    let rules = changed_rules_between(&range.repo, range.base, range.head, keep)?;
    Ok((rules, range.note))
}

/// The committer date (UTC) of the checkout's HEAD commit; `None` without a
/// checkout or a commit.
pub fn head_date(workspace: &Path, env: Env<'_>) -> Option<jiff::civil::Date> {
    let os = os_env(env);
    let repo = open_with(workspace, &os).ok()?;
    let head = head_commit(&repo)?;
    let seconds = repo.seconds(head);
    let at = jiff::Timestamp::from_second(seconds).ok()?;
    (seconds > 0).then(|| crate::exclusions::day(at))
}

/// The merge base of HEAD with the default branch of the checkout at
/// `workspace`, which `exclusion_lifetime` judges an entry against, as
/// `validate` and the language server read it from the process's environment
/// (git's own `GIT_DIR` and `GIT_CONFIG_*`, and the CI's variables): the check
/// is given no environment of the run.
#[expect(
    clippy::disallowed_methods,
    reason = "git places the checkout by the process's variables, as `RootOptions::from_env` does the workspace"
)]
pub fn lifetime_base(workspace: &Path) -> Option<Box<dyn BaseRevision>> {
    base_revision(workspace, &|name| std::env::var(name).ok())
}

/// The commit `exclusion_lifetime` compares HEAD with: the merge base with the
/// default branch, the one the CI (or `OPENTIDE_DEFAULT_BRANCH`) names, else
/// `origin/HEAD`'s, else the first of [`DEFAULT_BRANCH_NAMES`], its copy on
/// `origin` before the local one. Where that merge base is HEAD itself and the
/// run is a push, it is the commit the branch held before the push, when the
/// run names it (as [`changed_paths_noted`] reads it). `None` without a
/// checkout or a commit, without such a branch, and where the history does not
/// reach the merge base (a shallow clone).
///
/// The base of a commit is kept and shared: each call reads HEAD and the
/// default branch again, and a new base is read when either moved.
pub fn base_revision(workspace: &Path, env: Env<'_>) -> Option<Box<dyn BaseRevision>> {
    let os = os_env(env);
    let (top, git_dir) = discover_with(workspace, &os)?;
    let repo = opened(&top, &git_dir)?;
    let head = head_commit(&repo)?;
    let names: Vec<String> = match default_branch(ci(env), env) {
        Some(name) => vec![name],
        None => remote_default_branch(&repo)
            .into_iter()
            .chain(DEFAULT_BRANCH_NAMES.map(str::to_owned))
            .collect(),
    };
    let target = names
        .iter()
        .map(|name| format!("origin/{name}"))
        .chain(names.iter().cloned())
        .find_map(|name| commit_id(&repo, &name))?;
    let before = pushed_before(&repo, env);
    let real_top = dunce::canonicalize(&top).unwrap_or_else(|_| top.clone());
    let root = dunce::canonicalize(workspace).unwrap_or_else(|_| workspace.to_path_buf());
    let prefix = slashed(root.strip_prefix(&real_top).unwrap_or(Path::new("")));
    let key = BaseKey {
        git_dir: git_dir.clone(),
        prefix,
        head,
        target,
        before,
    };
    let mut kept = BASES
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(base) = kept.iter().find(|base| base.key == key) {
        return Some(Box::new(Kept(Arc::clone(base))));
    }
    let merged = merge_base(&repo, head, target)?;
    let base = before.filter(|_| merged == head).unwrap_or(merged);
    let seconds = repo.seconds(head);
    let at = jiff::Timestamp::from_second(seconds).ok()?;
    if seconds <= 0 {
        return None;
    }
    let base = Arc::new(DefaultBase {
        git_dir,
        opened_at: top,
        top: real_top,
        base,
        head_date: crate::exclusions::day(at),
        files: Mutex::default(),
        rules: OnceLock::new(),
        key,
    });
    // One per workspace: the commits before it are not asked for again.
    kept.retain(|other| {
        (&other.key.git_dir, &other.key.prefix) != (&base.key.git_dir, &base.key.prefix)
    });
    kept.push(Arc::clone(&base));
    Some(Box::new(Kept(base)))
}

/// The commit a push's branch held before it, when the run is a push and
/// names one the checkout holds.
fn pushed_before(repo: &Repo, env: Env<'_>) -> Option<ObjectId> {
    if diff_source(env) != DiffSource::Push {
        return None;
    }
    // A wrong `OPENTIDE_PUSH_BASE` is the diff's error to report.
    if let Ok(Some(base)) = push_base_override(repo, env) {
        return Some(base);
    }
    let before = match ci(env) {
        Ci::GitHub => github_push_before(repo, env),
        Ci::GitLab => gitlab_push_before(repo, env),
        Ci::Azure | Ci::Local => return None,
    };
    match before {
        PushBefore::Commit(before) => commit_id(repo, &before),
        PushBefore::Created | PushBefore::Unknown(_) => None,
    }
}

thread_local! {
    /// The repository this thread last read a base from. Its handles stay on
    /// one thread, so each thread opens its own, once.
    static OPENED: RefCell<Option<(PathBuf, Rc<Repo>)>> = const { RefCell::new(None) };
}

/// The repository at `top` whose git directory is `git_dir`, opened once.
fn opened(top: &Path, git_dir: &Path) -> Option<Rc<Repo>> {
    OPENED.with_borrow_mut(|kept| {
        if let Some((at, repo)) = kept
            && at == git_dir
        {
            return Some(Rc::clone(repo));
        }
        let repo = Rc::new(open_at(top, git_dir.to_path_buf()).ok()?);
        *kept = Some((git_dir.to_path_buf(), Rc::clone(&repo)));
        Some(repo)
    })
}

/// A relative path as git names it.
fn slashed(path: &Path) -> String {
    path.components()
        .map(|part| part.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

/// What a [`DefaultBase`] is the base of. A commit's content never changes, so
/// two runs that read the same key share one.
#[derive(Debug, PartialEq, Eq)]
struct BaseKey {
    git_dir: PathBuf,
    /// The workspace below the top level, as git names it; empty for the top.
    prefix: String,
    head: ObjectId,
    /// The default branch's commit.
    target: ObjectId,
    /// [`pushed_before`].
    before: Option<ObjectId>,
}

/// The bases read last, one per workspace.
static BASES: Mutex<Vec<Arc<DefaultBase>>> = Mutex::new(Vec::new());

/// The texts of the base's YAML files by each uuid they hold.
type ByUuid = HashMap<String, Vec<Arc<str>>>;

/// [`base_revision`]'s base commit, read on demand and kept.
#[derive(Debug)]
struct DefaultBase {
    git_dir: PathBuf,
    /// The checkout's top level, as discovered.
    opened_at: PathBuf,
    /// The checkout's top level, canonical.
    top: PathBuf,
    base: ObjectId,
    head_date: jiff::civil::Date,
    /// The files read so far, by their path from the top level.
    files: Mutex<HashMap<String, Committed>>,
    /// [`DefaultBase::scan`], read once.
    rules: OnceLock<ByUuid>,
    key: BaseKey,
}

impl DefaultBase {
    fn open(&self) -> Option<Rc<Repo>> {
        opened(&self.opened_at, &self.git_dir)
    }

    fn read(&self, relative: &str) -> Committed {
        let (folder, name) = relative.rsplit_once('/').unwrap_or(("", relative));
        let Some(repo) = self.open() else {
            return Committed::Unknown;
        };
        let Ok(entries) = tree_entries(&repo, self.base, folder) else {
            return Committed::Unknown;
        };
        match entries
            .into_iter()
            .find(|(found, _, blob)| *blob && found == name)
        {
            Some((_, id, _)) => blob_text(&repo, &id).map_or(Committed::Unknown, Committed::Text),
            None => Committed::Absent,
        }
    }

    /// One pass over the YAML files of the workspace in the base; `None` when
    /// the tree cannot be read, which is not kept.
    fn scan(&self) -> Option<ByUuid> {
        let repo = self.open()?;
        let changes = tree_changes(&repo, None, self.base).ok()?;
        let below = if self.key.prefix.is_empty() {
            String::new()
        } else {
            format!("{}/", self.key.prefix)
        };
        let mut found = ByUuid::new();
        for change in changes {
            let gix_diff::tree::recorder::Change::Addition {
                entry_mode,
                path,
                oid,
                ..
            } = change
            else {
                continue;
            };
            let path = String::from_utf8_lossy(&path);
            let yaml = Path::new(path.as_ref())
                .extension()
                .is_some_and(|extension| extension == "yaml" || extension == "yml");
            if !(entry_mode.is_blob() && yaml && path.starts_with(&below)) {
                continue;
            }
            let Ok(text) = blob_text(&repo, &oid) else {
                continue;
            };
            let text: Arc<str> = text.into();
            for uuid in uuids(&text) {
                found.entry(uuid).or_default().push(Arc::clone(&text));
            }
        }
        Some(found)
    }
}

/// The uuids `text` writes, lower-cased, each once.
fn uuids(text: &str) -> BTreeSet<String> {
    text.split(|c: char| !(c.is_ascii_hexdigit() || c == '-'))
        .filter(|word| word.len() == 36 && uuid::Uuid::try_parse(word).is_ok())
        .map(str::to_ascii_lowercase)
        .collect()
}

/// A kept [`DefaultBase`], as one run holds it.
#[derive(Debug)]
struct Kept(Arc<DefaultBase>);

impl BaseRevision for Kept {
    fn head_date(&self) -> jiff::civil::Date {
        self.0.head_date
    }

    fn file(&self, path: &Path) -> Committed {
        // The file may not be saved yet (an editor's new buffer): its folder
        // is what is resolved then.
        let real = dunce::canonicalize(path).ok().or_else(|| {
            let folder = dunce::canonicalize(path.parent()?).ok()?;
            Some(folder.join(path.file_name()?))
        });
        let Some(relative) = real
            .as_deref()
            .and_then(|real| real.strip_prefix(&self.0.top).ok())
            .map(slashed)
        else {
            return Committed::Unknown;
        };
        let mut files = self
            .0
            .files
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(read) = files.get(&relative) {
            return read.clone();
        }
        let found = self.0.read(&relative);
        // A read that failed is tried again.
        if found != Committed::Unknown {
            files.insert(relative, found.clone());
        }
        found
    }

    fn holding(&self, uuid: &str) -> Vec<String> {
        let rules = match self.0.rules.get() {
            Some(rules) => rules,
            None => match self.0.scan() {
                Some(rules) => self.0.rules.get_or_init(|| rules),
                None => return Vec::new(),
            },
        };
        rules
            .get(&uuid.to_ascii_lowercase())
            .map(|texts| texts.iter().map(|text| text.as_ref().to_owned()).collect())
            .unwrap_or_default()
    }
}

/// One revision of a file on the branch: the commit that made the file what it
/// is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Revision {
    /// The commit.
    pub commit: String,
    /// The commit's committer time, in seconds since the epoch.
    pub seconds: i64,
    /// What the file held after the commit; `None` when the commit deleted it.
    pub content: Option<Vec<u8>>,
}

/// A file's revisions on a branch.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FileHistory {
    /// Where the file changed, newest first, down to the first change at or
    /// before the floor it was asked for.
    pub revisions: Vec<Revision>,
    /// Whether the walk reached that change (or the first commit of the
    /// branch). `false`: a shallow clone ends before it, so what the file held
    /// at the floor is unknown.
    pub complete: bool,
}

/// The history of each file now in `folder` (relative to `workspace`, as `/`)
/// along the first parents from HEAD: for each file the commits that changed
/// it, newest first, down to the first at or before `floor` (seconds since the
/// epoch), the revision that was in force then. One walk serves every file,
/// and a commit that leaves the folder as it was costs one comparison.
///
/// `None` when the checkout has no commit. A shallow clone's oldest commit is
/// the revision in force for what it holds when it is at or before the floor;
/// a file whose walk ends at the edge before that is not `complete`.
///
/// # Errors
///
/// [`GitError`]: no checkout holds `workspace`, or an object cannot be read.
pub fn folder_history(
    workspace: &Path,
    env: Env<'_>,
    folder: &str,
    floor: i64,
) -> Result<Option<std::collections::BTreeMap<String, FileHistory>>, GitError> {
    use std::collections::{BTreeMap, BTreeSet};
    let os = os_env(env);
    let (top, _) = discover_with(workspace, &os)
        .ok_or_else(|| GitError::MissingCheckout(workspace.to_path_buf()))?;
    let repo = open_with(workspace, &os)?;
    let Some(head) = head_or_unborn(&repo)? else {
        return Ok(None);
    };
    let top = std::fs::canonicalize(&top).unwrap_or(top);
    let root = std::fs::canonicalize(workspace).unwrap_or_else(|_| workspace.to_path_buf());
    let prefix = root
        .strip_prefix(&top)
        .map(|relative| relative.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    let folder = folder.trim_matches('/');
    let path = if prefix.is_empty() {
        folder.to_owned()
    } else {
        format!("{prefix}/{folder}")
    };
    let entries = |id: ObjectId| -> Result<BTreeMap<String, ObjectId>, GitError> {
        Ok(tree_entries(&repo, id, &path)?
            .into_iter()
            .filter(|(_, _, blob)| *blob)
            .map(|(name, oid, _)| (name, oid))
            .collect())
    };
    let blob = |oid: &ObjectId| -> Result<Vec<u8>, GitError> {
        let mut buf = Vec::new();
        repo.odb
            .find_blob(oid, &mut buf)
            .map(|found| found.data.to_vec())
            .map_err(|error| failed(format!("Could not find git object {oid}: {error}")))
    };
    let mut current = head;
    let mut here = entries(current)?;
    let mut pending: BTreeSet<String> = here.keys().cloned().collect();
    let mut found: BTreeMap<String, FileHistory> = pending
        .iter()
        .map(|name| (name.clone(), FileHistory::default()))
        .collect();
    while !pending.is_empty() {
        let commit = repo
            .commit(current)
            .ok_or_else(|| failed(format!("Could not find git commit {current}")))?;
        let seconds = repo.seconds(current);
        let revision = |oid: Option<&ObjectId>| -> Result<Revision, GitError> {
            Ok(Revision {
                commit: current.to_string(),
                seconds,
                content: oid.map(blob).transpose()?,
            })
        };
        let Some(parent) = commit.parents.first().copied() else {
            // The first commit: every file still pending began here.
            for name in std::mem::take(&mut pending) {
                let history = found.entry(name.clone()).or_default();
                if let Some(oid) = here.get(&name) {
                    history.revisions.push(revision(Some(oid))?);
                }
                history.complete = true;
            }
            break;
        };
        // A shallow clone names a parent it does not hold: the walk ends. A
        // file's version in force at the floor is the one this oldest held
        // commit has when the commit is at or before the floor (every later
        // change is already a revision); otherwise it is unknown.
        if repo.commit(parent).is_none() {
            if seconds <= floor {
                for name in std::mem::take(&mut pending) {
                    let history = found.entry(name.clone()).or_default();
                    if let Some(oid) = here.get(&name) {
                        history.revisions.push(revision(Some(oid))?);
                    }
                    history.complete = true;
                }
            }
            break;
        }
        let before = entries(parent)?;
        for name in pending.clone() {
            let (now, then) = (here.get(&name), before.get(&name));
            if now == then {
                continue;
            }
            let history = found.entry(name.clone()).or_default();
            history.revisions.push(revision(now)?);
            if seconds <= floor {
                history.complete = true;
                pending.remove(&name);
            }
        }
        current = parent;
        here = before;
    }
    Ok(Some(found))
}

/// The files of the base commit under one folder: path and bytes.
pub type BaseFiles = Vec<(String, Vec<u8>)>;

/// The files the **base** of the run's diff holds under `under` (a folder
/// relative to `workspace`, as `/`, such as `.opentide/configurations`), each
/// with its path relative to `workspace` and its bytes: the trusted copy of a
/// folder a change may edit (`opentide backtest --changed` reads the budgets
/// and the platforms' settings from here, so a change never judges itself).
/// `None` when the diff has no base (a root commit, a push that created its
/// branch, a checkout with no commit): nothing is trusted then. The same
/// diff, so the same errors as [`changed_rules`]'s.
///
/// # Errors
///
/// [`GitError`]: the checkout cannot be found or read, or the base cannot be
/// found (a shallow checkout without it).
pub fn base_files(
    workspace: &Path,
    cwd: &Path,
    env: Env<'_>,
    source: DiffSource,
    under: &str,
) -> Result<Option<BaseFiles>, GitError> {
    let Some(range) = diff_range(workspace, cwd, env, source)? else {
        return Ok(None);
    };
    let Some(base) = range.base else {
        return Ok(None);
    };
    let os = os_env(env);
    let top = top_on_disk(workspace, &os)
        .ok_or_else(|| GitError::MissingCheckout(workspace.to_path_buf()))?;
    let top = std::fs::canonicalize(&top).unwrap_or(top);
    let root = std::fs::canonicalize(workspace).unwrap_or_else(|_| workspace.to_path_buf());
    let prefix = root
        .strip_prefix(&top)
        .map(|relative| relative.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    let folder = under.trim_matches('/');
    let wanted = if prefix.is_empty() {
        format!("{folder}/")
    } else {
        format!("{prefix}/{folder}/")
    };
    let mut files = Vec::new();
    // Every file of the base, as the additions of an empty tree.
    for change in tree_changes(&range.repo, None, base)? {
        let gix_diff::tree::recorder::Change::Addition {
            entry_mode,
            path,
            oid,
            ..
        } = change
        else {
            continue;
        };
        let path = String::from_utf8_lossy(&path).into_owned();
        if entry_mode.is_tree() || !path.starts_with(&wanted) {
            continue;
        }
        if !entry_mode.is_blob() {
            return Err(GitError::Refused(format!(
                "{path} is a link or a submodule in the base: links and submodules under \
                 {folder} are not read from the base, so the configuration cannot be trusted. \
                 Commit it as a regular file."
            )));
        }
        let mut buf = Vec::new();
        let blob = range
            .repo
            .odb
            .find_blob(&oid, &mut buf)
            .map_err(|error| failed(format!("Could not find git object {oid}: {error}")))?;
        let relative = path
            .strip_prefix(&format!("{prefix}/"))
            .or_else(|| path.strip_prefix(&prefix))
            .unwrap_or(&path)
            .trim_start_matches('/')
            .to_owned();
        files.push((relative, blob.data.to_vec()));
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(Some(files))
}

/// The branch a pull or merge request targets, as its CI names it:
/// `GITHUB_BASE_REF`, `CI_MERGE_REQUEST_TARGET_BRANCH_NAME`, or
/// `SYSTEM_PULLREQUEST_TARGETBRANCH` (its `refs/heads/` stripped, else
/// `SYSTEM_PULLREQUEST_TARGETBRANCHNAME`). `None` outside such a run.
pub fn request_target_branch(env: Env<'_>) -> Option<String> {
    match ci(env) {
        Ci::GitHub => set(env, "GITHUB_BASE_REF"),
        Ci::GitLab => set(env, "CI_MERGE_REQUEST_TARGET_BRANCH_NAME"),
        Ci::Azure => set(env, "SYSTEM_PULLREQUEST_TARGETBRANCH")
            .map(|branch| branch.trim_start_matches("refs/heads/").to_owned())
            .filter(|branch| !branch.is_empty())
            .or_else(|| set(env, "SYSTEM_PULLREQUEST_TARGETBRANCHNAME")),
        Ci::Local => None,
    }
}

/// Whether the checkout of *workspace* is the fetched default-branch tip:
/// `HEAD` is the commit `refs/remotes/origin/<branch>` names, the branch
/// [`default_branch`] gives (`OPENTIDE_DEFAULT_BRANCH`, or the CI's), else
/// the one `refs/remotes/origin/HEAD` points to. `opentide deploy
/// retire-staging` reads its facts from the checkout, which must therefore
/// be that tip, never a pull request's merge ref (deployment-state, "Closed
/// without merging").
///
/// # Errors
///
/// Why it is not, in the reader's words: no checkout, no default branch
/// named or fetched, or `HEAD` another commit.
pub fn head_is_default_tip(workspace: &Path, env: Env<'_>) -> Result<(), String> {
    let os = os_env(env);
    let repo = open_with(workspace, &os).map_err(|error| match error {
        GitError::MissingCheckout(_) => {
            format!("no git checkout was found from {}", workspace.display())
        }
        other => other.message(),
    })?;
    let tip_name = default_branch(ci(env), env).map_or_else(
        || "refs/remotes/origin/HEAD".to_owned(),
        |branch| format!("refs/remotes/origin/{branch}"),
    );
    let tip = commit_id(&repo, &tip_name).ok_or_else(|| {
        format!(
            "{tip_name} is not in the checkout (fetch the default branch, or name it with \
             {DEFAULT_BRANCH_ENV})"
        )
    })?;
    let head = commit_id(&repo, "HEAD").ok_or_else(|| "HEAD names no commit".to_owned())?;
    if head == tip {
        Ok(())
    } else {
        Err(format!(
            "HEAD is {head}, not the default-branch tip {tip_name} ({tip}): check out the \
             default branch"
        ))
    }
}

/// Whether the working tree holds, under each of *folders* (relative to
/// `workspace`), exactly the files `HEAD` does, byte for byte up to line
/// endings: none changed, added or deleted. A path under one of *skip* is
/// not looked at.
///
/// # Errors
///
/// The first path that differs (`uncommitted changes: <path>`), or why the
/// checkout or a file cannot be read.
pub fn tree_matches_head(
    workspace: &Path,
    env: Env<'_>,
    folders: &[&str],
    skip: &[&str],
) -> Result<(), String> {
    let os = os_env(env);
    let repo = open_with(workspace, &os).map_err(|error| error.message())?;
    let head = commit_id(&repo, "HEAD").ok_or_else(|| "HEAD is not a commit".to_owned())?;
    let skipped = |path: &str| {
        path == ".git"
            || path.starts_with(".git/")
            || skip.iter().any(|skip| {
                let skip = skip.trim_matches('/');
                path == skip || path.starts_with(&format!("{skip}/"))
            })
    };
    for folder in folders {
        let folder = folder.trim_matches('/');
        let committed: std::collections::BTreeMap<String, String> =
            files_at(&repo, workspace, &os, "HEAD", head, folder)?
                .into_iter()
                .filter(|(path, _)| !skipped(path))
                .collect();
        let mut on_disk = std::collections::BTreeMap::new();
        worktree_files(workspace, folder, &skipped, &mut on_disk)?;
        let changed = committed.keys().chain(on_disk.keys()).find(|path| {
            committed.get(*path).map(|text| text.replace("\r\n", "\n"))
                != on_disk.get(*path).map(|text| text.replace("\r\n", "\n"))
        });
        if let Some(path) = changed {
            return Err(format!("uncommitted changes: {path}"));
        }
    }
    Ok(())
}

/// Every file under *folder* of the working tree at *workspace*, by its path
/// relative to `workspace` (with `/`), into *files*; a link is refused.
fn worktree_files(
    workspace: &Path,
    folder: &str,
    skipped: &dyn Fn(&str) -> bool,
    files: &mut std::collections::BTreeMap<String, String>,
) -> Result<(), String> {
    let dir = if folder.is_empty() {
        workspace.to_path_buf()
    } else {
        workspace.join(folder)
    };
    let entries = match opentide_workspace::fs::list(&dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(format!("{} could not be read ({error})", dir.display())),
    };
    for entry in entries {
        let name = entry.file_name().to_string_lossy().into_owned();
        let relative = if folder.is_empty() {
            name
        } else {
            format!("{folder}/{name}")
        };
        if skipped(&relative) {
            continue;
        }
        if entry.is_dir() {
            worktree_files(workspace, &relative, skipped, files)?;
        } else if entry.is_file() {
            let bytes = std::fs::read(entry.path())
                .map_err(|error| format!("{relative} could not be read ({error})"))?;
            files.insert(relative, String::from_utf8_lossy(&bytes).into_owned());
        } else {
            return Err(format!("{relative} is a link"));
        }
    }
    Ok(())
}

/// Whether the GitHub Actions event (`GITHUB_EVENT_PATH`) is the pull
/// request *number* and says it merged (`pull_request.merged`): the
/// `closed` event of a merged pull request. `false` for any other event, or
/// one that cannot be read.
pub fn github_pull_request_merged(env: Env<'_>, number: u64) -> bool {
    event(env)
        .and_then(|event| event.get("pull_request").cloned())
        .is_some_and(|pull| {
            pull.get("number").and_then(serde_json::Value::as_u64) == Some(number)
                && pull.get("merged").and_then(serde_json::Value::as_bool) == Some(true)
        })
}

/// The commit production deploys from now, as a revision: the tip of the
/// branch a pull or merge request targets ([`request_target_branch`]),
/// `refs/remotes/origin/<branch>`; on a push to the default branch, the pushed
/// commit (`HEAD`); on one to another branch or a tag, the default branch's
/// tip. A push that cannot be told to be one or the other is an error: its
/// commit may not be what production deploys ([`default_branch_push`]).
fn production_tip(env: Env<'_>) -> Result<String, String> {
    let ci = ci(env);
    let branch = if let Some(branch) = request_target_branch(env) {
        branch
    } else if ci == Ci::Local || is_change_request(ci, env) {
        return Err("the CI names no target branch".to_owned());
    } else if default_branch_push(ci, env) == Some(true) {
        return Ok("HEAD".to_owned());
    } else {
        default_branch(ci, env).ok_or("the CI names no default branch")?
    };
    Ok(format!("refs/remotes/origin/{branch}"))
}

/// Every regular file under *folder* (relative to `workspace`, as `/`) at
/// the commit production deploys from now: the tip of the branch a pull or
/// merge request targets, `refs/remotes/origin/<branch>`, or on a push the
/// pushed commit (the default branch's tip, when the push is to another
/// branch). Each is its path relative to `workspace` and its text, sorted by
/// path; none for a folder that is not there. The full remote ref is resolved,
/// so a tag or a local branch named `origin/<branch>` never stands in for it.
///
/// # Errors
///
/// Why the tip cannot be read, in the reader's words: no target branch in
/// the CI's variables, no checkout, the remote branch not fetched (a shallow
/// or single-branch checkout), a workspace outside its repository, or a link
/// or submodule under *folder*.
pub fn target_tip_files(
    workspace: &Path,
    env: Env<'_>,
    folder: &str,
) -> Result<Vec<(String, String)>, String> {
    let tip_name = production_tip(env)?;
    let os = os_env(env);
    let repo = open_with(workspace, &os).map_err(|error| error.message())?;
    let tip = commit_id(&repo, &tip_name).ok_or_else(|| {
        let fetch = tip_name.trim_start_matches("refs/remotes/");
        format!("{tip_name} is not in the checkout (fetch {fetch})")
    })?;
    files_at(&repo, workspace, &os, &tip_name, tip, folder)
}

/// A file the checked-out commit holds and the work tree does not
/// ([`left_out_files`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeftOut {
    /// Where it would be.
    pub path: PathBuf,
    /// What it holds, through a symbolic link too; `None` when that is not
    /// known: a partial clone does not hold it, or it is a submodule that is
    /// not checked out or a link to anything but a file of the commit.
    pub bytes: Option<Vec<u8>>,
}

/// The files under *folders* (absolute, their links resolved) that the
/// checked-out commit holds and the work tree does not, by path: a sparse
/// checkout left them out, or nobody committed their deletion. The commit is
/// that of the repository of *start*, and of each other one a folder is in (a
/// submodule, or where a link leads). Of the files only those whose name is
/// *wanted*; what may be a folder (a submodule, a link) whatever its name.
/// None outside a checkout, or before its first commit.
///
/// # Errors
///
/// A repository, its HEAD or a tree of the commit does not read.
pub fn left_out_files(
    start: &Path,
    env: Env<'_>,
    folders: &[PathBuf],
    wanted: &dyn Fn(&str) -> bool,
) -> Result<Vec<LeftOut>, GitError> {
    let os = os_env(env);
    let mut files = std::collections::BTreeMap::new();
    let mut read = std::collections::BTreeSet::new();
    if let Some(top) = work_tree_top(start, &os)? {
        left_out_of(start, &os, &top, folders, wanted, &mut files)?;
        read.insert(top);
    }
    // The variables name the repository of *start* only.
    let own = |name: &str| os(name).filter(|_| !matches!(name, "GIT_DIR" | "GIT_WORK_TREE"));
    for folder in folders {
        let Some(at) = folder.ancestors().find(|folder| folder.is_dir()) else {
            continue;
        };
        if let Some(top) = work_tree_top(at, &own)?
            && !read.contains(&top)
        {
            left_out_of(at, &own, &top, folders, wanted, &mut files)?;
            read.insert(top);
        }
    }
    let file = |(path, bytes)| LeftOut { path, bytes };
    Ok(files.into_iter().map(file).collect())
}

/// A workspace of the repository, as the checked-out commit holds it
/// ([`committed_workspaces`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommittedWorkspace {
    /// Its folder, in the checkout.
    pub folder: PathBuf,
    /// The same from the top level, with `/`; empty for the top level itself.
    pub below: String,
    /// Whether a committed file of its configuration, or of the parent
    /// instance's, is not in the work tree.
    pub configuration_missing: bool,
}

/// The workspaces of the repository of *start*, by what its checked-out
/// commit holds, in path order: each folder with files under
/// `.opentide/configurations/`, and each folder directly in one of those that
/// holds `.opentide/` or `objects/` and so reads its parent's configuration.
/// None outside a checkout, or before its first commit.
///
/// # Errors
///
/// The repository, its HEAD or a tree of the commit does not read.
pub fn committed_workspaces(
    start: &Path,
    env: Env<'_>,
) -> Result<Vec<CommittedWorkspace>, GitError> {
    use gix_diff::tree::recorder::Change;
    let os = os_env(env);
    let Some(top) = work_tree_top(start, &os)? else {
        return Ok(Vec::new());
    };
    let repo = open_with(start, &os)?;
    let Some(head) = head_or_unborn(&repo)? else {
        return Ok(Vec::new());
    };
    // Each folder with a configuration, and whether a file of it is missing.
    let mut configured = std::collections::BTreeMap::<Vec<&[u8]>, bool>::new();
    let mut marked = std::collections::BTreeSet::<Vec<&[u8]>>::new();
    let changes = tree_changes(&repo, None, head)?;
    for change in &changes {
        let Change::Addition {
            entry_mode, path, ..
        } = change
        else {
            continue;
        };
        if entry_mode.is_tree() {
            continue;
        }
        let parts: Vec<&[u8]> = path.split(|byte| *byte == b'/').collect();
        for (at, part) in parts.iter().enumerate() {
            let folder = &part[..];
            if folder != b".opentide" && folder != b"objects" {
                continue;
            }
            let workspace = parts[..at].to_vec();
            // `.opentide` or its `configurations` may be a link or a submodule.
            let holds = folder == b".opentide"
                && parts
                    .get(at + 1)
                    .is_none_or(|next| *next == b"configurations");
            if holds {
                let missing = gix_path::from_byte_slice(path).map_or(true, |relative| {
                    top.join(relative).symlink_metadata().is_err()
                });
                *configured.entry(workspace.clone()).or_default() |= missing;
            }
            marked.insert(workspace);
        }
    }
    let mut workspaces = configured.clone();
    for folder in marked {
        if let Some((_, parent)) = folder.split_last()
            && let Some(parent_missing) = configured.get(parent)
        {
            *workspaces.entry(folder).or_default() |= *parent_missing;
        }
    }
    Ok(workspaces
        .into_iter()
        .map(|(parts, configuration_missing)| {
            let below = String::from_utf8_lossy(&parts.join(&b'/')).into_owned();
            let mut folder = top.clone();
            for part in parts {
                folder.push(gix_path::from_byte_slice(part).unwrap_or(Path::new("\u{fffd}")));
            }
            CommittedWorkspace {
                folder,
                below,
                configuration_missing,
            }
        })
        .collect())
}

/// The top level of the checkout *start* is in, its links resolved.
///
/// # Errors
///
/// A `.git` file there names a repository that is not there.
fn work_tree_top(start: &Path, env: OsEnv<'_>) -> Result<Option<PathBuf>, GitError> {
    if let Some((top, _)) = discover_with(start, env) {
        return Ok(Some(dunce::canonicalize(&top).unwrap_or(top)));
    }
    let start = absolute(start);
    let dangling = (start.ancestors().map(|folder| folder.join(".git"))).find(|git| git.is_file());
    match dangling {
        Some(git) => Err(failed(format!(
            "{} names no git repository that can be read",
            git.display()
        ))),
        None => Ok(None),
    }
}

/// The commit HEAD names; `None` before the first one.
///
/// # Errors
///
/// HEAD, its branch or the commit does not read.
fn head_or_unborn(repo: &Repo) -> Result<Option<ObjectId>, GitError> {
    if let Some(head) = head_commit(repo) {
        return Ok(Some(head));
    }
    let unreadable = || failed("HEAD names no commit that can be read");
    let head = (repo.refs.try_find("HEAD").ok().flatten()).ok_or_else(unreadable)?;
    let branch = head.target.try_name().ok_or_else(unreadable)?;
    match repo.refs.try_find(branch) {
        Ok(None) => Ok(None),
        _ => Err(unreadable()),
    }
}

/// [`left_out_files`] of the repository of *start*, whose top level is *top*,
/// into *files*.
fn left_out_of(
    start: &Path,
    env: OsEnv<'_>,
    top: &Path,
    folders: &[PathBuf],
    wanted: &dyn Fn(&str) -> bool,
    files: &mut std::collections::BTreeMap<PathBuf, Option<Vec<u8>>>,
) -> Result<(), GitError> {
    use gix_diff::tree::recorder::Change;
    let repo = open_with(start, env)?;
    let Some(head) = head_or_unborn(&repo)? else {
        return Ok(());
    };
    let scopes: Vec<Vec<u8>> = (folders.iter())
        .filter_map(|folder| gix_path::into_bstr(folder.strip_prefix(top).ok()?).ok())
        .map(|below| {
            let mut scope = gix_path::to_unix_separators_on_windows(below).to_vec();
            if !scope.is_empty() {
                scope.push(b'/');
            }
            scope
        })
        .collect();
    let mut committed = std::collections::BTreeMap::new();
    for change in tree_changes(&repo, None, head)? {
        if let Change::Addition {
            entry_mode,
            path,
            oid,
            ..
        } = change
            && !entry_mode.is_tree()
        {
            committed.insert(path.to_vec(), (entry_mode, oid));
        }
    }
    let bytes = |id: &ObjectId| {
        let mut buf = Vec::new();
        let blob = repo.odb.find_blob(id, &mut buf).ok()?;
        Some(blob.data.to_vec())
    };
    for (path, (mode, id)) in &committed {
        let below = |scope: &Vec<u8>| path.starts_with(scope);
        // A folder may be in a submodule, or be one.
        let around = |scope: &Vec<u8>| {
            (scope.strip_prefix(path.as_slice())).is_some_and(|rest| rest.starts_with(b"/"))
        };
        let within = |scope: &Vec<u8>| below(scope) || (mode.is_commit() && around(scope));
        if !scopes.iter().any(within) {
            continue;
        }
        let Ok(relative) = gix_path::from_byte_slice(path) else {
            continue;
        };
        let place = top.join(relative);
        // A submodule that is not checked out is an empty folder.
        let there = if mode.is_commit() {
            place.join(".git")
        } else {
            place.clone()
        };
        if there.symlink_metadata().is_ok() {
            continue;
        }
        let file = if mode.is_link() {
            let target = bytes(id).and_then(|target| link_target(path, &target));
            (target.and_then(|target| committed.get(&target)))
                .filter(|(mode, _)| mode.is_blob())
                .map(|(_, id)| id)
        } else {
            mode.is_blob().then_some(id)
        };
        let name = path.rsplit(|byte| *byte == b'/').next().unwrap_or(path);
        if file.is_some() && !wanted(&String::from_utf8_lossy(name)) {
            continue;
        }
        files.insert(place, file.and_then(bytes));
    }
    Ok(())
}

/// The path from the top level that the symbolic link at *path* (from there
/// too) names with *target*; `None` when it leads out of the repository.
fn link_target(path: &[u8], target: &[u8]) -> Option<Vec<u8>> {
    if target.starts_with(b"/") {
        return None;
    }
    let mut parts: Vec<&[u8]> = path.split(|byte| *byte == b'/').collect();
    parts.pop();
    for part in target.split(|byte| *byte == b'/') {
        match part {
            b"" | b"." => {}
            b".." => {
                parts.pop()?;
            }
            part => parts.push(part),
        }
    }
    Some(parts.join(&b'/'))
}

/// Every regular file under *folder* (relative to `workspace`) in the
/// commit *tip* (named *tip_name* in errors): its path relative to
/// `workspace` and its text, sorted by path.
fn files_at(
    repo: &Repo,
    workspace: &Path,
    os: OsEnv<'_>,
    tip_name: &str,
    tip: ObjectId,
    folder: &str,
) -> Result<Vec<(String, String)>, String> {
    let (top, _) = discover_with(workspace, os)
        .ok_or_else(|| GitError::MissingCheckout(workspace.to_path_buf()).message())?;
    let top = std::fs::canonicalize(&top).unwrap_or(top);
    let root = std::fs::canonicalize(workspace).unwrap_or_else(|_| workspace.to_path_buf());
    let prefix = root
        .strip_prefix(&top)
        .map_err(|_| {
            format!(
                "the workspace {} is not inside its repository {}",
                dunce::simplified(&root).display(),
                dunce::simplified(&top).display()
            )
        })?
        .to_string_lossy()
        .replace('\\', "/");
    let prefix = if prefix.is_empty() {
        String::new()
    } else {
        format!("{prefix}/")
    };
    let folder = folder.trim_matches('/');
    let wanted = if folder.is_empty() {
        prefix.clone()
    } else {
        format!("{prefix}{folder}/")
    };
    let mut files = Vec::new();
    for change in tree_changes(repo, None, tip).map_err(|error| error.message())? {
        let gix_diff::tree::recorder::Change::Addition {
            entry_mode,
            path,
            oid,
            ..
        } = change
        else {
            continue;
        };
        let path = String::from_utf8_lossy(&path).into_owned();
        if entry_mode.is_tree() || !path.starts_with(&wanted) {
            continue;
        }
        if !entry_mode.is_blob() {
            return Err(format!("{path} is a link or a submodule at {tip_name}"));
        }
        let text = blob_text(repo, &oid).map_err(|error| error.message())?;
        let relative = path.strip_prefix(&prefix).unwrap_or(&path).to_owned();
        files.push((relative, text));
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(files)
}

/// The blob `oid` as text.
fn blob_text(repo: &Repo, oid: &ObjectId) -> Result<String, GitError> {
    let mut buf = Vec::new();
    let blob = repo
        .odb
        .find_blob(oid, &mut buf)
        .map_err(|error| failed(format!("Could not find git object {oid}: {error}")))?;
    Ok(String::from_utf8_lossy(blob.data).into_owned())
}

/// [`changed_rules`] between two commits.
fn changed_rules_between(
    repo: &Repo,
    base: Option<ObjectId>,
    head: ObjectId,
    keep: &dyn Fn(&str) -> bool,
) -> Result<Vec<ChangedRule>, GitError> {
    use gix_diff::tree::recorder::Change;
    let mut rules = Vec::new();
    for change in tree_changes(repo, base, head)? {
        let (state, entry_mode, path, previous, current) = match change {
            Change::Addition {
                entry_mode,
                path,
                oid,
                ..
            } => (ChangeState::Added, entry_mode, path, None, Some(oid)),
            Change::Modification {
                entry_mode,
                path,
                previous_oid,
                oid,
                ..
            } => (
                ChangeState::Modified,
                entry_mode,
                path,
                Some(previous_oid),
                Some(oid),
            ),
            Change::Deletion {
                entry_mode,
                path,
                oid,
                ..
            } => (ChangeState::Deleted, entry_mode, path, Some(oid), None),
        };
        let path = String::from_utf8_lossy(&path).into_owned();
        if entry_mode.is_tree() || !keep(&path) {
            continue;
        }
        let base = match previous {
            Some(oid) => Some(blob_text(repo, &oid)?),
            None => None,
        };
        let head = match current {
            Some(oid) => Some(blob_text(repo, &oid)?),
            None => None,
        };
        rules.push(ChangedRule {
            path,
            state,
            base,
            head,
        });
    }
    rules.sort_by(|a, b| a.path.cmp(&b.path));
    rules.dedup_by(|a, b| a.path == b.path);
    Ok(rules)
}

/// The commits the run's diff spans; `None` for a local checkout with no
/// commit yet.
fn diff_range(
    workspace: &Path,
    cwd: &Path,
    env: Env<'_>,
    source: DiffSource,
) -> Result<Option<Range>, GitError> {
    let platform = ci(env);
    let os = os_env(env);
    let variables = if source == DiffSource::LastCommit {
        None
    } else {
        ci_variables(platform)
    };
    let Some(variables) = variables else {
        return local_range(workspace, &os, source);
    };
    let searched =
        set(env, variables.checkout).map_or_else(|| cwd.to_path_buf(), |dir| cwd.join(dir));
    let repo = open_with(&searched, &os)?;
    let head = head_or_unborn(&repo)?;
    let tip_name = variables.trigger;
    let mut tip = Tip {
        latest: set(env, tip_name),
        note: None,
    };
    // A push diffs from HEAD's first parent when its event names no base: a
    // checkout without a commit has none, which a CI run never is.
    let first_parent = || -> Result<Option<ObjectId>, GitError> {
        match head {
            Some(head) => production_base(&repo, head),
            None => Err(no_commits_yet(&searched, &os)),
        }
    };
    let pushed_base = if source == DiffSource::Push {
        push_base_override(&repo, env)?.map(|base| base.to_string())
    } else {
        None
    };
    let picked = match (platform, source) {
        (_, DiffSource::LastCommit) | (Ci::Local, _) => Picked::Base(None),
        (_, DiffSource::Push) if pushed_base.is_some() => Picked::Base(pushed_base),
        (Ci::GitHub, DiffSource::Push) => {
            picked_after_push(github_push_before(&repo, env), &first_parent, &mut tip)?
        }
        (Ci::GitHub, DiffSource::ChangeRequest) => {
            Picked::Base(github_request_base(&repo, env, &mut tip)?)
        }
        (Ci::GitLab, DiffSource::Push) => {
            picked_after_push(gitlab_push_before(&repo, env), &first_parent, &mut tip)?
        }
        (Ci::GitLab, DiffSource::ChangeRequest) => {
            Picked::Base(gitlab_request_base(&repo, env, &mut tip))
        }
        // Azure Pipelines names no commit the branch held before the push.
        (Ci::Azure, DiffSource::Push) => azure_push_pick(&first_parent, &mut tip)?,
        (Ci::Azure, DiffSource::ChangeRequest) => {
            Picked::Base(azure_request_base(&repo, env, &mut tip)?)
        }
    };
    let Tip { latest, note } = tip;
    let base = match picked {
        Picked::Whole => return whole_tree(repo, latest.as_deref(), tip_name).map(Some),
        Picked::Root => return root_changes(repo, latest.as_deref(), tip_name).map(Some),
        Picked::Base(base) => base,
    };
    let source_commit = base
        .as_deref()
        .and_then(|base| commit_id(&repo, base))
        .ok_or_else(|| failed("No Source Commit Found"))?;
    let latest = latest.ok_or_else(|| {
        failed(format!(
            "{tip_name} is required to compute the changed rules"
        ))
    })?;
    let latest = commit_id(&repo, &latest)
        .ok_or_else(|| failed(format!("Could not find git commit {latest}")))?;
    Ok(Some(Range {
        repo,
        base: Some(source_commit),
        head: latest,
        note,
    }))
}

/// The run's commit and the note about how its diff was drawn, which the
/// per-platform base pickers fill in.
struct Tip {
    latest: Option<String>,
    note: Option<String>,
}

/// What a platform's picker settled: the base commit to diff from, or that
/// the diff is the whole tree or the root commit's changes.
enum Picked {
    Whole,
    Root,
    Base(Option<String>),
}

/// The diff of a checkout outside CI (or of the last commit alone): HEAD
/// against its first parent.
fn local_range(
    workspace: &Path,
    os: OsEnv<'_>,
    source: DiffSource,
) -> Result<Option<Range>, GitError> {
    if source == DiffSource::ChangeRequest {
        return Err(failed("A pull or merge request diff needs a CI run"));
    }
    let repo = open_with(workspace, os)?;
    let Some(head) = head_or_unborn(&repo)? else {
        return Ok(None);
    };
    // A root commit (no parent) added every file it holds.
    let base = production_base(&repo, head)?;
    Ok(Some(Range {
        repo,
        base,
        head,
        note: None,
    }))
}

/// A GitHub or GitLab push's base from the event's `before`.
fn picked_after_push(
    before: PushBefore,
    first_parent: &dyn Fn() -> Result<Option<ObjectId>, GitError>,
    tip: &mut Tip,
) -> Result<Picked, GitError> {
    Ok(match before {
        PushBefore::Commit(before) => Picked::Base(Some(before)),
        PushBefore::Created => Picked::Whole,
        PushBefore::Unknown(why) => match first_parent()? {
            Some(base) => {
                tip.note = Some(last_commit_only(&why));
                Picked::Base(Some(base.to_string()))
            }
            None => Picked::Root,
        },
    })
}

/// A GitHub pull request's base.
fn github_request_base(
    repo: &Repo,
    env: Env<'_>,
    tip: &mut Tip,
) -> Result<Option<String>, GitError> {
    let (Some(source_branch), Some(target_branch)) =
        (set(env, "GITHUB_HEAD_REF"), set(env, "GITHUB_BASE_REF"))
    else {
        return Err(failed(
            "Expected to find GITHUB_HEAD_REF and GITHUB_BASE_REF | Ensure this is running \
             in a Pull Request pipeline",
        ));
    };
    let target_run = env("GITHUB_EVENT_NAME").as_deref() == Some("pull_request_target");
    let merge_parent = if target_run {
        None
    } else {
        merge_first_parent(repo, tip.latest.as_deref(), None)
    };
    let request = if target_run {
        github_request_shas(repo, env)
    } else {
        None
    };
    let request_base = request.as_ref().and_then(|(base, head)| {
        merge_base(
            repo,
            ObjectId::from_hex(base.as_bytes()).ok()?,
            ObjectId::from_hex(head.as_bytes()).ok()?,
        )
    });
    if let Some(parent) = merge_parent {
        Ok(Some(parent.to_string()))
    } else if let (Some((_, head)), Some(base)) = (&request, request_base) {
        tip.latest = Some(head.clone());
        Ok(Some(base.to_string()))
    } else {
        let (base, source) = origin_request(repo, &source_branch, &target_branch)?;
        tip.latest = Some(source.to_string());
        Ok(Some(base.to_string()))
    }
}

/// A GitLab merge request's base.
fn gitlab_request_base(repo: &Repo, env: Env<'_>, tip: &mut Tip) -> Option<String> {
    let mut base = set(env, "CI_MERGE_REQUEST_DIFF_BASE_SHA");
    if matches!(
        env("CI_MERGE_REQUEST_EVENT_TYPE").as_deref(),
        Some("merged_result" | "merge_train")
    ) {
        let source_head = set(env, "CI_MERGE_REQUEST_SOURCE_BRANCH_SHA");
        if let Some(parent) =
            merge_first_parent(repo, tip.latest.as_deref(), source_head.as_deref())
        {
            base = Some(parent.to_string());
        } else if let Some(source_head) = source_head {
            tip.latest = Some(source_head);
        }
    }
    base
}

/// An Azure Pipelines push's base: it names no commit the branch held
/// before the push.
fn azure_push_pick(
    first_parent: &dyn Fn() -> Result<Option<ObjectId>, GitError>,
    tip: &mut Tip,
) -> Result<Picked, GitError> {
    Ok(match first_parent()? {
        Some(base) => {
            tip.note = Some(last_commit_only(
                "Azure Pipelines does not name the commit the branch held before the push \
                 (the diff is exact for a one-commit push, and for a merge a pull request \
                 completed on the target branch; set OPENTIDE_PUSH_BASE, or build every \
                 commit with a branch policy, for the rest)",
            ));
            Picked::Base(Some(base.to_string()))
        }
        None => Picked::Root,
    })
}

/// An Azure Pipelines pull request's base.
fn azure_request_base(
    repo: &Repo,
    env: Env<'_>,
    tip: &mut Tip,
) -> Result<Option<String>, GitError> {
    let (Some(source_branch), Some(target_branch)) = (
        set(env, "SYSTEM_PULLREQUEST_SOURCEBRANCH"),
        set(env, "SYSTEM_PULLREQUEST_TARGETBRANCHNAME"),
    ) else {
        return Err(failed(
            "Expected to find SYSTEM_PULLREQUEST_SOURCEBRANCH and \
             SYSTEM_PULLREQUEST_TARGETBRANCHNAME | Ensure this is running in a Pull Request \
             pipeline",
        ));
    };
    let head = set(env, "SYSTEM_PULLREQUEST_SOURCECOMMITID");
    if let Some(parent) = merge_first_parent(repo, tip.latest.as_deref(), head.as_deref()) {
        Ok(Some(parent.to_string()))
    } else {
        let (base, source) = origin_request(repo, &source_branch, &target_branch)?;
        tip.latest = Some(source.to_string());
        Ok(Some(base.to_string()))
    }
}

/// A push that created its branch (an all-zero `before`): every file
/// `latest`, the run's commit named by `tip_name`, holds.
fn whole_tree(repo: Repo, latest: Option<&str>, tip_name: &str) -> Result<Range, GitError> {
    let latest = latest.ok_or_else(|| {
        failed(format!(
            "{tip_name} is required to compute the changed rules"
        ))
    })?;
    let commit = commit_id(&repo, latest)
        .ok_or_else(|| failed(format!("Could not find git commit {latest}")))?;
    Ok(Range {
        repo,
        base: None,
        head: commit,
        note: None,
    })
}

/// A push whose HEAD has no parent: the files `latest`, the run's commit
/// named by `tip_name`, changed against its own first parent, or, when it
/// has none (the repository's first commit), every file it holds.
fn root_changes(repo: Repo, latest: Option<&str>, tip_name: &str) -> Result<Range, GitError> {
    let latest = latest.ok_or_else(|| {
        failed(format!(
            "{tip_name} is required to compute the changed rules"
        ))
    })?;
    let commit = commit_id(&repo, latest)
        .ok_or_else(|| failed(format!("Could not find git commit {latest}")))?;
    let base = production_base(&repo, commit)?;
    Ok(Range {
        repo,
        base,
        head: commit,
        note: None,
    })
}

/// The failure of a CI checkout at `searched` whose HEAD names no commit.
fn no_commits_yet(searched: &Path, env: OsEnv<'_>) -> GitError {
    let top = discover_with(searched, env).map_or_else(|| searched.to_path_buf(), |(top, _)| top);
    failed(format!(
        "The git repository at {} has no commits yet",
        dunce::simplified(&top).display()
    ))
}

// --- the push's diff up to HEAD (`changed_through_head`) -------------------

/// What an object id or a reference names: 40 hex digits are an object id;
/// anything else, or an id the store does not hold, is a reference's exact
/// name, symbolic references followed and annotated tags peeled. `None` when neither finds an object.
fn exact_object(repo: &Repo, name: &str) -> Option<ObjectId> {
    let mut buf = Vec::new();
    if name.len() == 40
        && let Ok(id) = ObjectId::from_hex(name.as_bytes())
        && matches!(repo.odb.try_find(&id, &mut buf), Ok(Some(_)))
    {
        return Some(id);
    }
    let mut reference = repo.refs.try_find(name).ok()??;
    // Only the exact name counts: a partial name the store finds under
    // `refs/` (`main` for `refs/heads/main`) names nothing here.
    if reference.name.as_bstr() != name.as_bytes().as_bstr() {
        return None;
    }
    reference.peel_to_id(&repo.refs, &repo.odb).ok()
}

/// Whether `id` is a commit the checkout holds.
fn is_commit(repo: &Repo, id: ObjectId) -> bool {
    repo.commit(id).is_some()
}

/// The commit an object id or a reference's exact name holds; `Could not
/// find git commit <text>` when nothing is found, and `Object <text> is not
/// a commit` for a tag, tree or blob.
fn dulwich_commit(repo: &Repo, text: &str) -> Result<ObjectId, GitError> {
    match exact_object(repo, text) {
        Some(id) if is_commit(repo, id) => Ok(id),
        Some(_) => Err(failed(format!("Object {text} is not a commit"))),
        None => Err(failed(format!("Could not find git commit {text}"))),
    }
}

/// The reference name tried first for `rev`: `refs/...` as written,
/// `origin/<branch>` under `refs/remotes/`, `HEAD`, and anything else as a
/// branch.
fn normalized_ref(rev: &str) -> String {
    if rev.starts_with("refs/") || rev == "HEAD" {
        rev.to_owned()
    } else if rev.starts_with("origin/") {
        format!("refs/remotes/{rev}")
    } else {
        format!("refs/heads/{rev}")
    }
}

/// The commit `--since` names: a full commit id, a reference's exact name, or
/// a branch, `origin/<branch>` or `refs/...` name, an annotated tag peeled.
/// Short ids and revision syntax (`HEAD~1`) are not read: unless a reference
/// has that exact name, they fail with `Could not find git commit <rev>`.
fn since_commit(repo: &Repo, rev: &str) -> Result<ObjectId, GitError> {
    if let Some(id) = exact_object(repo, rev).filter(|id| is_commit(repo, *id)) {
        return Ok(id);
    }
    let normalized = normalized_ref(rev);
    let id = [normalized.as_str(), rev]
        .into_iter()
        .find_map(|name| {
            let mut reference = repo.refs.try_find(name).ok()??;
            (reference.name.as_bstr() == name.as_bytes().as_bstr())
                .then(|| reference.peel_to_id(&repo.refs, &repo.odb).ok())
                .flatten()
        })
        .ok_or_else(|| failed(format!("Could not find git commit {rev}")))?;
    if is_commit(repo, id) {
        Ok(id)
    } else {
        Err(failed(format!("Object {id} is not a commit")))
    }
}

/// Where the triggering push's diff starts: on GitLab
/// `CI_COMMIT_BEFORE_SHA` unless it is unset or all zeros, else the
/// triggering commit's first parent; `None` when that commit is the first.
/// `variable` names the triggering commit on `ci`.
fn push_baseline(
    repo: &Repo,
    ci: Ci,
    variable: &str,
    env: Env<'_>,
) -> Result<Option<ObjectId>, GitError> {
    let trigger = set(env, variable).ok_or_else(|| {
        failed(format!(
            "{variable} is required to compute the changed objects"
        ))
    })?;
    if let Some(base) = push_base_override(repo, env)? {
        return Ok(Some(base));
    }
    if ci == Ci::GitLab
        && let Some(before) =
            set(env, "CI_COMMIT_BEFORE_SHA").filter(|sha| !sha.trim_matches('0').is_empty())
    {
        return dulwich_commit(repo, &before).map(Some);
    }
    let commit = dulwich_commit(repo, &trigger)?;
    let Some(parent) = parents(repo, commit).and_then(|parents| parents.first().copied()) else {
        return Ok(None);
    };
    // A shallow clone names the parent without holding it: that fails here.
    dulwich_commit(repo, &parent.to_string()).map(Some)
}

/// The paths a push changed, up to the checkout's HEAD rather than the
/// pushed commit (`changed_through_head`), for a job that runs after the
/// production deploy and checks out the default branch's tip. The diff starts
/// where the triggering push's starts (`push_baseline`), or at `since`, a
/// commit id or reference, which also works outside CI; it ends at HEAD.
/// Added, renamed and modified files count, from the git top level.
///
/// Outside CI the checkout holds `workspace`; in CI it is found from the
/// platform's checkout variable (`GITHUB_WORKSPACE`, `CI_PROJECT_DIR`,
/// `BUILD_SOURCESDIRECTORY`), else from `cwd`. A missing checkout is
/// [`GitError::MissingCheckout`] with the folder searched.
pub fn changed_through_head(
    workspace: &Path,
    cwd: &Path,
    env: Env<'_>,
    since: Option<&str>,
) -> Result<Vec<String>, GitError> {
    let platform = ci(env);
    let os = os_env(env);
    let variables = ci_variables(platform);
    let (repo, top) = if let Some(variables) = variables {
        let searched =
            set(env, variables.checkout).map_or_else(|| cwd.to_path_buf(), |dir| cwd.join(dir));
        let top = discover_with(&searched, &os)
            .map(|(top, _)| top)
            .ok_or_else(|| GitError::MissingCheckout(searched.clone()))?;
        (open_with(&searched, &os)?, top)
    } else {
        if since.is_none() {
            return Err(outside_ci_without_since());
        }
        let top = discover_with(workspace, &os)
            .map(|(top, _)| top)
            .ok_or_else(|| GitError::MissingCheckout(workspace.to_path_buf()))?;
        (open_with(workspace, &os)?, top)
    };
    let head = head_or_unborn(&repo)?.ok_or_else(|| {
        failed(format!(
            "The git repository at {} has no commits yet",
            dunce::simplified(&top).display()
        ))
    })?;
    let base = match since {
        Some(since) => Some(since_commit(&repo, since)?),
        None => match variables {
            Some(variables) => push_baseline(&repo, platform, variables.trigger, env)?,
            None => return Err(outside_ci_without_since()),
        },
    };
    // No base: HEAD is the repository's first commit, which added every file.
    changed_between(&repo, base, head)
}

/// A run outside CI has no push to diff from: `--since` must name the commit.
fn outside_ci_without_since() -> GitError {
    failed("Outside CI, --since must name the commit to diff from")
}

/// A folder of the workspace as the diff names it: its path from the git top
/// level, as `/`, empty for the top level itself. A repository may hold several
/// workspaces, each with an `objects/rules`, so a changed path is the
/// workspace's only when its **whole** path is below this one: never by how the
/// path ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckoutFolder(String);

impl CheckoutFolder {
    /// `path`'s place below the folder; `None` when it is not below it.
    #[must_use]
    pub fn below<'a>(&self, path: &'a str) -> Option<&'a str> {
        if self.0.is_empty() {
            return Some(path);
        }
        path.strip_prefix(self.0.as_str())?.strip_prefix('/')
    }
}

/// Where `folder` is in its checkout, to compare with the paths of the run's
/// diff ([`changed_paths`] with the same `workspace`, `cwd` and `env`).
/// `spelled` is the folder from the workspace.
///
/// The workspace's own checkout places it. In CI that need not be the one the
/// diff reads: a job may check the repository out a second time, in a folder of
/// the first. A folder outside it is placed in the diff's checkout; one that is
/// in neither is read as the top level's.
#[must_use]
pub fn folder_in_checkout(
    workspace: &Path,
    cwd: &Path,
    env: Env<'_>,
    folder: &Path,
    spelled: &str,
) -> CheckoutFolder {
    let os = os_env(env);
    let named = || {
        let names = ci_variables(ci(env))?;
        let searched =
            set(env, names.checkout).map_or_else(|| cwd.to_path_buf(), |dir| cwd.join(dir));
        worktree(&searched, &os)
    };
    let real = OsFs.resolve(folder);
    let below = |top: PathBuf| real.strip_prefix(OsFs.resolve(&top)).ok().map(slashed);
    let placed = top_on_disk(workspace, &os)
        .and_then(below)
        .or_else(|| named().and_then(below));
    CheckoutFolder(placed.unwrap_or_else(|| spelled.trim_matches('/').to_owned()))
}

/// The work tree of the checkout at or above `start`. git runs a linked
/// worktree's hooks with `GIT_DIR` set and no `GIT_WORK_TREE`, and then reads
/// the folder it runs in as the work tree: `start`, which may be a folder of it.
/// So the checkout on disk is taken when it is of the repository `GIT_DIR` names.
fn top_on_disk(start: &Path, os: OsEnv<'_>) -> Option<PathBuf> {
    let (top, git_dir) = discover_with(start, os)?;
    let given = |name: &str| os(name).is_some_and(|value| !value.is_empty());
    if given("GIT_DIR") && !given("GIT_WORK_TREE") {
        let hidden = |name: &str| if name == "GIT_DIR" { None } else { os(name) };
        if let Some((found, own)) = discover_with(start, &hidden)
            && OsFs.resolve(&own) == OsFs.resolve(&git_dir)
        {
            return Some(found);
        }
    }
    Some(top)
}

/// Splits changed paths into the rule files directly in `folder` (the rules
/// folder) and those in its subfolders.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "a rule file is `*.yaml` or `*.yml`, case-sensitive: `rule.YAML` is not one"
)]
pub fn split_rule_paths(changed: &[String], folder: &CheckoutFolder) -> (Vec<String>, Vec<String>) {
    let mut top = Vec::new();
    let mut nested = Vec::new();
    for path in changed {
        if path.is_empty() || !(path.ends_with(".yaml") || path.ends_with(".yml")) {
            continue;
        }
        let Some(rest) = folder.below(path) else {
            continue;
        };
        // Scratch output (`x.debug.yaml`) is never an object (#4730).
        let name = rest.rsplit('/').next().unwrap_or(rest);
        if !opentide_workspace::discover::is_object_file_name(name) {
            continue;
        }
        if rest.contains('/') {
            nested.push(path.clone());
        } else {
            top.push(path.clone());
        }
    }
    nested.sort();
    (top, nested)
}

/// Why a run outside CI read no changed file: HEAD names no commit yet
/// (`no_commits_warning`). `None` in CI, outside a checkout, once HEAD names a
/// commit, or when it cannot be read.
pub fn no_commits_warning(workspace: &Path, env: Env<'_>, advice: &str) -> Option<String> {
    if ci(env) != Ci::Local {
        return None;
    }
    let repo = open_with(workspace, &os_env(env)).ok()?;
    // A HEAD that does not read gets no note: the diff's read failed on it.
    if !matches!(head_or_unborn(&repo), Ok(None)) {
        return None;
    }
    Some(format!(
        "HEAD names no commit yet (a new repository or an orphan branch), so no file has changed: \
         {advice}"
    ))
}

/// `folder` and, when `recursive`, every folder below it, for the
/// uncommitted-files note (a hidden folder is left out).
fn folders_below(folder: &Path, recursive: bool, into: &mut Vec<PathBuf>) {
    into.push(folder.to_path_buf());
    if !recursive {
        return;
    }
    let Ok(entries) = opentide_workspace::fs::list(folder) else {
        return;
    };
    let mut below: Vec<PathBuf> = entries
        .into_iter()
        .filter(|entry| entry.is_dir() && !entry.file_name().to_string_lossy().starts_with('.'))
        .map(opentide_workspace::fs::Listed::into_path)
        .collect();
    below.sort();
    for path in below {
        folders_below(&path, true, into);
    }
}

/// How many uncommitted object files a note names.
const UNCOMMITTED_SHOWN: usize = 3;

/// The note of a run outside CI that reads the last commit (`--changed`,
/// deploy's default scope) while object files in the work tree or the index
/// differ from HEAD or are untracked, and the scope leaves them out (F-05):
/// the command reads files from disk, so a file the scope names is read as
/// it is now, and is not in the note. `folders` are the folders the scope can
/// hold files of (the YAML files directly in each count, and below it when
/// `recursive`); `in_scope` are the files the scope names. A file deleted
/// from disk cannot be passed to `--file` and is not named. `None` in CI,
/// outside a checkout, before HEAD names a commit, or when every such file is
/// committed or in scope.
pub fn uncommitted_warning(
    workspace: &Path,
    env: Env<'_>,
    folders: &[PathBuf],
    recursive: bool,
    in_scope: &[PathBuf],
) -> Option<String> {
    if ci(env) != Ci::Local || folders.is_empty() {
        return None;
    }
    let repo = open_with(workspace, &os_env(env)).ok()?;
    head_commit(&repo)?;
    let mut all = Vec::new();
    for folder in folders {
        folders_below(folder, recursive, &mut all);
    }
    let keep = |name: &str| {
        Path::new(name)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("yaml") || ext.eq_ignore_ascii_case("yml"))
    };
    let dirty = changed_in_folders_against(workspace, &os_env(env), &all, &keep, &|repo, _| {
        head_commit(repo).ok_or_else(|| failed(NO_GIT_MESSAGE))
    })
    .ok()?;
    let real = |path: &Path| dunce::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let in_scope: Vec<PathBuf> = in_scope.iter().map(|path| real(path)).collect();
    let left_out: Vec<&ChangedFile> = dirty
        .iter()
        .filter(|file| file.absolute.is_file() && !in_scope.contains(&real(&file.absolute)))
        .collect();
    if left_out.is_empty() {
        return None;
    }
    let shown: Vec<&str> = left_out
        .iter()
        .take(UNCOMMITTED_SHOWN)
        .map(|file| file.relative.as_str())
        .collect();
    let more = left_out.len().saturating_sub(UNCOMMITTED_SHOWN);
    let names = if more == 0 {
        shown.join(", ")
    } else {
        format!("{} and {more} more", shown.join(", "))
    };
    let (count, verb) = if left_out.len() == 1 {
        ("1 uncommitted object file".to_owned(), "is")
    } else {
        (
            format!("{} uncommitted object files", left_out.len()),
            "are",
        )
    };
    Some(format!(
        "{count} {verb} not in scope ({names}); commit them or pass --file"
    ))
}

// --- the default-branch baseline ---------------------------------------------

/// The message of a run that needs a commit to compare with.
pub const NO_GIT_MESSAGE: &str =
    "changed-object discovery requires a git repository with at least one commit";

/// Default-branch names tried as `origin/<name>`, then `<name>`.
pub const DEFAULT_BRANCH_NAMES: [&str; 3] = ["development", "main", "master"];

/// The configuration of the repository `git_dir` belongs to.
fn config(git_dir: &Path) -> Option<gix_config::File> {
    let common =
        match gix_discover::path::from_plain_file_relative_to_file(&git_dir.join("commondir")) {
            Some(Ok(common)) => common,
            _ => git_dir.to_path_buf(),
        };
    gix_config::File::from_path_no_includes(common.join("config"), gix_config::Source::Local).ok()
}

/// What `opentide doctor` reports of a checkout, read with gix rather than
/// the `git` program (the WASI build, which cannot run one).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checkout {
    /// Its work tree.
    pub top: PathBuf,
    /// The branch `origin/HEAD` names, when it is set.
    pub default_branch: Option<String>,
    /// Whether it has an `origin` remote.
    pub has_origin: bool,
    /// The branch HEAD is on; `None` when HEAD is detached.
    pub current_branch: Option<String>,
}

/// The checkout at or above `start`, found through `env`, or `None` when
/// there is none (or it cannot be opened).
pub fn checkout(start: &Path, env: OsEnv<'_>) -> Option<Checkout> {
    let (top, git_dir) = discover_with(start, env)?;
    // The branches are symbolic references, which any format's files name.
    let repo = open_any(&top, git_dir).ok()?;
    Some(Checkout {
        top,
        default_branch: remote_default_branch(&repo),
        has_origin: origin_url(start, env).is_some(),
        current_branch: current_branch(&repo),
    })
}

/// The URL of the `origin` remote of the checkout at or above `start`, found
/// through `env`.
pub fn origin_url(start: &Path, env: OsEnv<'_>) -> Option<String> {
    let (_, git_dir) = discover_with(start, env)?;
    let url = config(&git_dir)?.string("remote.origin.url")?;
    Some(String::from_utf8_lossy(&url).into_owned())
}

/// Whether `start` is in a git checkout (`git rev-parse --git-dir`), found
/// through `env`.
pub fn in_repository(start: &Path, env: OsEnv<'_>) -> bool {
    discover_with(start, env).is_some()
}

/// The local branches of the checkout at or above `start`, loose and
/// packed, sorted by name as `git for-each-ref refs/heads/` lists them;
/// empty outside a checkout. The checkout is found through `env`.
pub fn local_branches(start: &Path, env: OsEnv<'_>) -> Vec<String> {
    let Ok(repo) = open_with(start, env) else {
        return Vec::new();
    };
    let Ok(platform) = repo.refs.iter() else {
        return Vec::new();
    };
    let Ok(prefix) = <&gix_path::RelativePath>::try_from("refs/heads/") else {
        return Vec::new();
    };
    let Ok(references) = platform.prefixed(prefix) else {
        return Vec::new();
    };
    let mut names: Vec<String> = references
        .filter_map(Result::ok)
        .filter_map(|reference| {
            reference
                .name
                .as_bstr()
                .to_str()
                .ok()?
                .strip_prefix("refs/heads/")
                .map(str::to_owned)
        })
        .collect();
    names.sort();
    names.dedup();
    names
}

/// The value `git config --get <key>` prints from `start`: the last one set
/// in the system, global and, in a checkout, repository configuration, then
/// in the `GIT_CONFIG_COUNT` overrides. The files are found through `env`
/// (`HOME`, `XDG_CONFIG_HOME`, `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_NOSYSTEM`,
/// `GIT_CONFIG_SYSTEM`), as git finds them in its own environment, and the
/// checkout through it too (`GIT_DIR`, `GIT_WORK_TREE`,
/// `GIT_CEILING_DIRECTORIES`; see [`discover_with`]). With
/// `extensions.worktreeConfig` on, the worktree's own `config.worktree` is
/// read after the repository's file, as git reads it. Includes are
/// followed; conditional ones (`includeIf`) are not.
pub fn config_value(start: &Path, key: &str, env: Env<'_>) -> Option<String> {
    if let Some(value) = config_override(key, env) {
        return Some(value);
    }
    let os = os_env(env);
    let git_dir = discover_with(start, &os).map(|(_, git_dir)| git_dir);
    let config = config_file(git_dir.as_deref(), &os, false)?;
    let value = config.string(key)?;
    Some(String::from_utf8_lossy(&value).into_owned())
}

/// The configuration files git reads, found through `env` (`HOME`,
/// `XDG_CONFIG_HOME`, `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_NOSYSTEM`,
/// `GIT_CONFIG_SYSTEM`) and never the process's environment: the
/// installation's, system and global files, then, with `git_dir`, the
/// repository's and, with `extensions.worktreeConfig` on, the worktree's.
/// Includes are followed; conditional ones (`includeIf`) only when
/// `conditional`, evaluated against `git_dir`. `None` when no file exists.
fn config_file(
    git_dir: Option<&Path>,
    env: OsEnv<'_>,
    conditional: bool,
) -> Option<gix_config::File> {
    let mut var = |name: &str| {
        env(name).or_else(|| {
            (name == "HOME")
                .then(|| home(env).map(PathBuf::into_os_string))
                .flatten()
        })
    };
    let mut metas: Vec<gix_config::file::Metadata> = [
        gix_config::Source::GitInstallation,
        gix_config::Source::System,
        gix_config::Source::Git,
        gix_config::Source::User,
    ]
    .into_iter()
    .filter_map(|source| {
        let path = source.storage_location(&mut var)?;
        path.is_file()
            .then(|| gix_config::file::Metadata::from(source).at(path))
    })
    .collect();
    if let Some(git_dir) = git_dir {
        let common = match gix_discover::path::from_plain_file_relative_to_file(
            &git_dir.join("commondir"),
        ) {
            Some(Ok(common)) => common,
            _ => git_dir.to_path_buf(),
        };
        metas.push(
            gix_config::file::Metadata::from(gix_config::Source::Local).at(common.join("config")),
        );
        if worktree_config(git_dir) {
            metas.push(
                gix_config::file::Metadata::from(gix_config::Source::Worktree)
                    .at(git_dir.join("config.worktree")),
            );
        }
    }
    metas.retain(|meta| meta.path.as_deref().is_some_and(Path::is_file));
    let home = home(env);
    let includes = match git_dir {
        Some(git_dir) if conditional => gix_config::file::includes::Options::follow(
            gix_config::path::interpolate::Context {
                home_dir: home.as_deref(),
                ..Default::default()
            },
            gix_config::file::includes::conditional::Context {
                git_dir: Some(git_dir),
                branch_name: None,
            },
        ),
        _ => gix_config::file::includes::Options::follow_without_conditional(home.as_deref()),
    };
    let options = gix_config::file::init::Options {
        includes,
        ..Default::default()
    };
    gix_config::File::from_paths_metadata(metas, options).ok()?
}

/// The home folder in the run's environment: `HOME`, else what Windows sets
/// (`USERPROFILE`, `HOMEDRIVE` and `HOMEPATH`), as `gix_path::env::home_dir`
/// reads the process's.
fn home(env: OsEnv<'_>) -> Option<PathBuf> {
    let set = |name: &str| env(name).filter(|value| !value.is_empty());
    set("HOME").or_else(|| set("USERPROFILE")).map_or_else(
        || {
            let mut path = set("HOMEDRIVE")?;
            path.push(set("HOMEPATH")?);
            Some(PathBuf::from(path))
        },
        |home| Some(PathBuf::from(home)),
    )
}

/// `env` as discovery reads it: each value as an [`std::ffi::OsString`].
fn os_env(env: Env<'_>) -> impl Fn(&str) -> Option<std::ffi::OsString> + '_ {
    move |name| env(name).map(std::ffi::OsString::from)
}

/// Whether the repository `git_dir` belongs to has `extensions.worktreeConfig`
/// on, so each worktree's `config.worktree` is read (git reads the extension
/// whatever `core.repositoryFormatVersion` says).
fn worktree_config(git_dir: &Path) -> bool {
    config(git_dir)
        .and_then(|config| config.boolean("extensions.worktreeConfig").ok().flatten())
        .unwrap_or(false)
}

/// Whether `start`, below the work tree `top` of the checkout whose git
/// directory is `git_dir`, is where git finds no work tree: inside the git
/// directory itself, or inside a repository nested in the work tree (a bare
/// `nested.git`, say), which git finds first.
fn outside_the_work_tree(start: &Path, top: &Path, git_dir: &Path) -> bool {
    let real = |path: &Path| gix_path::realpath(path).unwrap_or_else(|_| absolute(path));
    let (start, top) = (real(start), real(top));
    if start.starts_with(real(git_dir)) {
        return true;
    }
    start
        .ancestors()
        .take_while(|dir| *dir != top && dir.starts_with(&top))
        .any(|dir| gix_discover::is_git(dir).is_ok())
}

/// The last `GIT_CONFIG_KEY_<n>` naming `key` among the first
/// `GIT_CONFIG_COUNT`, with its value: section and name compared without
/// case, as git compares them.
fn config_override(key: &str, env: Env<'_>) -> Option<String> {
    let count: usize = env("GIT_CONFIG_COUNT")?.trim().parse().ok()?;
    let normal = |key: &str| -> String {
        let mut parts: Vec<String> = key.split('.').map(str::to_owned).collect();
        let last = parts.len().saturating_sub(1);
        for (index, part) in parts.iter_mut().enumerate() {
            if index == 0 || index == last {
                *part = part.to_ascii_lowercase();
            }
        }
        parts.join(".")
    };
    let wanted = normal(key);
    (0..count).rev().find_map(|index| {
        let name = env(&format!("GIT_CONFIG_KEY_{index}"))?;
        (normal(&name) == wanted)
            .then(|| env(&format!("GIT_CONFIG_VALUE_{index}")))
            .flatten()
    })
}

/// Where a checkout's hooks are, as `git rev-parse --show-toplevel
/// --git-path hooks --git-common-dir` prints them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HooksLayout {
    /// Its work tree.
    pub top: PathBuf,
    /// The git directory its worktrees share (a linked worktree's main
    /// repository).
    pub common_dir: PathBuf,
    /// The folder git runs its hooks from: `core.hooksPath`, `~` expanded
    /// and a relative one taken from the work tree, else the common
    /// directory's `hooks`.
    pub hooks_dir: PathBuf,
}

/// The hooks layout of the checkout at or above `start`, `None` outside one,
/// in a bare repository, or where git finds no work tree (inside the git
/// directory, or inside a repository nested in the work tree). The checkout
/// is found through `env` (`GIT_DIR`, `GIT_WORK_TREE`,
/// `GIT_CEILING_DIRECTORIES`; see [`discover_with`]), and `core.hooksPath`
/// is read as [`config_value`] reads it, through `env` too.
pub fn hooks_layout(start: &Path, env: Env<'_>) -> Option<HooksLayout> {
    let (top, git_dir) = discover_with(start, &os_env(env))?;
    // With `GIT_DIR` set git searches nothing, so nothing nested hides it.
    if env("GIT_DIR").is_none_or(|dir| dir.is_empty())
        && outside_the_work_tree(start, &top, &git_dir)
    {
        return None;
    }
    let common_dir =
        match gix_discover::path::from_plain_file_relative_to_file(&git_dir.join("commondir")) {
            Some(Ok(common)) => common,
            Some(Err(_)) => return None,
            None => git_dir,
        };
    let hooks_dir = match config_value(start, "core.hooksPath", env).filter(|v| !v.is_empty()) {
        Some(configured) => {
            let home = || env("HOME").map(PathBuf::from);
            let path = if configured == "~" {
                home().unwrap_or_else(|| PathBuf::from(&configured))
            } else if let Some(rest) = configured.strip_prefix("~/") {
                home().map_or_else(|| PathBuf::from(&configured), |home| home.join(rest))
            } else {
                PathBuf::from(&configured)
            };
            top.join(path)
        }
        None => common_dir.join("hooks"),
    };
    Some(HooksLayout {
        top,
        common_dir,
        hooks_dir,
    })
}

/// A file changed against the baseline: where it is, and its bytes at the
/// baseline, when the baseline has it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChangedFile {
    /// Its path from the git top level, `/`-separated.
    pub relative: String,
    /// Where it is (or was) on disk.
    pub absolute: PathBuf,
    /// Its content at the baseline.
    pub baseline: Option<Vec<u8>>,
}

/// The name of the branch HEAD is on, if any.
fn current_branch(repo: &Repo) -> Option<String> {
    let head = repo.refs.try_find("HEAD").ok()??;
    match head.target {
        gix_ref::Target::Symbolic(name) => name
            .as_bstr()
            .to_str()
            .ok()?
            .strip_prefix("refs/heads/")
            .map(str::to_owned),
        gix_ref::Target::Object(_) => None,
    }
}

/// What `git rev-parse --abbrev-ref HEAD` prints from `start`: the branch
/// HEAD is on, or `HEAD` when it is detached. `None` outside a checkout and
/// when HEAD names no commit yet (a branch with no commit). The checkout is
/// found through `env`.
pub fn head_name(start: &Path, env: OsEnv<'_>) -> Option<String> {
    let repo = open_with(start, env).ok()?;
    head_commit(&repo)?;
    Some(current_branch(&repo).unwrap_or_else(|| "HEAD".to_owned()))
}

/// The branch `origin/HEAD` names.
fn remote_default_branch(repo: &Repo) -> Option<String> {
    let reference = repo.refs.try_find("refs/remotes/origin/HEAD").ok()??;
    match reference.target {
        gix_ref::Target::Symbolic(name) => name
            .as_bstr()
            .to_str()
            .ok()?
            .strip_prefix("refs/remotes/origin/")
            .map(str::to_owned),
        gix_ref::Target::Object(_) => None,
    }
}

/// The upstream `branch` tracks (`@{upstream}`): `origin/<branch>` for a
/// remote's branch, the local branch for `remote = .`, and whether it is the
/// branch's own copy.
fn upstream(git_dir: &Path, branch: &str) -> Option<(String, bool)> {
    let config = config(git_dir)?;
    let remote = config.string(format!("branch.{branch}.remote").as_str())?;
    let merge = config.string(format!("branch.{branch}.merge").as_str())?;
    let remote = remote.to_str().ok()?;
    let merge = merge.to_str().ok()?;
    let name = merge.strip_prefix("refs/heads/")?;
    let own = merge == format!("refs/heads/{branch}");
    if remote == "." {
        Some((name.to_owned(), own))
    } else {
        Some((format!("{remote}/{name}"), own))
    }
}

/// What `<branch>@{upstream}` names.
enum Upstream {
    /// The reference it maps to.
    Mapped(String),
    /// The merge reference, which none of the remote's refspecs fetches.
    Unfetched {
        /// `branch.<b>.merge`.
        merge: String,
    },
}

/// The reference `<branch>@{upstream}` names, as git maps it: with
/// `branch.<b>.remote = .` the merge reference itself; otherwise the merge
/// reference mapped through the first of the remote's fetch refspecs that
/// matches it. `None` when the branch has no upstream; [`Upstream::Unfetched`]
/// when no refspec fetches it.
fn upstream_ref(git_dir: &Path, branch: &str) -> Option<Upstream> {
    let config = config(git_dir)?;
    let remote = config.string(format!("branch.{branch}.remote").as_str())?;
    let merge = config.string(format!("branch.{branch}.merge").as_str())?;
    let remote = remote.to_str().ok()?;
    let merge = merge.to_str().ok()?.to_owned();
    if remote == "." {
        return Some(Upstream::Mapped(merge));
    }
    let specs = config
        .strings(format!("remote.{remote}.fetch").as_str())
        .unwrap_or_default();
    let mapped = specs.iter().find_map(|spec| {
        let spec = spec.to_str().ok()?;
        if spec.starts_with('^') {
            return None;
        }
        let (source, destination) = spec.trim_start_matches('+').split_once(':')?;
        match (source.split_once('*'), destination.split_once('*')) {
            (Some((prefix, suffix)), Some((to_prefix, to_suffix))) => {
                let middle = merge.strip_prefix(prefix)?.strip_suffix(suffix)?;
                Some(format!("{to_prefix}{middle}{to_suffix}"))
            }
            (None, None) if source == merge && !destination.is_empty() => {
                Some(destination.to_owned())
            }
            _ => None,
        }
    });
    Some(mapped.map_or(Upstream::Unfetched { merge }, Upstream::Mapped))
}

/// The baseline refs to try, most specific first (`candidate_refs`), and
/// the last resort apart: a non-default branch's own upstream, tried after
/// every other.
fn candidate_refs(repo: &Repo, git_dir: &Path) -> (Vec<String>, Option<String>) {
    let head_branch = current_branch(repo);
    let remote_default = remote_default_branch(repo);
    let followed = head_branch
        .as_deref()
        .and_then(|branch| upstream(git_dir, branch));
    let mut candidates: Vec<String> = Vec::new();
    let mut last_resort = None;
    if let (Some((upstream, own)), Some(branch)) = (&followed, &head_branch) {
        let is_default = match &remote_default {
            Some(default) => branch == default,
            None => DEFAULT_BRANCH_NAMES.contains(&branch.as_str()),
        };
        if !own || is_default {
            candidates.push(upstream.clone());
        } else {
            last_resort = Some(upstream.clone());
        }
    }
    if let Some(default) = &remote_default {
        candidates.push(format!("origin/{default}"));
    }
    candidates.extend(
        DEFAULT_BRANCH_NAMES
            .iter()
            .map(|name| format!("origin/{name}")),
    );
    candidates.extend(DEFAULT_BRANCH_NAMES.iter().map(|name| (*name).to_owned()));
    let mut ordered: Vec<String> = Vec::new();
    for candidate in candidates {
        if Some(&candidate) == head_branch.as_ref() || ordered.contains(&candidate) {
            continue;
        }
        ordered.push(candidate);
    }
    let last_resort = last_resort.filter(|candidate| {
        Some(candidate) != head_branch.as_ref() && !ordered.contains(candidate)
    });
    (ordered, last_resort)
}

/// The commit the work is compared with: HEAD's merge
/// base with the first candidate ref that has one, else HEAD itself.
///
/// A merge base the walk cannot finish (a commit it needs is not in the
/// clone) is an error, and so is none at all in a shallow clone, whose walk
/// stops where its history does: it says to fetch more history, never
/// compares with HEAD instead (#1931). So is a shallow clone that holds no
/// candidate but the branch's own upstream (`actions/checkout`'s default:
/// one commit of one ref); a full clone compares with that upstream, else
/// HEAD.
fn baseline(repo: &Repo, git_dir: &Path) -> Result<ObjectId, GitError> {
    let head = head_or_unborn(repo)?.ok_or_else(|| failed(NO_GIT_MESSAGE))?;
    let (candidates, last_resort) = candidate_refs(repo, git_dir);
    if repo.shallow
        && !candidates
            .iter()
            .any(|candidate| commit_id(repo, candidate).is_some())
    {
        return Err(failed(format!(
            "Could not find a default branch to compare HEAD with: {SHALLOW_HINT}"
        )));
    }
    for candidate in candidates.into_iter().chain(last_resort) {
        let Some(id) = commit_id(repo, &candidate) else {
            continue;
        };
        let mut graph = gix_revwalk::Graph::new(&repo.odb, None);
        match gix_revision::merge_base(head, &[id], &mut graph) {
            Ok(Some(bases)) => return Ok(*bases.first()),
            Ok(None) if repo.shallow => {
                return Err(failed(format!(
                    "Could not find the merge base of HEAD and {candidate}: {SHALLOW_HINT}"
                )));
            }
            Ok(None) => {}
            Err(error) => {
                let why = if repo.shallow {
                    SHALLOW_HINT.to_owned()
                } else {
                    error.to_string()
                };
                return Err(failed(format!(
                    "Could not find the merge base of HEAD and {candidate}: {why}"
                )));
            }
        }
    }
    Ok(head)
}

/// The entries of the tree at `path` (`/`-separated, from the top level) in
/// the commit `id`: name, object and whether it is a blob. A name that is not
/// UTF-8 is left out; a folder the commit does not hold has no entries.
///
/// # Errors
///
/// The commit, or a tree on the way, cannot be read (#1931): an empty list
/// would read as every file added, or every committed file deleted.
fn tree_entries(
    repo: &Repo,
    id: ObjectId,
    path: &str,
) -> Result<Vec<(String, ObjectId, bool)>, GitError> {
    let commit = repo.commit(id).ok_or_else(|| missing_parent(repo, id))?;
    let unreadable = |tree: &ObjectId, error: &dyn std::fmt::Display| {
        failed(format!("Could not find git object {tree}: {error}"))
    };
    let mut tree = commit.tree;
    let mut buf = Vec::new();
    for part in path.split('/').filter(|part| !part.is_empty()) {
        let iter = repo
            .odb
            .find_tree_iter(&tree, &mut buf)
            .map_err(|error| unreadable(&tree, &error))?;
        let mut next = None;
        for entry in iter {
            let entry = entry.map_err(|error| unreadable(&tree, &error))?;
            if entry.filename == part.as_bytes().as_bstr() && entry.mode.is_tree() {
                next = Some(entry.oid.to_owned());
                break;
            }
        }
        match next {
            Some(oid) => tree = oid,
            None => return Ok(Vec::new()),
        }
    }
    let iter = repo
        .odb
        .find_tree_iter(&tree, &mut buf)
        .map_err(|error| unreadable(&tree, &error))?;
    let mut entries = Vec::new();
    for entry in iter {
        let entry = entry.map_err(|error| unreadable(&tree, &error))?;
        // A name that is not UTF-8 is left out, as on disk.
        let Ok(name) = std::str::from_utf8(entry.filename) else {
            tracing::warn!("git_path_not_utf8");
            continue;
        };
        entries.push((name.to_owned(), entry.oid.to_owned(), entry.mode.is_blob()));
    }
    Ok(entries)
}

/// The repository's configuration as git reads it for the work tree: the
/// installation's, system, global and local files ([`config_file`], through
/// `env`), then the `GIT_CONFIG_COUNT` overrides of `env`.
fn full_config(git_dir: &Path, env: OsEnv<'_>) -> Option<gix_config::File> {
    // No file at all still has the overrides.
    let mut config = config_file(Some(git_dir), env, true).unwrap_or_else(|| {
        gix_config::File::new(gix_config::file::Metadata::from(gix_config::Source::Api))
    });
    if let Some(overrides) = config_overrides(env) {
        config.append(overrides).ok()?;
    }
    Some(config)
}

/// The settings `GIT_CONFIG_COUNT` and its `GIT_CONFIG_KEY_<n>` and
/// `GIT_CONFIG_VALUE_<n>` give in `env`, as a configuration file; `None`
/// when there are none. An entry that is missing a half or has no section is
/// skipped.
fn config_overrides(env: OsEnv<'_>) -> Option<gix_config::File> {
    let count: usize = env("GIT_CONFIG_COUNT")?.to_str()?.trim().parse().ok()?;
    let mut file = gix_config::File::new(gix_config::file::Metadata::from(
        gix_config::Source::EnvOverride,
    ));
    for index in 0..count {
        let (Some(key), Some(value)) = (
            env(&format!("GIT_CONFIG_KEY_{index}")),
            env(&format!("GIT_CONFIG_VALUE_{index}")),
        ) else {
            continue;
        };
        let (Some(key), Some(value)) = (key.to_str(), value.to_str()) else {
            continue;
        };
        let Some((section, rest)) = key.split_once('.') else {
            continue;
        };
        let (subsection, name) = match rest.rsplit_once('.') {
            Some((subsection, name)) => (Some(subsection), name),
            None => (None, rest),
        };
        // A setting gix refuses is skipped, as an entry with no section is.
        let _refused = file.set_raw_value_by(
            section,
            subsection.map(gix_object::bstr::BStr::new),
            name,
            value,
        );
    }
    Some(file)
}

/// A path setting (`core.excludesFile`), `~` expanded; else the XDG default
/// (`$XDG_CONFIG_HOME/git/<default>`), as git falls back to it.
fn config_path(
    config: Option<&gix_config::File>,
    key: &str,
    default: &str,
    env: OsEnv<'_>,
) -> Option<PathBuf> {
    let configured = config.and_then(|config| config.path(key)).and_then(|path| {
        let home = home(env);
        path.interpolate(gix_config::path::interpolate::Context {
            home_dir: home.as_deref(),
            ..Default::default()
        })
        .ok()
    });
    configured.or_else(|| gix_path::env::xdg_config(default, &mut |name| env(name)))
}

/// The work tree as `git diff <baseline>` and `git ls-files --others
/// --exclude-standard` read it: the index says which files are tracked; an
/// untracked file counts unless an exclude file ignores it; a file's content
/// is what git would store for it, through the clean filters its attributes
/// and the configuration choose (`core.autocrlf`, `core.eol`, `text`, `eol`,
/// `ident`, `working-tree-encoding`, `filter.<driver>.clean`).
struct WorkTree {
    index: gix_index::File,
    stack: gix_worktree::Stack,
    pipeline: gix_filter::Pipeline,
}

impl WorkTree {
    fn open(top: &Path, git_dir: &Path, env: OsEnv<'_>) -> Self {
        let common = match gix_discover::path::from_plain_file_relative_to_file(
            &git_dir.join("commondir"),
        ) {
            Some(Ok(common)) => common,
            _ => git_dir.to_path_buf(),
        };
        let index = read_index(git_dir);
        let config = full_config(git_dir, env);
        let config = config.as_ref();
        let mut buf = Vec::new();
        let ignore = ignore_state(&common, config, env, &mut buf);
        let attributes = attributes_state(&common, config, env, &mut buf);
        let stack = gix_worktree::Stack::from_state_and_ignore_case(
            top,
            config_flag(config, "core.ignoreCase"),
            gix_worktree::stack::State::for_add(attributes, ignore),
            &index,
            index.path_backing(),
        );
        let pipeline = clean_pipeline(top, git_dir, config);
        Self {
            index,
            stack,
            pipeline,
        }
    }

    /// The object the index holds for `relative`, at stage 0 or "ours".
    fn tracked(&self, relative: &str) -> Option<ObjectId> {
        self.index
            .entry_by_path(relative.as_bytes().as_bstr())
            .map(|entry| entry.id)
    }

    /// Whether an exclude file ignores the untracked file `relative`.
    fn ignored(&mut self, relative: &str, odb: &gix_odb::Handle) -> bool {
        self.stack
            .at_entry(
                relative.as_bytes().as_bstr(),
                Some(gix_index::entry::Mode::FILE),
                odb,
            )
            .is_ok_and(|platform| platform.is_excluded())
    }

    /// The object id git would store for `bytes` at `relative`, through the
    /// clean filters; `None` when a filter fails.
    fn stored_id(
        &mut self,
        relative: &str,
        bytes: &[u8],
        odb: &gix_odb::Handle,
    ) -> Option<ObjectId> {
        let in_index = self.tracked(relative);
        let stack = &mut self.stack;
        let mut attributes = |path: &BStr, out: &mut gix_attributes::search::Outcome| {
            if let Ok(platform) = stack.at_entry(path, Some(gix_index::entry::Mode::FILE), odb) {
                platform.matching_attributes(out);
            }
        };
        let mut index_object = |buf: &mut Vec<u8>| match in_index {
            Some(id) => odb.try_find(&id, buf).map(|found| found.map(|_| ())),
            None => Ok(None),
        };
        let outcome = self
            .pipeline
            .convert_to_git(
                bytes,
                Path::new(relative),
                &mut attributes,
                &mut index_object,
            )
            .ok()?;
        let hash = |data: &[u8]| {
            gix_object::compute_hash(gix_hash::Kind::Sha1, gix_object::Kind::Blob, data).ok()
        };
        match outcome {
            gix_filter::pipeline::convert::ToGitOutcome::Unchanged(_) => hash(bytes),
            gix_filter::pipeline::convert::ToGitOutcome::Buffer(data) => hash(data),
            gix_filter::pipeline::convert::ToGitOutcome::Process(mut read) => {
                let mut data = Vec::new();
                std::io::Read::read_to_end(&mut read, &mut data).ok()?;
                hash(&data)
            }
        }
    }
}

/// The index at `git_dir`; none (nothing staged yet) reads as an empty one,
/// as git reads it.
fn read_index(git_dir: &Path) -> gix_index::File {
    let kind = gix_hash::Kind::Sha1;
    gix_index::File::at(
        git_dir.join("index"),
        kind,
        false,
        gix_index::decode::Options::default(),
    )
    .unwrap_or_else(|_| {
        gix_index::File::from_state(gix_index::State::new(kind), git_dir.join("index"))
    })
}

/// A boolean setting `key`, false when unset.
fn config_flag(config: Option<&gix_config::File>, key: &str) -> bool {
    config
        .and_then(|config| config.boolean(key).ok().flatten())
        .unwrap_or(false)
}

/// A string setting `key`, lower-cased.
fn config_setting(config: Option<&gix_config::File>, key: &str) -> Option<String> {
    config
        .and_then(|config| config.string(key))
        .map(|value| value.to_str_lossy().to_lowercase())
}

/// The exclude files a work tree's ignore stack reads.
fn ignore_state(
    common: &Path,
    config: Option<&gix_config::File>,
    env: OsEnv<'_>,
    buf: &mut Vec<u8>,
) -> gix_worktree::stack::state::Ignore {
    let ignore_globals = gix_ignore::Search::from_git_dir(
        common,
        config_path(config, "core.excludesFile", "ignore", env),
        buf,
        gix_ignore::search::Ignore::default(),
    )
    .unwrap_or_default();
    gix_worktree::stack::state::Ignore::new(
        gix_ignore::Search::default(),
        ignore_globals,
        None,
        gix_worktree::stack::state::ignore::Source::WorktreeThenIdMappingIfNotSkipped,
        gix_ignore::search::Ignore::default(),
    )
}

/// The attribute files a work tree's stack reads.
fn attributes_state(
    common: &Path,
    config: Option<&gix_config::File>,
    env: OsEnv<'_>,
    buf: &mut Vec<u8>,
) -> gix_worktree::stack::state::Attributes {
    let mut collection = gix_attributes::search::MetadataCollection::default();
    let attribute_globals = gix_attributes::Search::new_globals(
        config_path(config, "core.attributesFile", "attributes", env),
        buf,
        &mut collection,
    )
    .unwrap_or_default();
    gix_worktree::stack::state::Attributes::new(
        attribute_globals,
        Some(common.join("info").join("attributes")),
        gix_worktree::stack::state::attributes::Source::WorktreeThenIdMapping,
        collection,
    )
}

/// The clean filters the configuration chooses (`core.autocrlf`,
/// `core.eol`, `filter.<driver>.*`).
fn clean_pipeline(
    top: &Path,
    git_dir: &Path,
    config: Option<&gix_config::File>,
) -> gix_filter::Pipeline {
    let auto_crlf = match config_setting(config, "core.autocrlf").as_deref() {
        Some("input") => gix_filter::eol::AutoCrlf::Input,
        _ if config_flag(config, "core.autocrlf") => gix_filter::eol::AutoCrlf::Enabled,
        _ => gix_filter::eol::AutoCrlf::Disabled,
    };
    let eol = match config_setting(config, "core.eol").as_deref() {
        Some("lf") => Some(gix_filter::eol::Mode::Lf),
        Some("crlf") => Some(gix_filter::eol::Mode::CrLf),
        _ => None,
    };
    let drivers = config
        .and_then(|config| config.sections_by_name("filter"))
        .into_iter()
        .flatten()
        .filter_map(|section| {
            let name = section.header().subsection_name()?.to_owned();
            let body = section.body();
            Some(gix_filter::Driver {
                name,
                clean: body.value("clean"),
                smudge: body.value("smudge"),
                process: body.value("process"),
                required: body.value("required").is_some_and(|value| {
                    gix_config::Boolean::try_from(value.as_bstr()).is_ok_and(|b| b.0)
                }),
            })
        })
        .collect();
    gix_filter::Pipeline::new(
        gix_command::Context {
            git_dir: Some(git_dir.to_path_buf()),
            worktree_dir: Some(top.to_path_buf()),
            ..Default::default()
        },
        gix_hash::Kind::Sha1,
        gix_filter::pipeline::Options {
            drivers,
            eol_config: gix_filter::eol::Configuration { auto_crlf, eol },
            crlf_roundtrip_check: gix_filter::pipeline::CrlfRoundTripCheck::Skip,
            ..Default::default()
        },
    )
}

/// The files directly in each of `folders` that differ from the default
/// branch's baseline, as `git diff <baseline>` and `git ls-files --others
/// --exclude-standard` report them (`changed_paths` read for the object
/// folders only): a tracked file whose content, through the clean filters,
/// is not the baseline's; one deleted or no longer in the index; an
/// untracked file no exclude file ignores. `keep` picks the file names that
/// count. Sorted by path.
///
/// # Errors
///
/// No checkout holds `workspace`, or HEAD names no commit:
/// [`NO_GIT_MESSAGE`].
pub fn changed_in_folders(
    workspace: &Path,
    env: OsEnv<'_>,
    folders: &[PathBuf],
    keep: &dyn Fn(&str) -> bool,
) -> Result<Vec<ChangedFile>, GitError> {
    changed_in_folders_against(workspace, env, folders, keep, &|repo, git_dir| {
        baseline(repo, git_dir)
    })
}

/// [`changed_in_folders`] against the commit `base_of` picks.
fn changed_in_folders_against(
    workspace: &Path,
    env: OsEnv<'_>,
    folders: &[PathBuf],
    keep: &dyn Fn(&str) -> bool,
    base_of: &dyn Fn(&Repo, &Path) -> Result<ObjectId, GitError>,
) -> Result<Vec<ChangedFile>, GitError> {
    let (top, git_dir) = discover_with(workspace, env).ok_or_else(|| failed(NO_GIT_MESSAGE))?;
    let repo = open_with(workspace, env)?;
    let base = base_of(&repo, &git_dir)?;
    let top = dunce::canonicalize(&top).unwrap_or(top);
    let mut work = WorkTree::open(&top, &git_dir, env);
    let mut changed = Vec::new();
    for folder in folders {
        let Ok(real) = dunce::canonicalize(folder) else {
            continue;
        };
        let Ok(relative) = real.strip_prefix(&top) else {
            continue;
        };
        let prefix: String = relative
            .components()
            .map(|part| part.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
        let path_of = |name: &str| {
            if prefix.is_empty() {
                name.to_owned()
            } else {
                format!("{prefix}/{name}")
            }
        };
        let committed: std::collections::BTreeMap<String, ObjectId> =
            tree_entries(&repo, base, &prefix)?
                .into_iter()
                .filter(|(name, _, blob)| *blob && keep(name))
                .map(|(name, id, _)| (name, id))
                .collect();
        let mut on_disk: std::collections::BTreeMap<String, Vec<u8>> =
            std::collections::BTreeMap::new();
        // A folder or file that cannot be read is the run's failure: left
        // out, its committed files would read as deleted (#1931). One gone
        // between the listing and the read is deleted.
        let unreadable = |path: &Path, error: &std::io::Error| {
            failed(format!("Could not read {}: {error}", path.display()))
        };
        let entries = match opentide_workspace::fs::list(&real) {
            Ok(entries) => Some(entries),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => return Err(unreadable(&real, &error)),
        };
        for entry in entries.into_iter().flatten() {
            // Files are compared by UTF-8 name: one whose name is not UTF-8
            // is left out, with a `git_path_not_utf8` warning.
            let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
                tracing::warn!("git_path_not_utf8");
                continue;
            };
            if !keep(&name) || !entry.is_file() {
                continue;
            }
            match std::fs::read(entry.path()) {
                Ok(bytes) => {
                    on_disk.insert(name, bytes);
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => return Err(unreadable(entry.path(), &error)),
            }
        }
        let mut names: Vec<&String> = committed.keys().chain(on_disk.keys()).collect();
        names.sort();
        names.dedup();
        for name in names {
            let relative = path_of(name);
            let before = committed.get(name);
            let in_index = work.tracked(&relative).is_some();
            let differs = match on_disk.get(name) {
                // Deleted from the work tree: a change only if the baseline had it.
                None => before.is_some(),
                Some(_) if !in_index && work.ignored(&relative, &repo.odb) => {
                    // Ignored and untracked: `git ls-files --exclude-standard`
                    // skips it; `git diff` still reports a baseline file the
                    // index no longer holds.
                    before.is_some()
                }
                // Untracked, or no longer in the index: the baseline's file
                // reads as deleted, and the one on disk as new.
                Some(_) if !in_index => true,
                Some(bytes) => before.is_none_or(|id| {
                    work.stored_id(&relative, bytes, &repo.odb)
                        .is_none_or(|stored| stored != *id)
                }),
            };
            if !differs {
                continue;
            }
            // A committed file whose text cannot be read is not a new file.
            let baseline = match before {
                None => None,
                Some(id) => {
                    let mut buf = Vec::new();
                    let blob = repo.odb.find_blob(id, &mut buf).map_err(|error| {
                        failed(format!("Could not find git object {id}: {error}"))
                    })?;
                    Some(blob.data.to_vec())
                }
            };
            changed.push(ChangedFile {
                absolute: top.join(&relative),
                relative,
                baseline,
            });
        }
    }
    changed.sort_by(|a, b| a.relative.cmp(&b.relative));
    changed.dedup_by(|a, b| a.relative == b.relative);
    Ok(changed)
}

/// The git ignore rule that hides `.opentide/states/deployment/` from git
/// (its shards must be committed, so a deploy refuses to run under it, and
/// so does a state migration): its pattern, and the file and line it is on
/// when it is in the work tree's `.gitignore` files or the repository's
/// `info/exclude`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IgnoreRule {
    /// The pattern, as written.
    pub pattern: String,
    /// The file it is in, relative to the git top level.
    pub source: Option<String>,
    /// Its line in that file.
    pub line: Option<usize>,
}

impl IgnoreRule {
    /// `<source>:<line>: <pattern>`, or the pattern alone (`describe`).
    pub fn describe(&self) -> String {
        match (&self.source, self.line) {
            (Some(source), Some(line)) => format!("{source}:{line}: {}", self.pattern),
            _ => self.pattern.clone(),
        }
    }
}

/// The pattern that decides whether a path is ignored.
struct Decided {
    excluded: bool,
    pattern: String,
    source: Option<PathBuf>,
    line: usize,
}

/// The folder deploy keeps its state in, and a shard inside it, relative to
/// the workspace (`deployment_state_ignore`'s probes).
/// The Sysdig Falco definitions' state (`.opentide/states/sysdig-falco/`) is
/// probed as well: ids lost to an ignore rule would duplicate every append.
/// So is the Splunk search macros' state (`.opentide/states/splunk-macros/`,
/// deployment-state 1.19): a macro deploy created and git never saw would
/// be someone else's to the next run (`splunk_macro_name_taken`).
const STATE_PROBES: [&str; 8] = [
    ".opentide/",
    ".opentide/states/",
    ".opentide/states/deployment/",
    ".opentide/states/deployment/00000000-0000-4000-8000-000000000000.json",
    ".opentide/states/sysdig-falco/",
    ".opentide/states/sysdig-falco/tenant.json",
    ".opentide/states/splunk-macros/",
    ".opentide/states/splunk-macros/tenant.json",
];

/// The applied exclusions' folder and a record inside it (`exclusions_ignore`).
const EXCLUSION_PROBES: [&str; 4] = [
    ".opentide/",
    ".opentide/states/",
    ".opentide/states/exclusions/",
    ".opentide/states/exclusions/00000000-0000-4000-8000-000000000000.json",
];

/// The ignore rule that hides `.opentide/states/deployment/` of the
/// workspace at `workspace` from git, with git's own ignore semantics:
/// the `.gitignore` files of the work tree, the
/// repository's `info/exclude` and `core.excludesFile`; a folder ignored
/// above the shards hides them too. `None` when git keeps them. Outside a
/// checkout, the workspace's `.gitignore` files alone are read. The checkout
/// and the configuration are found through `env` (`GIT_DIR`,
/// `GIT_WORK_TREE`, `GIT_CEILING_DIRECTORIES`, `HOME`, `XDG_CONFIG_HOME`,
/// `GIT_CONFIG_*`), never the process's environment.
pub fn state_ignore(workspace: &Path, env: OsEnv<'_>) -> Option<IgnoreRule> {
    ignored_folder(
        workspace,
        env,
        &STATE_PROBES,
        ".opentide/states/deployment/",
    )
}

/// [`state_ignore`] for the applied exclusions,
/// `.opentide/states/exclusions/` (exclusions 1.0, "The record"): a deploy
/// warns and goes on.
pub fn exclusions_ignore(workspace: &Path, env: OsEnv<'_>) -> Option<IgnoreRule> {
    ignored_folder(
        workspace,
        env,
        &EXCLUSION_PROBES,
        ".opentide/states/exclusions/",
    )
}

/// The rule that hides one of *probes* from the third on (the first two are
/// the folders above), *folder* standing for it when no pattern is its own.
fn ignored_folder(
    workspace: &Path,
    env: OsEnv<'_>,
    probes: &[&str],
    folder: &str,
) -> Option<IgnoreRule> {
    let root = std::fs::canonicalize(workspace).unwrap_or_else(|_| workspace.to_path_buf());
    let checkout_top = nearest_checkout(&root, env);
    let top = checkout_top.clone().unwrap_or_else(|| root.clone());
    let globals = if checkout_top.is_some() {
        // Found from the top level, as before: a relative `GIT_DIR` is read
        // against it, and git's own variables steer the rest.
        checkout_globals(&top, env)
    } else {
        gix_ignore::Search::default()
    };
    let ignore = gix_worktree::stack::state::Ignore::new(
        gix_ignore::Search::default(),
        globals,
        None,
        gix_worktree::stack::state::ignore::Source::WorktreeThenIdMappingIfNotSkipped,
        gix_ignore::search::Ignore::default(),
    );
    // No index: the ignore files are read from the work tree.
    let index = gix_index::State::new(gix_hash::Kind::Sha1);
    let mut stack = gix_worktree::Stack::from_state_and_ignore_case(
        &top,
        false,
        gix_worktree::stack::State::IgnoreStack(ignore),
        &index,
        index.path_backing(),
    );
    let prefix = root
        .strip_prefix(&top)
        .map(|relative| relative.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    let prefix = if prefix.is_empty() {
        String::new()
    } else {
        format!("{prefix}/")
    };
    let results: Vec<Option<Decided>> = probes
        .iter()
        .map(|probe| format!("{prefix}{probe}"))
        .map(|path| decided_pattern(&mut stack, &path))
        .collect();
    let ignored = |found: &Option<Decided>| found.as_ref().is_some_and(|found| found.excluded);
    if !results.iter().skip(2).any(ignored) {
        return None;
    }
    if let Some(decided) = results.iter().flatten().find(|decided| decided.excluded) {
        return Some(rule_of(decided, &top));
    }
    Some(IgnoreRule {
        pattern: folder.to_owned(),
        source: None,
        line: None,
    })
}

/// The work tree is the nearest folder holding `.git`, not looking into a
/// `GIT_CEILING_DIRECTORIES` entry above the workspace (#2279): a checkout
/// above a ceiling is not this workspace's. The folder stays in `root`'s own
/// spelling (verbatim on Windows), which the probes' prefix is cut from.
fn nearest_checkout(root: &Path, env: OsEnv<'_>) -> Option<PathBuf> {
    let ceilings = env("GIT_CEILING_DIRECTORIES")
        .map(|dirs| ceiling_dirs(&dirs))
        .unwrap_or_default();
    root.ancestors()
        .take_while(|candidate| {
            *candidate == root || !ceilings.contains(&simple((*candidate).to_path_buf()))
        })
        .find(|candidate| candidate.join(".git").exists())
        .map(Path::to_path_buf)
}

/// The global exclude files (`info/exclude`, `core.excludesFile`) of the
/// checkout at `top`.
fn checkout_globals(top: &Path, env: OsEnv<'_>) -> gix_ignore::Search {
    let mut buf = Vec::new();
    discover_with(top, env)
        .map(|(_, git_dir)| {
            let common = match gix_discover::path::from_plain_file_relative_to_file(
                &git_dir.join("commondir"),
            ) {
                Some(Ok(common)) => common,
                _ => git_dir.clone(),
            };
            let config = full_config(&git_dir, env);
            gix_ignore::Search::from_git_dir(
                &common,
                config_path(config.as_ref(), "core.excludesFile", "ignore", env),
                &mut buf,
                gix_ignore::search::Ignore::default(),
            )
            .unwrap_or_default()
        })
        .unwrap_or_default()
}

/// A probe's deciding pattern: whether it excludes, its text, its file and
/// its line.
fn decided_pattern(stack: &mut gix_worktree::Stack, path: &str) -> Option<Decided> {
    let directory = path.ends_with('/');
    let relative = path.trim_end_matches('/');
    let mode = if directory {
        gix_index::entry::Mode::DIR
    } else {
        gix_index::entry::Mode::FILE
    };
    let platform = stack
        .at_path(Path::new(relative), Some(mode), &gix_object::find::Never)
        .ok()?;
    let found = platform.matching_exclude_pattern()?;
    Some(Decided {
        excluded: !found.pattern.is_negative(),
        pattern: found.pattern.to_string(),
        source: found.source.map(Path::to_path_buf),
        line: found.sequence_number,
    })
}

/// The rule a probe's deciding pattern states: the line as written, and its
/// file when the work tree's or `info/exclude`.
fn rule_of(decided: &Decided, top: &Path) -> IgnoreRule {
    let Decided {
        pattern,
        source,
        line,
        ..
    } = decided;
    let written = source
        .as_ref()
        .and_then(|source| std::fs::read_to_string(source).ok())
        .and_then(|text| {
            text.lines()
                .nth(line.saturating_sub(1))
                .map(|text| text.trim().to_owned())
        })
        .filter(|text| !text.is_empty())
        .unwrap_or_else(|| pattern.clone());
    // Named only when the file is the work tree's or `info/exclude`;
    // `core.excludesFile` is outside both.
    let located = source.as_ref().and_then(|source| {
        // `top` is canonical, which on Windows is a verbatim path
        // (`\\?\C:\...`); `info/exclude` comes by the git dir
        // discovery found, which is not: compare both simplified.
        let relative = dunce::simplified(source)
            .strip_prefix(dunce::simplified(top))
            .ok()?;
        let text = relative.to_string_lossy().replace('\\', "/");
        (text.ends_with(".gitignore") || text == ".git/info/exclude").then_some(text)
    });
    IgnoreRule {
        pattern: written,
        line: located.as_ref().map(|_| *line),
        source: located,
    }
}

#[cfg(test)]
mod tests {
    /// An environment of nothing: a hook running the tests exports `GIT_DIR`.
    fn no_env(_: &str) -> Option<std::ffi::OsString> {
        None
    }

    use super::*;

    /// A reflog refusal reads as the message `deploy` has always given.
    #[test]
    fn reflog_refusals_read_as_before() {
        let name = || "refs/heads/é😀".to_owned();
        for (error, text) in [
            (
                ReflogError::Unreadable {
                    name: name(),
                    reason: "denied".to_owned(),
                },
                "could not read the reflog of refs/heads/é😀: denied",
            ),
            (
                ReflogError::Missing { name: name() },
                "refs/heads/é😀 has no reflog",
            ),
            (
                ReflogError::TooShort {
                    name: name(),
                    entries: 3,
                },
                "the reflog of refs/heads/é😀 has only 3 entries",
            ),
            (
                ReflogError::Empty { name: name() },
                "the reflog of refs/heads/é😀 is empty",
            ),
            (
                ReflogError::Head("bad".to_owned()),
                "HEAD is not a reference name: bad",
            ),
            (
                ReflogError::FewCheckouts(5),
                "HEAD's reflog names fewer than 5 checked-out branches",
            ),
        ] {
            assert_eq!(error.to_string(), text);
        }
    }

    fn strings(items: &[&str]) -> Vec<String> {
        items.iter().map(|item| (*item).to_owned()).collect()
    }

    fn lookup(pairs: &[(&str, &str)]) -> impl Fn(&str) -> Option<String> {
        let pairs: Vec<(String, String)> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect();
        move |name: &str| {
            pairs
                .iter()
                .find(|(key, _)| key == name)
                .map(|(_, value)| value.clone())
        }
    }

    /// `git init` in `dir`, with `args` (`--bare`).
    fn git_init(dir: &Path, args: &[&str]) {
        std::fs::create_dir_all(dir).unwrap();
        let status = std::process::Command::new("git")
            .arg("init")
            .arg("-q")
            .args(args)
            .current_dir(dir)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("HOME", dir)
            // A hook running the tests exports these (a linked worktree's
            // `GIT_DIR`): `git init --bare` would then rewrite that
            // repository rather than create one here.
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .env_remove("GIT_CEILING_DIRECTORIES")
            .env_remove("GIT_COMMON_DIR")
            .env_remove("GIT_OBJECT_DIRECTORY")
            .env_remove("GIT_ALTERNATE_OBJECT_DIRECTORIES")
            .env_remove("GIT_NAMESPACE")
            .env_remove("GIT_PREFIX")
            .status()
            .expect("git runs");
        assert!(status.success());
    }

    /// `git config <key> <value>` in the repository at `git_dir`.
    fn git_config(git_dir: &Path, key: &str, value: &Path) {
        let status = std::process::Command::new("git")
            .arg("--git-dir")
            .arg(git_dir)
            .args(["config", key])
            .arg(value)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_COMMON_DIR")
            .status()
            .expect("git runs");
        assert!(status.success());
    }

    fn os_lookup(pairs: &[(&str, &Path)]) -> impl Fn(&str) -> Option<std::ffi::OsString> + use<> {
        let pairs: Vec<(String, PathBuf)> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_owned(), v.to_path_buf()))
            .collect();
        move |name: &str| {
            pairs
                .iter()
                .find(|(key, _)| key == name)
                .map(|(_, value)| value.clone().into_os_string())
        }
    }

    #[test]
    fn git_dir_and_git_work_tree_name_a_bare_repository_and_its_work_tree() {
        let dir = tempfile::tempdir().unwrap();
        let root = dunce::canonicalize(dir.path()).unwrap();
        let bare = root.join("dépôt.git");
        git_init(&bare, &["--bare"]);
        let work_tree = root.join("arbre 😀");
        let sub = work_tree.join("rules");
        std::fs::create_dir_all(&sub).unwrap();
        // Discovery alone finds nothing: the work tree has no `.git`.
        assert_eq!(discover_with(&sub, &os_lookup(&[])), None);
        let env = os_lookup(&[("GIT_DIR", &bare), ("GIT_WORK_TREE", &work_tree)]);
        assert_eq!(
            discover_with(&sub, &env),
            Some((work_tree.clone(), bare.clone()))
        );
        // Relative paths are read against the directory git runs in.
        let relative = os_lookup(&[
            ("GIT_DIR", Path::new("../../dépôt.git")),
            ("GIT_WORK_TREE", Path::new("..")),
        ]);
        let (top, git_dir) = discover_with(&sub, &relative).unwrap();
        assert_eq!(dunce::canonicalize(top).unwrap(), work_tree);
        assert_eq!(dunce::canonicalize(git_dir).unwrap(), bare);
        // A bare repository without `GIT_WORK_TREE` has no work tree.
        assert_eq!(discover_with(&sub, &os_lookup(&[("GIT_DIR", &bare)])), None);
        // `core.bare` wins over `core.worktree`, as in git.
        git_config(&bare, "core.worktree", &work_tree);
        assert_eq!(discover_with(&sub, &os_lookup(&[("GIT_DIR", &bare)])), None);
        git_config(&bare, "core.bare", Path::new("false"));
        assert_eq!(
            discover_with(&sub, &os_lookup(&[("GIT_DIR", &bare)])),
            Some((work_tree.clone(), bare.clone()))
        );
        // `GIT_DIR` naming no repository finds none, without a search.
        let missing = os_lookup(&[("GIT_DIR", &root.join("missing"))]);
        assert_eq!(discover_with(&sub, &missing), None);
    }

    #[test]
    fn git_dir_alone_makes_the_running_directory_the_work_tree() {
        let dir = tempfile::tempdir().unwrap();
        let root = dunce::canonicalize(dir.path()).unwrap();
        let repo = root.join("repo");
        git_init(&repo, &[]);
        let elsewhere = root.join("ailleurs");
        std::fs::create_dir_all(&elsewhere).unwrap();
        let git_dir = repo.join(".git");
        let env = os_lookup(&[("GIT_DIR", &git_dir)]);
        assert_eq!(
            discover_with(&elsewhere, &env),
            Some((elsewhere.clone(), git_dir.clone()))
        );
        // `GIT_WORK_TREE` alone names the work tree of the repository found.
        let env = os_lookup(&[("GIT_WORK_TREE", &elsewhere)]);
        assert_eq!(discover_with(&repo, &env), Some((elsewhere, git_dir)));
        // An empty variable is unset.
        let env = os_lookup(&[("GIT_DIR", Path::new("")), ("GIT_WORK_TREE", Path::new(""))]);
        assert_eq!(
            discover_with(&repo, &env),
            Some((repo.clone(), repo.join(".git")))
        );
    }

    #[test]
    fn a_ceiling_directory_stops_the_search_above_the_start() {
        let dir = tempfile::tempdir().unwrap();
        let root = dunce::canonicalize(dir.path()).unwrap();
        let repo = root.join("dépôt");
        git_init(&repo, &[]);
        let deep = repo.join("a").join("b");
        std::fs::create_dir_all(&deep).unwrap();
        let found = Some((repo.clone(), repo.join(".git")));
        assert_eq!(discover_with(&deep, &os_lookup(&[])), found);
        // A ceiling between the start and the repository hides it, and so
        // does the repository's own top level, which git does not enter.
        for ceiling in [repo.join("a"), repo.clone()] {
            let env = os_lookup(&[("GIT_CEILING_DIRECTORIES", &ceiling)]);
            assert_eq!(discover_with(&deep, &env), None, "{}", ceiling.display());
        }
        // The start itself is searched even when it is a ceiling.
        let env = os_lookup(&[("GIT_CEILING_DIRECTORIES", &repo)]);
        assert_eq!(discover_with(&repo, &env), found);
        // A ceiling that is not above the start, or a relative one, is
        // ignored rather than an error.
        let joined = std::env::join_paths([root.join("autre"), PathBuf::from("a")]).unwrap();
        let env = |name: &str| (name == "GIT_CEILING_DIRECTORIES").then(|| joined.clone());
        assert_eq!(discover_with(&deep, &env), found);
    }

    #[test]
    fn a_github_push_promotes_only_on_the_default_branch() {
        let dir = tempfile::tempdir().unwrap();
        let event = dir.path().join("event.json");
        std::fs::write(&event, r#"{"repository":{"default_branch":"main"}}"#).unwrap();
        let path = event.to_str().unwrap();
        let on = |reference: &str| {
            default_branch_push(
                Ci::GitHub,
                &lookup(&[("GITHUB_REF", reference), ("GITHUB_EVENT_PATH", path)]),
            )
        };
        assert_eq!(on("refs/heads/main"), Some(true));
        assert_eq!(on("refs/heads/feature/foo"), Some(false));
        assert_eq!(on("refs/tags/main"), Some(false));
        // No event file: the default branch is unknown.
        let no_event = lookup(&[("GITHUB_REF", "refs/heads/main")]);
        assert_eq!(default_branch_push(Ci::GitHub, &no_event), None);
        // The override wins, and a tag stays false under it.
        let over = |reference: &str| {
            default_branch_push(
                Ci::GitHub,
                &lookup(&[
                    ("GITHUB_REF", reference),
                    ("GITHUB_EVENT_PATH", path),
                    (DEFAULT_BRANCH_ENV, "release"),
                ]),
            )
        };
        assert_eq!(over("refs/heads/release"), Some(true));
        assert_eq!(over("refs/heads/main"), Some(false));
        assert_eq!(over("refs/tags/release"), Some(false));
        let only = lookup(&[
            ("GITHUB_REF", "refs/heads/trunk"),
            (DEFAULT_BRANCH_ENV, "trunk"),
        ]);
        assert_eq!(default_branch_push(Ci::GitHub, &only), Some(true));
    }

    #[test]
    fn the_variable_naming_the_pushed_branch_depends_on_the_platform() {
        assert_eq!(pushed_branch_variable(Ci::GitHub), "GITHUB_REF");
        assert_eq!(pushed_branch_variable(Ci::GitLab), "CI_COMMIT_BRANCH");
        assert_eq!(pushed_branch_variable(Ci::Azure), "BUILD_SOURCEBRANCH");
        // Bare `CI=true` is read as GitLab.
        assert_eq!(pushed_branch(Ci::GitLab, &lookup(&[("CI", "true")])), None);
    }

    #[test]
    fn only_a_ci_platform_names_a_checkout_and_a_trigger_variable() {
        let names = |ci| ci_variables(ci).map(|v| (v.checkout, v.trigger));
        assert_eq!(names(Ci::GitHub), Some(("GITHUB_WORKSPACE", "GITHUB_SHA")));
        assert_eq!(names(Ci::GitLab), Some(("CI_PROJECT_DIR", "CI_COMMIT_SHA")));
        assert_eq!(
            names(Ci::Azure),
            Some(("BUILD_SOURCESDIRECTORY", "BUILD_SOURCEVERSION"))
        );
        // Outside CI there is no variable, not an empty name.
        assert_eq!(names(Ci::Local), None);
    }

    #[test]
    fn a_gitlab_push_promotes_only_on_the_default_branch() {
        let on = |pairs: &[(&str, &str)]| default_branch_push(Ci::GitLab, &lookup(pairs));
        let default = ("CI_DEFAULT_BRANCH", "main");
        assert_eq!(on(&[("CI_COMMIT_BRANCH", "main"), default]), Some(true));
        assert_eq!(on(&[("CI_COMMIT_BRANCH", "dev"), default]), Some(false));
        // A tag pipeline has no CI_COMMIT_BRANCH.
        assert_eq!(on(&[("CI_COMMIT_TAG", "v1"), default]), Some(false));
        assert_eq!(on(&[("CI_COMMIT_BRANCH", "main")]), None);
        assert_eq!(on(&[default]), None);
        let over = [
            ("CI_COMMIT_BRANCH", "dev"),
            default,
            (DEFAULT_BRANCH_ENV, "dev"),
        ];
        assert_eq!(on(&over), Some(true));
    }

    #[test]
    fn an_azure_push_needs_the_default_branch_variable() {
        let on = |pairs: &[(&str, &str)]| default_branch_push(Ci::Azure, &lookup(pairs));
        let branch = ("BUILD_SOURCEBRANCH", "refs/heads/main");
        assert_eq!(on(&[branch]), None);
        assert_eq!(on(&[branch, (DEFAULT_BRANCH_ENV, "main")]), Some(true));
        assert_eq!(
            on(&[
                ("BUILD_SOURCEBRANCH", "refs/heads/feature/x"),
                (DEFAULT_BRANCH_ENV, "main")
            ]),
            Some(false)
        );
        assert_eq!(
            on(&[
                ("BUILD_SOURCEBRANCH", "refs/tags/v1"),
                (DEFAULT_BRANCH_ENV, "main")
            ]),
            Some(false)
        );
        assert_eq!(default_branch_push(Ci::Local, &lookup(&[])), None);
    }

    #[test]
    fn rule_paths_split_by_depth() {
        let changed = strings(&[
            "objects/rules/a.yaml",
            "objects/rules/b.yml",
            "objects/rules/sub/c.yaml",
            "objects/rules/a.txt",
            "xobjects/rules/d.yaml",
            "objects/rulesx/d.yaml",
            // Another workspace of the repository.
            "ws/objects/rules/e.yaml",
            "objects/threats/t.yaml",
            "objects/rules/é.yaml",
        ]);
        let folder = CheckoutFolder("objects/rules".to_owned());
        let (top, nested) = split_rule_paths(&changed, &folder);
        assert_eq!(
            top,
            [
                "objects/rules/a.yaml",
                "objects/rules/b.yml",
                "objects/rules/é.yaml"
            ]
        );
        assert_eq!(nested, ["objects/rules/sub/c.yaml"]);
    }

    /// The branch a pull or merge request targets, as each CI names it;
    /// Azure's full ref loses `refs/heads/`, and its short name stands in.
    #[test]
    fn a_requests_target_branch_comes_from_its_ci() {
        let env = |pairs: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                pairs
                    .iter()
                    .find(|(key, _)| *key == name)
                    .map(|(_, v)| (*v).to_owned())
            }
        };
        let target =
            |pairs: &'static [(&'static str, &'static str)]| request_target_branch(&env(pairs));
        assert_eq!(
            target(&[("GITHUB_ACTIONS", "true"), ("GITHUB_BASE_REF", "main")]),
            Some("main".to_owned())
        );
        assert_eq!(
            target(&[
                ("CI", "true"),
                ("CI_MERGE_REQUEST_TARGET_BRANCH_NAME", "develop"),
            ]),
            Some("develop".to_owned())
        );
        assert_eq!(
            target(&[
                ("TF_BUILD", "True"),
                ("SYSTEM_PULLREQUEST_TARGETBRANCH", "refs/heads/release/1"),
                ("SYSTEM_PULLREQUEST_TARGETBRANCHNAME", "other"),
            ]),
            Some("release/1".to_owned())
        );
        assert_eq!(
            target(&[
                ("TF_BUILD", "True"),
                ("SYSTEM_PULLREQUEST_TARGETBRANCHNAME", "trunk"),
            ]),
            Some("trunk".to_owned())
        );
        assert_eq!(target(&[("GITHUB_ACTIONS", "true")]), None);
        assert_eq!(target(&[("GITHUB_BASE_REF", "main")]), None);
    }

    #[test]
    fn the_ci_platform_and_source_come_from_the_environment() {
        let env = |pairs: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                pairs
                    .iter()
                    .find(|(key, _)| *key == name)
                    .map(|(_, v)| (*v).to_owned())
            }
        };
        let github_pr = env(&[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ]);
        assert_eq!(ci(&github_pr), Ci::GitHub);
        assert_eq!(diff_source(&github_pr), DiffSource::ChangeRequest);
        let gitlab_push = env(&[("CI", "true")]);
        assert_eq!(diff_source(&gitlab_push), DiffSource::Push);
        let azure = env(&[("TF_BUILD", "True"), ("GITHUB_ACTIONS", "true")]);
        assert_eq!(ci(&azure), Ci::Azure);
        let local = env(&[]);
        assert_eq!(diff_source(&local), DiffSource::LastCommit);
    }

    #[test]
    fn a_missing_checkout_says_what_to_do() {
        assert_eq!(
            GitError::MissingCheckout(PathBuf::from("/w")).message(),
            "deploy reads the rule files the last commit, push or pull request changed, which \
             needs a git checkout; no .git was found from /w. Run inside the repository, or pass \
             --all to read every rule file."
        );
    }

    #[test]
    fn a_missing_checkout_names_the_path_without_a_verbatim_prefix() {
        let dir = tempfile::tempdir().unwrap();
        // `\\?\C:\...` on Windows, as `std::fs::canonicalize` answers there.
        let verbatim = std::fs::canonicalize(dir.path()).unwrap();
        let message = GitError::MissingCheckout(verbatim).message();
        assert!(!message.contains(r"\\?\"), "{message}");
        let plain = dunce::canonicalize(dir.path()).unwrap();
        assert!(
            message.contains(&format!("no .git was found from {}.", plain.display())),
            "{message}"
        );
    }

    #[test]
    fn deployment_state_hidden_by_an_ignore_file_is_named_with_its_line() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        // No checkout: the workspace's own `.gitignore` files are read.
        assert_eq!(state_ignore(root, &no_env), None);
        std::fs::write(root.join(".gitignore"), "target/\n.opentide/states/\n").unwrap();
        let rule = state_ignore(root, &no_env).unwrap();
        assert_eq!(rule.pattern, ".opentide/states/");
        assert_eq!(rule.source.as_deref(), Some(".gitignore"));
        assert_eq!(rule.line, Some(2));
        assert_eq!(rule.describe(), ".gitignore:2: .opentide/states/");
        // A negation for the shards keeps them.
        std::fs::write(
            root.join(".gitignore"),
            ".opentide/states/*\n!.opentide/states/deployment/\n!.opentide/states/sysdig-falco/\n\
             !.opentide/states/splunk-macros/\n",
        )
        .unwrap();
        assert_eq!(state_ignore(root, &no_env), None);
        // The Falco definitions' state is probed too: hiding it alone counts.
        std::fs::write(root.join(".gitignore"), ".opentide/states/sysdig-falco/\n").unwrap();
        let rule = state_ignore(root, &no_env).unwrap();
        assert_eq!(rule.pattern, ".opentide/states/sysdig-falco/");
        // And the Splunk macros' state: hiding the folder, or its files, alone counts.
        std::fs::write(root.join(".gitignore"), ".opentide/states/splunk-macros/\n").unwrap();
        let rule = state_ignore(root, &no_env).unwrap();
        assert_eq!(rule.pattern, ".opentide/states/splunk-macros/");
        std::fs::write(
            root.join(".gitignore"),
            ".opentide/states/splunk-macros/*.json\n",
        )
        .unwrap();
        let rule = state_ignore(root, &no_env).unwrap();
        assert_eq!(rule.pattern, ".opentide/states/splunk-macros/*.json");
        // Leaving the shards and the Falco state visible does not hide it.
        std::fs::write(
            root.join(".gitignore"),
            ".opentide/states/*\n!.opentide/states/deployment/\n!.opentide/states/sysdig-falco/\n",
        )
        .unwrap();
        assert_eq!(
            state_ignore(root, &no_env).map(|rule| rule.pattern),
            Some(".opentide/states/*".to_owned())
        );
        // The shards themselves.
        std::fs::write(root.join(".gitignore"), "*.json\n").unwrap();
        let rule = state_ignore(root, &no_env).unwrap();
        assert_eq!(rule.pattern, "*.json");
        // In a checkout, `info/exclude` counts too.
        std::fs::write(root.join(".gitignore"), "").unwrap();
        std::fs::create_dir_all(root.join(".git/info")).unwrap();
        std::fs::write(root.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
        std::fs::create_dir_all(root.join(".git/objects")).unwrap();
        std::fs::create_dir_all(root.join(".git/refs/heads")).unwrap();
        std::fs::write(root.join(".git/info/exclude"), ".opentide/\n").unwrap();
        let rule = state_ignore(root, &no_env).unwrap();
        assert_eq!(rule.pattern, ".opentide/");
        assert_eq!(rule.source.as_deref(), Some(".git/info/exclude"));
        assert_eq!(
            IgnoreRule {
                pattern: "x/".into(),
                source: None,
                line: None
            }
            .describe(),
            "x/"
        );
    }

    #[test]
    fn rule_paths_with_multi_byte_folders() {
        // #1946: the folder is split off, never sliced by byte.
        let changed = vec![
            "é/objects/rules/😀.yaml".to_owned(),
            "é/objects/rules/é/x.yml".to_owned(),
            "é/objects/rulesé/x.yaml".to_owned(),
            "😀/objects/rules/é.yaml".to_owned(),
        ];
        let folder = CheckoutFolder("é/objects/rules".to_owned());
        let (top, nested) = split_rule_paths(&changed, &folder);
        assert_eq!(top, ["é/objects/rules/😀.yaml"]);
        assert_eq!(nested, ["é/objects/rules/é/x.yml"]);
    }

    #[test]
    fn a_folder_is_placed_by_its_whole_path_in_the_checkout_the_diff_reads() {
        let dir = tempfile::tempdir().unwrap();
        let repo = |name: &str| {
            let top = dir.path().join(name);
            for folder in ["objects", "refs"] {
                std::fs::create_dir_all(top.join(".git").join(folder)).unwrap();
            }
            std::fs::write(top.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
            std::fs::create_dir_all(top.join("a/objects")).unwrap();
            top
        };
        let (one, two) = (repo("one"), repo("two"));
        let place = |workspace: &Path, cwd: &Path, env: &[(&str, &str)]| {
            // The rules folder itself need not be there: its last rule is gone.
            let rules = workspace.join("objects/rules");
            folder_in_checkout(workspace, cwd, &lookup(env), &rules, "objects/rules").0
        };
        assert_eq!(place(&one, &one, &[]), "objects/rules");
        assert_eq!(place(&one.join("a"), &one, &[]), "a/objects/rules");
        // In CI, the variable's checkout, else the working directory's.
        let ci = ("GITHUB_ACTIONS", "true");
        let named = ("GITHUB_WORKSPACE", one.to_str().unwrap());
        assert_eq!(place(&one.join("a"), &two, &[ci, named]), "a/objects/rules");
        assert_eq!(place(&one.join("a"), &one, &[ci]), "a/objects/rules");
        // A second checkout, beside the first or in a folder of it.
        assert_eq!(place(&two.join("a"), &one, &[ci, named]), "a/objects/rules");
        let nested = repo("one/second");
        assert_eq!(place(&nested, &one, &[ci, named]), "objects/rules");
        assert_eq!(
            place(&nested.join("a"), &one, &[ci, named]),
            "a/objects/rules"
        );
        // A rules folder outside the workspace's checkout, in the diff's.
        let shared = one.join("objects/rules");
        let env = [ci, named];
        let outside = folder_in_checkout(&nested, &one, &lookup(&env), &shared, "../objects/rules");
        assert_eq!(outside.0, "objects/rules");
        // A hook's `GIT_DIR` does not make the workspace the top level.
        let git_dir = one.join(".git");
        let hook = ("GIT_DIR", git_dir.to_str().unwrap());
        assert_eq!(place(&one.join("a"), &one, &[hook]), "a/objects/rules");
        // `GIT_WORK_TREE` says where it is, and another repository's
        // `GIT_DIR` reads the workspace as its top level.
        let tree = one.join("a");
        let named_tree = ("GIT_WORK_TREE", tree.to_str().unwrap());
        assert_eq!(place(&tree, &one, &[hook, named_tree]), "objects/rules");
        assert_eq!(place(&two.join("a"), &two, &[hook]), "objects/rules");
        // A workspace in no checkout is read as the top level's.
        let bare = dir.path().join("bare");
        assert_eq!(place(&bare, &one, &[ci, named]), "objects/rules");
        // A rules folder that is the top level holds every path.
        let top = folder_in_checkout(&one, &one, &lookup(&[]), &one, "");
        assert_eq!(top.below("a.yaml"), Some("a.yaml"));
    }

    /// `git <args>` in `dir`, on commits dated `date`, reading no configuration
    /// of the machine; its output.
    fn git(dir: &Path, date: &str, args: &[&str]) -> String {
        let output = std::process::Command::new("git")
            .args([
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@example.com",
                "-c",
                "commit.gpgsign=false",
                "-c",
                "protocol.file.allow=always",
            ])
            .args(args)
            .current_dir(dir)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_AUTHOR_DATE", date)
            .env("GIT_COMMITTER_DATE", date)
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .env_remove("GIT_COMMON_DIR")
            .env_remove("GIT_OBJECT_DIRECTORY")
            .output()
            .expect("git runs");
        assert!(output.status.success(), "{args:?}: {output:?}");
        String::from_utf8(output.stdout).unwrap().trim().to_owned()
    }

    const DATE: &str = "2024-03-05T12:00:00+00:00";

    /// A repository on `main` at `dir` whose one commit holds `files`.
    fn committed(dir: &Path, date: &str, files: &[&str]) {
        git_init(dir, &["--initial-branch=main"]);
        for file in files {
            let path = dir.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, "name: a\n").unwrap();
        }
        git(dir, date, &["add", "-A"]);
        git(dir, date, &["commit", "-q", "--allow-empty", "-m", "one"]);
    }

    fn canonical_temp() -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let root = dunce::canonicalize(dir.path()).unwrap();
        (dir, root)
    }

    #[test]
    fn the_head_date_is_the_commits_and_the_epoch_is_none() {
        let (_dir, root) = canonical_temp();
        let dated = root.join("dated");
        committed(&dated, DATE, &[]);
        let day = jiff::civil::date(2024, 3, 5);
        assert_eq!(head_date(&dated, &|_| None), Some(day));
        let base = base_revision(&dated, &|_| None).unwrap();
        assert_eq!(base.head_date(), day);

        let epoch = root.join("epoch");
        committed(&epoch, "@0 +0000", &[]);
        assert_eq!(head_date(&epoch, &|_| None), None);
    }

    #[test]
    #[expect(
        clippy::disallowed_methods,
        reason = "`lifetime_base` reads the process's environment"
    )]
    fn the_lifetime_base_is_read_under_the_processs_environment() {
        let env = |name: &str| std::env::var(name).ok();
        // A hook's `GIT_DIR` would name another repository.
        if env("GIT_DIR").is_some() {
            return;
        }
        let (_dir, root) = canonical_temp();
        committed(&root, DATE, &[]);
        // Under CI the default branch is the one its variables name.
        if let Some(branch) = default_branch(ci(&env), &env).filter(|name| name != "main") {
            git(&root, DATE, &["branch", &branch]);
        }
        let base = lifetime_base(&root).expect("a base");
        assert_eq!(base.head_date(), jiff::civil::date(2024, 3, 5));
    }

    #[test]
    fn each_workspace_keeps_its_own_base_one_per_workspace() {
        let (_dir, root) = canonical_temp();
        let (one, two) = (root.join("one"), root.join("two"));
        committed(&one, DATE, &[]);
        committed(&two, DATE, &[]);
        let env = |_: &str| None;
        base_revision(&one, &env).unwrap();
        base_revision(&two, &env).unwrap();
        git(&one, DATE, &["commit", "-q", "--allow-empty", "-m", "two"]);
        base_revision(&one, &env).unwrap();
        let kept = |repo: &Path| {
            let git_dir = repo.join(".git");
            let bases = BASES.lock().unwrap();
            bases
                .iter()
                .filter(|base| base.key.git_dir == git_dir)
                .count()
        };
        assert_eq!((kept(&one), kept(&two)), (1, 1));
    }

    #[test]
    fn a_thread_opens_a_repository_once_and_another_one_anew() {
        let (_dir, root) = canonical_temp();
        let (one, two) = (root.join("one"), root.join("two"));
        committed(&one, DATE, &[]);
        committed(&two, DATE, &[]);
        let first = opened(&one, &one.join(".git")).unwrap();
        let again = opened(&one, &one.join(".git")).unwrap();
        assert!(Rc::ptr_eq(&first, &again));
        let other = opened(&two, &two.join(".git")).unwrap();
        assert_eq!(other.git_dir, two.join(".git"));
    }

    #[test]
    fn only_a_uuid_in_its_hyphenated_form_is_read() {
        let text = "a 11111111-2222-4333-8444-55555555555A \
                    111111112222433384445555555555555 11111111222243338444555555555555 \
                    deadbeef-deadbeef-deadbeef-deadbeef-";
        assert_eq!(
            uuids(text),
            BTreeSet::from(["11111111-2222-4333-8444-55555555555a".to_owned()])
        );
    }

    #[test]
    fn a_pull_request_merged_only_where_its_event_says_so() {
        let (_dir, root) = canonical_temp();
        let merged = |event: &str, number: u64| {
            let path = root.join("event.json");
            std::fs::write(&path, event).unwrap();
            let variables = [("GITHUB_EVENT_PATH", path.to_str().unwrap())];
            let env = lookup(&variables);
            github_pull_request_merged(&env, number)
        };
        let event = r#"{"pull_request":{"number":7,"merged":true}}"#;
        assert!(merged(event, 7));
        assert!(!merged(event, 8));
        assert!(!merged(
            r#"{"pull_request":{"number":7,"merged":false}}"#,
            7
        ));
    }

    #[test]
    fn the_head_is_the_default_tip_until_it_moves() {
        let (_dir, root) = canonical_temp();
        committed(&root, DATE, &[]);
        git(
            &root,
            DATE,
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        git(
            &root,
            DATE,
            &[
                "symbolic-ref",
                "refs/remotes/origin/HEAD",
                "refs/remotes/origin/main",
            ],
        );
        assert_eq!(head_is_default_tip(&root, &|_| None), Ok(()));
        git(&root, DATE, &["commit", "-q", "--allow-empty", "-m", "two"]);
        let why = head_is_default_tip(&root, &|_| None).unwrap_err();
        assert!(why.starts_with("HEAD is "), "{why}");
    }

    /// The variables name the repository of the start only: a folder in
    /// another one is read from that one.
    #[test]
    fn files_left_out_are_read_from_each_folders_own_repository() {
        let (_dir, root) = canonical_temp();
        let (one, two) = (root.join("one"), root.join("two"));
        committed(&one, DATE, &["rules/a.yaml"]);
        committed(&two, DATE, &["rules/b.yaml"]);
        std::fs::remove_file(one.join("rules/a.yaml")).unwrap();
        std::fs::remove_file(two.join("rules/b.yaml")).unwrap();
        let git_dir = one.join(".git").into_os_string().into_string().unwrap();
        let work_tree = one.clone().into_os_string().into_string().unwrap();
        let variables = [("GIT_DIR", &*git_dir), ("GIT_WORK_TREE", &*work_tree)];
        let env = lookup(&variables);
        let folders = [one.join("rules"), two.join("rules")];
        let found = left_out_files(&one, &env, &folders, &|_| true).unwrap();
        let paths: Vec<PathBuf> = found.into_iter().map(|file| file.path).collect();
        assert_eq!(paths, [one.join("rules/a.yaml"), two.join("rules/b.yaml")]);
    }

    #[test]
    fn a_submodule_beside_the_folders_is_not_left_out_of_them() {
        let (_dir, root) = canonical_temp();
        committed(&root, DATE, &["rules/a.yaml"]);
        let head = git(&root, DATE, &["rev-parse", "HEAD"]);
        let link = format!("160000,{head},vendor/lib");
        git(
            &root,
            DATE,
            &["update-index", "--add", "--cacheinfo", &link],
        );
        git(&root, DATE, &["commit", "-q", "-m", "submodule"]);
        let folders = [root.join("rules")];
        let found = left_out_files(&root, &|_| None, &folders, &|_| true).unwrap();
        assert_eq!(found, []);
    }

    #[test]
    fn exclusion_records_hidden_by_an_ignore_file_are_named() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join(".gitignore"),
            ".opentide/states/exclusions/\n",
        )
        .unwrap();
        let rule = exclusions_ignore(dir.path(), &no_env).unwrap();
        assert_eq!(
            rule.describe(),
            ".gitignore:1: .opentide/states/exclusions/"
        );
    }
}
