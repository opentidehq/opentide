//! The git baseline on repositories the `git` program builds: each CI diff
//! source, and the failures a run reports.
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "test helpers: git builds every repository here"
)]

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use opentide_compile::git::{self, DiffSource, GitError};

fn git_cmd(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        // No automatic maintenance or gc: either works in `.git` in the
        // background after a commit, while the test reads the repository (#934).
        .env("GIT_CONFIG_COUNT", "2")
        .env("GIT_CONFIG_KEY_0", "maintenance.auto")
        .env("GIT_CONFIG_VALUE_0", "false")
        .env("GIT_CONFIG_KEY_1", "gc.auto")
        .env("GIT_CONFIG_VALUE_1", "0")
        .env("HOME", dir)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.invalid")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.invalid")
        .output()
        .expect("git runs");
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

fn write(dir: &Path, path: &str, text: &str) {
    let path = dir.join(path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn commit(dir: &Path, message: &str) -> String {
    git_cmd(dir, &["add", "-A"]);
    git_cmd(dir, &["commit", "-q", "-m", message]);
    git_cmd(dir, &["rev-parse", "HEAD"])
}

/// main: a (first), b (edits r1); feature from a: c (adds r2); merge of
/// feature into main (m).
struct History {
    _dir: tempfile::TempDir,
    root: PathBuf,
    a: String,
    b: String,
    c: String,
    m: String,
}

fn history() -> History {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/r1.yaml", "a: 1\n");
    let a = commit(&root, "a");
    git_cmd(&root, &["checkout", "-q", "-b", "feature"]);
    write(&root, "objects/rules/r2.yaml", "b: 1\n");
    let c = commit(&root, "c");
    git_cmd(&root, &["checkout", "-q", "main"]);
    write(&root, "objects/rules/r1.yaml", "a: 2\n");
    let b = commit(&root, "b");
    git_cmd(&root, &["merge", "-q", "--no-ff", "-m", "m", "feature"]);
    let m = git_cmd(&root, &["rev-parse", "HEAD"]);
    History {
        _dir: dir,
        root,
        a,
        b,
        c,
        m,
    }
}

fn changed(root: &Path, pairs: &[(&str, &str)]) -> Result<Vec<String>, GitError> {
    let map: HashMap<String, String> = pairs
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect();
    let env = move |name: &str| map.get(name).cloned();
    let source = git::diff_source(&env);
    git::changed_paths(root, root, &env, source)
}

#[test]
fn outside_ci_the_last_commit_is_read() {
    let h = history();
    // HEAD is the merge: its first parent is b, so the feature's file changed.
    assert_eq!(changed(&h.root, &[]).unwrap(), ["objects/rules/r2.yaml"]);
}

#[test]
fn a_github_push_reads_from_the_events_before() {
    let h = history();
    let event = h.root.join("event.json");
    std::fs::write(&event, format!("{{\"before\": \"{}\"}}", h.a)).unwrap();
    let event = event.to_string_lossy().into_owned();
    let got = changed(
        &h.root,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_SHA", &h.m),
            ("GITHUB_EVENT_PATH", &event),
        ],
    )
    .unwrap();
    assert_eq!(got, ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]);
    // Without a usable before, HEAD's first parent.
    let got = changed(&h.root, &[("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", &h.m)]).unwrap();
    assert_eq!(got, ["objects/rules/r2.yaml"]);
    let missing = changed(&h.root, &[("GITHUB_ACTIONS", "true")]).unwrap_err();
    assert_eq!(
        missing,
        GitError::Failed("GITHUB_SHA is required to compute the changed rules".into())
    );
}

#[test]
fn a_github_pull_request_diffs_its_merge_commit_from_the_first_parent() {
    let h = history();
    let base = [
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_HEAD_REF", "feature"),
        ("GITHUB_BASE_REF", "main"),
    ];
    let mut pairs = base.to_vec();
    pairs.push(("GITHUB_SHA", &h.m));
    assert_eq!(changed(&h.root, &pairs).unwrap(), ["objects/rules/r2.yaml"]);
    // Not a merge commit: the request's branches, as origin holds them.
    git_cmd(&h.root, &["update-ref", "refs/remotes/origin/main", &h.b]);
    git_cmd(
        &h.root,
        &["update-ref", "refs/remotes/origin/feature", &h.c],
    );
    let mut pairs = base.to_vec();
    pairs.push(("GITHUB_SHA", &h.c));
    assert_eq!(changed(&h.root, &pairs).unwrap(), ["objects/rules/r2.yaml"]);
    let refused = changed(
        &h.root,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    )
    .unwrap_err();
    assert!(
        matches!(refused, GitError::Failed(message) if message.starts_with("Expected to find GITHUB_HEAD_REF"))
    );
}

#[test]
fn a_pull_request_target_run_reads_the_events_commits() {
    let h = history();
    let event = h.root.join("event.json");
    std::fs::write(
        &event,
        format!(
            "{{\"pull_request\": {{\"base\": {{\"sha\": \"{}\"}}, \"head\": {{\"sha\": \"{}\"}}}}}}",
            h.b, h.c
        ),
    )
    .unwrap();
    let event = event.to_string_lossy().into_owned();
    let got = changed(
        &h.root,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request_target"),
            ("GITHUB_HEAD_REF", "feature"),
            ("GITHUB_BASE_REF", "main"),
            ("GITHUB_SHA", &h.b),
            ("GITHUB_EVENT_PATH", &event),
        ],
    )
    .unwrap();
    assert_eq!(got, ["objects/rules/r2.yaml"]);
}

#[test]
fn gitlab_reads_the_before_sha_and_the_merged_result() {
    let h = history();
    let push = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_COMMIT_SHA", &h.m),
            ("CI_COMMIT_BEFORE_SHA", &h.a),
        ],
    )
    .unwrap();
    assert_eq!(push, ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]);
    let first = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_COMMIT_SHA", &h.m),
            (
                "CI_COMMIT_BEFORE_SHA",
                "0000000000000000000000000000000000000000",
            ),
        ],
    )
    .unwrap();
    // An all-zero before: the push created the branch, so every file is new (#1683).
    assert_eq!(first, ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]);
    let merged = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_PIPELINE_SOURCE", "merge_request_event"),
            ("CI_MERGE_REQUEST_EVENT_TYPE", "merged_result"),
            ("CI_MERGE_REQUEST_SOURCE_BRANCH_SHA", &h.c),
            ("CI_MERGE_REQUEST_DIFF_BASE_SHA", &h.a),
            ("CI_COMMIT_SHA", &h.m),
        ],
    )
    .unwrap();
    assert_eq!(merged, ["objects/rules/r2.yaml"]);
    let detached = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_PIPELINE_SOURCE", "merge_request_event"),
            ("CI_MERGE_REQUEST_DIFF_BASE_SHA", &h.a),
            ("CI_COMMIT_SHA", &h.c),
        ],
    )
    .unwrap();
    assert_eq!(detached, ["objects/rules/r2.yaml"]);
}

#[test]
fn azure_reads_the_first_parent_and_the_pull_requests_merge() {
    let h = history();
    let push = changed(
        &h.root,
        &[("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", &h.m)],
    )
    .unwrap();
    assert_eq!(push, ["objects/rules/r2.yaml"]);
    let request = changed(
        &h.root,
        &[
            ("TF_BUILD", "True"),
            ("BUILD_REASON", "PullRequest"),
            ("SYSTEM_PULLREQUEST_SOURCEBRANCH", "refs/heads/feature"),
            ("SYSTEM_PULLREQUEST_TARGETBRANCHNAME", "main"),
            ("SYSTEM_PULLREQUEST_SOURCECOMMITID", &h.c),
            ("BUILD_SOURCEVERSION", &h.m),
        ],
    )
    .unwrap();
    assert_eq!(request, ["objects/rules/r2.yaml"]);
    let unknown = changed(
        &h.root,
        &[
            ("TF_BUILD", "True"),
            ("BUILD_REASON", "PullRequest"),
            ("SYSTEM_PULLREQUEST_SOURCEBRANCH", "gone"),
            ("SYSTEM_PULLREQUEST_TARGETBRANCHNAME", "main"),
            ("BUILD_SOURCEVERSION", &h.c),
        ],
    )
    .unwrap_err();
    assert_eq!(
        unknown,
        GitError::Failed("Could not find git ref origin/main".into())
    );
}

#[test]
fn a_merge_whose_second_parent_is_not_the_requests_head_reads_the_origin_branches() {
    let h = history();
    // origin's branches put the request at b on top of a: the diff a..b
    // edits r1, where the merge's first parent (b) would give r2.
    git_cmd(&h.root, &["update-ref", "refs/remotes/origin/main", &h.a]);
    git_cmd(
        &h.root,
        &["update-ref", "refs/remotes/origin/feature", &h.b],
    );
    let azure = changed(
        &h.root,
        &[
            ("TF_BUILD", "True"),
            ("BUILD_REASON", "PullRequest"),
            ("SYSTEM_PULLREQUEST_SOURCEBRANCH", "refs/heads/feature"),
            ("SYSTEM_PULLREQUEST_TARGETBRANCHNAME", "main"),
            ("SYSTEM_PULLREQUEST_SOURCECOMMITID", &h.b),
            ("BUILD_SOURCEVERSION", &h.m),
        ],
    )
    .unwrap();
    assert_eq!(azure, ["objects/rules/r1.yaml"]);
    // GitLab: the source head is read instead, from the diff base.
    let gitlab = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_PIPELINE_SOURCE", "merge_request_event"),
            ("CI_MERGE_REQUEST_EVENT_TYPE", "merged_result"),
            ("CI_MERGE_REQUEST_SOURCE_BRANCH_SHA", &h.b),
            ("CI_MERGE_REQUEST_DIFF_BASE_SHA", &h.a),
            ("CI_COMMIT_SHA", &h.m),
        ],
    )
    .unwrap();
    assert_eq!(gitlab, ["objects/rules/r1.yaml"]);
}

#[test]
fn a_shallow_clone_names_the_parent_it_does_not_hold() {
    let h = history();
    let dir = tempfile::tempdir().unwrap();
    let shallow = dunce::canonicalize(dir.path()).unwrap().join("shallow");
    let path = h.root.to_string_lossy().replace('\\', "/");
    let url = format!("file:///{}", path.trim_start_matches('/'));
    git_cmd(
        dir.path(),
        &[
            "clone",
            "-q",
            "--depth",
            "1",
            &url,
            &shallow.to_string_lossy(),
        ],
    );
    // HEAD is the merge; its first parent, b, is not in the clone, and the
    // error says why and what to fetch.
    let hint = "the checkout is shallow, so it does not hold the commits the diff needs. \
                Check out the full history (`fetch-depth: 0` in GitHub Actions, \
                `GIT_DEPTH: \"0\"` on GitLab, `fetchDepth: 0` on Azure Pipelines)";
    assert_eq!(
        changed(&shallow, &[]).unwrap_err(),
        GitError::Failed(format!("Could not find git commit {}: {hint}", h.b))
    );
    // So does a CI push read from a depth-1 checkout: its event names a
    // `before` the clone does not hold (a push of several commits), and the
    // fallback to the pushed commit's parent finds none either.
    let events = tempfile::tempdir().unwrap();
    let event = events.path().join("event.json");
    std::fs::write(&event, format!("{{\"before\": \"{}\"}}", h.a)).unwrap();
    let event = event.to_string_lossy().into_owned();
    let pushed = changed(
        &shallow,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_SHA", &h.m),
            ("GITHUB_EVENT_PATH", &event),
        ],
    )
    .unwrap_err();
    assert_eq!(
        pushed,
        GitError::Failed(format!("Could not find git commit {}: {hint}", h.b))
    );
}

#[test]
fn a_ci_run_without_a_checkout_names_where_it_looked() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let error = changed(&root, &[("CI", "true")]).unwrap_err();
    assert_eq!(error, GitError::MissingCheckout(root.clone()));
    let env = |_: &str| None::<String>;
    assert!(git::no_commits_warning(&root, &env, "x").is_none());
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    assert_eq!(
        git::no_commits_warning(&root, &env, "commit them").as_deref(),
        Some(
            "HEAD names no commit yet (a new repository or an orphan branch), so no file has changed: commit them"
        )
    );
    assert_eq!(
        git::changed_paths(&root, &root, &env, DiffSource::ChangeRequest).unwrap_err(),
        GitError::Failed("A pull or merge request diff needs a CI run".into())
    );
}

#[test]
fn a_linked_worktree_reads_the_common_repository() {
    let h = history();
    let linked = h.root.join("linked");
    git_cmd(
        &h.root,
        &[
            "worktree",
            "add",
            "-q",
            "--detach",
            linked.to_str().unwrap(),
            &h.m,
        ],
    );
    let env = |_: &str| None::<String>;
    let got = git::changed_paths(&linked, &linked, &env, DiffSource::LastCommit).unwrap();
    assert_eq!(got, ["objects/rules/r2.yaml"]);
}

#[test]
fn the_dry_run_reads_the_changed_rules_from_the_rules_folder() {
    let h = history();
    let env = |_: &str| None::<String>;
    let rules = h.root.join("objects/rules");
    let (scope, warning) =
        opentide_compile::dry_run::git_scope(&h.root, &h.root, &env, &rules, "objects/rules")
            .unwrap();
    assert_eq!(scope.files, [rules.join("r2.yaml")]);
    assert!(scope.nested.is_empty());
    assert_eq!(warning, None);
    // A repository without a commit has changed nothing, and says why.
    let empty = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(empty.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    let (scope, warning) = opentide_compile::dry_run::git_scope(
        &root,
        &root,
        &env,
        &root.join("objects/rules"),
        "objects/rules",
    )
    .unwrap();
    assert!(scope.files.is_empty());
    assert!(
        warning.is_some_and(|warning| warning.starts_with("HEAD names no commit yet")
            && warning.ends_with("commit the rules, or pass --all to read every rule file"))
    );
    // Outside a checkout, the error says what to do.
    let bare = tempfile::tempdir().unwrap();
    assert!(
        opentide_compile::dry_run::git_scope(bare.path(), bare.path(), &env, bare.path(), "x")
            .is_err()
    );
}

#[test]
fn revisions_are_read_as_git_rev_parse_reads_them() {
    let h = history();
    // A short id, and a parent step from HEAD (the merge's second parent, c).
    let short = &h.a[..12];
    let got = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_COMMIT_BEFORE_SHA", short),
            ("CI_COMMIT_SHA", "HEAD^2"),
        ],
    );
    assert_eq!(got.unwrap(), ["objects/rules/r2.yaml"]);
    // An annotated tag is peeled to its commit; a branch is a partial name.
    git_cmd(&h.root, &["tag", "-a", "-m", "first", "v1", &h.a]);
    let got = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_COMMIT_BEFORE_SHA", "v1"),
            ("CI_COMMIT_SHA", "feature"),
        ],
    );
    assert_eq!(got.unwrap(), ["objects/rules/r2.yaml"]);
    // HEAD~1 is the merge's first parent, b.
    let got = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_COMMIT_BEFORE_SHA", "HEAD~1"),
            ("CI_COMMIT_SHA", &h.m),
        ],
    );
    assert_eq!(got.unwrap(), ["objects/rules/r2.yaml"]);
    // A reflog entry names no commit a run diffs: as a before the checkout
    // does not hold (#1683), the run reads the last commit, from HEAD's
    // first parent (b), and the dry run warns.
    let got = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_COMMIT_BEFORE_SHA", "HEAD@{1}"),
            ("CI_COMMIT_SHA", &h.m),
        ],
    );
    assert_eq!(got.unwrap(), ["objects/rules/r2.yaml"]);
    // An unknown tip is named.
    let got = changed(
        &h.root,
        &[
            ("CI", "true"),
            ("CI_COMMIT_BEFORE_SHA", &h.b),
            ("CI_COMMIT_SHA", "no-such-branch"),
        ],
    );
    assert_eq!(
        got,
        Err(GitError::Failed(
            "Could not find git commit no-such-branch".into()
        ))
    );
}

#[test]
fn the_checkout_is_found_from_a_subfolder_and_a_bare_repository_is_none() {
    let h = history();
    let below = h.root.join("objects/rules");
    let env = |_: &str| None::<String>;
    let got = git::changed_paths(&below, &below, &env, DiffSource::LastCommit).unwrap();
    assert_eq!(got, ["objects/rules/r2.yaml"]);
    assert_eq!(git::worktree(&below, &no_env), Some(h.root.clone()));
    let bare = h.root.join("bare.git");
    git_cmd(
        &h.root,
        &["clone", "-q", "--bare", ".", bare.to_str().unwrap()],
    );
    let inside = bare.join("refs");
    // The bare repository sits inside the checkout: discovery passes it by
    // and finds the checkout above.
    assert_eq!(git::worktree(&inside, &no_env), Some(h.root.clone()));
    let lone = tempfile::tempdir().unwrap();
    let lone_bare = dunce::canonicalize(lone.path()).unwrap().join("b.git");
    git_cmd(
        &h.root,
        &["clone", "-q", "--bare", ".", lone_bare.to_str().unwrap()],
    );
    assert_eq!(git::worktree(&lone_bare, &no_env), None);
    assert_eq!(
        git::changed_paths(&lone_bare, &lone_bare, &env, DiffSource::LastCommit),
        Err(GitError::MissingCheckout(lone_bare.clone()))
    );
}

/// `generate docs --changed`: the object files that differ from the default
/// branch's merge base, committed on the branch, edited, added (untracked)
/// or deleted; files of other folders and nested files are not read.
#[test]
fn docs_read_the_object_files_changed_against_the_default_branch() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/kept.yaml", "name: kept\n");
    write(&root, "objects/rules/edited.yaml", "name: edited\n");
    write(&root, "objects/rules/deleted.yaml", "name: deleted\n");
    write(&root, "objects/rules/committed.yaml", "name: committed\n");
    write(&root, "other/elsewhere.yaml", "name: elsewhere\n");
    commit(&root, "base");
    git_cmd(&root, &["checkout", "-q", "-b", "feature"]);
    write(
        &root,
        "objects/rules/committed.yaml",
        "name: committed on the branch\n",
    );
    commit(&root, "on the branch");
    write(
        &root,
        "objects/rules/edited.yaml",
        "name: edited in the work tree\n",
    );
    write(&root, "objects/rules/added.yaml", "name: added\n");
    write(&root, "objects/rules/notes.md", "not an object\n");
    write(&root, "objects/rules/sub/nested.yaml", "name: nested\n");
    write(&root, "other/elsewhere.yaml", "name: changed elsewhere\n");
    std::fs::remove_file(root.join("objects/rules/deleted.yaml")).unwrap();
    let keep = |name: &str| {
        std::path::Path::new(name)
            .extension()
            .is_some_and(|ext| ext == "yaml")
    };
    let changed =
        git::changed_in_folders(&root, &no_env, &[root.join("objects/rules")], &keep).unwrap();
    let found: Vec<(&str, Option<&[u8]>)> = changed
        .iter()
        .map(|file| (file.relative.as_str(), file.baseline.as_deref()))
        .collect();
    assert_eq!(
        found,
        [
            ("objects/rules/added.yaml", None),
            (
                "objects/rules/committed.yaml",
                Some(b"name: committed\n".as_slice())
            ),
            (
                "objects/rules/deleted.yaml",
                Some(b"name: deleted\n".as_slice())
            ),
            (
                "objects/rules/edited.yaml",
                Some(b"name: edited\n".as_slice())
            ),
        ]
    );
    assert_eq!(changed[0].absolute, root.join("objects/rules/added.yaml"));
}

/// On the default branch with nothing else to compare with, the baseline is
/// HEAD: only work not committed yet counts.
#[test]
fn docs_on_a_lone_branch_compare_with_head() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "trunk"]);
    write(&root, "rules/a.yaml", "a: 1\n");
    commit(&root, "a");
    write(&root, "rules/b.yaml", "b: 1\n");
    commit(&root, "b");
    let keep = |_: &str| true;
    assert!(
        git::changed_in_folders(&root, &no_env, &[root.join("rules")], &keep)
            .unwrap()
            .is_empty()
    );
    write(&root, "rules/b.yaml", "b: 2\n");
    let changed = git::changed_in_folders(&root, &no_env, &[root.join("rules")], &keep).unwrap();
    assert_eq!(changed.len(), 1);
    assert_eq!(changed[0].relative, "rules/b.yaml");
}

/// No commit, or no checkout: the run says what it needs.
#[test]
fn docs_changes_need_a_commit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let keep = |_: &str| true;
    let error =
        git::changed_in_folders(&root, &no_env, std::slice::from_ref(&root), &keep).unwrap_err();
    assert_eq!(error.message(), git::NO_GIT_MESSAGE);
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    let error =
        git::changed_in_folders(&root, &no_env, std::slice::from_ref(&root), &keep).unwrap_err();
    assert_eq!(error.message(), git::NO_GIT_MESSAGE);
}

/// The `origin` remote's URL picks the Markdown flavour of a local run.
#[test]
fn the_origin_url_is_read_from_the_configuration() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    assert_eq!(git::origin_url(&root, &no_env), None);
    git_cmd(
        &root,
        &[
            "remote",
            "add",
            "origin",
            "git@gitlab.example.org:team/detections.git",
        ],
    );
    std::fs::create_dir_all(root.join("nested")).unwrap();
    assert_eq!(
        git::origin_url(&root.join("nested"), &no_env).as_deref(),
        Some("git@gitlab.example.org:team/detections.git")
    );
}

/// A feature branch tracking its own remote copy still compares with the
/// default branch, not with what it already pushed.
#[test]
fn docs_on_a_pushed_feature_branch_compare_with_the_default_branch() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/a.yaml", "a: 1\n");
    commit(&root, "a");
    git_cmd(&root, &["checkout", "-q", "-b", "feature"]);
    write(&root, "rules/a.yaml", "a: 2\n");
    let head = commit(&root, "on the branch");
    git_cmd(
        &root,
        &["update-ref", "refs/remotes/origin/feature", head.as_str()],
    );
    git_cmd(&root, &["config", "branch.feature.remote", "origin"]);
    git_cmd(
        &root,
        &["config", "branch.feature.merge", "refs/heads/feature"],
    );
    let keep = |_: &str| true;
    let changed = git::changed_in_folders(&root, &no_env, &[root.join("rules")], &keep).unwrap();
    assert_eq!(changed.len(), 1, "{changed:?}");
    assert_eq!(changed[0].baseline.as_deref(), Some(b"a: 1\n".as_slice()));
}

fn yaml(name: &str) -> bool {
    Path::new(name).extension().is_some_and(|ext| ext == "yaml")
}

fn changed_names(root: &Path, folder: &str) -> Vec<String> {
    git::changed_in_folders(root, &no_env, &[root.join(folder)], &yaml)
        .unwrap()
        .into_iter()
        .map(|file| file.relative)
        .collect()
}

/// What git itself reports for `folder` against `base`: `git diff
/// --name-only` and `git ls-files --others --exclude-standard`, opentide 0.23.0's
/// two commands.
fn git_reports(root: &Path, base: &str, folder: &str) -> Vec<String> {
    let mut names: Vec<String> = git_cmd(
        root,
        &[
            "diff",
            "--name-only",
            "--diff-filter=ACMRD",
            base,
            "--",
            folder,
        ],
    )
    .lines()
    .chain(
        git_cmd(
            root,
            &[
                "ls-files",
                "--others",
                "--exclude-standard",
                "--full-name",
                "--",
                folder,
            ],
        )
        .lines(),
    )
    .filter(|line| yaml(line) && !line[folder.len() + 1..].contains('/'))
    .map(str::to_owned)
    .collect();
    names.sort();
    names.dedup();
    names
}

/// An untracked file an exclude file ignores (`.gitignore`, a nested one,
/// `.git/info/exclude`) is no change, as `git ls-files --exclude-standard`
/// skips it; a tracked file stays read even when a pattern matches it.
#[test]
fn docs_changes_skip_ignored_untracked_files() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/tracked.yaml", "name: tracked\n");
    commit(&root, "tracked");
    write(&root, ".gitignore", "*.local.yaml\ntracked.yaml\n");
    write(&root, "objects/rules/.gitignore", "scratch-*.yaml\n");
    commit(&root, "base");
    write(&root, "objects/rules/draft.local.yaml", "name: draft\n");
    write(&root, "objects/rules/scratch-1.yaml", "name: scratch\n");
    write(&root, "objects/rules/excluded.yaml", "name: excluded\n");
    write(&root, ".git/info/exclude", "excluded.yaml\n");
    write(&root, "objects/rules/new.yaml", "name: new\n");
    write(
        &root,
        "objects/rules/tracked.yaml",
        "name: tracked, edited\n",
    );
    let expected = ["objects/rules/new.yaml", "objects/rules/tracked.yaml"];
    assert_eq!(git_reports(&root, "HEAD", "objects/rules"), expected);
    assert_eq!(changed_names(&root, "objects/rules"), expected);
}

/// A checkout with `core.autocrlf` (or a `text eol=crlf` attribute) has
/// CRLF files whose stored content is the baseline's: they are not changed,
/// as `git diff` compares a file through its clean filter.
#[test]
fn docs_changes_compare_files_through_the_clean_filters() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    git_cmd(&root, &["config", "core.autocrlf", "false"]);
    write(&root, "rules/a.yaml", "name: a\nlevel: 1\n");
    write(&root, "rules/b.yaml", "name: b\n");
    write(&root, "attributed/c.yaml", "name: c\n");
    write(&root, "attributed/.gitattributes", "*.yaml text eol=crlf\n");
    commit(&root, "base");
    // What a Windows checkout with autocrlf writes.
    git_cmd(&root, &["config", "core.autocrlf", "true"]);
    write(&root, "rules/a.yaml", "name: a\r\nlevel: 1\r\n");
    write(&root, "rules/b.yaml", "name: b, edited\r\n");
    write(&root, "attributed/c.yaml", "name: c\r\n");
    assert_eq!(git_reports(&root, "HEAD", "rules"), ["rules/b.yaml"]);
    assert_eq!(changed_names(&root, "rules"), ["rules/b.yaml"]);
    assert!(git_reports(&root, "HEAD", "attributed").is_empty());
    assert!(changed_names(&root, "attributed").is_empty());
    // Without the conversion, the CRLF bytes are a change.
    git_cmd(&root, &["config", "core.autocrlf", "false"]);
    assert_eq!(
        changed_names(&root, "rules"),
        ["rules/a.yaml", "rules/b.yaml"]
    );
}

/// A file removed from the index but left on disk reads as changed (`git
/// diff` reports the baseline's as deleted), even when it is ignored.
#[test]
fn docs_changes_report_a_file_no_longer_tracked() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/a.yaml", "name: a\n");
    write(&root, "rules/b.yaml", "name: b\n");
    commit(&root, "base");
    git_cmd(&root, &["rm", "-q", "--cached", "rules/a.yaml"]);
    write(&root, ".gitignore", "a.yaml\n");
    assert_eq!(git_reports(&root, "HEAD", "rules"), ["rules/a.yaml"]);
    assert_eq!(changed_names(&root, "rules"), ["rules/a.yaml"]);
}

/// The baseline is the merge base with the default branch, not its tip: a
/// commit the default branch gained after the work branched off is no
/// change of the work.
#[test]
fn docs_compare_with_the_merge_base_of_an_advanced_default_branch() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/a.yaml", "a: 1\n");
    write(&root, "rules/b.yaml", "b: 1\n");
    let fork = commit(&root, "base");
    git_cmd(&root, &["checkout", "-q", "-b", "feature"]);
    write(&root, "rules/a.yaml", "a: 2\n");
    commit(&root, "on the branch");
    git_cmd(&root, &["checkout", "-q", "main"]);
    write(&root, "rules/b.yaml", "b: 2\n");
    write(&root, "rules/c.yaml", "c: 1\n");
    commit(&root, "on main");
    git_cmd(&root, &["checkout", "-q", "feature"]);
    let changed = git::changed_in_folders(&root, &no_env, &[root.join("rules")], &yaml).unwrap();
    let found: Vec<(&str, Option<&[u8]>)> = changed
        .iter()
        .map(|file| (file.relative.as_str(), file.baseline.as_deref()))
        .collect();
    assert_eq!(found, [("rules/a.yaml", Some(b"a: 1\n".as_slice()))]);
    assert_eq!(git_reports(&root, &fork, "rules"), ["rules/a.yaml"]);
}

/// main: base; `release` from base: r (edits a); `feature` from release: f
/// (edits b).
fn release_history() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/a.yaml", "a: 1\n");
    write(&root, "rules/b.yaml", "b: 1\n");
    commit(&root, "base");
    git_cmd(&root, &["checkout", "-q", "-b", "release"]);
    write(&root, "rules/a.yaml", "a: 2\n");
    commit(&root, "r");
    git_cmd(&root, &["checkout", "-q", "-b", "feature"]);
    write(&root, "rules/b.yaml", "b: 2\n");
    commit(&root, "f");
    (dir, root)
}

/// A branch tracking another remote branch than its own copy compares with
/// that upstream, ahead of the default branch.
#[test]
fn docs_compare_with_a_tracked_upstream_that_is_not_the_branch_itself() {
    let (_dir, root) = release_history();
    assert_eq!(
        changed_names(&root, "rules"),
        ["rules/a.yaml", "rules/b.yaml"]
    );
    let release = git_cmd(&root, &["rev-parse", "release"]);
    git_cmd(
        &root,
        &[
            "update-ref",
            "refs/remotes/origin/release",
            release.as_str(),
        ],
    );
    git_cmd(&root, &["config", "branch.feature.remote", "origin"]);
    git_cmd(
        &root,
        &["config", "branch.feature.merge", "refs/heads/release"],
    );
    assert_eq!(changed_names(&root, "rules"), ["rules/b.yaml"]);
}

/// A branch tracking a local branch (`remote = .`) compares with that
/// branch.
#[test]
fn docs_compare_with_a_tracked_local_branch() {
    let (_dir, root) = release_history();
    git_cmd(&root, &["config", "branch.feature.remote", "."]);
    git_cmd(
        &root,
        &["config", "branch.feature.merge", "refs/heads/release"],
    );
    assert_eq!(changed_names(&root, "rules"), ["rules/b.yaml"]);
}

/// `origin/HEAD` names the default branch when it has none of the usual
/// names.
#[test]
fn docs_compare_with_the_default_branch_origin_head_names() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "trunk"]);
    write(&root, "rules/a.yaml", "a: 1\n");
    let base = commit(&root, "base");
    git_cmd(&root, &["checkout", "-q", "-b", "feature"]);
    write(&root, "rules/a.yaml", "a: 2\n");
    commit(&root, "on the branch");
    git_cmd(&root, &["branch", "-q", "-D", "trunk"]);
    git_cmd(
        &root,
        &["update-ref", "refs/remotes/origin/trunk", base.as_str()],
    );
    // Without origin/HEAD nothing names the default branch: the baseline is
    // HEAD, and the committed edit is no change.
    assert!(changed_names(&root, "rules").is_empty());
    git_cmd(
        &root,
        &[
            "symbolic-ref",
            "refs/remotes/origin/HEAD",
            "refs/remotes/origin/trunk",
        ],
    );
    assert_eq!(changed_names(&root, "rules"), ["rules/a.yaml"]);
}

fn through_head(
    root: &Path,
    pairs: &[(&str, &str)],
    since: Option<&str>,
) -> Result<Vec<String>, GitError> {
    let map: HashMap<String, String> = pairs
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect();
    let env = move |name: &str| map.get(name).cloned();
    git::changed_through_head(root, root, &env, since)
}

/// `share push --changed` (#834): the push's diff up to HEAD, from the
/// trigger's first parent, GitLab's before SHA, or `--since`.
#[test]
fn the_push_is_read_up_to_head_from_its_base() {
    let h = history();
    // A deploy's write-back after the push: HEAD moves past the trigger.
    write(&h.root, "objects/rules/r3.yaml", "c: 1\n");
    commit(&h.root, "write-back");
    let github = [("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", h.m.as_str())];
    assert_eq!(
        through_head(&h.root, &github, None).unwrap(),
        ["objects/rules/r2.yaml", "objects/rules/r3.yaml"]
    );
    // The event's `before` is not read: the trigger's first parent is the base.
    let event = h.root.join("event.json");
    std::fs::write(&event, format!("{{\"before\": \"{}\"}}", h.a)).unwrap();
    let event = event.to_string_lossy().into_owned();
    let with_event = [
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_SHA", h.m.as_str()),
        ("GITHUB_EVENT_PATH", event.as_str()),
    ];
    assert_eq!(
        through_head(&h.root, &with_event, None).unwrap(),
        ["objects/rules/r2.yaml", "objects/rules/r3.yaml"]
    );
    // GitLab's before SHA, unless all zeros.
    let gitlab = [
        ("CI", "true"),
        ("CI_COMMIT_SHA", h.m.as_str()),
        ("CI_COMMIT_BEFORE_SHA", h.c.as_str()),
    ];
    assert_eq!(
        through_head(&h.root, &gitlab, None).unwrap(),
        ["objects/rules/r1.yaml", "objects/rules/r3.yaml"]
    );
    let zeros = [
        ("CI", "true"),
        ("CI_COMMIT_SHA", h.m.as_str()),
        (
            "CI_COMMIT_BEFORE_SHA",
            "0000000000000000000000000000000000000000",
        ),
    ];
    assert_eq!(
        through_head(&h.root, &zeros, None).unwrap(),
        ["objects/rules/r2.yaml", "objects/rules/r3.yaml"]
    );
    // Azure: the trigger's first parent.
    let azure = [("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", "HEAD")];
    assert_eq!(
        through_head(&h.root, &azure, None).unwrap(),
        ["objects/rules/r3.yaml"]
    );
    // A push of the first commit started from nothing: every file up to
    // HEAD is new (smoke E9/D10).
    let every: Vec<String> = git_cmd(&h.root, &["ls-files"])
        .lines()
        .map(str::to_owned)
        .collect();
    assert_eq!(
        through_head(
            &h.root,
            &[("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", &h.a)],
            None
        )
        .unwrap(),
        every
    );
}

#[test]
fn a_push_without_its_trigger_or_with_an_unknown_one_fails() {
    let h = history();
    assert_eq!(
        through_head(&h.root, &[("GITHUB_ACTIONS", "true")], None).unwrap_err(),
        GitError::Failed("GITHUB_SHA is required to compute the changed objects".into())
    );
    assert_eq!(
        through_head(&h.root, &[("CI", "true"), ("CI_COMMIT_SHA", "")], None).unwrap_err(),
        GitError::Failed("CI_COMMIT_SHA is required to compute the changed objects".into())
    );
    let unknown = "0123456789abcdef0123456789abcdef01234567";
    assert_eq!(
        through_head(
            &h.root,
            &[("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", unknown)],
            None
        )
        .unwrap_err(),
        GitError::Failed(format!("Could not find git commit {unknown}"))
    );
    // A tree is no commit.
    let tree = git_cmd(&h.root, &["rev-parse", "HEAD^{tree}"]);
    assert_eq!(
        through_head(
            &h.root,
            &[("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", &tree)],
            None
        )
        .unwrap_err(),
        GitError::Failed(format!("Object {tree} is not a commit"))
    );
}

/// `--since` names a commit as opentide 0.23.0 read it: a full id, a branch,
/// `origin/<branch>`, `refs/...` (an annotated tag peeled); never a short id
/// or a revision expression.
#[test]
fn since_names_a_commit_as_dulwich_read_it() {
    let h = history();
    let local = |since: &str| through_head(&h.root, &[], Some(since));
    assert_eq!(local(&h.b).unwrap(), ["objects/rules/r2.yaml"]);
    assert_eq!(
        local(&h.a).unwrap(),
        ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]
    );
    assert!(local("main").unwrap().is_empty());
    assert!(local("HEAD").unwrap().is_empty());
    assert_eq!(local("feature").unwrap(), ["objects/rules/r1.yaml"]);
    assert_eq!(
        local("refs/heads/feature").unwrap(),
        ["objects/rules/r1.yaml"]
    );
    git_cmd(&h.root, &["update-ref", "refs/remotes/origin/main", &h.b]);
    assert_eq!(local("origin/main").unwrap(), ["objects/rules/r2.yaml"]);
    git_cmd(&h.root, &["tag", "-a", "-m", "release", "v1", &h.a]);
    assert_eq!(
        local("refs/tags/v1").unwrap(),
        ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]
    );
    for refused in ["v1", "HEAD~1", "HEAD^", &h.a[..12], "nope"] {
        assert_eq!(
            local(refused).unwrap_err(),
            GitError::Failed(format!("Could not find git commit {refused}")),
            "{refused}"
        );
    }
    // A CI run takes --since in place of the push's base.
    assert_eq!(
        through_head(&h.root, &[("GITHUB_ACTIONS", "true")], Some(&h.a)).unwrap(),
        ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]
    );
}

#[test]
fn outside_ci_the_diff_needs_since_and_a_checkout_with_a_commit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    assert_eq!(
        through_head(&root, &[], None).unwrap_err(),
        GitError::Failed("Outside CI, --since must name the commit to diff from".into())
    );
    assert_eq!(
        through_head(&root, &[], Some("HEAD")).unwrap_err(),
        GitError::MissingCheckout(root.clone())
    );
    assert_eq!(
        through_head(&root, &[("GITHUB_ACTIONS", "true")], None).unwrap_err(),
        GitError::MissingCheckout(root.clone())
    );
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    assert_eq!(
        through_head(&root, &[], Some("HEAD")).unwrap_err(),
        GitError::Failed(format!(
            "The git repository at {} has no commits yet",
            root.display()
        ))
    );
}

/// `git::checkout` says what `git` itself says of a checkout (`opentide
/// doctor` under WASI, which cannot run git): its top level, origin's
/// default branch when origin/HEAD is set, and the current branch.
#[test]
fn a_checkout_is_read_as_git_reads_it() {
    let history = history();
    let root = &history.root;
    let nested = root.join("objects/rules");
    let found = git::checkout(&nested, &no_env).unwrap();
    assert_eq!(found.top, *root);
    assert_eq!(
        (
            found.default_branch.as_deref(),
            found.has_origin,
            found.current_branch.as_deref()
        ),
        (None, false, Some("main"))
    );
    git_cmd(
        root,
        &["remote", "add", "origin", "https://example.invalid/r.git"],
    );
    git_cmd(
        root,
        &["update-ref", "refs/remotes/origin/main", &history.m],
    );
    let found = git::checkout(root, &no_env).unwrap();
    assert_eq!((found.default_branch, found.has_origin), (None, true));
    git_cmd(
        root,
        &[
            "symbolic-ref",
            "refs/remotes/origin/HEAD",
            "refs/remotes/origin/main",
        ],
    );
    assert_eq!(
        git::checkout(root, &no_env)
            .unwrap()
            .default_branch
            .as_deref(),
        Some("main")
    );
    git_cmd(root, &["checkout", "-q", "--detach", "HEAD"]);
    assert_eq!(git::checkout(root, &no_env).unwrap().current_branch, None);
    let outside = tempfile::tempdir().unwrap();
    assert_eq!(git::checkout(outside.path(), &no_env), None);
}

/// A repository's first commit has no parent: it added every file it holds,
/// so a run on it reads them all (smoke E9/D10, the first push of a new
/// detection repository), outside CI, on a CI push and up to HEAD.
#[test]
fn the_first_commit_added_every_file() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/r1.yaml", "a: 1\n");
    write(&root, "objects/rules/sub/r2.yaml", "b: 1\n");
    let first = commit(&root, "first");
    let every = ["objects/rules/r1.yaml", "objects/rules/sub/r2.yaml"];
    assert_eq!(changed(&root, &[]).unwrap(), every);
    // GitHub's first push names an all-zero `before` (the event file sits
    // outside the checkout, as the runner's does).
    let events = tempfile::tempdir().unwrap();
    let event = events.path().join("event.json");
    std::fs::write(&event, format!("{{\"before\": \"{}\"}}", "0".repeat(40))).unwrap();
    let event = event.to_string_lossy().into_owned();
    let github = [
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_SHA", first.as_str()),
        ("GITHUB_EVENT_PATH", event.as_str()),
    ];
    assert_eq!(changed(&root, &github).unwrap(), every);
    let gitlab = [
        ("CI", "true"),
        ("CI_COMMIT_SHA", first.as_str()),
        (
            "CI_COMMIT_BEFORE_SHA",
            "0000000000000000000000000000000000000000",
        ),
    ];
    assert_eq!(changed(&root, &gitlab).unwrap(), every);
    let azure = [
        ("TF_BUILD", "True"),
        ("BUILD_SOURCEVERSION", first.as_str()),
    ];
    assert_eq!(changed(&root, &azure).unwrap(), every);
    assert_eq!(through_head(&root, &github, None).unwrap(), every);
    // The run's commit decides, not HEAD: a push of the second commit, read
    // from a checkout of the first, diffs it from its own parent.
    write(&root, "objects/rules/r3.yaml", "c: 1\n");
    let second = commit(&root, "second");
    git_cmd(&root, &["checkout", "-q", "--detach", &first]);
    let pushed = [("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", second.as_str())];
    assert_eq!(changed(&root, &pushed).unwrap(), ["objects/rules/r3.yaml"]);
}

/// A CI push from a checkout whose HEAD names no commit fails with the
/// documented message, not with the run's commit that is not there.
#[test]
fn a_ci_push_without_a_commit_says_so() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    let sha = "1".repeat(40);
    for env in [
        vec![("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", sha.as_str())],
        vec![("CI", "true"), ("CI_COMMIT_SHA", sha.as_str())],
        vec![("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", sha.as_str())],
    ] {
        assert_eq!(
            changed(&root, &env).unwrap_err(),
            GitError::Failed(format!(
                "The git repository at {} has no commits yet",
                root.display()
            )),
            "{env:?}"
        );
    }
}

/// #1683: the first push of a new repository often holds several commits.
/// The diff starts where the branch was before the push (all zeros: every
/// file), not at the last commit's parent; where the platform names no such
/// commit, the dry run's scope says that only the last commit was read.
#[test]
fn a_push_of_several_commits_reads_from_before_the_push() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/r1.yaml", "a: 1\n");
    let a = commit(&root, "a");
    write(&root, "objects/rules/r2.yaml", "b: 1\n");
    commit(&root, "b");
    write(&root, "objects/rules/r3.yaml", "c: 1\n");
    let c = commit(&root, "c");
    let every = [
        "objects/rules/r1.yaml",
        "objects/rules/r2.yaml",
        "objects/rules/r3.yaml",
    ];
    let zeros = "0".repeat(40);
    let events = tempfile::tempdir().unwrap();
    let event = |before: &str| {
        let path = events.path().join(format!("{before}.json"));
        std::fs::write(&path, format!("{{\"before\": \"{before}\"}}")).unwrap();
        path.to_string_lossy().into_owned()
    };
    // GitHub: the first push (a, b and c at once) names an all-zero before.
    let created = event(&zeros);
    fn github<'a>(sha: &'a str, path: &'a str) -> Vec<(&'a str, &'a str)> {
        vec![
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_SHA", sha),
            ("GITHUB_EVENT_PATH", path),
        ]
    }
    assert_eq!(changed(&root, &github(&c, &created)).unwrap(), every);
    // A later push of b and c names a.
    let later = event(&a);
    assert_eq!(
        changed(&root, &github(&c, &later)).unwrap(),
        ["objects/rules/r2.yaml", "objects/rules/r3.yaml"]
    );
    // GitLab: the same first push.
    let gitlab = [
        ("CI", "true"),
        ("CI_COMMIT_SHA", c.as_str()),
        ("CI_COMMIT_BEFORE_SHA", zeros.as_str()),
    ];
    assert_eq!(changed(&root, &gitlab).unwrap(), every);
    let pushed = [gitlab.as_slice(), &[("CI_PIPELINE_SOURCE", "push")]].concat();
    assert_eq!(changed(&root, &pushed).unwrap(), every);
    // A scheduled or manual pipeline sends all zeros too, but created no
    // branch: it reads the last commit.
    let scheduled = [gitlab.as_slice(), &[("CI_PIPELINE_SOURCE", "schedule")]].concat();
    assert_eq!(
        changed(&root, &scheduled).unwrap(),
        ["objects/rules/r3.yaml"]
    );

    let rules = root.join("objects/rules");
    let scope = |pairs: &[(&str, &str)]| {
        let map: HashMap<String, String> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect();
        let env = move |name: &str| map.get(name).cloned();
        opentide_compile::dry_run::git_scope(&root, &root, &env, &rules, "objects/rules").unwrap()
    };
    // A push that names where the branch was says nothing more.
    let (read, warning) = scope(&github(&c, &created));
    assert_eq!(read.files.len(), 3);
    assert_eq!(warning, None);
    // Azure names no such commit: the last commit is read, and the run says so.
    let (read, warning) = scope(&[("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", c.as_str())]);
    assert_eq!(read.files, [rules.join("r3.yaml")]);
    let warning = warning.unwrap();
    assert!(
        warning
            .contains("Azure Pipelines does not name the commit the branch held before the push")
            && warning.ends_with("pass --all to deploy every rule file"),
        "{warning}"
    );
    // So does a GitHub run with no push event, and one whose before is not
    // in the checkout (a force push), and GitLab without its variable or
    // with a before the checkout does not hold.
    let gone = event(&"1".repeat(40));
    let missing = "1".repeat(40);
    for pairs in [
        vec![("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", c.as_str())],
        github(&c, &gone),
        vec![("CI", "true"), ("CI_COMMIT_SHA", c.as_str())],
        vec![
            ("CI", "true"),
            ("CI_COMMIT_SHA", c.as_str()),
            ("CI_COMMIT_BEFORE_SHA", missing.as_str()),
        ],
        scheduled.clone(),
    ] {
        let (read, warning) = scope(&pairs);
        assert_eq!(read.files, [rules.join("r3.yaml")], "{pairs:?}");
        assert!(
            warning.is_some_and(|warning| warning.contains("pass --all")),
            "{pairs:?}"
        );
    }
}

fn noted(root: &Path, pairs: &[(&str, &str)]) -> Result<(Vec<String>, Option<String>), GitError> {
    let map: HashMap<String, String> = pairs
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect();
    let env = move |name: &str| map.get(name).cloned();
    let source = git::diff_source(&env);
    git::changed_paths_noted(root, root, &env, source)
}

/// An Azure push names no commit before it, and a merge commit's first parent
/// is the previous tip only for a merge made on the target branch: the run
/// warns for every such push, merge commits included.
#[test]
fn an_azure_push_warns_even_when_head_is_a_merge_commit() {
    let h = history();
    let azure = |sha: &str, more: &[(&str, &str)]| {
        let mut pairs = vec![("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", sha)];
        pairs.extend_from_slice(more);
        noted(&h.root, &pairs).unwrap()
    };
    let warns = |note: Option<String>| {
        note.is_some_and(|note| {
            note.starts_with(git::LAST_COMMIT_ONLY_PREFIX) && note.contains("OPENTIDE_PUSH_BASE")
        })
    };
    // A pull request completed on the target branch: exact, and still warned.
    let (paths, note) = azure(&h.m, &[]);
    assert_eq!(paths, ["objects/rules/r2.yaml"]);
    assert!(warns(note));
    // `git pull` (a merge of main into the branch) and a direct push of
    // three commits: the first parent is the branch's own last commit, so the
    // two commits before it are not in the diff.
    git_cmd(&h.root, &["checkout", "-q", "-b", "topic", &h.a]);
    write(&h.root, "objects/rules/t1.yaml", "t: 1\n");
    commit(&h.root, "t1");
    write(&h.root, "objects/rules/t2.yaml", "t: 2\n");
    commit(&h.root, "t2");
    git_cmd(&h.root, &["merge", "-q", "--no-ff", "-m", "pull", &h.b]);
    let pulled = git_cmd(&h.root, &["rev-parse", "HEAD"]);
    let (paths, note) = azure(&pulled, &[]);
    assert_eq!(paths, ["objects/rules/r1.yaml"], "t1 and t2 are missed");
    assert!(warns(note));
    // The override reads the whole push and drops the warning.
    let (paths, note) = azure(&pulled, &[("OPENTIDE_PUSH_BASE", &h.a)]);
    assert_eq!(
        paths,
        [
            "objects/rules/r1.yaml",
            "objects/rules/t1.yaml",
            "objects/rules/t2.yaml"
        ]
    );
    assert_eq!(note, None);
    // A plain commit warns as before.
    git_cmd(&h.root, &["checkout", "-q", &h.b]);
    assert!(warns(azure(&h.b, &[]).1));
}

#[test]
fn opentide_push_base_starts_a_pushs_diff_on_any_provider() {
    let h = history();
    let base = [("OPENTIDE_PUSH_BASE", h.a.as_str())];
    let azure = [
        &[("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", h.m.as_str())][..],
        &base,
    ]
    .concat();
    let (paths, note) = noted(&h.root, &azure).unwrap();
    assert_eq!(paths, ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]);
    assert_eq!(note, None);
    // GitHub with no push event: the override replaces the note's fallback.
    let github = [
        &[("GITHUB_ACTIONS", "true"), ("GITHUB_SHA", h.m.as_str())][..],
        &base,
    ]
    .concat();
    let (paths, note) = noted(&h.root, &github).unwrap();
    assert_eq!(paths, ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]);
    assert_eq!(note, None);
    // `share push --changed` reads the same base.
    let map: HashMap<String, String> = azure
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect();
    let env = move |name: &str| map.get(name).cloned();
    assert_eq!(
        git::changed_through_head(&h.root, &h.root, &env, None).unwrap(),
        ["objects/rules/r1.yaml", "objects/rules/r2.yaml"]
    );
}

#[test]
fn opentide_push_base_must_be_an_ancestor_of_head() {
    let h = history();
    // c is on the feature branch: not an ancestor of b.
    git_cmd(&h.root, &["checkout", "-q", &h.b]);
    let azure = |base: &str| {
        noted(
            &h.root,
            &[
                ("TF_BUILD", "True"),
                ("BUILD_SOURCEVERSION", h.b.as_str()),
                ("OPENTIDE_PUSH_BASE", base),
            ],
        )
    };
    let error = azure(&h.c).unwrap_err();
    assert_eq!(error.exit_code(), 2);
    let GitError::PushBase(message) = error else {
        panic!("a usage failure");
    };
    assert!(
        message.contains("OPENTIDE_PUSH_BASE") && message.contains("not an ancestor of HEAD"),
        "{message}"
    );
    let error = azure(&"1".repeat(40)).unwrap_err();
    assert_eq!(error.exit_code(), 2);
    let GitError::PushBase(message) = error else {
        panic!("a usage failure");
    };
    assert!(
        message.contains("is not a commit of this checkout"),
        "{message}"
    );
    // A valid ancestor works.
    assert_eq!(azure(&h.a).unwrap().0, ["objects/rules/r1.yaml"]);
}

/// F-05: outside CI the scope is the last commit, and the commands read files
/// from disk: object files that are edited, staged or new and that the scope
/// does not name are left out of the run, and the run says so.
#[test]
fn uncommitted_object_files_the_scope_leaves_out_are_noted_outside_ci() {
    let h = history();
    let rules = h.root.join("objects/rules");
    let objects = [rules.clone(), h.root.join("objects/threats")];
    let no_env = |_: &str| None::<String>;
    let note = |recursive: bool, in_scope: &[PathBuf]| {
        git::uncommitted_warning(&h.root, &no_env, &objects, recursive, in_scope)
    };
    assert_eq!(note(true, &[]), None, "a clean tree says nothing");
    // r1 edited, r2 (the file the last commit changed, so in scope) staged,
    // a new rule below the rules folder, and a file that is no object.
    write(&h.root, "objects/rules/r1.yaml", "a: 3\n");
    write(&h.root, "objects/rules/r2.yaml", "b: 2\n");
    git_cmd(&h.root, &["add", "objects/rules/r2.yaml"]);
    write(&h.root, "objects/rules/nested/r4.yaml", "d: 1\n");
    write(&h.root, "objects/rules/notes.txt", "x\n");
    let r2 = [rules.join("r2.yaml")];
    // A file the scope names is read from disk as it is: not in the note.
    assert_eq!(
        note(true, &r2).as_deref(),
        Some(
            "2 uncommitted object files are not in scope (objects/rules/nested/r4.yaml, \
             objects/rules/r1.yaml); commit them or pass --file"
        )
    );
    // Only the rules folder's own files can be in a deploy's scope.
    assert_eq!(
        note(false, &r2).as_deref(),
        Some(
            "1 uncommitted object file is not in scope (objects/rules/r1.yaml); commit them or \
             pass --file"
        )
    );
    // With nothing in scope, all three; a fourth, in another folder, is counted.
    assert!(note(true, &[]).is_some_and(|text| text.starts_with("3 uncommitted object files")));
    write(&h.root, "objects/threats/t1.yaml", "t: 1\n");
    let four = note(true, &[]).unwrap();
    assert!(
        four.starts_with("4 uncommitted object files are not in scope (")
            && four.contains(" and 1 more)"),
        "{four}"
    );
    // The dry run's scope is unchanged (the last commit), and its warning
    // names the one rules-folder file it leaves out.
    let (scope, warning) =
        opentide_compile::dry_run::git_scope(&h.root, &h.root, &no_env, &rules, "objects/rules")
            .unwrap();
    assert_eq!(scope.files, [rules.join("r2.yaml")]);
    assert_eq!(
        warning.as_deref(),
        Some(
            "1 uncommitted object file is not in scope (objects/rules/r1.yaml); commit them or \
             pass --file"
        )
    );
    // A file deleted from disk cannot be passed to `--file`: not named.
    std::fs::remove_file(rules.join("r1.yaml")).unwrap();
    assert!(note(false, &[]).is_some_and(|text| !text.contains("r1.yaml")));
    // Committing them clears it; CI never says it.
    commit(&h.root, "all");
    assert_eq!(note(true, &[]), None);
    write(&h.root, "objects/rules/r2.yaml", "b: 4\n");
    assert!(note(true, &[]).is_some());
    let ci = |name: &str| (name == "GITHUB_ACTIONS").then(|| "true".to_owned());
    assert_eq!(
        git::uncommitted_warning(&h.root, &ci, &objects, true, &[]),
        None
    );
}

fn deleted(root: &Path, pairs: &[(&str, &str)]) -> Result<Vec<(String, String)>, GitError> {
    let map: HashMap<String, String> = pairs
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect();
    let env = move |name: &str| map.get(name).cloned();
    let source = git::diff_source(&env);
    git::changed_rules(root, root, &env, source, &|_| true).map(|(files, _)| {
        files
            .into_iter()
            .filter(|file| file.state == git::ChangeState::Deleted)
            .filter_map(|file| Some((file.path, file.base?)))
            .collect()
    })
}

/// The files a diff deleted, with what its base held (#1713): the push's
/// range, not only its last commit; a file deleted and a modified one in
/// the same range are told apart.
#[test]
fn the_files_a_diff_deleted_come_with_their_last_content() {
    let h = history();
    // Outside CI, the last commit: the merge deleted nothing.
    assert_eq!(deleted(&h.root, &[]).unwrap(), Vec::new());
    std::fs::remove_file(h.root.join("objects/rules/r1.yaml")).unwrap();
    let d = commit(&h.root, "d");
    assert_eq!(
        deleted(&h.root, &[]).unwrap(),
        [("objects/rules/r1.yaml".to_owned(), "a: 2\n".to_owned())]
    );
    // A push from a: r1 was there at a (as `a: 1`), and is gone at d.
    let event = h.root.join("event.json");
    std::fs::write(&event, format!("{{\"before\": \"{}\"}}", h.a)).unwrap();
    let event = event.to_string_lossy().into_owned();
    let pushed = deleted(
        &h.root,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_SHA", &d),
            ("GITHUB_EVENT_PATH", &event),
        ],
    )
    .unwrap();
    assert_eq!(
        pushed,
        [("objects/rules/r1.yaml".to_owned(), "a: 1\n".to_owned())]
    );
    // A push that created its branch has no base: nothing was deleted.
    std::fs::write(
        h.root.join("event.json"),
        "{\"before\": \"0000000000000000000000000000000000000000\"}",
    )
    .unwrap();
    let created = deleted(
        &h.root,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_SHA", &d),
            ("GITHUB_EVENT_PATH", &event),
        ],
    )
    .unwrap();
    assert_eq!(created, Vec::new());
}

/// A shallow checkout's deletions are its diff's failure, never an empty
/// list a deploy would read as "nothing deleted" (#1713).
#[test]
fn a_shallow_clone_cannot_list_what_it_deleted() {
    let h = history();
    let dir = tempfile::tempdir().unwrap();
    let shallow = dunce::canonicalize(dir.path()).unwrap().join("shallow");
    let path = h.root.to_string_lossy().replace('\\', "/");
    let url = format!("file:///{}", path.trim_start_matches('/'));
    git_cmd(
        dir.path(),
        &[
            "clone",
            "-q",
            "--depth",
            "1",
            &url,
            &shallow.to_string_lossy(),
        ],
    );
    assert!(matches!(
        deleted(&shallow, &[]).unwrap_err(),
        GitError::Failed(message) if message.contains("the checkout is shallow")
    ));
}

/// The loose object file of `id`, made unreadable by git: its bytes no
/// longer inflate.
fn corrupt_object(root: &Path, id: &str) {
    let path = root.join(".git/objects").join(&id[..2]).join(&id[2..]);
    let mut permissions = std::fs::metadata(&path).unwrap().permissions();
    #[expect(
        clippy::permissions_set_readonly_false,
        reason = "git writes loose objects read-only; the test overwrites one"
    )]
    permissions.set_readonly(false);
    std::fs::set_permissions(&path, permissions).unwrap();
    std::fs::write(&path, b"not a zlib stream").unwrap();
}

/// A baseline object that cannot be read is the run's failure, never an
/// empty folder or a file without its committed text (#1931): the baseline
/// decides which rules a run reads and retires.
#[test]
fn docs_changes_fail_on_a_baseline_object_that_cannot_be_read() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/kept é.yaml", "name: kept 😀\n");
    write(&root, "rules/edited.yaml", "name: edited\n");
    commit(&root, "base");
    write(
        &root,
        "rules/edited.yaml",
        "name: edited in the work tree\n",
    );
    let keep = |_: &str| true;
    // The edited file's committed text cannot be read: not an added file.
    let blob = git_cmd(&root, &["rev-parse", "HEAD:rules/edited.yaml"]);
    corrupt_object(&root, &blob);
    let error = git::changed_in_folders(&root, &no_env, &[root.join("rules")], &keep).unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.starts_with(&format!("Could not find git object {blob}"))),
        "{error:?}"
    );
    // The folder's tree cannot be read: not an empty folder whose files are all new.
    let tree = git_cmd(&root, &["rev-parse", "HEAD:rules"]);
    corrupt_object(&root, &tree);
    let error = git::changed_in_folders(&root, &no_env, &[root.join("rules")], &keep).unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.starts_with(&format!("Could not find git object {tree}"))),
        "{error:?}"
    );
}

/// A shallow clone that does not hold the merge base with the default
/// branch says to fetch more history, not compare with HEAD or an empty
/// tree (#1931).
#[test]
fn docs_changes_in_a_shallow_clone_without_the_merge_base_say_to_fetch_history() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let origin = root.join("origin");
    std::fs::create_dir_all(&origin).unwrap();
    git_cmd(&origin, &["init", "-q", "-b", "main"]);
    write(&origin, "rules/a.yaml", "a: 1\n");
    commit(&origin, "a");
    git_cmd(&origin, &["checkout", "-q", "-b", "feature"]);
    write(&origin, "rules/b.yaml", "b: 1\n");
    commit(&origin, "on the branch");
    git_cmd(&origin, &["checkout", "-q", "main"]);
    write(&origin, "rules/a.yaml", "a: 2\n");
    commit(&origin, "main moves on");
    let path = origin.to_string_lossy().replace('\\', "/");
    let url = format!("file:///{}", path.trim_start_matches('/'));
    let shallow = root.join("shallow");
    git_cmd(
        &root,
        &[
            "clone",
            "-q",
            "--depth",
            "1",
            "--no-single-branch",
            "--branch",
            "feature",
            &url,
            &shallow.to_string_lossy(),
        ],
    );
    let keep = |_: &str| true;
    let error =
        git::changed_in_folders(&shallow, &no_env, &[shallow.join("rules")], &keep).unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.contains("the checkout is shallow") && message.contains("fetch-depth: 0")),
        "{error:?}"
    );
}

/// A shallow single-branch clone (`actions/checkout`'s default: depth 1, one
/// ref) holds no default-branch ref, and its branch's own upstream is HEAD:
/// it says to fetch more history, not compare with HEAD (#1931).
#[test]
fn docs_changes_in_a_shallow_single_branch_clone_say_to_fetch_history() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let origin = root.join("origin");
    std::fs::create_dir_all(&origin).unwrap();
    git_cmd(&origin, &["init", "-q", "-b", "main"]);
    write(&origin, "rules/a.yaml", "a: 1\n");
    commit(&origin, "a");
    git_cmd(&origin, &["checkout", "-q", "-b", "feature"]);
    write(&origin, "rules/bé.yaml", "b: 1\n");
    commit(&origin, "on the branch");
    git_cmd(&origin, &["checkout", "-q", "main"]);
    let path = origin.to_string_lossy().replace('\\', "/");
    let url = format!("file:///{}", path.trim_start_matches('/'));
    let shallow = root.join("shallow");
    git_cmd(
        &root,
        &[
            "clone",
            "-q",
            "--depth",
            "1",
            "--single-branch",
            "--branch",
            "feature",
            &url,
            &shallow.to_string_lossy(),
        ],
    );
    let keep = |_: &str| true;
    let error =
        git::changed_in_folders(&shallow, &no_env, &[shallow.join("rules")], &keep).unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.contains("the checkout is shallow") && message.contains("fetch-depth: 0")),
        "{error:?}"
    );
}

/// `commit_changes` lists what `git diff --no-renames <rev>^ <rev> --
/// <folder>` lists, with both sides' content: a modification, a deletion and
/// an addition under the folder, not the file beside it; the folder is read
/// from where the run starts, the paths from the top level (#1955).
#[test]
fn a_commits_changes_under_a_folder_carry_both_sides() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q"]);
    write(&root, "w/états/kept.json", "1");
    write(&root, "w/états/gone.json", "2");
    write(&root, "w/other.json", "3");
    commit(&root, "base");
    write(&root, "w/états/kept.json", "1é");
    std::fs::remove_file(root.join("w/états/gone.json")).unwrap();
    write(&root, "w/états/sub/new 😀.json", "4");
    write(&root, "w/other.json", "5");
    commit(&root, "ours");
    let changes = git::commit_changes(&root.join("w"), &no_env, "HEAD", "états").unwrap();
    let seen: Vec<_> = changes
        .iter()
        .map(|change| {
            (
                change.path.as_str(),
                change.before.as_deref(),
                change.after.as_deref(),
            )
        })
        .collect();
    assert_eq!(
        seen,
        [
            ("w/états/gone.json", Some(&b"2"[..]), None),
            ("w/états/kept.json", Some(&b"1"[..]), Some("1é".as_bytes())),
            ("w/états/sub/new 😀.json", None, Some(&b"4"[..])),
        ]
    );
    // A parent step names the commit too; the first commit has no parent.
    let first = git::commit_changes(&root, &no_env, "HEAD~1", "w").unwrap_err();
    assert!(
        matches!(&first, GitError::Failed(message) if message.contains("no parent")),
        "{first:?}"
    );
    let missing = git::commit_changes(&root, &no_env, "no-such-commit", "w").unwrap_err();
    assert!(
        matches!(&missing, GitError::Failed(message) if message.contains("no-such-commit")),
        "{missing:?}"
    );
}

/// `config_value` reads what `git config --get` prints: the global file the
/// environment names (and its includes), the repository's file over it, the
/// last value of a key winning, and `GIT_CONFIG_COUNT` over every file.
/// `local_branches` lists packed and loose branches (#1955).
#[test]
fn configuration_and_branches_are_read_as_git_reads_them() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let included = root.join("inclus é.gitconfig");
    std::fs::write(&included, "[init]\n\tdefaultBranch = included\n").unwrap();
    let global = root.join("global.gitconfig");
    std::fs::write(
        &global,
        format!(
            "[init]\n\tdefaultBranch = first\n[include]\n\tpath = {}\n",
            // A backslash in a config value escapes the next character: the
            // path is spelled with `/`, as git for Windows reads it.
            included.to_string_lossy().replace('\\', "/")
        ),
    )
    .unwrap();
    let global_text = global.to_str().unwrap().to_owned();
    let env = move |name: &str| match name {
        "GIT_CONFIG_GLOBAL" => Some(global_text.clone()),
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        _ => None,
    };
    let outside = root.join("outside");
    std::fs::create_dir_all(&outside).unwrap();
    assert_eq!(
        git::config_value(&outside, "init.defaultBranch", &env).as_deref(),
        Some("included")
    );
    assert!(!git::in_repository(&outside, &no_env));
    assert!(git::local_branches(&outside, &no_env).is_empty());
    let repo = root.join("repo");
    std::fs::create_dir_all(&repo).unwrap();
    git_cmd(&repo, &["init", "-q", "-b", "main"]);
    git_cmd(&repo, &["config", "init.defaultBranch", "local"]);
    assert!(git::in_repository(&repo, &no_env));
    assert_eq!(
        git::config_value(&repo, "init.defaultBranch", &env).as_deref(),
        Some("local")
    );
    let overridden = |name: &str| match name {
        "GIT_CONFIG_COUNT" => Some("2".to_owned()),
        "GIT_CONFIG_KEY_0" => Some("init.defaultbranch".to_owned()),
        "GIT_CONFIG_VALUE_0" => Some("zero".to_owned()),
        "GIT_CONFIG_KEY_1" => Some("other.key".to_owned()),
        "GIT_CONFIG_VALUE_1" => Some("one".to_owned()),
        other => env(other),
    };
    assert_eq!(
        git::config_value(&repo, "init.defaultBranch", &overridden).as_deref(),
        Some("zero")
    );
    write(&repo, "a.txt", "a");
    commit(&repo, "first");
    git_cmd(&repo, &["branch", "feature/x"]);
    git_cmd(&repo, &["pack-refs", "--all"]);
    git_cmd(&repo, &["branch", "loose"]);
    assert_eq!(
        git::local_branches(&repo, &no_env),
        ["feature/x", "loose", "main"]
    );
}

/// What `git rev-parse --show-toplevel --git-path hooks --git-common-dir`
/// prints from `dir`, each path resolved.
fn rev_parse_layout(dir: &Path) -> [PathBuf; 3] {
    let printed = git_cmd(
        dir,
        &[
            "rev-parse",
            "--show-toplevel",
            "--git-path",
            "hooks",
            "--git-common-dir",
        ],
    );
    let lines: Vec<PathBuf> = printed
        .lines()
        .map(|line| dunce::canonicalize(dir.join(line)).unwrap())
        .collect();
    [lines[0].clone(), lines[1].clone(), lines[2].clone()]
}

/// `hooks_layout` from `dir`, `home` the home folder, each path resolved.
fn read_layout(dir: &Path, home: &Path) -> [PathBuf; 3] {
    let home = home.display().to_string();
    let lookup = |name: &str| match name {
        "HOME" => Some(home.clone()),
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        _ => None,
    };
    let layout = git::hooks_layout(dir, &lookup).unwrap();
    [layout.top, layout.hooks_dir, layout.common_dir].map(|path| dunce::canonicalize(path).unwrap())
}

/// The hooks layout is what `git rev-parse` prints (#1955): from a
/// subfolder, with `core.hooksPath` unset, relative, under `~/` and
/// absolute, and from a linked worktree, whose hooks are the main
/// repository's. Outside a checkout there is none.
#[test]
fn the_hooks_layout_is_read_as_git_rev_parse_prints_it() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let repo = root.join("dépôt");
    let deep = repo.join("sous/😀");
    std::fs::create_dir_all(&deep).unwrap();
    git_cmd(&repo, &["init", "-q", "-b", "main"]);
    write(&repo, "a.txt", "a\n");
    commit(&repo, "a");
    for folder in [".git/hooks", "mes-hooks", "h", "../absolus"] {
        std::fs::create_dir_all(repo.join(folder)).unwrap();
    }
    assert_eq!(read_layout(&deep, &repo), rev_parse_layout(&deep));
    let absolute = root.join("absolus").display().to_string();
    // git_cmd's HOME is the folder it runs in: git runs at the top level,
    // so `~/h` is the same folder for both.
    for configured in ["mes-hooks", "~/h", absolute.as_str()] {
        git_cmd(&repo, &["config", "core.hooksPath", configured]);
        let expected = rev_parse_layout(&repo);
        assert_eq!(read_layout(&repo, &repo), expected, "{configured}");
        assert_eq!(read_layout(&deep, &repo)[1], expected[1], "{configured}");
    }
    git_cmd(&repo, &["config", "--unset", "core.hooksPath"]);
    let linked = root.join("lié");
    git_cmd(
        &repo,
        &["worktree", "add", "-q", "-b", "w", linked.to_str().unwrap()],
    );
    let layout = read_layout(&linked, &repo);
    assert_eq!(layout, rev_parse_layout(&linked));
    assert_eq!(layout[1], repo.join(".git/hooks"));
    let outside = root.join("ailleurs");
    std::fs::create_dir_all(&outside).unwrap();
    assert_eq!(git::hooks_layout(&outside, &|_: &str| None), None);
}

/// `hooks_layout` and `config_value` find the checkout through the run's
/// environment, as `git rev-parse` and `git config` did (#1955): `GIT_DIR`
/// and `GIT_WORK_TREE` from outside the checkout, and a
/// `GIT_CEILING_DIRECTORIES` that hides it.
#[test]
fn the_hooks_layout_and_configuration_follow_the_runs_git_variables() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let repo = root.join("dépôt");
    let deep = repo.join("sous/😀");
    std::fs::create_dir_all(&deep).unwrap();
    git_cmd(&repo, &["init", "-q", "-b", "main"]);
    git_cmd(&repo, &["config", "core.hooksPath", "mes-hooks"]);
    git_cmd(&repo, &["config", "user.name", "Zoë 😀"]);
    std::fs::create_dir_all(repo.join("mes-hooks")).unwrap();
    let outside = root.join("ailleurs");
    std::fs::create_dir_all(&outside).unwrap();
    let git_dir = repo.join(".git").display().to_string();
    let work_tree = repo.display().to_string();
    let named = |name: &str| match name {
        "GIT_DIR" => Some(git_dir.clone()),
        "GIT_WORK_TREE" => Some(work_tree.clone()),
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        _ => None,
    };
    let layout = git::hooks_layout(&outside, &named).unwrap();
    let printed = Command::new("git")
        .args(["rev-parse", "--show-toplevel"])
        .current_dir(&outside)
        .env("GIT_DIR", &git_dir)
        .env("GIT_WORK_TREE", &work_tree)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .output()
        .unwrap();
    assert!(printed.status.success());
    let printed = String::from_utf8(printed.stdout).unwrap();
    assert_eq!(
        dunce::canonicalize(&layout.top).unwrap(),
        dunce::canonicalize(printed.trim_end()).unwrap()
    );
    // A relative `core.hooksPath` is taken from the top level, where git
    // runs its hooks.
    assert_eq!(layout.hooks_dir, repo.join("mes-hooks"));
    assert_eq!(layout.common_dir, repo.join(".git"));
    assert_eq!(
        git::config_value(&outside, "user.name", &named).as_deref(),
        Some("Zoë 😀")
    );
    let bare = |name: &str| match name {
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        _ => None,
    };
    assert_eq!(git::hooks_layout(&outside, &bare), None);
    assert_eq!(git::config_value(&outside, "user.name", &bare), None);
    // A ceiling at the top level hides the checkout from a subfolder.
    let ceiling = |name: &str| match name {
        "GIT_CEILING_DIRECTORIES" => Some(work_tree.clone()),
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        _ => None,
    };
    assert_eq!(git::hooks_layout(&deep, &ceiling), None);
    assert_eq!(git::config_value(&deep, "user.name", &ceiling), None);
    assert!(git::hooks_layout(&deep, &bare).is_some());
}

/// With `extensions.worktreeConfig` on, a linked worktree's
/// `git config --worktree core.hooksPath` is where git runs its hooks, and
/// `hooks_layout` reads it there; the main worktree keeps its own hooks
/// (#1955).
#[test]
fn a_worktree_hooks_path_is_read_with_the_worktree_config_extension() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let repo = root.join("dépôt");
    std::fs::create_dir_all(&repo).unwrap();
    git_cmd(&repo, &["init", "-q", "-b", "main"]);
    write(&repo, "a.txt", "a\n");
    commit(&repo, "a");
    let linked = root.join("lié");
    git_cmd(
        &repo,
        &["worktree", "add", "-q", "-b", "w", linked.to_str().unwrap()],
    );
    git_cmd(&repo, &["config", "extensions.worktreeConfig", "true"]);
    let only = root.join("seulement 😀");
    std::fs::create_dir_all(&only).unwrap();
    std::fs::create_dir_all(repo.join(".git/hooks")).unwrap();
    git_cmd(
        &linked,
        &[
            "config",
            "--worktree",
            "core.hooksPath",
            only.to_str().unwrap(),
        ],
    );
    let layout = read_layout(&linked, &repo);
    assert_eq!(layout, rev_parse_layout(&linked));
    assert_eq!(layout[1], only);
    assert_eq!(read_layout(&repo, &repo), rev_parse_layout(&repo));
    assert_eq!(read_layout(&repo, &repo)[1], repo.join(".git/hooks"));
}

/// Where git finds no work tree, `hooks_layout` finds no layout rather than
/// the checkout around it (#1955): inside the git directory, and inside a
/// bare repository nested in the work tree.
#[test]
fn no_hooks_layout_inside_the_git_directory_or_a_nested_bare_repository() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let repo = root.join("dépôt");
    std::fs::create_dir_all(&repo).unwrap();
    git_cmd(&repo, &["init", "-q", "-b", "main"]);
    git_cmd(&repo, &["init", "-q", "--bare", "imbriqué 😀.git"]);
    let nested = repo.join("imbriqué 😀.git");
    let hooks = repo.join(".git/hooks");
    std::fs::create_dir_all(&hooks).unwrap();
    let lookup = |name: &str| match name {
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        _ => None,
    };
    for probe in [
        hooks.as_path(),
        repo.join(".git").as_path(),
        nested.as_path(),
        nested.join("refs").as_path(),
    ] {
        let status = Command::new("git")
            .args(["rev-parse", "--show-toplevel"])
            .current_dir(probe)
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .output()
            .unwrap()
            .status;
        assert!(!status.success(), "{}", probe.display());
        assert_eq!(
            git::hooks_layout(probe, &lookup),
            None,
            "{}",
            probe.display()
        );
    }
    assert!(git::hooks_layout(&repo, &lookup).is_some());
}

/// Discovery without the process's git variables (a hook running the tests
/// exports `GIT_DIR`).
fn no_env(_: &str) -> Option<std::ffi::OsString> {
    None
}

/// What `commit_changes` reads `a.json` as at `rev`: its content before and
/// after that commit.
fn sides(root: &Path, rev: &str) -> Result<(String, String), GitError> {
    let changes = git::commit_changes(root, &no_env, rev, "w")?;
    let [change] = changes.as_slice() else {
        panic!("{rev}: {changes:?}");
    };
    let text = |side: &Option<Vec<u8>>| String::from_utf8(side.clone().unwrap()).unwrap();
    Ok((text(&change.before), text(&change.after)))
}

/// Three commits on `main` edit `w/a.json` (0, 1, 2); the second's message
/// is `première étape 😀`.
fn three_steps() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    for (text, message) in [("0", "base"), ("1", "première étape 😀"), ("2", "seconde")] {
        write(&root, "w/a.json", text);
        commit(&root, message);
    }
    (dir, root)
}

/// A reflog entry names the commit a reference held: `HEAD@{1}` and
/// `main@{1}` are the commit before the last, `main@{2}` the one before
/// it; one past the reflog is refused with its length (#1955).
#[test]
fn a_reflog_entry_names_a_commit() {
    let (_dir, root) = three_steps();
    let second = ("0".to_owned(), "1".to_owned());
    assert_eq!(sides(&root, "HEAD@{1}").unwrap(), second);
    assert_eq!(sides(&root, "main@{1}").unwrap(), second);
    assert_eq!(sides(&root, "@{1}").unwrap(), second);
    assert_eq!(
        sides(&root, "HEAD@{0}").unwrap(),
        ("1".to_owned(), "2".to_owned())
    );
    // A date after every entry is the newest one.
    assert_eq!(
        sides(&root, "main@{2999-01-01}").unwrap(),
        ("1".to_owned(), "2".to_owned())
    );
    let error = sides(&root, "HEAD@{9}").unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.contains("has only 3 entries")),
        "{error:?}"
    );
}

/// A reflog line longer than any read window (a 5,000-character, non-ASCII
/// commit subject) still reads: `HEAD@{n}` and `@{-1}` resolve (#1955).
#[test]
fn a_long_reflog_line_is_read() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["checkout", "-q", "-b", "longue-é"]);
    write(&root, "w/a.json", "3");
    commit(&root, &"é😀".repeat(2_500));
    git_cmd(&root, &["checkout", "-q", "main"]);
    let last = ("2".to_owned(), "3".to_owned());
    assert_eq!(sides(&root, "@{-1}").unwrap(), last);
    assert_eq!(sides(&root, "HEAD@{1}").unwrap(), last);
    assert_eq!(sides(&root, "longue-é@{0}").unwrap(), last);
    assert_eq!(
        sides(&root, "HEAD@{3}").unwrap(),
        ("1".to_owned(), "2".to_owned())
    );
}

/// `:/text` is the newest commit whose message matches, from every
/// reference; `<rev>^{/text}` searches from `<rev>` (#1955).
#[test]
fn a_message_search_names_the_newest_match() {
    let (_dir, root) = three_steps();
    let second = ("0".to_owned(), "1".to_owned());
    assert_eq!(sides(&root, ":/première").unwrap(), second);
    assert_eq!(sides(&root, ":/étape 😀").unwrap(), second);
    assert_eq!(sides(&root, "HEAD^{/^premi}").unwrap(), second);
    assert_eq!(
        sides(&root, ":/!-première").unwrap(),
        ("1".to_owned(), "2".to_owned())
    );
    let error = sides(&root, ":/introuvable").unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.contains("no commit's message matches introuvable")),
        "{error:?}"
    );
}

/// `@{-1}` is the branch checked out before; `@{u}` a branch's upstream
/// (#1955).
#[test]
fn the_previous_branch_and_the_upstream_name_commits() {
    let (_dir, root) = three_steps();
    let second = ("0".to_owned(), "1".to_owned());
    git_cmd(&root, &["branch", "ancien-é", "HEAD~1"]);
    git_cmd(&root, &["checkout", "-q", "ancien-é"]);
    git_cmd(&root, &["checkout", "-q", "main"]);
    assert_eq!(sides(&root, "@{-1}").unwrap(), second);
    // `@{-1}~1` is the first commit, which has no parent to compare with.
    let error = sides(&root, "@{-1}~1").unwrap_err();
    assert!(error.message().contains("no parent"), "{error:?}");
    let error = sides(&root, "@{-5}").unwrap_err();
    assert!(error.message().contains("fewer than 5"), "{error:?}");
    // No upstream yet.
    let error = sides(&root, "@{u}").unwrap_err();
    assert!(
        error.message().contains("branch main has no upstream"),
        "{error:?}"
    );
    git_cmd(&root, &["config", "branch.main.remote", "."]);
    git_cmd(
        &root,
        &["config", "branch.main.merge", "refs/heads/ancien-é"],
    );
    assert_eq!(sides(&root, "@{u}").unwrap(), second);
    assert_eq!(sides(&root, "main@{upstream}").unwrap(), second);
    assert_eq!(sides(&root, "HEAD@{u}").unwrap(), second);
    // A remote's branch is its remote-tracking reference.
    git_cmd(&root, &["update-ref", "refs/remotes/origin/main", "HEAD~1"]);
    git_cmd(&root, &["config", "branch.main.remote", "origin"]);
    git_cmd(&root, &["config", "branch.main.merge", "refs/heads/main"]);
    git_cmd(
        &root,
        &[
            "config",
            "remote.origin.fetch",
            "+refs/heads/*:refs/remotes/origin/*",
        ],
    );
    assert_eq!(sides(&root, "@{u}").unwrap(), second);
    // The remote's fetch refspec maps the branch, as git maps it; a local
    // branch named `origin/main` is not the upstream.
    git_cmd(&root, &["update-ref", "-d", "refs/remotes/origin/main"]);
    git_cmd(&root, &["update-ref", "refs/heads/origin/main", "HEAD~1"]);
    let error = sides(&root, "@{u}").unwrap_err();
    assert!(
        error.message().contains("is not in the checkout"),
        "{error:?}"
    );
    git_cmd(
        &root,
        &[
            "config",
            "remote.origin.fetch",
            "+refs/heads/*:refs/miroir/é/*",
        ],
    );
    git_cmd(&root, &["update-ref", "refs/miroir/é/main", "HEAD~1"]);
    assert_eq!(sides(&root, "@{u}").unwrap(), second);
    git_cmd(
        &root,
        &["config", "remote.origin.fetch", "+refs/tags/*:refs/tags/*"],
    );
    let error = sides(&root, "@{u}").unwrap_err();
    assert!(
        error.message().contains("none of its remote's refspecs"),
        "{error:?}"
    );
}

/// What names no single commit is refused, saying why (#1955).
#[test]
fn a_revision_that_names_no_commit_is_refused_with_the_reason() {
    let (_dir, root) = three_steps();
    for (rev, reason) in [
        ("HEAD~1..HEAD", "a range"),
        ("HEAD~1...HEAD", "a range"),
        ("HEAD:w/a.json", "a file in a commit"),
        (":w/a.json", "a file in the index"),
        ("HEAD^{tree}", "is not a commit"),
        ("@{push}", "@{push} is not supported"),
    ] {
        let error = sides(&root, rev).unwrap_err();
        assert!(error.message().contains(reason), "{rev}: {error:?}");
    }
}

/// An environment of the variables `pairs` name, as a run holds them (#2279).
fn env_of<'a>(pairs: &'a [(&'a str, String)]) -> impl Fn(&str) -> Option<std::ffi::OsString> + 'a {
    move |name| {
        pairs
            .iter()
            .find(|(key, _)| *key == name)
            .map(|(_, value)| std::ffi::OsString::from(value))
    }
}

/// An outer checkout with a commit, an `origin` and a plain folder
/// `outer/tmp/work` inside it: the shape of a run whose scratch folder sits
/// in a checkout (`TMPDIR` under a worktree).
fn checkout_around_a_scratch_folder() -> (tempfile::TempDir, PathBuf, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let outer = root.join("outer");
    let work = outer.join("tmp/work");
    std::fs::create_dir_all(&work).unwrap();
    git_cmd(&outer, &["init", "-q", "-b", "main"]);
    git_cmd(
        &outer,
        &["remote", "add", "origin", "https://example.invalid/o.git"],
    );
    write(&outer, "a.txt", "a");
    commit(&outer, "first");
    (dir, outer, work)
}

/// A ceiling in the run's environment (`GIT_CEILING_DIRECTORIES`) hides an
/// outer checkout from every lookup, as it hides it from `git`, and the same
/// lookups with no ceiling find it (#2279). Each took the process's
/// environment, which the run's never reached.
#[test]
fn an_outer_checkout_above_the_runs_ceiling_is_found_by_no_lookup() {
    let (_dir, outer, work) = checkout_around_a_scratch_folder();
    let ceiling = outer.join("tmp").display().to_string();
    let pairs = [("GIT_CEILING_DIRECTORIES", ceiling)];
    let hidden = env_of(&pairs);

    assert_eq!(git::worktree(&work, &no_env), Some(outer.clone()));
    assert_eq!(git::worktree(&work, &hidden), None);
    assert!(git::in_repository(&work, &no_env));
    assert!(!git::in_repository(&work, &hidden));
    assert_eq!(
        git::origin_url(&work, &no_env).as_deref(),
        Some("https://example.invalid/o.git")
    );
    assert_eq!(git::origin_url(&work, &hidden), None);
    assert_eq!(git::checkout(&work, &no_env).unwrap().top, outer);
    assert_eq!(git::checkout(&work, &hidden), None);
    assert_eq!(git::local_branches(&work, &no_env), ["main"]);
    assert!(git::local_branches(&work, &hidden).is_empty());
    assert_eq!(git::head_name(&work, &no_env).as_deref(), Some("main"));
    assert_eq!(git::head_name(&work, &hidden), None);
    let keep = |_: &str| true;
    assert!(git::changed_in_folders(&work, &no_env, std::slice::from_ref(&work), &keep).is_ok());
    assert!(
        git::changed_in_folders(&work, &hidden, std::slice::from_ref(&work), &keep).is_err(),
        "the checkout above the ceiling must not be read"
    );
    // The lookups that take the run's string environment.
    let strings = |name: &str| (name == "GIT_CEILING_DIRECTORIES").then(|| ceiling_text(&outer));
    let open = |_: &str| None::<String>;
    assert!(git::changed_paths(&work, &work, &open, DiffSource::LastCommit).is_ok());
    assert_eq!(
        git::changed_paths(&work, &work, &strings, DiffSource::LastCommit),
        Err(GitError::MissingCheckout(work.clone()))
    );
    assert_eq!(
        git::no_commits_warning(&work, &strings, "advice"),
        None,
        "no checkout, so no warning about its commits"
    );
}

fn ceiling_text(outer: &Path) -> String {
    outer.join("tmp").display().to_string()
}

/// The deployment-state ignore check reads the checkout git would find from
/// the run's environment (#2279): an outer checkout's `.gitignore` above a
/// ceiling does not hide the workspace's shards.
#[test]
fn the_state_ignore_check_stops_at_the_runs_ceiling() {
    let (_dir, outer, work) = checkout_around_a_scratch_folder();
    // Not anchored (a pattern with a slash in it is): the workspace is
    // `outer/tmp/work`, below the `.gitignore`.
    write(&outer, ".gitignore", "states/\n");
    let ceiling = outer.join("tmp").display().to_string();
    let pairs = [("GIT_CEILING_DIRECTORIES", ceiling)];
    let rule = git::state_ignore(&work, &no_env).expect("the outer .gitignore hides the shards");
    assert_eq!(rule.pattern, "states/");
    assert_eq!(git::state_ignore(&work, &env_of(&pairs)), None);
}

/// A nested workspace is probed under its own folder: a rule anchored to the
/// checkout's top level (`/tmp/work/.opentide/states/`) hides it, a relative `GIT_DIR`
/// (what a hook exports) is read against the top level, not the workspace.
#[test]
fn the_state_ignore_check_probes_a_nested_workspace_from_the_top_level() {
    let (_dir, outer, work) = checkout_around_a_scratch_folder();
    write(&outer, ".gitignore", "/tmp/work/.opentide/states/\n");
    let rule = git::state_ignore(&work, &no_env).expect("the anchored rule hides the shards");
    assert_eq!(rule.pattern, "/tmp/work/.opentide/states/");
    let pairs = [("GIT_DIR", ".git".to_owned())];
    assert!(git::state_ignore(&work, &env_of(&pairs)).is_some());
}

/// The configuration the ignore check reads is the run's: a global file and
/// `GIT_CONFIG_COUNT` overrides in the run's environment, not the process's
/// (#2279).
#[test]
fn the_state_ignore_check_reads_the_runs_configuration() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let repo = root.join("repo");
    std::fs::create_dir_all(&repo).unwrap();
    git_cmd(&repo, &["init", "-q", "-b", "main"]);
    let excludes = root.join("excludes");
    std::fs::write(&excludes, ".opentide/states/\n").unwrap();
    let global = root.join("gitconfig");
    std::fs::write(
        &global,
        format!(
            "[core]\n\texcludesFile = {}\n",
            excludes.to_string_lossy().replace('\\', "/")
        ),
    )
    .unwrap();
    // No configuration in the run's environment: the shards are kept.
    assert_eq!(git::state_ignore(&repo, &no_env), None);
    let pairs = [
        ("GIT_CONFIG_GLOBAL", global.display().to_string()),
        ("GIT_CONFIG_NOSYSTEM", "1".to_owned()),
    ];
    let rule = git::state_ignore(&repo, &env_of(&pairs)).expect("the global excludes file counts");
    assert_eq!(rule.pattern, ".opentide/states/");
    // The same file named by an override of the run's environment, with no
    // configuration file at all (the overrides stand alone).
    let bare = root.join("bare");
    std::fs::create_dir_all(bare.join(".git/info")).unwrap();
    std::fs::write(bare.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
    std::fs::create_dir_all(bare.join(".git/objects")).unwrap();
    std::fs::create_dir_all(bare.join(".git/refs")).unwrap();
    let alone = [
        ("GIT_CONFIG_NOSYSTEM", "1".to_owned()),
        ("GIT_CONFIG_COUNT", "2".to_owned()),
        ("GIT_CONFIG_KEY_0", "malformed".to_owned()),
        ("GIT_CONFIG_VALUE_0", "x".to_owned()),
        ("GIT_CONFIG_KEY_1", "core.excludesFile".to_owned()),
        ("GIT_CONFIG_VALUE_1", excludes.display().to_string()),
    ];
    assert!(git::state_ignore(&bare, &env_of(&alone)).is_some());
    // The home folder reads as Windows spells it when `HOME` is unset.
    let home = root.join("home");
    std::fs::create_dir_all(&home).unwrap();
    std::fs::write(
        home.join(".gitconfig"),
        "[core]\n\texcludesFile = ~/excludes\n",
    )
    .unwrap();
    std::fs::copy(&excludes, home.join("excludes")).unwrap();
    let profile = [
        ("USERPROFILE", home.display().to_string()),
        ("GIT_CONFIG_NOSYSTEM", "1".to_owned()),
    ];
    assert!(git::state_ignore(&repo, &env_of(&profile)).is_some());
    // The same file named by an override of the run's environment.
    let overridden = [
        ("GIT_CONFIG_NOSYSTEM", "1".to_owned()),
        ("GIT_CONFIG_COUNT", "1".to_owned()),
        ("GIT_CONFIG_KEY_0", "core.excludesFile".to_owned()),
        ("GIT_CONFIG_VALUE_0", excludes.display().to_string()),
    ];
    assert!(git::state_ignore(&repo, &env_of(&overridden)).is_some());
}

// ---- the history of a folder's files ------------------------------------------

/// A commit made at `seconds` since the epoch.
fn commit_at(dir: &Path, message: &str, seconds: i64) -> String {
    git_cmd(dir, &["add", "-A"]);
    let date = format!("@{seconds} +0000");
    let output = Command::new("git")
        .args(["commit", "-q", "-m", message])
        .current_dir(dir)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("HOME", dir)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.invalid")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.invalid")
        .env("GIT_AUTHOR_DATE", &date)
        .env("GIT_COMMITTER_DATE", &date)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    git_cmd(dir, &["rev-parse", "HEAD"])
}

fn history_of(root: &Path, floor: i64) -> std::collections::BTreeMap<String, git::FileHistory> {
    let env = |_: &str| None;
    git::folder_history(root, &env, "objects/rules", floor)
        .unwrap()
        .unwrap()
}

/// r1 at 1000 (`a`), 2000 (`b`), 3000 (`c`); r2 at 2000 (added); r3 at 1000
/// then deleted at 2000 and added again at 3000; `other/` is not the folder.
fn folder_repo() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/r1.yaml", "a\n");
    write(&root, "objects/rules/r3.yaml", "x\n");
    write(&root, "other/o.yaml", "o\n");
    commit_at(&root, "one", 1000);
    write(&root, "objects/rules/r1.yaml", "b\n");
    write(&root, "objects/rules/r2.yaml", "n\n");
    std::fs::remove_file(root.join("objects/rules/r3.yaml")).unwrap();
    commit_at(&root, "two", 2000);
    write(&root, "objects/rules/r1.yaml", "c\n");
    write(&root, "objects/rules/r3.yaml", "y\n");
    commit_at(&root, "three", 3000);
    (dir, root)
}

fn texts(history: &git::FileHistory) -> Vec<(i64, Option<String>)> {
    history
        .revisions
        .iter()
        .map(|revision| {
            (
                revision.seconds,
                revision
                    .content
                    .as_ref()
                    .map(|bytes| String::from_utf8(bytes.clone()).unwrap()),
            )
        })
        .collect()
}

/// Each file of the folder, its revisions newest first with what each held, and
/// nothing of another folder.
#[test]
fn a_folders_files_have_their_revisions_newest_first() {
    let (_dir, root) = folder_repo();
    let found = history_of(&root, 0);
    assert_eq!(
        found.keys().map(String::as_str).collect::<Vec<_>>(),
        ["r1.yaml", "r2.yaml", "r3.yaml"]
    );
    // floor 0: every revision down to the first commit.
    assert_eq!(
        texts(&found["r1.yaml"]),
        [
            (3000, Some("c\n".into())),
            (2000, Some("b\n".into())),
            (1000, Some("a\n".into()))
        ]
    );
    assert!(found["r1.yaml"].complete);
    assert_eq!(texts(&found["r2.yaml"]), [(2000, Some("n\n".into()))]);
    assert!(found["r2.yaml"].complete);
    // r3 was deleted at 2000 and added again at 3000: the deletion is a
    // revision with no content.
    assert_eq!(
        texts(&found["r3.yaml"]),
        [
            (3000, Some("y\n".into())),
            (2000, None),
            (1000, Some("x\n".into()))
        ]
    );
}

/// The walk stops at the first change at or before the floor: a change at the
/// floor itself is the revision in force, one second after it is not.
#[test]
fn the_walk_ends_at_the_revision_in_force_at_the_floor() {
    let (_dir, root) = folder_repo();
    let at = |floor: i64| texts(&history_of(&root, floor)["r1.yaml"]);
    // The floor is the change's own time: that change is in force, nothing older is read.
    assert_eq!(
        at(2000),
        [(3000, Some("c\n".into())), (2000, Some("b\n".into()))]
    );
    // One second before it: the older change is in force.
    assert_eq!(
        at(1999),
        [
            (3000, Some("c\n".into())),
            (2000, Some("b\n".into())),
            (1000, Some("a\n".into()))
        ]
    );
    // After the newest change: it alone.
    assert_eq!(at(3500), [(3000, Some("c\n".into()))]);
    assert!(history_of(&root, 3500)["r1.yaml"].complete);
}

/// A shallow clone ends before the revision in force: the file's history is
/// not complete, and a revision it does hold is kept. The clone's oldest
/// commit has no parent to compare with, so it names no revision.
#[test]
fn a_shallow_clone_leaves_the_history_incomplete() {
    let (_dir, root) = folder_repo();
    let clone_dir = tempfile::tempdir().unwrap();
    let clone = dunce::canonicalize(clone_dir.path()).unwrap().join("c");
    git_cmd(
        clone_dir.path(),
        &[
            "clone",
            "-q",
            "--depth",
            "2",
            &format!("file://{}", root.display()),
            clone.to_str().unwrap(),
        ],
    );
    // The clone holds the 3000 and 2000 commits. r1 changed at 3000 (held); the
    // revision in force at 1500 was made at 1000, beyond the clone.
    let found = history_of(&clone, 1500);
    assert_eq!(texts(&found["r1.yaml"]), [(3000, Some("c\n".into()))]);
    assert!(!found["r1.yaml"].complete);
    // The clone's oldest commit (2000) is at or before this floor: it holds
    // what was in force, for a file the clone's commits changed and one they
    // did not.
    let found = history_of(&clone, 2500);
    assert_eq!(
        texts(&found["r1.yaml"]),
        [(3000, Some("c\n".into())), (2000, Some("b\n".into()))]
    );
    assert!(found["r1.yaml"].complete);
    assert_eq!(texts(&found["r2.yaml"]), [(2000, Some("n\n".into()))]);
    assert!(found["r2.yaml"].complete);
    // A floor the held revision is at or before ends the walk there.
    let found = history_of(&clone, 3000);
    assert_eq!(texts(&found["r1.yaml"]), [(3000, Some("c\n".into()))]);
    assert!(found["r1.yaml"].complete);
    // A file the held commits did not change has no revision at all, and its
    // history is incomplete: it may have changed before them.
    let found = history_of(&clone, 1500);
    assert_eq!(
        texts(&found["r2.yaml"]),
        Vec::<(i64, Option<String>)>::new()
    );
    assert!(!found["r2.yaml"].complete);
}

/// A checkout with no commit has no history.
#[test]
fn a_checkout_without_a_commit_has_no_history() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    let env = |_: &str| None;
    assert_eq!(
        git::folder_history(&root, &env, "objects/rules", 0).unwrap(),
        None
    );
}

// ---- the files a change touched, and the base's folder ------------------------------

/// `.opentide/configurations` and rules, committed (`one`), then edited (`two`):
/// a.yaml modified, b.yaml untouched, c.yaml deleted, d.yaml added, a
/// configuration file edited, a file outside both changed.
fn rules_and_configurations() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/a.yaml", "a1\n");
    write(&root, "objects/rules/b.yaml", "b1\n");
    write(&root, "objects/rules/c.yaml", "c1\n");
    write(&root, ".opentide/configurations/backtest.toml", "x1\n");
    write(
        &root,
        ".opentide/configurations/platforms/sentinel.toml",
        "s1\n",
    );
    write(&root, ".opentide/other/o.toml", "o1\n");
    write(&root, "outside.txt", "t1\n");
    commit(&root, "one");
    write(&root, "objects/rules/a.yaml", "a2\n");
    std::fs::remove_file(root.join("objects/rules/c.yaml")).unwrap();
    write(&root, "objects/rules/d.yaml", "d1\n");
    write(&root, ".opentide/configurations/backtest.toml", "x2\n");
    write(&root, "outside.txt", "t2\n");
    commit(&root, "two");
    (dir, root)
}

fn rules_changed(
    root: &Path,
    keep: &dyn Fn(&str) -> bool,
) -> (Vec<git::ChangedRule>, Option<String>) {
    let env = |_: &str| None;
    let source = git::diff_source(&env);
    git::changed_rules(root, root, &env, source, keep).unwrap()
}

fn summary(
    rules: &[git::ChangedRule],
) -> Vec<(String, git::ChangeState, Option<String>, Option<String>)> {
    rules
        .iter()
        .map(|rule| {
            (
                rule.path.clone(),
                rule.state,
                rule.base.clone(),
                rule.head.clone(),
            )
        })
        .collect()
}

/// The last commit's changes the filter keeps, sorted by path, each with its
/// state and the text its base and its head held: a modification has both, a
/// deletion only the base, an addition only the head. An untouched file is not
/// there.
#[test]
fn the_changed_rules_have_their_state_and_both_texts() {
    let (_dir, root) = rules_and_configurations();
    let (rules, note) = rules_changed(&root, &|path| path.starts_with("objects/rules/"));
    assert_eq!(note, None);
    assert_eq!(
        summary(&rules),
        [
            (
                "objects/rules/a.yaml".to_owned(),
                git::ChangeState::Modified,
                Some("a1\n".to_owned()),
                Some("a2\n".to_owned())
            ),
            (
                "objects/rules/c.yaml".to_owned(),
                git::ChangeState::Deleted,
                Some("c1\n".to_owned()),
                None
            ),
            (
                "objects/rules/d.yaml".to_owned(),
                git::ChangeState::Added,
                None,
                Some("d1\n".to_owned())
            ),
        ]
    );
}

/// The filter decides which paths come back, whatever the folder: the
/// configuration's file and the one outside are there when it keeps them, and
/// nothing is when it keeps nothing.
#[test]
fn the_filter_decides_which_changed_files_come_back() {
    let (_dir, root) = rules_and_configurations();
    let (all, _) = rules_changed(&root, &|_| true);
    let paths: Vec<&str> = all.iter().map(|rule| rule.path.as_str()).collect();
    assert_eq!(
        paths,
        [
            ".opentide/configurations/backtest.toml",
            "objects/rules/a.yaml",
            "objects/rules/c.yaml",
            "objects/rules/d.yaml",
            "outside.txt"
        ]
    );
    let (nothing, after) = rules_changed(&root, &|_| false);
    assert_eq!((nothing, after), (Vec::new(), None));
    let (one, _) = rules_changed(&root, &|path| path == "outside.txt");
    assert_eq!(
        summary(&one),
        [(
            "outside.txt".to_owned(),
            git::ChangeState::Modified,
            Some("t1\n".to_owned()),
            Some("t2\n".to_owned())
        )]
    );
}

/// A repository's first commit has no base: every file is an addition with no
/// base text.
#[test]
fn a_first_commit_adds_every_file_with_no_base() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/a.yaml", "a1\n");
    commit(&root, "one");
    let (rules, _) = rules_changed(&root, &|_| true);
    assert_eq!(
        summary(&rules),
        [(
            "objects/rules/a.yaml".to_owned(),
            git::ChangeState::Added,
            None,
            Some("a1\n".to_owned())
        )]
    );
}

/// An Azure push names no commit before it: the files are the last commit's,
/// and the note says so.
#[test]
fn the_note_of_the_diff_comes_back_with_the_rules() {
    let (_dir, root) = rules_and_configurations();
    let sha = git_cmd(&root, &["rev-parse", "HEAD"]);
    let map: HashMap<String, String> =
        [("TF_BUILD", "True"), ("BUILD_SOURCEVERSION", sha.as_str())]
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect();
    let env = move |name: &str| map.get(name).cloned();
    let source = git::diff_source(&env);
    let (rules, note) =
        git::changed_rules(&root, &root, &env, source, &|path| path == "outside.txt").unwrap();
    assert_eq!(rules.len(), 1);
    let note = note.expect("a push with no commit before it is warned");
    assert!(note.starts_with(git::LAST_COMMIT_ONLY_PREFIX), "{note}");
}

fn base_files(root: &Path, under: &str) -> Result<Option<git::BaseFiles>, GitError> {
    let env = |_: &str| None;
    let source = git::diff_source(&env);
    git::base_files(root, root, &env, source, under)
}

/// The files the **base** holds under the folder, as they were before the last
/// commit: their path relative to the workspace and their bytes, sorted, and
/// nothing outside the folder (the rules, a sibling folder, the file at the root)
/// or of the head's edits.
#[test]
fn the_base_files_are_the_folders_as_the_base_held_it() {
    let (_dir, root) = rules_and_configurations();
    let found = base_files(&root, ".opentide/configurations")
        .unwrap()
        .unwrap();
    assert_eq!(
        found,
        [
            (
                ".opentide/configurations/backtest.toml".to_owned(),
                b"x1\n".to_vec()
            ),
            (
                ".opentide/configurations/platforms/sentinel.toml".to_owned(),
                b"s1\n".to_vec()
            ),
        ]
    );
    // The folder is spelled with or without slashes.
    assert_eq!(
        base_files(&root, "/.opentide/configurations/")
            .unwrap()
            .unwrap(),
        found
    );
    // A folder the base lacks holds nothing; one whose name only starts the same
    // does not leak in.
    assert_eq!(base_files(&root, "nothing").unwrap().unwrap(), Vec::new());
    assert_eq!(
        base_files(&root, ".opentide/config").unwrap().unwrap(),
        Vec::new()
    );
}

/// With no base (a first commit) nothing is trusted: `None`, not an empty folder.
#[test]
fn the_base_files_of_a_first_commit_are_none() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, ".opentide/configurations/backtest.toml", "x1\n");
    commit(&root, "one");
    assert_eq!(base_files(&root, ".opentide/configurations").unwrap(), None);
}

/// A workspace inside a larger repository: the paths are relative to the
/// workspace, and only its own folder is read (a sibling workspace's is not).
#[test]
fn the_base_files_of_a_workspace_below_the_top_are_relative_to_it() {
    let dir = tempfile::tempdir().unwrap();
    let top = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&top, &["init", "-q", "-b", "main"]);
    write(&top, "ws/.opentide/configurations/backtest.toml", "x1\n");
    write(&top, "other/.opentide/configurations/backtest.toml", "y1\n");
    write(&top, "ws/note.txt", "n1\n");
    commit(&top, "one");
    write(&top, "ws/note.txt", "n2\n");
    commit(&top, "two");
    let found = base_files(&top.join("ws"), ".opentide/configurations")
        .unwrap()
        .unwrap();
    assert_eq!(
        found,
        [(
            ".opentide/configurations/backtest.toml".to_owned(),
            b"x1\n".to_vec()
        )]
    );
}

/// A link or a submodule the base holds in the folder is refused, naming its
/// path: its target text is not a file to trust.
#[cfg(unix)]
#[test]
fn a_link_or_a_submodule_in_the_base_folder_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "elsewhere/backtest.toml", "x1\n");
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    std::os::unix::fs::symlink(
        "../../elsewhere/backtest.toml",
        root.join(".opentide/configurations/backtest.toml"),
    )
    .unwrap();
    write(&root, "note.txt", "n1\n");
    commit(&root, "one");
    write(&root, "note.txt", "n2\n");
    commit(&root, "two");
    let Err(GitError::Refused(message)) = base_files(&root, ".opentide/configurations") else {
        panic!("a link in the base is refused");
    };
    assert!(
        message.starts_with(".opentide/configurations/backtest.toml is a link or a submodule"),
        "{message}"
    );
    // A link outside the folder is no concern of it.
    let outside = tempfile::tempdir().unwrap();
    let other = dunce::canonicalize(outside.path()).unwrap();
    git_cmd(&other, &["init", "-q", "-b", "main"]);
    write(&other, "elsewhere/x.toml", "x\n");
    std::os::unix::fs::symlink("elsewhere/x.toml", other.join("link.toml")).unwrap();
    write(&other, ".opentide/configurations/backtest.toml", "x1\n");
    commit(&other, "one");
    write(&other, "note.txt", "n");
    commit(&other, "two");
    assert_eq!(
        base_files(&other, ".opentide/configurations")
            .unwrap()
            .unwrap()
            .len(),
        1
    );
}

/// RFC 0025: an exclusion's longest lifetime counts from the HEAD commit's
/// date, and there is none outside a checkout.
#[test]
fn the_head_date_is_the_commits_utc_date() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    assert_eq!(git::head_date(&root, &|_| None), None);
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    assert_eq!(git::head_date(&root, &|_| None), None);
    write(&root, "a", "1\n");
    git_cmd(&root, &["add", "-A"]);
    git_cmd(&root, &["commit", "-q", "-m", "a"]);
    let written = git_cmd(&root, &["log", "-1", "--format=%ct"]);
    let at = jiff::Timestamp::from_second(written.parse().unwrap()).unwrap();
    assert_eq!(
        git::head_date(&root, &|_| None),
        Some(opentide_compile::exclusions::day(at))
    );
}

/// What `tree_matches_head` says of `states` in `root`, its inflight folder and
/// its local file left out.
fn states_match_head(root: &Path) -> Result<(), String> {
    git::tree_matches_head(
        root,
        &|_: &str| None,
        &["states"],
        &["states/inflight/", "states/local.json"],
    )
}

/// The work tree matches `HEAD` up to line endings, whatever it holds under a
/// skipped folder or at a skipped file; a path that only starts like a skipped
/// one is compared.
#[test]
fn the_tree_matches_head_outside_the_skipped_paths() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "states/rule.json", "a\nb\n");
    write(&root, "states/inflight/one.json", "1\n");
    write(&root, "states/inflight-old/one.json", "1\n");
    write(&root, "states/local.json", "1\n");
    commit(&root, "one");
    assert_eq!(states_match_head(&root), Ok(()));
    write(&root, "states/rule.json", "a\r\nb\r\n");
    write(&root, "states/inflight/one.json", "2\n");
    write(&root, "states/inflight/new/two.json", "2\n");
    write(&root, "states/local.json", "2\n");
    assert_eq!(states_match_head(&root), Ok(()));
    write(&root, "states/inflight-old/one.json", "2\n");
    assert_eq!(
        states_match_head(&root),
        Err("uncommitted changes: states/inflight-old/one.json".to_owned())
    );
}

/// A folder neither `HEAD` nor the work tree holds matches, as one no run has
/// written yet; a committed folder deleted from the work tree is a change.
#[test]
fn a_folder_missing_from_the_work_tree_is_compared_as_empty() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "states/rule.json", "1\n");
    commit(&root, "one");
    let matches = |folder: &str| git::tree_matches_head(&root, &|_: &str| None, &[folder], &[]);
    assert_eq!(matches("configurations"), Ok(()));
    std::fs::remove_dir_all(root.join("states")).unwrap();
    assert_eq!(
        matches("states"),
        Err("uncommitted changes: states/rule.json".to_owned())
    );
}

/// The target branch's tip: every file under the folder, at any depth, relative
/// to a workspace below the repository's top, and no file outside the folder.
#[test]
fn the_target_tips_files_are_the_folders_at_any_depth() {
    let dir = tempfile::tempdir().unwrap();
    let top = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&top, &["init", "-q", "-b", "main"]);
    write(&top, "ws/rules/b.yaml", "b\n");
    write(&top, "ws/rules/nested/a.yaml", "a\n");
    write(&top, "ws/rules-old/c.yaml", "c\n");
    write(&top, "ws/note.txt", "n\n");
    write(&top, "other/rules/d.yaml", "d\n");
    commit(&top, "one");
    git_cmd(&top, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    write(&top, "ws/rules/b.yaml", "changed since\n");
    commit(&top, "two");
    let env = |name: &str| match name {
        "GITHUB_ACTIONS" => Some("true".to_owned()),
        "GITHUB_BASE_REF" => Some("main".to_owned()),
        _ => None,
    };
    assert_eq!(
        git::target_tip_files(&top.join("ws"), &env, "rules").unwrap(),
        [
            ("rules/b.yaml".to_owned(), "b\n".to_owned()),
            ("rules/nested/a.yaml".to_owned(), "a\n".to_owned()),
        ]
    );
}

/// On a push the pushed commit is the tip, whatever `origin/main` says; on a
/// push known to be to another branch, or of a tag, the default branch's tip
/// is. A run that does not name the default branch cannot tell.
#[test]
fn a_pushs_tip_is_its_own_commit_or_the_default_branchs() {
    let dir = tempfile::tempdir().unwrap();
    let top = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&top, &["init", "-q", "-b", "main"]);
    write(&top, "rules/a.yaml", "main\n");
    commit(&top, "one");
    git_cmd(&top, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    write(&top, "rules/a.yaml", "pushed\n");
    commit(&top, "two");
    write(&top, "rules/a.yaml", "work tree\n");
    let read = |pairs: &[(&str, &str)]| {
        let env = |name: &str| {
            let pair = pairs.iter().find(|(key, _)| *key == name)?;
            Some(pair.1.to_owned())
        };
        git::target_tip_files(&top, &env, "rules").map(|files| files[0].1.clone())
    };
    let github = ("GITHUB_ACTIONS", "true");
    let push = ("GITHUB_EVENT_NAME", "push");
    let default = ("OPENTIDE_DEFAULT_BRANCH", "main");
    let on = |reference| ("GITHUB_REF", reference);
    for (pairs, text) in [
        (
            vec![github, push, on("refs/heads/main"), default],
            "pushed\n",
        ),
        (
            vec![github, push, on("refs/heads/topic"), default],
            "main\n",
        ),
        (vec![github, push, on("refs/tags/v1"), default], "main\n"),
    ] {
        assert_eq!(read(&pairs).as_deref(), Ok(text), "{pairs:?}");
    }
    for (pairs, why) in [
        (vec![github, push], "no default branch"),
        (
            vec![github, push, on("refs/heads/main")],
            "no default branch",
        ),
        (vec![github, push, on("refs/tags/v1")], "no default branch"),
        (
            vec![github, ("GITHUB_EVENT_NAME", "pull_request")],
            "no target branch",
        ),
        (vec![], "no target branch"),
    ] {
        let error = read(&pairs).unwrap_err();
        assert!(error.contains(why), "{pairs:?}: {error}");
    }
}

/// The files the commit holds and the work tree does not, under the folders
/// asked for: from a sparse index too, and in a folder outside the one the
/// search starts in. Not another folder's of a longer name, nor one that is
/// there.
#[test]
fn the_files_only_the_commit_holds_are_listed() {
    for sparse_index in ["--no-sparse-index", "--sparse-index"] {
        let dir = tempfile::tempdir().unwrap();
        let root = dunce::canonicalize(dir.path()).unwrap();
        git_cmd(&root, &["init", "-q", "-b", "main"]);
        write(&root, "ws/rules/top.yaml", "a: 1\n");
        write(&root, "ws/rules/removed.yaml", "a: 2\n");
        write(&root, "ws/rules/team/deep/r.yaml", "a: 3\n");
        write(&root, "ws/rules/team/deep/r.txt", "a: 4\n");
        write(&root, "ws/rules-old/r.yaml", "a: 5\n");
        write(&root, "shared/s.yaml", "a: 6\n");
        commit(&root, "all");
        let start = root.join("ws");
        let left_out = |folders: &[&str]| {
            let folders: Vec<PathBuf> = folders.iter().map(|folder| root.join(folder)).collect();
            git::left_out_files(&start, &|_| None, &folders, &|name| {
                name.rsplit_once('.').is_some_and(|(_, end)| end == "yaml")
            })
            .unwrap()
            .into_iter()
            .map(|file| {
                let path = file.path.strip_prefix(&root).unwrap().to_path_buf();
                let text = String::from_utf8(file.bytes.unwrap()).unwrap();
                (path.to_str().unwrap().replace('\\', "/"), text)
            })
            .collect::<Vec<_>>()
        };
        let held = |path: &str, text: &str| (path.to_owned(), text.to_owned());
        assert_eq!(left_out(&["ws/rules", "shared"]), []);
        // The files directly in ws/rules, and no other folder.
        git_cmd(
            &root,
            &[
                "sparse-checkout",
                "set",
                "--cone",
                sparse_index,
                "ws/rules/none",
            ],
        );
        std::fs::remove_file(root.join("ws/rules/removed.yaml")).unwrap();
        let removed = held("ws/rules/removed.yaml", "a: 2\n");
        let deep = held("ws/rules/team/deep/r.yaml", "a: 3\n");
        let shared = held("shared/s.yaml", "a: 6\n");
        let old = held("ws/rules-old/r.yaml", "a: 5\n");
        assert_eq!(left_out(&["ws/rules"]), [removed.clone(), deep.clone()]);
        assert_eq!(
            left_out(&["ws/rules", "ws/rules/team", "shared"]),
            [shared.clone(), removed.clone(), deep.clone()]
        );
        assert_eq!(
            left_out(&["ws/rules/team/deep"]),
            std::slice::from_ref(&deep)
        );
        // The repository itself, and a folder outside it.
        assert_eq!(left_out(&[""]), [shared, removed, deep, old]);
        assert_eq!(left_out(&["../elsewhere"]), []);
    }
}

/// A link reads as the file of the commit it leads to; one that leads to
/// anything else has no known content.
#[cfg(unix)]
#[test]
fn a_link_only_the_commit_holds_reads_as_its_target() {
    use std::os::unix::fs::symlink;
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "shared/r.yaml", "a: 1\n");
    write(&root, "rules/kept.yaml", "a: 2\n");
    for (name, target) in [
        ("a.yaml", ".././shared//r.yaml"),
        ("b.yaml", "a.yaml"),
        ("c.yaml", "/shared/r.yaml"),
        ("d.yaml", "../../shared/r.yaml"),
        ("e.txt", "../shared/r.yaml"),
        ("f.txt", "../shared"),
    ] {
        symlink(target, root.join("rules").join(name)).unwrap();
    }
    commit(&root, "links");
    for name in ["a.yaml", "b.yaml", "c.yaml", "d.yaml", "e.txt", "f.txt"] {
        std::fs::remove_file(root.join("rules").join(name)).unwrap();
    }
    let yaml = |name: &str| name.rsplit_once('.').is_some_and(|(_, end)| end == "yaml");
    let files = git::left_out_files(&root, &|_| None, &[root.join("rules")], &yaml).unwrap();
    let files: Vec<(String, Option<&[u8]>)> = (files.iter())
        .map(|file| {
            let name = file.path.file_name().unwrap().to_str().unwrap();
            (name.to_owned(), file.bytes.as_deref())
        })
        .collect();
    let unknown = |name: &str| (name.to_owned(), None);
    assert_eq!(
        files,
        [
            ("a.yaml".to_owned(), Some(&b"a: 1\n"[..])),
            unknown("b.yaml"),
            unknown("c.yaml"),
            unknown("d.yaml"),
            unknown("f.txt"),
        ]
    );
}

#[test]
fn no_file_is_left_out_without_a_commit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let ceiling = root.parent().unwrap().to_string_lossy().into_owned();
    let env = move |name: &str| (name == "GIT_CEILING_DIRECTORIES").then(|| ceiling.clone());
    let folders = [root.clone()];
    let list = || git::left_out_files(&root, &env, &folders, &|_| true).unwrap();
    assert_eq!(list(), []);
    git_cmd(&root, &["init", "-q"]);
    assert_eq!(list(), []);
}

/// A repository of SHA-256 names is not read: its commit is unknown, which is
/// not one that holds nothing.
#[test]
fn a_commit_that_does_not_read_is_an_error() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "--object-format=sha256"]);
    write(&root, "rules/a.yaml", "a: 1\n");
    commit(&root, "all");
    let folders = [root.join("rules")];
    assert!(git::left_out_files(&root, &|_| None, &folders, &|_| true).is_err());
}

/// Scratch output is no rule (#4730), at the top of the folder or below it.
#[test]
fn debug_files_are_not_rule_paths() {
    let paths = [
        "objects/rules/a.yaml",
        "objects/rules/a.debug.yaml",
        "objects/rules/team/b.yml",
        "objects/rules/team/b.debug.yml",
    ]
    .map(str::to_owned);
    let dir = tempfile::tempdir().unwrap();
    git_cmd(dir.path(), &["init", "-q"]);
    let rules = dir.path().join("objects/rules");
    let folder =
        git::folder_in_checkout(dir.path(), dir.path(), &|_| None, &rules, "objects/rules");
    let (top, nested) = git::split_rule_paths(&paths, &folder);
    assert_eq!(top, ["objects/rules/a.yaml"]);
    assert_eq!(nested, ["objects/rules/team/b.yml"]);
}

/// `exclusion_lifetime`'s base (exclusions, "Expiry"): the merge base of HEAD
/// with the default branch, as `origin` or the clone holds it.
#[test]
fn the_lifetime_base_is_the_merge_base_with_the_default_branch() {
    use opentide_workspace::validate::Committed;
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let none = |_: &str| None;
    assert!(git::base_revision(&root, &none).is_none(), "no checkout");
    git_cmd(&root, &["init", "-q", "-b", "trunk"]);
    assert!(git::base_revision(&root, &none).is_none(), "no commit");
    write(&root, "rules/a.yaml", "needle: one\n");
    write(&root, "rules/b.txt", "needle\n");
    let named = format!("metadata:\n  uuid: \"{UUID}\"\n");
    write(&root, "rules/named.yaml", &named);
    write(&root, "rules/named.txt", &named);
    git_cmd(&root, &["add", "-A"]);
    git_cmd(&root, &["commit", "-q", "-m", "a"]);
    assert!(
        git::base_revision(&root, &none).is_none(),
        "no default branch"
    );
    // On the default branch the base is HEAD.
    git_cmd(&root, &["branch", "-m", "main"]);
    let base = git::base_revision(&root, &none).expect("main");
    assert_eq!(
        base.file(&root.join("rules/a.yaml")),
        Committed::Text("needle: one\n".to_owned())
    );
    // Commits of a branch are not in the base.
    git_cmd(&root, &["switch", "-q", "-c", "feature"]);
    write(&root, "rules/a.yaml", "needle: two\n");
    write(&root, "rules/c.yaml", "needle: new\n");
    git_cmd(&root, &["add", "-A"]);
    git_cmd(&root, &["commit", "-q", "-m", "b"]);
    let base = git::base_revision(&root, &none).expect("merge base");
    assert_eq!(
        base.file(&root.join("rules/a.yaml")),
        Committed::Text("needle: one\n".to_owned())
    );
    assert_eq!(base.file(&root.join("rules/c.yaml")), Committed::Absent);
    assert_eq!(base.file(&root.join("new/d.yaml")), Committed::Unknown);
    assert_eq!(
        base.file(root.parent().unwrap().join("e.yaml").as_path()),
        Committed::Unknown
    );
    assert_eq!(base.holding(UUID), std::slice::from_ref(&named));
    assert_eq!(base.holding(&UUID.to_uppercase()), [named]);
    assert!(base.holding(&UUID.replace('a', "b")).is_empty());
    // A default branch the CI names, and the checkout does not hold.
    let named = |name: &str| (name == git::DEFAULT_BRANCH_ENV).then(|| "release".to_owned());
    assert!(git::base_revision(&root, &named).is_none());
    // A kept base is not the next commit's: HEAD and the default branch are
    // read on each call.
    git_cmd(&root, &["switch", "-q", "main"]);
    let base = git::base_revision(&root, &none).expect("main");
    assert_eq!(
        base.file(&root.join("rules/a.yaml")),
        Committed::Text("needle: one\n".to_owned())
    );
    git_cmd(&root, &["merge", "-q", "--ff-only", "feature"]);
    let base = git::base_revision(&root, &none).expect("main, moved");
    assert_eq!(
        base.file(&root.join("rules/a.yaml")),
        Committed::Text("needle: two\n".to_owned())
    );
}

/// `validate`'s compile check reads the merge base of a repository, which an
/// exclusion's longest lifetime is judged against.
#[test]
fn the_compile_check_reads_the_lifetime_base_of_a_repository() {
    use opentide_workspace::validate::{Committed, CompileCheck};
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.yaml", "one\n");
    git_cmd(&root, &["add", "-A"]);
    git_cmd(&root, &["commit", "-q", "-m", "a"]);
    write(&root, "a.yaml", "two\n");
    let read = opentide_compile::validate::Compilers.read_base().unwrap();
    // The default branch is the one the run's CI names, which this repository
    // does not hold: read as the run reads it.
    let run = |name: &str| std::env::var(name).ok();
    let committed = |base: Option<Box<dyn opentide_workspace::validate::BaseRevision>>| {
        base.map(|base| base.file(&root.join("a.yaml")))
    };
    let found = committed(read(&root));
    assert_eq!(found, committed(git::base_revision(&root, &run)));
    if run("CI").is_none() {
        assert_eq!(found, Some(Committed::Text("one\n".to_owned())));
    }
}

const UUID: &str = "0a0a0a0a-1111-4222-8333-444444444444";

/// On the default branch the merge base of a push is the pushed commit
/// itself, so the base is the commit the branch held before the push.
#[test]
fn the_lifetime_base_of_a_push_to_the_default_branch_is_the_commit_before_it() {
    use opentide_workspace::validate::Committed;
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.yaml", "one\n");
    let first = commit(&root, "one");
    write(&root, "a.yaml", "two\n");
    commit(&root, "two");
    write(&root, "a.yaml", "three\n");
    commit(&root, "three");

    let event = root.join("event.json");
    let held = |env: git::Env<'_>| {
        git::base_revision(&root, env)
            .expect("a base")
            .file(&root.join("a.yaml"))
    };
    let github = |name: &str| match name {
        "GITHUB_ACTIONS" => Some("true".to_owned()),
        "GITHUB_EVENT_NAME" => Some("push".to_owned()),
        "GITHUB_EVENT_PATH" => Some(event.display().to_string()),
        _ => None,
    };
    let pushed = Committed::Text("three\n".to_owned());
    let before = |sha: &str| {
        std::fs::write(&event, format!("{{\"before\": \"{sha}\"}}")).unwrap();
    };
    before(&first);
    assert_eq!(held(&github), Committed::Text("one\n".to_owned()));
    // A new branch, or a commit the checkout does not hold: the merge base.
    for unusable in ["0".repeat(40), "1".repeat(40)] {
        before(&unusable);
        assert_eq!(held(&github), pushed, "{unusable}");
    }
    let gitlab = |name: &str| match name {
        "CI" => Some("true".to_owned()),
        "CI_COMMIT_BEFORE_SHA" => Some(first.clone()),
        _ => None,
    };
    assert_eq!(held(&gitlab), Committed::Text("one\n".to_owned()));
    // A branch of its own keeps its merge base, whatever a push held before.
    git_cmd(&root, &["switch", "-q", "-c", "feature"]);
    write(&root, "a.yaml", "four\n");
    commit(&root, "four");
    before(&first);
    assert_eq!(held(&github), pushed);
}

// ---- unusual repositories ------------------------------------------------------

/// `GIT_DIR` may name a gitfile (`gitdir: <path>`), as a submodule or a linked
/// worktree has one: the repository it names is read. A gitfile that says
/// something else names none.
#[test]
fn git_dir_naming_a_gitfile_is_followed() {
    let (_dir, root) = three_steps();
    let other = tempfile::tempdir().unwrap();
    let work = dunce::canonicalize(other.path()).unwrap();
    let link = work.join("gitfile");
    let git_dir = root.join(".git");
    std::fs::write(&link, format!("gitdir: {}\n", git_dir.display())).unwrap();
    let pairs = [
        ("GIT_DIR", link.display().to_string()),
        ("GIT_WORK_TREE", work.display().to_string()),
    ];
    assert_eq!(
        git::discover_with(&work, &env_of(&pairs)),
        Some((work.clone(), git_dir))
    );
    std::fs::write(&link, "nonsense\n").unwrap();
    assert_eq!(git::discover_with(&work, &env_of(&pairs)), None);
}

/// `GIT_CEILING_DIRECTORIES`: an entry's links are resolved, except after an
/// empty entry, where git takes it as written.
#[cfg(unix)]
#[test]
fn a_ceiling_after_an_empty_entry_is_taken_as_written() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let repo = root.join("repo");
    let below = repo.join("below");
    std::fs::create_dir_all(&below).unwrap();
    git_cmd(&repo, &["init", "-q", "-b", "main"]);
    let alias = root.join("alias");
    std::os::unix::fs::symlink(&repo, &alias).unwrap();
    let found = |ceilings: String| {
        let pairs = [("GIT_CEILING_DIRECTORIES", ceilings)];
        git::worktree(&below, &env_of(&pairs))
    };
    assert_eq!(found(alias.display().to_string()), None);
    assert_eq!(found(format!(":{}", alias.display())), Some(repo.clone()));
}

/// The message of a run that cannot open the repository at `root`.
fn cannot_open(root: &Path) -> String {
    format!("Could not open the git repository at {}: ", root.display())
}

/// The run's `GIT_DIR` naming the `.git` of `root`, which is then not
/// searched for.
fn git_dir_of(root: &Path) -> impl Fn(&str) -> Option<String> {
    let git_dir = root.join(".git").display().to_string();
    move |name: &str| (name == "GIT_DIR").then(|| git_dir.clone())
}

/// An empty `commondir` names no shared repository: git stops there, and so
/// does every lookup that opens the repository `GIT_DIR` names.
#[test]
fn an_empty_commondir_is_a_repository_that_does_not_open() {
    let h = history();
    let env = git_dir_of(&h.root);
    assert!(git::hooks_layout(&h.root, &env).is_some());
    std::fs::write(h.root.join(".git/commondir"), "").unwrap();
    let error = git::changed_paths(&h.root, &h.root, &env, DiffSource::LastCommit).unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.starts_with(&cannot_open(&h.root)) && message.contains("empty path")),
        "{error:?}"
    );
    assert_eq!(
        git::head_is_default_tip(&h.root, &env),
        Err(error.message())
    );
    assert_eq!(git::hooks_layout(&h.root, &env), None);
}

/// A `commondir` that names a folder with no objects does not open either.
#[test]
fn a_commondir_without_objects_is_a_repository_that_does_not_open() {
    let h = history();
    std::fs::write(h.root.join(".git/commondir"), "../elsewhere\n").unwrap();
    let env = git_dir_of(&h.root);
    let error = git::changed_paths(&h.root, &h.root, &env, DiffSource::LastCommit).unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.starts_with(&cannot_open(&h.root)) && message.contains("wasn't a directory")),
        "{error:?}"
    );
}

/// An object id names a commit through any number of annotated tags; a blob's
/// id names none.
#[test]
fn an_annotated_tag_named_by_its_id_is_its_commit() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["tag", "-a", "v1", "-m", "one", "HEAD~1"]);
    git_cmd(&root, &["tag", "-a", "v2", "-m", "two", "v1"]);
    let second = ("0".to_owned(), "1".to_owned());
    for tag in ["v1", "v2"] {
        let id = git_cmd(&root, &["rev-parse", tag]);
        assert_eq!(sides(&root, &id).unwrap(), second, "{tag}");
    }
    let blob = git_cmd(&root, &["rev-parse", "HEAD:w/a.json"]);
    assert_eq!(
        sides(&root, &blob).unwrap_err().message(),
        format!("Could not find git commit {blob}: {blob} is not a commit")
    );
}

/// With a detached HEAD, `@{n}` reads HEAD's reflog, not the branch's.
#[test]
fn a_detached_heads_reflog_is_its_own() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["checkout", "-q", "--detach", "HEAD~1"]);
    // HEAD held the last commit before; `main` held the one before that.
    assert_eq!(
        sides(&root, "@{1}").unwrap(),
        ("1".to_owned(), "2".to_owned())
    );
    assert_eq!(
        sides(&root, "main@{1}").unwrap(),
        ("0".to_owned(), "1".to_owned())
    );
}

/// A reflog that is damaged, missing or empty is named in the refusal.
#[test]
fn a_reflog_that_cannot_be_used_says_which_and_why() {
    let (_dir, root) = three_steps();
    let branch = root.join(".git/logs/refs/heads/main");
    let refused = |rev: &str| sides(&root, rev).unwrap_err().message();
    std::fs::write(&branch, "not a reflog line\n").unwrap();
    let damaged = refused("main@{1}");
    let prefix =
        "Could not find git commit main@{1}: could not read the reflog of refs/heads/main: ";
    assert!(
        damaged.starts_with(prefix) && damaged.len() > prefix.len(),
        "{damaged}"
    );
    std::fs::write(&branch, "").unwrap();
    assert_eq!(
        refused("main@{2000-01-01}"),
        "Could not find git commit main@{2000-01-01}: the reflog of refs/heads/main is empty"
    );
    std::fs::remove_file(&branch).unwrap();
    assert_eq!(
        refused("main@{1}"),
        "Could not find git commit main@{1}: refs/heads/main has no reflog"
    );
}

/// Entries git expired: the value before the oldest one left is still `@{n}`,
/// one past them, and what a date before every entry names.
#[test]
fn an_expired_reflog_still_names_the_value_before_its_oldest_entry() {
    let (_dir, root) = three_steps();
    write(&root, "w/a.json", "3");
    commit(&root, "third");
    let log = root.join(".git/logs/refs/heads/main");
    let text = std::fs::read_to_string(&log).unwrap();
    let kept: Vec<&str> = text.lines().skip(2).collect();
    assert_eq!(kept.len(), 2);
    std::fs::write(&log, format!("{}\n", kept.join("\n"))).unwrap();
    let second = ("0".to_owned(), "1".to_owned());
    assert_eq!(sides(&root, "main@{2}").unwrap(), second);
    assert_eq!(sides(&root, "main@{2000-01-01}").unwrap(), second);
}

/// A short id two objects share names neither.
#[test]
fn an_ambiguous_short_id_names_no_commit() {
    let (_dir, root) = three_steps();
    // Both blob ids start with `6d80`.
    for text in ["ambiguous 83\n", "ambiguous 258\n"] {
        write(&root, "blob", text);
        let id = git_cmd(&root, &["hash-object", "-w", "blob"]);
        assert!(id.starts_with("6d80"), "{id}");
    }
    assert_eq!(
        sides(&root, "6d80").unwrap_err().message(),
        "Could not find git commit 6d80"
    );
}

/// A folder of the object store that cannot be read refuses a short id
/// rather than say what the rest holds.
#[cfg(unix)]
#[test]
fn a_short_id_in_a_damaged_object_store_names_no_commit() {
    let (_dir, root) = three_steps();
    // A folder that holds no object yet (ids differ from run to run).
    let name = (0..=255)
        .map(|byte| format!("{byte:02x}"))
        .find(|name| !root.join(".git/objects").join(name).exists())
        .unwrap();
    std::os::unix::fs::symlink(&name, root.join(".git/objects").join(&name)).unwrap();
    let short = format!("{name}00");
    assert_eq!(
        sides(&root, &short).unwrap_err().message(),
        format!("Could not find git commit {short}")
    );
}

/// `@{-1}` may be a commit (a detached checkout), or a branch that is gone.
#[test]
fn the_previous_checkout_may_be_a_commit_or_a_deleted_branch() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["checkout", "-q", "--detach", "HEAD~1"]);
    git_cmd(&root, &["checkout", "-q", "main"]);
    assert_eq!(
        sides(&root, "@{-1}").unwrap(),
        ("0".to_owned(), "1".to_owned())
    );
    git_cmd(&root, &["checkout", "-q", "-b", "gone"]);
    git_cmd(&root, &["checkout", "-q", "main"]);
    git_cmd(&root, &["branch", "-q", "-D", "gone"]);
    assert_eq!(
        sides(&root, "@{-1}").unwrap_err().message(),
        "Could not find git commit @{-1}: the branch checked out before, gone, no longer exists"
    );
}

/// The loose object file of `id`, deleted.
fn remove_object(root: &Path, id: &str) {
    std::fs::remove_file(root.join(".git/objects").join(&id[..2]).join(&id[2..])).unwrap();
}

/// `<rev>^{object}` is the commit when the store holds it, and nothing when a
/// parent step leads to an object it does not.
#[test]
fn an_object_peel_needs_the_object() {
    let (_dir, root) = three_steps();
    assert_eq!(
        sides(&root, "HEAD~1^{object}").unwrap(),
        ("0".to_owned(), "1".to_owned())
    );
    let parent = git_cmd(&root, &["rev-parse", "HEAD~1"]);
    remove_object(&root, &parent);
    assert_eq!(
        sides(&root, "HEAD~1^{object}").unwrap_err().message(),
        "Could not find git commit HEAD~1^{object}"
    );
}

/// A full clone that lost the parent says which commit is missing, and does
/// not blame a shallow checkout.
#[test]
fn a_missing_parent_in_a_full_clone_is_named() {
    let h = history();
    remove_object(&h.root, &h.b);
    let expected = GitError::Failed(format!("Could not find git commit {}", h.b));
    assert_eq!(changed(&h.root, &[]).unwrap_err(), expected);
    assert_eq!(
        git::commit_changes(&h.root, &no_env, "HEAD", "objects").unwrap_err(),
        expected
    );
}

/// A depth-1 clone of the repository at `source`, in `into`.
fn shallow_clone_of(source: &Path, into: &Path) -> PathBuf {
    let shallow = dunce::canonicalize(into).unwrap().join("shallow");
    let path = source.to_string_lossy().replace('\\', "/");
    let url = format!("file:///{}", path.trim_start_matches('/'));
    git_cmd(
        into,
        &[
            "clone",
            "-q",
            "--depth",
            "1",
            &url,
            &shallow.to_string_lossy(),
        ],
    );
    shallow
}

/// `OPENTIDE_PUSH_BASE` a shallow clone does not hold: a usage error that says
/// to fetch the history.
#[test]
fn a_push_base_a_shallow_clone_does_not_hold_says_to_fetch_history() {
    let h = history();
    let dir = tempfile::tempdir().unwrap();
    let shallow = shallow_clone_of(&h.root, dir.path());
    let error = changed(
        &shallow,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_SHA", &h.m),
            ("OPENTIDE_PUSH_BASE", &h.a),
        ],
    )
    .unwrap_err();
    assert_eq!(error.exit_code(), 2);
    assert!(
        matches!(&error, GitError::PushBase(message) if message.starts_with(&format!(
            "OPENTIDE_PUSH_BASE={} is not a commit of this checkout: the checkout is shallow, so it does not hold it.",
            h.a
        ))),
        "{error:?}"
    );
}

/// A pull request between branches with no commit in common has no base.
#[test]
fn a_pull_request_of_unrelated_histories_has_no_base() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    git_cmd(&root, &["checkout", "-q", "--orphan", "alone"]);
    commit(&root, "alone");
    git_cmd(&root, &["update-ref", "refs/remotes/origin/alone", "HEAD"]);
    let error = changed(
        &root,
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
            ("GITHUB_BASE_REF", "main"),
            ("GITHUB_HEAD_REF", "alone"),
        ],
    )
    .unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.starts_with("You may not have a sufficient Checkout Depth")),
        "{error:?}"
    );
}

/// An Azure Pipelines pull request without its branch variables says which
/// are missing.
#[test]
fn an_azure_pull_request_needs_its_branch_variables() {
    let h = history();
    let error = changed(
        &h.root,
        &[("TF_BUILD", "True"), ("BUILD_REASON", "PullRequest")],
    )
    .unwrap_err();
    assert_eq!(
        error,
        GitError::Failed(
            "Expected to find SYSTEM_PULLREQUEST_SOURCEBRANCH and \
             SYSTEM_PULLREQUEST_TARGETBRANCHNAME | Ensure this is running in a Pull Request \
             pipeline"
                .to_owned()
        )
    );
}

/// A push that creates its branch, or one of the first commit, reads the run's
/// commit, which must be named.
#[test]
fn a_push_of_a_whole_tree_or_a_root_commit_needs_the_runs_commit() {
    let (_dir, root) = three_steps();
    let needs = GitError::Failed("GITHUB_SHA is required to compute the changed rules".into());
    let event = root.join("event.json");
    std::fs::write(&event, format!("{{\"before\": \"{}\"}}", "0".repeat(40))).unwrap();
    let event = event.display().to_string();
    let created = [("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_PATH", &event)];
    assert_eq!(changed(&root, &created).unwrap_err(), needs);
    let first = tempfile::tempdir().unwrap();
    let first = dunce::canonicalize(first.path()).unwrap();
    git_cmd(&first, &["init", "-q", "-b", "main"]);
    write(&first, "a.yaml", "a\n");
    commit(&first, "first");
    assert_eq!(
        changed(&first, &[("GITHUB_ACTIONS", "true")]).unwrap_err(),
        needs
    );
}

/// A commit whose tree is gone is an error, not an empty diff.
#[test]
fn a_tree_that_cannot_be_read_fails_the_diff() {
    let (_dir, root) = three_steps();
    let tree = git_cmd(&root, &["rev-parse", "HEAD^{tree}"]);
    remove_object(&root, &tree);
    let error = changed(&root, &[]).unwrap_err();
    assert!(
        matches!(&error, GitError::Failed(message) if message.starts_with(&format!("Could not find git object {tree}: "))),
        "{error:?}"
    );
}

/// A run folder whose path cannot be resolved (a link to itself), with the
/// repository named by the environment: the pathspec is read from the top.
#[cfg(unix)]
#[test]
fn a_pathspec_from_an_unresolvable_folder_is_read_from_the_top() {
    let (_dir, root) = three_steps();
    let around = tempfile::tempdir().unwrap();
    let looped = around.path().join("loop");
    std::os::unix::fs::symlink("loop", &looped).unwrap();
    let pairs = [
        ("GIT_DIR", root.join(".git").display().to_string()),
        ("GIT_WORK_TREE", root.display().to_string()),
    ];
    let paths: Vec<String> = git::commit_changes(&looped, &env_of(&pairs), "HEAD", "w")
        .unwrap()
        .into_iter()
        .map(|change| change.path)
        .collect();
    assert_eq!(paths, ["w/a.json"]);
}

/// Before the first commit nothing changed: no rule and no note.
#[test]
fn a_checkout_without_a_commit_has_no_changed_rules_and_no_base_files() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "objects/rules/a.yaml", "a\n");
    let (rules, note) = rules_changed(&root, &|_| true);
    assert_eq!((rules, note), (Vec::new(), None));
    assert_eq!(base_files(&root, "objects").unwrap(), None);
}

/// A commit dated at the epoch has no date a lifetime counts from: no base.
#[test]
fn a_head_commit_dated_at_the_epoch_has_no_base() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.yaml", "one\n");
    commit_at(&root, "epoch", 0);
    assert!(git::base_revision(&root, &|_| None).is_none());
    write(&root, "a.yaml", "two\n");
    commit_at(&root, "a second later", 1);
    assert!(git::base_revision(&root, &|_| None).is_some());
}

/// Azure Pipelines names no commit before a push, so the base of one to the
/// default branch is the merge base (HEAD); `OPENTIDE_PUSH_BASE` names it.
#[test]
fn the_lifetime_base_of_an_azure_push_is_head_unless_the_push_base_names_one() {
    use opentide_workspace::validate::Committed;
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.yaml", "one\n");
    let first = commit(&root, "one");
    write(&root, "a.yaml", "two\n");
    commit(&root, "two");
    write(&root, "a.yaml", "three\n");
    commit(&root, "three");
    let held = |push_base: Option<&str>| {
        let env = |name: &str| match name {
            "TF_BUILD" => Some("True".to_owned()),
            "OPENTIDE_PUSH_BASE" => push_base.map(str::to_owned),
            _ => None,
        };
        git::base_revision(&root, &env)
            .expect("a base")
            .file(&root.join("a.yaml"))
    };
    assert_eq!(held(None), Committed::Text("three\n".to_owned()));
    assert_eq!(held(Some(&first)), Committed::Text("one\n".to_owned()));
}

/// A rule file of the base that names `UUID`.
fn named_rule(name: &str) -> String {
    format!("name: {name}\nmetadata:\n  uuid: {UUID}\n")
}

/// A base whose objects cannot be read answers that it does not know, and
/// reads again once they can.
#[test]
fn a_base_that_cannot_be_read_is_unknown_and_read_again() {
    use opentide_workspace::validate::Committed;
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    let text = named_rule("kept");
    write(&root, "rules/a.yaml", &text);
    write(&root, "rules/b.yaml", "name: b\n");
    commit(&root, "one");
    let base = git::base_revision(&root, &|_| None).expect("main");
    let tree = git_cmd(&root, &["rev-parse", "HEAD:rules"]);
    let object = root.join(".git/objects").join(&tree[..2]).join(&tree[2..]);
    let aside = root.join("aside");
    std::fs::rename(&object, &aside).unwrap();
    let a = root.join("rules/a.yaml");
    assert_eq!(base.file(&a), Committed::Unknown);
    assert_eq!(base.holding(UUID), Vec::<String>::new());
    std::fs::rename(&aside, &object).unwrap();
    assert_eq!(base.file(&a), Committed::Text(text.clone()));
    assert_eq!(base.holding(UUID), std::slice::from_ref(&text));
    // Another repository read on this thread: the first one is opened again,
    // and its object store is gone.
    let (_other, second) = three_steps();
    assert!(git::base_revision(&second, &|_| None).is_some());
    std::fs::rename(root.join(".git/objects"), root.join(".git/moved")).unwrap();
    assert_eq!(base.file(&root.join("rules/b.yaml")), Committed::Unknown);
}

/// The files of a base that name a rule are the workspace's own, and one that
/// cannot be read does not hide the others.
#[test]
fn the_base_files_holding_a_uuid_are_the_workspaces() {
    let dir = tempfile::tempdir().unwrap();
    let top = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&top, &["init", "-q", "-b", "main"]);
    let mine = named_rule("mine");
    write(&top, "ws/rules/a.yaml", &mine);
    write(&top, "ws/rules/broken.yaml", &named_rule("broken"));
    write(&top, "other/rules/a.yaml", &named_rule("other"));
    commit(&top, "one");
    let broken = git_cmd(&top, &["rev-parse", "HEAD:ws/rules/broken.yaml"]);
    remove_object(&top, &broken);
    let base = git::base_revision(&top.join("ws"), &|_| None).expect("main");
    assert_eq!(base.holding(UUID), [mine]);
}

/// The history of a folder of a workspace below the repository's top.
#[test]
fn the_history_of_a_workspace_below_the_top_reads_its_own_folder() {
    let dir = tempfile::tempdir().unwrap();
    let top = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&top, &["init", "-q", "-b", "main"]);
    write(&top, "ws/rules/a.yaml", "a\n");
    write(&top, "rules/top.yaml", "t\n");
    commit(&top, "one");
    let found = git::folder_history(&top.join("ws"), &|_| None, "rules", 0)
        .unwrap()
        .unwrap();
    assert_eq!(found.keys().collect::<Vec<_>>(), ["a.yaml"]);
}

/// `HEAD` must be compared with the whole working tree when asked for the
/// workspace itself, at any depth.
#[test]
fn the_whole_workspace_is_compared_with_head() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.txt", "a\n");
    write(&root, "sub/b.txt", "b\n");
    commit(&root, "one");
    let matches = || git::tree_matches_head(&root, &|_| None, &[""], &[]);
    assert_eq!(matches(), Ok(()));
    write(&root, "sub/b.txt", "edited\n");
    assert_eq!(matches(), Err("uncommitted changes: sub/b.txt".to_owned()));
}

/// A folder to compare that is a file now, or holds a link, is not compared
/// as matching.
#[cfg(unix)]
#[test]
fn a_folder_that_is_a_file_or_holds_a_link_does_not_match_head() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "states/rule.json", "1\n");
    write(&root, "other.txt", "1\n");
    commit(&root, "one");
    let link = root.join("states/link.json");
    std::os::unix::fs::symlink("../other.txt", &link).unwrap();
    assert_eq!(
        states_match_head(&root),
        Err("states/link.json is a link".to_owned())
    );
    std::fs::remove_dir_all(root.join("states")).unwrap();
    write(&root, "states", "a file now\n");
    let error = states_match_head(&root).unwrap_err();
    assert!(
        error.starts_with(&format!(
            "{} could not be read (",
            root.join("states").display()
        )),
        "{error}"
    );
}

/// A link committed under the folder is refused at the tip, and at `HEAD`.
#[cfg(unix)]
#[test]
fn a_committed_link_under_the_folder_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "other.txt", "1\n");
    std::fs::create_dir_all(root.join("states")).unwrap();
    std::os::unix::fs::symlink("../other.txt", root.join("states/link.json")).unwrap();
    commit(&root, "one");
    git_cmd(&root, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    assert_eq!(
        git::target_tip_files(&root, &request_to_main, "states").unwrap_err(),
        "states/link.json is a link or a submodule at refs/remotes/origin/main"
    );
    assert_eq!(
        states_match_head(&root),
        Err("states/link.json is a link or a submodule at HEAD".to_owned())
    );
}

/// A GitHub pull request to `main`.
fn request_to_main(name: &str) -> Option<String> {
    match name {
        "GITHUB_ACTIONS" => Some("true".to_owned()),
        "GITHUB_BASE_REF" => Some("main".to_owned()),
        _ => None,
    }
}

/// The empty folder is the whole workspace: every file of it at the tip, and
/// none of a sibling's.
#[test]
fn the_tips_files_of_the_empty_folder_are_the_workspaces() {
    let dir = tempfile::tempdir().unwrap();
    let top = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&top, &["init", "-q", "-b", "main"]);
    write(&top, "ws/a.txt", "a\n");
    write(&top, "ws/sub/b.txt", "b\n");
    write(&top, "other/c.txt", "c\n");
    commit(&top, "one");
    git_cmd(&top, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    assert_eq!(
        git::target_tip_files(&top.join("ws"), &request_to_main, "").unwrap(),
        [
            ("a.txt".to_owned(), "a\n".to_owned()),
            ("sub/b.txt".to_owned(), "b\n".to_owned()),
        ]
    );
}

/// `GIT_DIR` and `GIT_WORK_TREE` naming a repository the workspace is not
/// inside: its files are not read.
#[test]
fn a_workspace_outside_its_repository_is_refused() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    let other = tempfile::tempdir().unwrap();
    let outside = dunce::canonicalize(other.path()).unwrap();
    let env = |name: &str| match name {
        "GIT_DIR" => Some(root.join(".git").display().to_string()),
        "GIT_WORK_TREE" => Some(root.display().to_string()),
        _ => request_to_main(name),
    };
    assert_eq!(
        git::target_tip_files(&outside, &env, "w").unwrap_err(),
        format!(
            "the workspace {} is not inside its repository {}",
            outside.display(),
            root.display()
        )
    );
}

/// A folder with no folder above it on disk is passed over, and the others are
/// still read.
#[test]
fn a_folder_that_is_nowhere_does_not_stop_the_left_out_files() {
    let (_dir, root) = three_steps();
    std::fs::remove_file(root.join("w/a.json")).unwrap();
    let folders = [root.join("w"), PathBuf::from("no-such-folder/below")];
    let files = git::left_out_files(&root, &|_| None, &folders, &|_| true).unwrap();
    let paths: Vec<&Path> = files.iter().map(|file| file.path.as_path()).collect();
    assert_eq!(paths, [root.join("w/a.json")]);
}

/// `--since refs/...` is the reference of that name, never a branch that
/// spells it, and one that names no commit is refused.
#[test]
fn since_a_full_reference_name_is_read_as_written() {
    let (_dir, root) = three_steps();
    let tree = git_cmd(&root, &["rev-parse", "HEAD^{tree}"]);
    git_cmd(&root, &["update-ref", "refs/tags/tree", &tree]);
    git_cmd(
        &root,
        &["update-ref", "refs/heads/refs/tags/tree", "HEAD~1"],
    );
    let since = git::changed_through_head(&root, &root, &|_| None, Some("refs/tags/tree"));
    assert_eq!(
        since.unwrap_err(),
        GitError::Failed(format!("Object {tree} is not a commit"))
    );
}

/// A `packed-refs` that does not read lists no branch: not the loose ones
/// alone.
#[test]
fn a_damaged_packed_refs_lists_no_branch() {
    let (_dir, root) = three_steps();
    assert_eq!(git::local_branches(&root, &no_env), ["main"]);
    std::fs::write(root.join(".git/packed-refs"), "garbage\n").unwrap();
    assert!(git::local_branches(&root, &no_env).is_empty());
}

/// Without `HOME` and `USERPROFILE`, the home folder is `HOMEDRIVE` then
/// `HOMEPATH`, as Windows names it.
#[test]
fn the_home_folder_is_read_from_homedrive_and_homepath() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    write(
        &root,
        "home/.gitconfig",
        "[user]\n\tname = from-the-drive\n",
    );
    let env = |name: &str| match name {
        "HOMEDRIVE" => Some(root.display().to_string()),
        "HOMEPATH" => Some("/home".to_owned()),
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        "GIT_CEILING_DIRECTORIES" => Some(root.parent().unwrap().display().to_string()),
        _ => None,
    };
    assert_eq!(
        git::config_value(&root, "user.name", &env).as_deref(),
        Some("from-the-drive")
    );
}

/// `core.hooksPath = ~` is the home folder.
#[test]
fn a_hooks_path_of_the_home_folder_alone_is_expanded() {
    let (_dir, root) = three_steps();
    let home = root.join("home");
    let env = |name: &str| match name {
        "HOME" => Some(home.display().to_string()),
        "GIT_CONFIG_NOSYSTEM" => Some("1".to_owned()),
        "GIT_CONFIG_COUNT" => Some("1".to_owned()),
        "GIT_CONFIG_KEY_0" => Some("core.hooksPath".to_owned()),
        "GIT_CONFIG_VALUE_0" => Some("~".to_owned()),
        _ => None,
    };
    assert_eq!(git::hooks_layout(&root, &env).unwrap().hooks_dir, home);
}

/// An `origin/HEAD` that points at a commit, not at a branch, names no default
/// branch.
#[test]
fn an_origin_head_that_is_a_commit_names_no_default_branch() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["update-ref", "refs/remotes/origin/HEAD", "HEAD"]);
    let checkout = git::checkout(&root, &no_env).unwrap();
    assert_eq!(checkout.default_branch, None);
    assert_eq!(checkout.current_branch.as_deref(), Some("main"));
}

/// A refspec without `*` maps the branch it names, and only that one; one with
/// no destination tracks nothing and is passed over.
#[test]
fn an_upstream_is_mapped_by_a_refspec_that_names_it() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["config", "branch.main.remote", "origin"]);
    git_cmd(&root, &["config", "branch.main.merge", "refs/heads/main"]);
    for spec in [
        "refs/heads/other:refs/remotes/origin/other",
        "refs/heads/main:",
        "refs/heads/main:refs/remotes/origin/principale",
    ] {
        git_cmd(&root, &["config", "--add", "remote.origin.fetch", spec]);
    }
    git_cmd(
        &root,
        &["update-ref", "refs/remotes/origin/principale", "HEAD~1"],
    );
    assert_eq!(
        sides(&root, "@{u}").unwrap(),
        ("0".to_owned(), "1".to_owned())
    );
}

// ---- what differs from the default branch --------------------------------------

/// The paths `changed_in_folders` reports of `folders`, with no environment.
fn differing(root: &Path, env: git::OsEnv<'_>, folders: &[PathBuf]) -> Vec<String> {
    let keep = |name: &str| !name.starts_with('.');
    git::changed_in_folders(root, env, folders, &keep)
        .unwrap()
        .into_iter()
        .map(|file| file.relative)
        .collect()
}

/// A branch with no commit in common with any candidate is compared with its
/// own HEAD, not with the unrelated branch.
#[test]
fn an_unrelated_default_branch_is_not_the_baseline() {
    let (_dir, root) = three_steps();
    git_cmd(&root, &["checkout", "-q", "--orphan", "alone"]);
    git_cmd(&root, &["rm", "-q", "-r", "-f", "."]);
    write(&root, "rules/a.yaml", "a\n");
    commit(&root, "alone");
    write(&root, "rules/new.yaml", "n\n");
    assert_eq!(
        differing(&root, &no_env, &[root.join("rules")]),
        ["rules/new.yaml"]
    );
}

/// A merge base the walk cannot finish (a commit that does not read) is an
/// error that names the branch; a shallow clone is told to fetch more.
#[test]
fn a_merge_base_that_cannot_be_walked_is_an_error() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/a.yaml", "1\n");
    let first = commit(&root, "one");
    write(&root, "rules/a.yaml", "2\n");
    commit(&root, "two");
    git_cmd(&root, &["checkout", "-q", "-b", "feature", "HEAD~1"]);
    write(&root, "rules/b.yaml", "b\n");
    commit(&root, "feature");
    corrupt_object(&root, &first);
    let keep = |_: &str| true;
    let failure = || {
        git::changed_in_folders(&root, &no_env, &[root.join("rules")], &keep)
            .unwrap_err()
            .message()
    };
    let prefix = "Could not find the merge base of HEAD and main: ";
    let full = failure();
    assert!(
        full.starts_with(prefix) && full.len() > prefix.len() && !full.contains("shallow"),
        "{full}"
    );
    std::fs::write(root.join(".git/shallow"), format!("{}\n", "1".repeat(40))).unwrap();
    let shallow = failure();
    assert!(
        shallow.starts_with(&format!("{prefix}the checkout is shallow")),
        "{shallow}"
    );
}

/// A folder outside the checkout holds nothing of it; the repository's top is a
/// folder like another.
#[test]
fn the_folders_compared_are_those_inside_the_checkout() {
    let (_dir, root) = three_steps();
    write(&root, "new.yaml", "n\n");
    let other = tempfile::tempdir().unwrap();
    write(other.path(), "x.yaml", "x\n");
    assert_eq!(
        differing(&root, &no_env, &[other.path().to_path_buf(), root.clone()]),
        ["new.yaml"]
    );
}

/// Without an index nothing is tracked, so every committed file reads as
/// changed, as `git diff` shows it.
#[test]
fn without_an_index_every_committed_file_reads_as_changed() {
    let (_dir, root) = three_steps();
    let folder = [root.join("w")];
    assert!(differing(&root, &no_env, &folder).is_empty());
    std::fs::rename(root.join(".git/index"), root.join(".git/index.aside")).unwrap();
    assert_eq!(differing(&root, &no_env, &folder), ["w/a.json"]);
}

/// A linked worktree shares the repository's `info/exclude`.
#[test]
fn a_linked_worktree_reads_the_shared_exclude_file() {
    let (_dir, root) = three_steps();
    let other = tempfile::tempdir().unwrap();
    let linked = dunce::canonicalize(other.path()).unwrap().join("linked");
    git_cmd(
        &root,
        &[
            "worktree",
            "add",
            "-q",
            "-b",
            "side",
            &linked.to_string_lossy(),
        ],
    );
    write(&root, ".git/info/exclude", "ignored.yaml\n");
    write(&linked, "w/ignored.yaml", "i\n");
    write(&linked, "w/seen.yaml", "s\n");
    assert_eq!(
        differing(&linked, &no_env, &[linked.join("w")]),
        ["w/seen.yaml"]
    );
}

/// A folder that is a file cannot be listed: the run fails rather than read
/// its committed files as deleted.
#[test]
fn a_folder_that_cannot_be_listed_fails_the_comparison() {
    let (_dir, root) = three_steps();
    let file = root.join("w").join("a.json");
    let keep = |_: &str| true;
    let error = git::changed_in_folders(&root, &no_env, std::slice::from_ref(&file), &keep)
        .unwrap_err()
        .message();
    assert!(
        error.starts_with(&format!("Could not read {}: ", file.display())),
        "{error}"
    );
}

/// Each file that differs: its path and the baseline's bytes.
type Compared = Vec<(String, Option<Vec<u8>>)>;

/// What happens to a folder or a file while it is compared: `change` runs when
/// the file name is asked about for the `nth` time (the committed entry is
/// asked first, the entry on disk second).
fn compared_while(root: &Path, nth: usize, change: &dyn Fn()) -> Result<Compared, GitError> {
    let asked = std::cell::Cell::new(0);
    let keep = |_: &str| {
        asked.set(asked.get() + 1);
        if asked.get() == nth {
            change();
        }
        true
    };
    git::changed_in_folders(root, &no_env, &[root.join("w")], &keep).map(|files| {
        files
            .into_iter()
            .map(|file| (file.relative, file.baseline))
            .collect()
    })
}

/// A folder or a file gone while it is read is deleted; one that turned into
/// something that does not read fails the run.
#[test]
fn a_folder_or_file_that_changes_while_it_is_compared() {
    let deleted = [("w/a.json".to_owned(), Some(b"2".to_vec()))];
    let (_dir, root) = three_steps();
    let folder = || std::fs::remove_dir_all(root.join("w")).unwrap();
    assert_eq!(compared_while(&root, 1, &folder).unwrap(), deleted);
    let (_dir, root) = three_steps();
    let file = root.join("w").join("a.json");
    let gone = || std::fs::remove_file(&file).unwrap();
    assert_eq!(compared_while(&root, 2, &gone).unwrap(), deleted);
    let (_dir, root) = three_steps();
    let file = root.join("w").join("a.json");
    let replaced = || {
        std::fs::remove_file(&file).unwrap();
        std::fs::create_dir(&file).unwrap();
    };
    let error = compared_while(&root, 2, &replaced).unwrap_err().message();
    assert!(
        error.starts_with(&format!("Could not read {}: ", file.display())),
        "{error}"
    );
}

/// The events a run logs, each as `name=value` pairs.
#[cfg(target_os = "linux")]
#[derive(Clone, Default)]
struct Events(std::sync::Arc<std::sync::Mutex<Vec<String>>>);

#[cfg(target_os = "linux")]
impl tracing::Subscriber for Events {
    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
        true
    }

    fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        tracing::span::Id::from_u64(1)
    }

    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}

    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}

    fn event(&self, event: &tracing::Event<'_>) {
        struct Text(String);
        impl tracing::field::Visit for Text {
            fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
                self.0.push_str(&format!("{}={value:?} ", field.name()));
            }
        }
        let mut text = Text(String::new());
        event.record(&mut text);
        self.0.lock().unwrap().push(text.0);
    }

    fn enter(&self, _: &tracing::span::Id) {}

    fn exit(&self, _: &tracing::span::Id) {}
}

/// A file whose name is not UTF-8 is left out of a folder of a commit, with a
/// warning.
#[cfg(target_os = "linux")]
#[test]
fn a_committed_name_that_is_not_utf8_is_left_out_with_a_warning() {
    use std::os::unix::ffi::OsStrExt as _;
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/ok.yaml", "a\n");
    let odd = std::ffi::OsStr::from_bytes(b"r\xff.yaml");
    std::fs::write(root.join("rules").join(odd), "b\n").unwrap();
    commit(&root, "one");
    let events = Events::default();
    let found = tracing::subscriber::with_default(events.clone(), || {
        git::folder_history(&root, &|_| None, "rules", 0)
    })
    .unwrap()
    .unwrap();
    assert_eq!(found.keys().collect::<Vec<_>>(), ["ok.yaml"]);
    let events = events.0.lock().unwrap();
    assert!(
        events
            .iter()
            .any(|event| event.contains("git_path_not_utf8")),
        "{events:?}"
    );
}

/// A `GIT_CONFIG_KEY_<n>` without its value, or one that is not UTF-8, is
/// skipped: the settings after it still count.
#[cfg(unix)]
#[test]
fn a_config_override_that_is_half_there_is_skipped() {
    use std::os::unix::ffi::OsStringExt as _;
    let (_dir, root) = three_steps();
    let excludes = root.join("excludes");
    std::fs::write(&excludes, ".opentide/states/\n").unwrap();
    let env = |name: &str| -> Option<std::ffi::OsString> {
        match name {
            "GIT_CONFIG_NOSYSTEM" => Some("1".into()),
            "GIT_CONFIG_COUNT" => Some("3".into()),
            "GIT_CONFIG_KEY_0" => Some("core.missingValue".into()),
            "GIT_CONFIG_KEY_1" => Some("core.other".into()),
            "GIT_CONFIG_VALUE_1" => Some(std::ffi::OsString::from_vec(vec![0xff])),
            "GIT_CONFIG_KEY_2" => Some("core.excludesFile".into()),
            "GIT_CONFIG_VALUE_2" => Some(excludes.clone().into_os_string()),
            _ => None,
        }
    };
    let rule = git::state_ignore(&root, &env).expect("the last override counts");
    assert_eq!(rule.pattern, ".opentide/states/");
}

/// A clean filter an override defines is run: the file is compared as git
/// would store it.
#[cfg(unix)]
#[test]
fn a_clean_filter_from_the_environment_is_applied() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, ".gitattributes", "*.yaml filter=up\n");
    write(&root, "rules/a.yaml", "ABC\n");
    commit(&root, "one");
    let pairs = [
        ("GIT_CONFIG_NOSYSTEM", "1".to_owned()),
        ("GIT_CONFIG_COUNT", "1".to_owned()),
        ("GIT_CONFIG_KEY_0", "filter.up.clean".to_owned()),
        ("GIT_CONFIG_VALUE_0", "tr a-z A-Z".to_owned()),
    ];
    let env = env_of(&pairs);
    let folder = [root.join("rules")];
    write(&root, "rules/a.yaml", "abc\n");
    assert!(differing(&root, &env, &folder).is_empty());
    assert_eq!(differing(&root, &no_env, &folder), ["rules/a.yaml"]);
    write(&root, "rules/a.yaml", "abd\n");
    assert_eq!(differing(&root, &env, &folder), ["rules/a.yaml"]);
}

/// The tip of the default branch is the one commit `retire-staging` reads its
/// facts from.
#[test]
fn only_the_default_branch_tip_is_the_head_retirement_reads() {
    let h = history();
    let env = |name: &str| (name == git::DEFAULT_BRANCH_ENV).then(|| "main".to_owned());
    let tip = "refs/remotes/origin/main";
    git_cmd(&h.root, &["update-ref", tip, &h.m]);
    assert_eq!(git::head_is_default_tip(&h.root, &env), Ok(()));
    git_cmd(&h.root, &["update-ref", tip, &h.b]);
    assert_eq!(
        git::head_is_default_tip(&h.root, &env),
        Err(format!(
            "HEAD is {}, not the default-branch tip {tip} ({}): check out the default branch",
            h.m, h.b
        ))
    );
}

#[test]
fn a_merged_pull_request_is_the_events_own_number_marked_merged() {
    let dir = tempfile::tempdir().unwrap();
    let event = dir.path().join("event.json");
    let env = |name: &str| (name == "GITHUB_EVENT_PATH").then(|| event.display().to_string());
    // No event file to read.
    assert!(!git::github_pull_request_merged(&env, 12));
    let merged = |text: &str| {
        std::fs::write(&event, text).unwrap();
        git::github_pull_request_merged(&env, 12)
    };
    assert!(merged(r#"{"pull_request":{"number":12,"merged":true}}"#));
    assert!(!merged(r#"{"pull_request":{"number":12,"merged":false}}"#));
    assert!(!merged(r#"{"pull_request":{"number":13,"merged":true}}"#));
    assert!(!merged(r#"{"pull_request":{"number":12}}"#));
    assert!(!merged(r#"{"number":12,"merged":true}"#));
}

/// A repository on `main` whose one commit holds `a.yaml` with `text`.
fn one_file_repository(text: &str) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.yaml", text);
    commit(&root, "one");
    (dir, root)
}

/// What the lifetime base of `root` holds of its `a.yaml`.
fn base_text(root: &Path) -> opentide_workspace::validate::Committed {
    git::base_revision(root, &|_| None)
        .expect("a base")
        .file(&root.join("a.yaml"))
}

/// One thread reads the base of one repository after another.
#[test]
fn each_repositorys_lifetime_base_is_read_from_that_repository() {
    use opentide_workspace::validate::Committed;
    let (_one, first) = one_file_repository("one\n");
    let (_two, second) = one_file_repository("two\n");
    assert_eq!(base_text(&first), Committed::Text("one\n".to_owned()));
    assert_eq!(base_text(&second), Committed::Text("two\n".to_owned()));
}

/// A base is kept for each workspace: another workspace's does not evict it.
#[test]
fn a_lifetime_base_is_kept_while_another_workspaces_is_read() {
    use opentide_workspace::validate::Committed;
    let (_one, first) = one_file_repository("one\n");
    let (_two, second) = one_file_repository("two\n");
    assert_eq!(base_text(&first), Committed::Text("one\n".to_owned()));
    assert_eq!(base_text(&second), Committed::Text("two\n".to_owned()));
    // The object is gone, so only the kept base still has its text.
    let object = git_cmd(&first, &["rev-parse", "HEAD:a.yaml"]);
    remove_object(&first, &object);
    assert_eq!(base_text(&first), Committed::Text("one\n".to_owned()));
}

/// An exclusion's longest lifetime counts from the date of HEAD, not of the
/// base it is compared with.
#[test]
fn a_lifetime_base_carries_the_head_commits_date() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.yaml", "one\n");
    commit_at(&root, "base", 19_000 * 86_400);
    git_cmd(&root, &["switch", "-q", "-c", "feature"]);
    write(&root, "a.yaml", "two\n");
    commit_at(&root, "head", 19_500 * 86_400);
    let base = git::base_revision(&root, &|_| None).expect("main");
    assert_eq!(base.head_date(), jiff::civil::date(2023, 5, 23));
}

#[test]
fn a_head_commit_dated_at_the_epoch_has_no_head_date() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "a.yaml", "one\n");
    commit_at(&root, "epoch", 0);
    assert_eq!(git::head_date(&root, &|_| None), None);
    write(&root, "a.yaml", "two\n");
    commit_at(&root, "a second later", 1);
    assert_eq!(
        git::head_date(&root, &|_| None),
        Some(jiff::civil::date(1970, 1, 1))
    );
}

/// `validate` and the language server read the base by the process's own
/// variables. The branch is `development`: the one this repository's CI names,
/// and the first name tried outside CI.
#[test]
fn the_lifetime_base_of_the_run_is_the_merge_base() {
    use opentide_workspace::validate::Committed;
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "development"]);
    write(&root, "a.yaml", "one\n");
    commit(&root, "one");
    git_cmd(&root, &["switch", "-q", "-c", "feature"]);
    write(&root, "a.yaml", "two\n");
    commit(&root, "two");
    let base = git::lifetime_base(&root).expect("a base");
    assert_eq!(
        base.file(&root.join("a.yaml")),
        Committed::Text("one\n".to_owned())
    );
}

/// A folder in another repository is read from that one, also where `GIT_DIR`
/// names the repository the search starts in.
#[test]
fn files_a_second_repository_holds_and_its_work_tree_does_not_are_listed() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    for (repository, file) in [("one", "rules/a.yaml"), ("two", "rules/b.yaml")] {
        let top = root.join(repository);
        std::fs::create_dir_all(&top).unwrap();
        git_cmd(&top, &["init", "-q", "-b", "main"]);
        write(&top, file, "a: 1\n");
        commit(&top, "all");
        std::fs::remove_file(top.join(file)).unwrap();
    }
    let start = root.join("one");
    let folders = [root.join("one/rules"), root.join("two/rules")];
    let left_out = |env: git::Env<'_>| {
        git::left_out_files(&start, env, &folders, &|_| true)
            .unwrap()
            .into_iter()
            .map(|file| file.path)
            .collect::<Vec<_>>()
    };
    let both = [root.join("one/rules/a.yaml"), root.join("two/rules/b.yaml")];
    assert_eq!(left_out(&|_| None), both);
    let git_dir = start.join(".git").display().to_string();
    let named = |name: &str| (name == "GIT_DIR").then(|| git_dir.clone());
    assert_eq!(left_out(&named), both);
}

/// A submodule that is not checked out is listed only where a folder asked for
/// is in it or holds it.
#[test]
fn a_submodule_outside_the_folders_is_not_left_out() {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    git_cmd(&root, &["init", "-q", "-b", "main"]);
    write(&root, "rules/a.yaml", "a: 1\n");
    let head = commit(&root, "rules");
    let gitlink = format!("160000,{head},vendor/lib");
    git_cmd(&root, &["update-index", "--add", "--cacheinfo", &gitlink]);
    git_cmd(&root, &["commit", "-q", "-m", "submodule"]);
    let left_out = |folder: &str| {
        git::left_out_files(&root, &|_| None, &[root.join(folder)], &|_| true).unwrap()
    };
    assert_eq!(left_out("rules"), []);
    let submodule = git::LeftOut {
        path: root.join("vendor/lib"),
        bytes: None,
    };
    assert_eq!(left_out("vendor/lib/rules"), [submodule]);
}
