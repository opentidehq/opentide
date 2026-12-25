//! `setup ci --exclusions`: the nightly exclusions pipeline each provider
//! gets, what its header records, and its shell run against a bare remote with
//! a stand-in `opentide` and `gh`: the clean-up branch and its one pull
//! request, the issue, and the exit code.

// Most of these tests run the generated shell (bash, git, jq, python3).
#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken case is a failure"
)]

use std::path::{Path, PathBuf};
use std::process::Command;

use indexmap::IndexMap;
use opentide_compile::Json;
use opentide_compile::ci::{
    DriftOptions, EXCLUSIONS_CRON, ExclusionsOptions, Options, Provider, exclusions,
    exclusions_options, render, render_exclusions,
};

fn options(provider: Provider, on: bool) -> Options {
    let mut credentials = IndexMap::new();
    credentials.insert(
        "sentinel".to_owned(),
        vec!["AZURE_CLIENT_SECRET".to_owned()],
    );
    Options {
        provider,
        platforms: vec!["sentinel".into()],
        staging: true,
        inflight: true,
        sharing: false,
        lint_changed: false,
        explorer_pages: false,
        python_version: "3.12".into(),
        opentide_version: "1.0.0".into(),
        default_branch: "main".into(),
        docs_output: "docs".into(),
        rules_folder: "objects/rules".into(),
        credentials,
        sharing_credentials: Vec::new(),
        variable_groups: Vec::new(),
        app_token: false,
        prune: true,
        drift: false,
        drift_options: DriftOptions::default(),
        exclusions: on,
        exclusions_options: ExclusionsOptions::default(),
        backtest: false,
        backtest_platforms: Vec::new(),
        backtest_credentials: IndexMap::new(),
        shared_tenants: Vec::new(),
        user_region: None,
    }
}

fn with(provider: Provider, change: impl FnOnce(&mut ExclusionsOptions)) -> Options {
    let mut options = options(provider, true);
    change(&mut options.exclusions_options);
    options
}

fn data(text: &str) -> Json {
    let document = opentide_schema::node::load(text).unwrap_or_else(|error| {
        panic!("not YAML: {error:?}\n{text}");
    });
    Json::from_node(document.root_node().unwrap())
}

fn file(options: &Options) -> String {
    render_exclusions(options).unwrap().unwrap().1
}

/// The `run` of the GitHub job's step `name`, when it has that step.
fn step(text: &str, name: &str) -> Option<String> {
    data(text)
        .get("jobs")?
        .get("exclusions")?
        .get("steps")?
        .as_array()?
        .iter()
        .find(|step| step.get("name").and_then(Json::as_str) == Some(name))?
        .get("run")?
        .as_str()
        .map(str::to_owned)
}

const BRANCH: &str = "opentide/exclusions-expired";
const CHECK: &str = "Check the exclusions";
const ISSUE: &str = "Open, update or close the exclusions issue";
const PR: &str = "Open, update or close the clean-up pull request";

#[test]
fn github_and_azure_get_a_scheduled_pipeline_of_their_own() {
    for (provider, path) in [
        (
            Provider::GitHub,
            ".github/workflows/opentide-exclusions.yml",
        ),
        (Provider::Azure, "opentide-exclusions.yml"),
    ] {
        let (written, text) = render_exclusions(&options(provider, true))
            .unwrap()
            .unwrap();
        assert_eq!(written, path);
        assert!(exclusions(&text), "{text}");
        assert!(text.contains(EXCLUSIONS_CRON), "{text}");
        assert!(text.contains("AZURE_CLIENT_SECRET"), "{text}");
        assert!(text.contains("a required reviewer"), "{text}");
        assert!(
            text.contains("opentide --json exclusions hygiene --rearm --format markdown"),
            "{text}"
        );
        let document = data(&text);
        // The main pipeline records the flag, so a regenerate keeps it.
        assert!(exclusions(&render(&options(provider, true)).unwrap()));
        if provider == Provider::GitHub {
            let on = document.get("on").unwrap();
            assert!(on.get("schedule").is_some() && on.get("push").is_none());
            let job = document.get("jobs").unwrap().get("exclusions").unwrap();
            assert_eq!(
                job.get("environment").and_then(Json::as_str),
                Some("production")
            );
            // The production deploy's group: the two never write at once.
            assert_eq!(
                job.get("concurrency")
                    .and_then(|group| group.get("group"))
                    .and_then(Json::as_str),
                Some("opentide-deploy-production")
            );
        } else {
            assert_eq!(document.get("trigger").and_then(Json::as_str), Some("none"));
            assert!(document.get("schedules").is_some(), "{text}");
            assert_eq!(
                document.get("lockBehavior").and_then(Json::as_str),
                Some("sequential")
            );
        }
    }
}

#[test]
fn without_exclusions_nothing_changes() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        assert!(
            render_exclusions(&options(provider, false))
                .unwrap()
                .is_none()
        );
        let text = render(&options(provider, false)).unwrap();
        assert!(
            !text.contains("OPENTIDE_EXCLUSIONS") && !text.contains("exclusions hygiene"),
            "{text}"
        );
    }
    assert!(
        render_exclusions(&options(Provider::GitLab, true))
            .unwrap()
            .is_none()
    );
}

#[test]
fn the_header_records_each_option_that_is_not_the_default() {
    let plain = render(&options(Provider::GitHub, true)).unwrap();
    assert!(
        plain.starts_with(
            "# Generated by opentide — regenerate with `opentide setup ci github --exclusions`\n"
        ),
        "{plain}"
    );
    assert_eq!(exclusions_options(&plain), ExclusionsOptions::default());
    let changed = with(Provider::Azure, |job| {
        job.schedule = "0 2 * * 1".into();
        job.rearm = false;
        job.pr = false;
        job.issue = false;
        job.unused = Some("30d".into());
    });
    assert_eq!(
        exclusions_options(&file(&changed)),
        changed.exclusions_options
    );
}

#[test]
fn each_switch_leaves_its_part_out() {
    let report_only = file(&with(Provider::GitHub, |job| job.rearm = false));
    assert!(
        !report_only.contains("AZURE_CLIENT_SECRET: ${{"),
        "{report_only}"
    );
    assert!(!report_only.contains("--rearm"), "{report_only}");
    assert!(
        step(&report_only, "Commit deployment write-backs").is_none(),
        "{report_only}"
    );
    let job = data(&report_only);
    let job = job.get("jobs").unwrap().get("exclusions").unwrap();
    assert!(job.get("environment").is_none() && job.get("concurrency").is_none());

    let no_pr = file(&with(Provider::GitHub, |job| job.pr = false));
    assert!(step(&no_pr, PR).is_none() && step(&no_pr, ISSUE).is_some());
    let no_issue = file(&with(Provider::GitHub, |job| job.issue = false));
    assert!(step(&no_issue, ISSUE).is_none() && step(&no_issue, PR).is_some());
    assert!(!no_issue.contains("issues: write"), "{no_issue}");
}

#[test]
fn a_gitlab_schedule_runs_the_exclusions_job_alone() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let document = data(&text);
    let never = "$CI_PIPELINE_SOURCE == \"schedule\" || $OPENTIDE_EXCLUSIONS == \"true\" || $OPENTIDE_STAGING_CLEANUP == \"true\"";
    let Json::Object(jobs) = &document else {
        panic!("not a mapping");
    };
    for (name, job) in jobs {
        let Some(rules) = job.get("rules").and_then(Json::as_array) else {
            continue;
        };
        if ["workflow", "opentide-exclusions", "staging_cleanup"].contains(&name.as_str()) {
            continue;
        }
        assert_eq!(
            rules
                .first()
                .and_then(|rule| rule.get("if"))
                .and_then(Json::as_str),
            Some(never),
            "{name}"
        );
    }
    let job = document.get("opentide-exclusions").unwrap();
    assert_eq!(
        job.get("resource_group"),
        document
            .get("deploy_production")
            .unwrap()
            .get("resource_group")
    );
}

/// A clone of a bare remote whose `rule.yaml` holds an expired entry, with a
/// stand-in `opentide` and `gh` that log their calls.
struct Workspace {
    dir: tempfile::TempDir,
}

const OPENTIDE: &str = r#"#!/bin/sh
echo "opentide $*" >> "$LOG"
case "$*" in
  *--remove-expired*)
    if [ -z "$NOTHING_EXPIRED" ]; then printf 'kept\n' > "$OPENTIDE_REPO_ROOT/rule.yaml"; echo '{"expired":[{"owner":"soc"}]}'; else echo '{"expired":[]}'; fi
    exit 1 ;;
  *'exclusions hygiene'*)
    echo report > opentide-reports/exclusions.md
    echo "{\"open_issue\":${OPEN_ISSUE:-true}}"
    exit "${STUB_EXIT:-0}" ;;
esac
"#;

const GH: &str = r#"#!/bin/sh
echo "gh $*" >> "$LOG"
case "$*" in
  'pr list'*) printf '%s' "$OPEN_NUMBER" ;;
  'issue list'*)
    # As gh does: the `--jq` filter, the last argument, over the open issues.
    for filter; do :; done
    own="[]"
    if [ -n "$OPEN_NUMBER" ]; then own="[{\"number\":$OPEN_NUMBER,\"body\":\"<!-- opentide-exclusions -->\\nreport\"}]"; fi
    printf '%s' "${ISSUES:-$own}" | jq -r "$filter" ;;
esac
"#;

impl Workspace {
    fn new() -> Self {
        use std::os::unix::fs::PermissionsExt;
        let this = Self {
            dir: tempfile::tempdir().unwrap(),
        };
        let root = this.dir.path().to_path_buf();
        git(&["init", "-q", "--bare", "-b", "main", "remote.git"], &root);
        git(&["clone", "-q", "remote.git", "work"], &root);
        let work = this.work();
        git(&["config", "user.name", "t"], &work);
        git(&["config", "user.email", "t@t"], &work);
        std::fs::write(work.join("rule.yaml"), "kept\nexpired\n").unwrap();
        git(&["add", "."], &work);
        git(&["commit", "-q", "-m", "init"], &work);
        git(&["push", "-q", "origin", "HEAD:main"], &work);
        std::fs::create_dir(root.join("bin")).unwrap();
        for (name, body) in [("opentide", OPENTIDE), ("gh", GH)] {
            let path = root.join("bin").join(name);
            std::fs::write(&path, body).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        this
    }

    fn work(&self) -> PathBuf {
        self.dir.path().join("work")
    }

    /// Runs `script` as a GitHub step: its exit code, the stubs' calls and
    /// `$GITHUB_OUTPUT`.
    fn run(&self, script: &str, env: &[(&str, &str)]) -> (i32, String, String) {
        let at = |name: &str| self.dir.path().join(name);
        let _ = std::fs::remove_file(at("log"));
        let _ = std::fs::remove_file(at("output"));
        std::fs::create_dir_all(self.work().join("opentide-reports")).unwrap();
        let path = format!("{}:{}", at("bin").display(), std::env::var("PATH").unwrap());
        let mut command = Command::new("bash");
        command
            .args(["-e", "-o", "pipefail", "-c", script])
            .current_dir(self.work())
            .env("PATH", path)
            .env("LOG", at("log"))
            .env("GITHUB_OUTPUT", at("output"))
            .env("GITHUB_STEP_SUMMARY", at("summary"))
            .env("RUN_URL", "https://example.invalid/run")
            .env_remove("NOTHING_EXPIRED")
            .env_remove("OPEN_NUMBER")
            .env_remove("ISSUES");
        for (name, value) in env {
            command.env(name, value);
        }
        let output = command.output().unwrap();
        (
            output.status.code().unwrap(),
            std::fs::read_to_string(at("log")).unwrap_or_default(),
            std::fs::read_to_string(at("output")).unwrap_or_default(),
        )
    }

    /// A clone of the clean-up branch, as a person's own.
    fn clone_branch(&self, name: &str) -> PathBuf {
        let root = self.dir.path();
        git(&["clone", "-q", "-b", BRANCH, "remote.git", name], root);
        let at = root.join(name);
        git(&["config", "user.name", "p"], &at);
        git(&["config", "user.email", "p@p"], &at);
        at
    }

    fn remote(&self, args: &[&str]) -> String {
        git(args, &self.dir.path().join("remote.git"))
    }
}

fn git(args: &[&str], at: &Path) -> String {
    let output = Command::new("git")
        .args(args)
        .current_dir(at)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn the_check_keeps_a_finished_runs_exit_code_and_fails_one_that_could_not_judge() {
    let workspace = Workspace::new();
    let script = step(&file(&options(Provider::GitHub, true)), CHECK).unwrap();
    for code in ["0", "1"] {
        let (status, calls, outputs) = workspace.run(&script, &[("STUB_EXIT", code)]);
        assert_eq!(status, 0, "{calls}");
        assert_eq!(outputs, format!("exit_code={code}\nopen_issue=true\n"));
    }
    let (status, _, outputs) = workspace.run(&script, &[("STUB_EXIT", "2")]);
    assert_eq!((status, outputs.as_str()), (2, ""));
}

#[test]
fn the_clean_up_pushes_one_branch_and_opens_updates_or_closes_its_request() {
    let workspace = Workspace::new();
    let script = step(&file(&options(Provider::GitHub, true)), PR).unwrap();
    let (status, calls, _) = workspace.run(&script, &[]);
    assert_eq!(status, 0, "{calls}");
    assert!(
        calls.contains("gh pr create --base main --head opentide/exclusions-expired"),
        "{calls}"
    );
    assert_eq!(
        workspace.remote(&["show", "opentide/exclusions-expired:rule.yaml"]),
        "kept\n"
    );
    // The default branch is not written, nor the job's checkout.
    assert_eq!(
        workspace.remote(&["show", "main:rule.yaml"]),
        "kept\nexpired\n"
    );
    assert_eq!(
        std::fs::read_to_string(workspace.work().join("rule.yaml")).unwrap(),
        "kept\nexpired\n"
    );
    let (status, calls, _) = workspace.run(&script, &[("OPEN_NUMBER", "7")]);
    assert_eq!(status, 0, "{calls}");
    assert!(
        calls.contains("gh pr comment 7") && !calls.contains("gh pr create"),
        "{calls}"
    );
    let (status, calls, _) =
        workspace.run(&script, &[("OPEN_NUMBER", "7"), ("NOTHING_EXPIRED", "1")]);
    assert_eq!(status, 0, "{calls}");
    assert!(calls.contains("gh pr close 7"), "{calls}");
}

#[test]
fn the_issue_is_opened_edited_or_closed_from_the_report() {
    let workspace = Workspace::new();
    let script = step(&file(&options(Provider::GitHub, true)), ISSUE).unwrap();
    std::fs::create_dir_all(workspace.work().join("opentide-reports")).unwrap();
    std::fs::write(
        workspace.work().join("opentide-reports/exclusions.md"),
        "report\n",
    )
    .unwrap();
    let run = |env: &[(&str, &str)]| {
        let (status, calls, _) = workspace.run(&script, env);
        assert_eq!(status, 0, "{calls}");
        calls
    };
    let calls = run(&[("OPEN_ISSUE", "true")]);
    assert!(calls.contains("gh issue create"), "{calls}");
    let calls = run(&[("OPEN_ISSUE", "true"), ("OPEN_NUMBER", "3")]);
    assert!(calls.contains("gh issue edit 3"), "{calls}");
    let calls = run(&[("OPEN_ISSUE", "false"), ("OPEN_NUMBER", "3")]);
    assert!(calls.contains("gh issue close 3"), "{calls}");
    let calls = run(&[("OPEN_ISSUE", "false")]);
    assert!(
        !calls.contains("create") || calls.contains("label create"),
        "{calls}"
    );
    assert!(!calls.contains("issue close"), "{calls}");
}

/// An issue a person filed under the job's label is not the job's to write.
#[test]
fn a_persons_issue_with_the_label_is_left_alone() {
    let workspace = Workspace::new();
    let script = step(&file(&options(Provider::GitHub, true)), ISSUE).unwrap();
    std::fs::create_dir_all(workspace.work().join("opentide-reports")).unwrap();
    std::fs::write(
        workspace.work().join("opentide-reports/exclusions.md"),
        "report\n",
    )
    .unwrap();
    let theirs = r#"{"number":5,"body":"See <!-- opentide-exclusions -->"}"#;
    let own = r#"{"number":3,"body":"<!-- opentide-exclusions -->\nreport"}"#;
    let run = |open: &str, issues: &str| {
        let (status, calls, _) =
            workspace.run(&script, &[("OPEN_ISSUE", open), ("ISSUES", issues)]);
        assert_eq!(status, 0, "{calls}");
        calls
    };
    let calls = run("true", &format!("[{theirs}]"));
    assert!(calls.contains("gh issue create"), "{calls}");
    assert!(!calls.contains("gh issue edit"), "{calls}");
    let calls = run("false", &format!("[{theirs}]"));
    assert!(!calls.contains("gh issue close"), "{calls}");
    let calls = run("true", &format!("[{theirs},{own}]"));
    assert!(calls.contains("gh issue edit 3"), "{calls}");
    let calls = run("false", &format!("[{theirs},{own}]"));
    assert!(calls.contains("gh issue close 3"), "{calls}");
}

/// The same of GitLab's helper, against an API that answers a person's issue
/// on its first page and the job's on its second.
#[test]
fn the_gitlab_helper_writes_only_its_own_issue() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let document = data(&text);
    let script: String = document
        .get("opentide-exclusions")
        .and_then(|job| job.get("script"))
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .filter_map(Json::as_str)
        .collect();
    let helper = script
        .split_once("<<'PY'\n")
        .and_then(|(_, rest)| rest.split_once("\nPY\n"))
        .unwrap()
        .0;
    // Stands in for the API: each call is logged, the pages of issues come
    // from `PAGES`.
    let fake = r#"
import io, json, os, sys, urllib.parse, urllib.request
def urlopen(request, timeout):
    url = urllib.parse.urlparse(request.full_url)
    print(request.get_method(), url.path)
    pages = json.loads(os.environ["PAGES"])
    page = int(urllib.parse.parse_qs(url.query).get("page", ["1"])[0])
    found = pages[page - 1] if request.get_method() == "GET" and page <= len(pages) else []
    return io.BytesIO(json.dumps(found).encode())
urllib.request.urlopen = urlopen
exec(os.environ["HELPER"])
"#;
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("opentide-reports")).unwrap();
    std::fs::write(
        dir.path().join("opentide-reports/exclusions.md"),
        "<!-- opentide-exclusions -->\nreport\n",
    )
    .unwrap();
    let run = |wanted: bool, pages: &str| {
        std::fs::write(
            dir.path().join("opentide-reports/exclusions.json"),
            format!("{{\"open_issue\":{wanted}}}"),
        )
        .unwrap();
        let output = Command::new("python3")
            .args(["-I", "-c", fake, "issue"])
            .current_dir(dir.path())
            .env("HELPER", helper)
            .env("PAGES", pages)
            .env("CI_API_V4_URL", "https://gitlab.invalid/api/v4")
            .env("CI_PROJECT_ID", "1")
            .env("OPENTIDE_EXCLUSIONS_TOKEN", "t")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let theirs = r#"{"iid":5,"description":null}"#;
    let own = r#"{"iid":3,"description":"<!-- opentide-exclusions -->\nreport"}"#;
    let calls = run(true, &format!("[[{theirs}]]"));
    assert!(
        calls.contains("POST /api/v4/projects/1/issues\n"),
        "{calls}"
    );
    assert!(!calls.contains("PUT"), "{calls}");
    let calls = run(false, &format!("[[{theirs}]]"));
    assert!(!calls.contains("PUT") && !calls.contains("POST"), "{calls}");
    let calls = run(true, &format!("[[{theirs}],[{own}]]"));
    assert!(
        calls.contains("PUT /api/v4/projects/1/issues/3\n"),
        "{calls}"
    );
}

#[test]
fn a_persons_commit_on_the_clean_up_branch_survives_the_next_run() {
    let workspace = Workspace::new();
    let script = step(&file(&options(Provider::GitHub, true)), PR).unwrap();
    let (status, calls, _) = workspace.run(&script, &[]);
    assert_eq!(status, 0, "{calls}");

    // A person renews the entry on the branch.
    let renew = workspace.clone_branch("renew");
    std::fs::write(renew.join("rule.yaml"), "kept\nrenewed\n").unwrap();
    git(&["commit", "-q", "-a", "-m", "renew"], &renew);
    git(&["push", "-q", "origin", "HEAD"], &renew);
    let theirs = workspace.remote(&["rev-parse", BRANCH]);

    for env in [
        &[("OPEN_NUMBER", "7")][..],
        &[("OPEN_NUMBER", "7"), ("NOTHING_EXPIRED", "1")][..],
    ] {
        let (status, calls, _) = workspace.run(&script, env);
        assert_eq!(status, 0, "{calls}");
        assert!(
            calls.contains("gh pr comment 7 --body opentide/exclusions-expired holds commits"),
            "{calls}"
        );
        assert!(!calls.contains("gh pr close"), "{calls}");
        assert_eq!(workspace.remote(&["rev-parse", BRANCH]), theirs);
    }
    // With no pull request the note goes to the issue.
    let (status, calls, _) = workspace.run(&script, &[]);
    assert_eq!(status, 0, "{calls}");
    assert!(calls.contains("gh issue list"), "{calls}");
    assert!(!calls.contains("gh pr create"), "{calls}");
    assert_eq!(workspace.remote(&["rev-parse", BRANCH]), theirs);
}

#[test]
fn an_amended_clean_up_commit_is_a_persons_and_a_jobs_own_is_refreshed() {
    let workspace = Workspace::new();
    let script = step(&file(&options(Provider::GitHub, true)), PR).unwrap();
    let (status, calls, _) = workspace.run(&script, &[]);
    assert_eq!(status, 0, "{calls}");
    assert!(
        workspace
            .remote(&["log", "-1", "--format=%B", BRANCH])
            .contains("Opentide-Exclusions-Hygiene: clean-up")
    );

    // The default branch moves on: the job's own branch follows it.
    std::fs::write(workspace.work().join("other.yaml"), "new\n").unwrap();
    git(&["add", "other.yaml"], &workspace.work());
    git(&["commit", "-q", "-m", "other"], &workspace.work());
    git(&["push", "-q", "origin", "HEAD:main"], &workspace.work());
    let (status, calls, _) = workspace.run(&script, &[("OPEN_NUMBER", "7")]);
    assert_eq!(status, 0, "{calls}");
    assert_eq!(
        workspace.remote(&["show", &format!("{BRANCH}:other.yaml")]),
        "new\n"
    );

    // A person amends the job's commit: its trailer stays, its committer does not.
    let renew = workspace.clone_branch("amend");
    std::fs::write(renew.join("rule.yaml"), "kept\nrenewed\n").unwrap();
    git(&["commit", "-q", "-a", "--amend", "--no-edit"], &renew);
    git(&["push", "-q", "--force", "origin", "HEAD"], &renew);
    let theirs = workspace.remote(&["rev-parse", BRANCH]);
    let (status, calls, _) = workspace.run(&script, &[("OPEN_NUMBER", "7")]);
    assert_eq!(status, 0, "{calls}");
    assert!(calls.contains("holds commits"), "{calls}");
    assert_eq!(workspace.remote(&["rev-parse", BRANCH]), theirs);
}

/// `--exclusions-unused`: each provider's job backtests over the window with
/// the tenants' backtest credentials, and no other pipeline changes.
#[test]
fn the_window_of_unused_reaches_the_run_with_the_backtest_credentials() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        let text = |unused: Option<&str>| {
            let mut options = with(provider, |job| job.unused = unused.map(str::to_owned));
            options
                .backtest_credentials
                .insert("sentinel".into(), vec!["AZURE_READER_SECRET".into()]);
            if provider == Provider::GitLab {
                render(&options).unwrap()
            } else {
                file(&options)
            }
        };
        let on = text(Some("30d"));
        assert!(
            on.contains(
                "opentide --json exclusions hygiene --rearm --unused 30d --format markdown"
            ),
            "{on}"
        );
        assert!(on.contains("AZURE_READER_SECRET"), "{on}");
        assert!(on.contains("AZURE_CLIENT_SECRET"), "{on}");
        data(&on);
        let off = text(None);
        assert!(
            !off.contains("--unused") && !off.contains("AZURE_READER_SECRET"),
            "{off}"
        );
    }
}

/// Azure has no issue: an exclusion that removed nothing is a warning there,
/// and what needs a person still fails the run.
#[test]
fn an_azure_run_warns_of_an_unused_exclusion_and_does_not_fail_for_it() {
    let text = file(&with(Provider::Azure, |job| {
        job.unused = Some("30d".into());
    }));
    let script = data(&text)
        .get("jobs")
        .and_then(Json::as_array)
        .and_then(|jobs| {
            jobs[0]
                .get("strategy")?
                .get("runOnce")?
                .get("deploy")?
                .get("steps")?
                .as_array()?
                .last()?
                .get("script")?
                .as_str()
                .map(str::to_owned)
        })
        .unwrap()
        .replace("$(OPENTIDE_HYGIENE)", "$HYGIENE");
    let workspace = Workspace::new();
    let reports = workspace.work().join("opentide-reports");
    std::fs::create_dir_all(&reports).unwrap();
    let unused = r#""unused":{"window":"30d","owners":[{"owner":"soc"}],"not_judged":0}"#;
    let nothing = r#""expiring":[],"over_lifetime":[]"#;
    for (report, hygiene, fails) in [
        (format!("{{{nothing},\"targets\":[],{unused}}}"), "0", 0),
        // The backtest did not run.
        (format!("{{{nothing},\"targets\":[]}}"), "0", 0),
        (
            format!("{{{nothing},\"targets\":[{{\"result\":\"rearmed\"}}],{unused}}}"),
            "0",
            0,
        ),
        (
            format!("{{{nothing},\"targets\":[{{\"result\":\"left\"}}]}}"),
            "0",
            1,
        ),
        (
            format!(r#"{{"expiring":[1],"over_lifetime":[],"targets":[],{unused}}}"#),
            "0",
            1,
        ),
        (format!("{{{nothing},\"targets\":[]}}"), "1", 1),
    ] {
        std::fs::write(reports.join("exclusions.json"), &report).unwrap();
        let (status, _, _) = workspace.run(&script, &[("HYGIENE", hygiene)]);
        assert_eq!(status, fails, "{report}");
    }
}
