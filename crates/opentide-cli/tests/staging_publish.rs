//! The generated GitHub staging job's script, run against a bare `origin`:
//! it publishes the inflight records a staging deploy wrote to the default
//! branch, and nothing else (deployment-state CI requirement 9). The deploy
//! is a stand-in; the replay of a conflicting record is the real
//! `opentide deploy replay-state`. GitLab and Azure run the same script
//! (`scripts.sh.j2`'s `publish_records`).

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken case is a failure"
)]

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use indexmap::IndexMap;
use opentide_compile::Json;
use opentide_compile::ci::{DriftOptions, Options, Provider, render, render_cleanup};
use opentide_workspace::MemoryFs;
use opentide_workspace::state::inflight::{Change, DeploymentRecord, Forge};
use opentide_workspace::state::shard::ExternalId;

const UUID: &str = "00000000-0000-4000-8003-000000000041";
const RECORD: &str = ".opentide/inflight/deployment/00000000-0000-4000-8003-000000000041.json";

/// The GitHub pipeline `setup ci` writes for a SentinelOne workspace.
fn options() -> Options {
    Options {
        provider: Provider::GitHub,
        platforms: vec!["sentinel_one".into()],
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
        credentials: IndexMap::new(),
        sharing_credentials: Vec::new(),
        variable_groups: Vec::new(),
        app_token: false,
        prune: true,
        drift: false,
        drift_options: DriftOptions::default(),
        exclusions: false,
        exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
        backtest: false,
        backtest_platforms: Vec::new(),
        backtest_credentials: IndexMap::new(),
        shared_tenants: Vec::new(),
        user_region: None,
    }
}

/// The stand-in deploy's "exit" that kills the job's shell instead.
const KILLED: i32 = -9;

/// GitLab's `deploy_staging`, from the pipeline `setup ci` writes for the
/// same workspace: the `before_script`'s marker reset and the `script`, as
/// one shell script, then the `after_script`.
fn gitlab_scripts() -> (String, String) {
    let options = Options {
        provider: Provider::GitLab,
        ..options()
    };
    let text = render(&options).unwrap();
    let document = opentide_schema::node::load(&text).unwrap();
    let root = Json::from_node(document.root_node().unwrap());
    let job = root.get("deploy_staging").unwrap();
    let items = |key: &str| -> Vec<String> {
        job.get(key)
            .and_then(Json::as_array)
            .unwrap()
            .iter()
            .filter_map(Json::as_str)
            .map(str::to_owned)
            .collect()
    };
    // The image's git and pip installs are the runner's, not the test's.
    let mut script: Vec<String> = items("before_script")
        .into_iter()
        .filter(|line| line.starts_with("rm -f .git/"))
        .collect();
    assert_eq!(script.len(), 1, "{script:?}");
    script.extend(items("script"));
    (script.join("\n"), items("after_script").join("\n"))
}

/// The two steps of *job* in the GitHub workflow *text*: *first*'s script,
/// then the publish's, which runs whatever *first*'s outcome (`always()`
/// once the step whose id is *id* ran).
fn steps_of(text: &str, job: &str, first: &str, id: &str) -> (String, String) {
    let document = opentide_schema::node::load(text).unwrap();
    let root = Json::from_node(document.root_node().unwrap());
    let steps = root
        .get("jobs")
        .and_then(|jobs| jobs.get(job))
        .and_then(|job| job.get("steps"))
        .and_then(Json::as_array)
        .unwrap();
    let named = |name: &str| {
        steps
            .iter()
            .find(|step| step.get("name").and_then(Json::as_str) == Some(name))
            .unwrap()
    };
    let run = |name: &str| {
        named(name)
            .get("run")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned()
    };
    assert_eq!(named(first).get("id").and_then(Json::as_str), Some(id));
    assert_eq!(
        named("Publish the inflight records")
            .get("if")
            .and_then(Json::as_str),
        Some(format!("${{{{ always() && steps.{id}.outcome != 'skipped' }}}}").as_str())
    );
    (run(first), run("Publish the inflight records"))
}

/// The deploy_staging job's two steps of the GitHub workflow `setup ci`
/// writes: the deploy's script, then the publish's.
fn scripts() -> (String, String) {
    steps_of(
        &render(&options()).unwrap(),
        "deploy_staging",
        "Deploy staging to reviewed tenants",
        "deploy",
    )
}

/// The staging_cleanup job's two steps of the GitHub staging cleanup
/// workflow `setup ci` writes beside the pipeline: the retire's, then the
/// publish's.
fn cleanup_scripts() -> (String, String) {
    let (_, text) = render_cleanup(&options()).unwrap().unwrap();
    steps_of(
        &text,
        "staging_cleanup",
        "Delete closed pull requests' staging copies",
        "retire",
    )
}

/// A job of two steps, as Actions runs it: the second runs whatever the
/// first's outcome, and the job fails with the first step that failed.
fn job(first: Output, publish: Output) -> Output {
    let mut output = if first.status.success() {
        publish.clone()
    } else {
        first.clone()
    };
    output.stdout = [first.stdout, publish.stdout].concat();
    output.stderr = [first.stderr, publish.stderr].concat();
    output
}

fn git(dir: &Path, args: &[&str]) -> String {
    let done = Command::new("git")
        .args(["-c", "user.name=t", "-c", "user.email=t@t"])
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .output()
        .unwrap();
    assert!(done.status.success(), "{args:?}: {done:?}");
    String::from_utf8(done.stdout).unwrap().trim().to_owned()
}

fn put(root: &Path, path: &str, text: &str) {
    let path = root.join(path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// A record binding `sentinel_one/lab` to *id*, held by *numbers*.
fn record(id: &str, numbers: &[u64]) -> String {
    let mut record = DeploymentRecord::load(&MemoryFs::new(), Path::new("/ws"), UUID).unwrap();
    for number in numbers {
        let change = Change {
            forge: Forge::GitHub,
            number: *number,
            url: format!("https://example.test/{number}"),
            version: Some(1),
            recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
            merged: false,
        };
        record
            .bind(
                "sentinel_one",
                "lab",
                &ExternalId::Text(id.to_owned()),
                change,
            )
            .unwrap();
    }
    record.render().unwrap()
}

struct Scene {
    dir: tempfile::TempDir,
    origin: PathBuf,
    work: PathBuf,
}

impl Scene {
    /// `origin` with *main* (path and text) on its default branch, and a
    /// checkout of a pull request one commit ahead of it.
    fn new(main: &[(&str, &str)]) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let (origin, seed, work) = (
            dir.path().join("origin.git"),
            dir.path().join("seed"),
            dir.path().join("work"),
        );
        std::fs::create_dir_all(&origin).unwrap();
        git(&origin, &["init", "-q", "--bare", "-b", "main"]);
        std::fs::create_dir_all(&seed).unwrap();
        git(&seed, &["init", "-q", "-b", "main"]);
        for (path, text) in main {
            put(&seed, path, text);
        }
        git(&seed, &["add", "-A"]);
        git(&seed, &["commit", "-q", "--allow-empty", "-m", "base"]);
        git(&seed, &["push", "-q", origin.to_str().unwrap(), "main"]);
        git(
            dir.path(),
            &[
                "clone",
                "-q",
                origin.to_str().unwrap(),
                work.to_str().unwrap(),
            ],
        );
        git(&work, &["checkout", "-q", "-b", "pr"]);
        put(
            &work,
            "objects/rules/rule.yaml",
            "name: the pull request's rule\n",
        );
        git(&work, &["add", "-A"]);
        git(&work, &["commit", "-q", "-m", "the pull request"]);
        Self { dir, origin, work }
    }

    /// Runs the step with a stand-in `opentide`: its deploy copies
    /// *written* into the checkout, then runs *race* (another run's push to
    /// `origin`), and exits *exit*.
    fn run(&self, written: &[(&str, &str)], race: Option<&[(&str, &str)]>, exit: i32) -> Output {
        self.run_on(written, race, exit, None)
    }

    /// [`Self::run`] with *first* ahead of the stand-in on `PATH`.
    fn run_on(
        &self,
        written: &[(&str, &str)],
        race: Option<&[(&str, &str)]>,
        exit: i32,
        first: Option<&Path>,
    ) -> Output {
        let bin = self.stand_in(written, race, exit);
        let step = |script: &str| {
            Command::new("bash")
                .args(["-e", "-c", script])
                .current_dir(&self.work)
                .env(
                    "PATH",
                    format!(
                        "{}{}:{}",
                        first.map_or(String::new(), |first| format!("{}:", first.display())),
                        bin.display(),
                        std::env::var("PATH").unwrap()
                    ),
                )
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("OPENTIDE_REPO_ROOT", &self.work)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .output()
                .unwrap()
        };
        let (deploy, publish) = scripts();
        job(step(&deploy), step(&publish))
    }

    /// The staging cleanup's job on this checkout, with a retire that
    /// deletes the record and exits *exit*; *closed* is the pull request
    /// the `closed` event names.
    fn cleanup(&self, closed: Option<&str>, exit: i32) -> Output {
        self.cleanup_on(closed, exit, None)
    }

    /// [`Self::cleanup`] with *first* ahead of the stand-in on `PATH`.
    fn cleanup_on(&self, closed: Option<&str>, exit: i32, first: Option<&Path>) -> Output {
        self.cleanup_with(closed, exit, first, None)
    }

    /// [`Self::cleanup`], the forge answering *answers*: a stand-in
    /// `opentide deploy change-states` logs its arguments and writes them to
    /// its `--output`, or fails when there are none (#4412).
    fn cleanup_asking(&self, closed: Option<&str>, exit: i32, answers: Option<&str>) -> Output {
        self.cleanup_with(closed, exit, None, answers)
    }

    /// [`Self::cleanup_on`] and [`Self::cleanup_asking`] in one.
    fn cleanup_with(
        &self,
        closed: Option<&str>,
        exit: i32,
        first: Option<&Path>,
        answers: Option<&str>,
    ) -> Output {
        let bin = self.dir.path().join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        let stub = bin.join("opentide");
        std::fs::write(
            &stub,
            format!(
                "#!/bin/bash\n\
                 if [ \"$1 $2\" = \"deploy change-states\" ]; then\n\
                 echo \"$*\" > '{asked}'\n\
                 {answer}\n\
                 fi\n\
                 if [ \"$1 $2\" = \"deploy retire-staging\" ]; then\n\
                 echo \"$*\" > '{args}'\n\
                 if [ \"$3\" = --change-states ]; then cp \"$4\" '{read}'; fi\n\
                 git rev-parse HEAD > '{head}'\n\
                 rm -f '{record}'\n\
                 exit {exit}\n\
                 fi\n\
                 echo \"unexpected: opentide $*\" >&2\n\
                 exit 99\n",
                asked = self.dir.path().join("asked").display(),
                answer = answers.map_or_else(
                    || "exit 1".to_owned(),
                    |answers| format!("printf '%s' '{answers}' > \"$4\"; exit 0")
                ),
                args = self.dir.path().join("args").display(),
                read = self.dir.path().join("read").display(),
                head = self.dir.path().join("head").display(),
                record = RECORD,
            ),
        )
        .unwrap();
        std::fs::set_permissions(&stub, std::fs::Permissions::from_mode(0o755)).unwrap();
        let step = |script: &str| {
            let mut command = Command::new("bash");
            command
                .args(["-e", "-c", script])
                .current_dir(&self.work)
                .env(
                    "PATH",
                    format!(
                        "{}{}:{}",
                        first.map_or(String::new(), |first| format!("{}:", first.display())),
                        bin.display(),
                        std::env::var("PATH").unwrap()
                    ),
                )
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("OPENTIDE_REPO_ROOT", &self.work)
                .env_remove("CLOSED_UNMERGED")
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE");
            if let Some(number) = closed {
                command.env("CLOSED_UNMERGED", number);
            }
            command.output().unwrap()
        };
        let (retire, publish) = cleanup_scripts();
        job(step(&retire), step(&publish))
    }

    fn logged(&self, name: &str) -> String {
        std::fs::read_to_string(self.dir.path().join(name))
            .unwrap()
            .trim()
            .to_owned()
    }

    /// GitLab's `deploy_staging` on this checkout: its `before_script`'s
    /// marker reset and its `script` in one shell, then its `after_script`
    /// in another, as the runner runs them. A *killed* deploy is the job
    /// cancelled mid-deploy: its shell dies, and only `after_script` runs on.
    fn gitlab(&self, written: &[(&str, &str)], killed: bool) -> (Output, Output) {
        let bin = self.stand_in(written, None, if killed { KILLED } else { 0 });
        let (script, after) = gitlab_scripts();
        let shell = |script: &str| {
            Command::new("bash")
                .args(["-e", "-c", script])
                .current_dir(&self.work)
                .env(
                    "PATH",
                    format!("{}:{}", bin.display(), std::env::var("PATH").unwrap()),
                )
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("OPENTIDE_REPO_ROOT", &self.work)
                .env("CI_DEFAULT_BRANCH", "main")
                .env("OPENTIDE_PUSH_URL", &self.origin)
                .env_remove("OPENTIDE_PUSH_SSH_KEY")
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .output()
                .unwrap()
        };
        (shell(&script), shell(&after))
    }

    /// The stand-in `opentide` on the returned directory: its deploy writes
    /// *written*, runs *race*, and exits *exit* ([`KILLED`]: kills the
    /// shell that ran it, as a cancelled job's runner does).
    fn stand_in(
        &self,
        written: &[(&str, &str)],
        race: Option<&[(&str, &str)]>,
        exit: i32,
    ) -> std::path::PathBuf {
        let bin = self.dir.path().join("bin");
        let deployed = self.dir.path().join("deployed");
        std::fs::create_dir_all(&bin).unwrap();
        std::fs::create_dir_all(&deployed).unwrap();
        for (path, text) in written {
            put(&deployed, path, text);
        }
        let race_script = self.dir.path().join("race.sh");
        let mut lines = vec!["set -e".to_owned()];
        if let Some(files) = race {
            let other = self.dir.path().join("other");
            lines.push(format!(
                "git clone -q {} {}",
                self.origin.display(),
                other.display()
            ));
            for (path, text) in files {
                let target = other.join(path);
                lines.push(format!("mkdir -p '{}'", target.parent().unwrap().display()));
                lines.push(format!("printf '%s' '{text}' > '{}'", target.display()));
            }
            lines.push(format!(
                "cd {} && git add -A && git -c user.name=o -c user.email=o@o commit -q -m 'another run' && git push -q origin main",
                other.display()
            ));
        }
        std::fs::write(&race_script, lines.join("\n")).unwrap();
        let stub = bin.join("opentide");
        std::fs::write(
            &stub,
            format!(
                "#!/bin/bash\n\
                 case \"$1 $2\" in\n\
                 \"deploy --dry-run\") exit 0 ;;\n\
                 \"deploy --strategy\") cat '{record}' > '{seen}' 2>/dev/null ; cp -R '{deployed}/.' . ; bash '{race}' ; {finish} ;;\n\
                 \"deploy replay-state\") exec '{real}' \"$@\" ;;\n\
                 esac\n\
                 echo \"unexpected: opentide $*\" >&2\n\
                 exit 99\n",
                deployed = deployed.display(),
                record = RECORD,
                seen = self.dir.path().join("seen").display(),
                race = race_script.display(),
                real = env!("CARGO_BIN_EXE_opentide-cli"),
                finish = if exit == KILLED {
                    "kill -9 $PPID".to_owned()
                } else {
                    format!("exit {exit}")
                },
            ),
        )
        .unwrap();
        std::fs::set_permissions(&stub, std::fs::Permissions::from_mode(0o755)).unwrap();
        bin
    }

    /// Another run's commit of *files* to `origin`'s default branch.
    fn advance(&self, files: &[(&str, &str)]) {
        let other = self.dir.path().join("advance");
        git(
            self.dir.path(),
            &[
                "clone",
                "-q",
                self.origin.to_str().unwrap(),
                other.to_str().unwrap(),
            ],
        );
        for (path, text) in files {
            put(&other, path, text);
        }
        git(&other, &["add", "-A"]);
        git(&other, &["commit", "-q", "-m", "another run"]);
        git(&other, &["push", "-q", "origin", "main"]);
    }

    /// The record the stand-in deploy found in the checkout, if any.
    fn seen(&self) -> Option<String> {
        std::fs::read_to_string(self.dir.path().join("seen"))
            .ok()
            .filter(|text| !text.is_empty())
    }

    /// *path* on `origin`'s default branch, `None` when it holds none.
    fn main(&self, path: &str) -> Option<String> {
        let done = Command::new("git")
            .args(["show", &format!("main:{path}")])
            .current_dir(&self.origin)
            .output()
            .unwrap();
        done.status
            .success()
            .then(|| String::from_utf8(done.stdout).unwrap())
    }

    /// The files the default branch's last commit changed, and its message.
    fn last_commit(&self) -> (Vec<String>, String) {
        let files = git(&self.origin, &["show", "--name-only", "--format=", "main"]);
        let message = git(&self.origin, &["log", "-1", "--format=%s", "main"]);
        (files.lines().map(str::to_owned).collect(), message)
    }
}

const CONFIGURATION: (&str, &str) = (".opentide/configurations/sentinel_one.toml", "# reviewed\n");

fn code(output: &Output) -> i32 {
    output.status.code().unwrap()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn the_records_reach_the_default_branch_and_nothing_else_does() {
    let scene = Scene::new(&[CONFIGURATION]);
    let text = record("100", &[41]);
    let written = [
        (RECORD, text.as_str()),
        (".opentide/states/deployment/x.json", "{}"),
        ("objects/rules/other.yaml", "name: written by the deploy\n"),
    ];
    let output = scene.run(&written, None, 0);
    assert_eq!(code(&output), 0, "{output:?}");
    let (files, message) = scene.last_commit();
    assert_eq!(files, [RECORD]);
    assert_eq!(message, "ci: record staging deployment [skip ci]");
    assert_eq!(scene.main(RECORD).unwrap(), text);
    assert!(scene.main("objects/rules/rule.yaml").is_none());
    // A rerun that changed nothing pushes nothing.
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let output = scene.run(&written, None, 0);
    assert_eq!(code(&output), 0, "{output:?}");
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
}

#[test]
fn a_failed_deploy_still_publishes_and_keeps_its_exit_status() {
    let scene = Scene::new(&[CONFIGURATION]);
    let text = record("100", &[41]);
    let output = scene.run(&[(RECORD, &text)], None, 3);
    assert_eq!(code(&output), 3, "{output:?}");
    assert_eq!(scene.main(RECORD).unwrap(), text);
}

#[test]
fn a_branch_that_moved_elsewhere_is_rebased_onto() {
    let scene = Scene::new(&[CONFIGURATION]);
    let text = record("100", &[41]);
    let output = scene.run(
        &[(RECORD, &text)],
        Some(&[("README.md", "another run\n")]),
        0,
    );
    assert_eq!(code(&output), 0, "{output:?}");
    assert_eq!(scene.main(RECORD).unwrap(), text);
    assert_eq!(scene.main("README.md").unwrap(), "another run\n");
}

#[test]
fn a_record_another_run_changed_is_replayed_and_a_second_id_fails_the_job() {
    let base = record("100", &[41]);
    let scene = Scene::new(&[CONFIGURATION, (RECORD, &base)]);
    // This run bound 300 for change 41 and 43; another run bound 200 for 42.
    let ours = record("300", &[41, 43]);
    let theirs = record("200", &[41, 42]);
    let output = scene.run(&[(RECORD, &ours)], Some(&[(RECORD, &theirs)]), 0);
    assert_eq!(code(&output), 1, "{output:?}");
    assert!(
        stderr(&output).contains("deployment_state_conflict"),
        "{}",
        stderr(&output)
    );
    let published = scene.main(RECORD).unwrap();
    let fs = MemoryFs::new();
    let path = Path::new("/ws").join(RECORD);
    fs.write(&path, published.clone());
    let merged = DeploymentRecord::from_file(&fs, &path, None).unwrap();
    assert_eq!(
        merged.get("sentinel_one", "lab"),
        Some("300"),
        "{published}"
    );
    let numbers: Vec<u64> = merged
        .changes_of("sentinel_one", "lab")
        .iter()
        .map(|change| change.number)
        .collect();
    assert_eq!(numbers, [41, 42, 43], "{published}");
    assert!(published.contains("\"200\""), "{published}");
}

#[test]
fn a_push_refused_while_the_branch_did_not_move_is_unpublished() {
    let scene = Scene::new(&[CONFIGURATION]);
    let hook = scene.origin.join("hooks/pre-receive");
    std::fs::write(&hook, "#!/bin/sh\necho protected >&2\nexit 1\n").unwrap();
    std::fs::set_permissions(&hook, std::fs::Permissions::from_mode(0o755)).unwrap();
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let output = scene.run(&[(RECORD, &record("100", &[41]))], None, 0);
    assert_eq!(code(&output), 1, "{output:?}");
    // Refused at once, not after five retries: the branch had not moved.
    let said = stderr(&output);
    assert!(said.contains("staging_record_unpublished"), "{said}");
    assert!(said.contains("the branch had not moved"), "{said}");
    assert_eq!(
        said.matches("HEAD -> main (pre-receive hook declined)")
            .count(),
        1,
        "{said}"
    );
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
}

#[test]
fn an_ignored_record_folder_fails_and_publishes_nothing() {
    let scene = Scene::new(&[CONFIGURATION, (".gitignore", ".opentide/inflight/\n")]);
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let output = scene.run(&[(RECORD, &record("100", &[41]))], None, 0);
    assert_eq!(code(&output), 1, "{output:?}");
    let said = stderr(&output);
    assert!(said.contains("inflight_record_ignored"), "{said}");
    // The records it could not publish are printed, the other two folders
    // being absent.
    assert!(
        said.contains("What they change on the default branch:"),
        "{said}"
    );
    assert!(said.contains(&format!("+++ b/{RECORD}")), "{said}");
    assert!(said.contains("\"sentinel_one\""), "{said}");
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
}

#[test]
fn no_reviewed_configuration_deploys_and_publishes_nothing() {
    let scene = Scene::new(&[]);
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let output = scene.run(&[(RECORD, &record("100", &[41]))], None, 0);
    assert_eq!(code(&output), 0, "{output:?}");
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
}

#[test]
fn the_deploy_reads_the_records_of_the_default_branch_not_the_pull_requests() {
    let scene = Scene::new(&[CONFIGURATION]);
    // Another run published a record after this pull request was cut.
    let theirs = record("200", &[42]);
    scene.advance(&[(RECORD, &theirs)]);
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let output = scene.run(&[], None, 0);
    assert_eq!(code(&output), 0, "{output:?}");
    assert_eq!(scene.seen().as_deref(), Some(theirs.as_str()));
    // Nothing of its own to publish, so nothing is pushed.
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
}

/// The side ref the trap pushed, if any: `refs/opentide/deployment-state/*`
/// on `origin`, with the files its commit changed.
fn side_refs(scene: &Scene) -> Vec<(String, Vec<String>)> {
    let refs = git(
        &scene.origin,
        &[
            "for-each-ref",
            "--format=%(refname)",
            "refs/opentide/deployment-state/",
        ],
    );
    refs.lines()
        .map(|name| {
            let files = git(&scene.origin, &["show", "--name-only", "--format=", name]);
            (name.to_owned(), files.lines().map(str::to_owned).collect())
        })
        .collect()
}

#[test]
fn an_unpublished_record_is_printed_and_pushed_to_its_side_ref() {
    let scene = Scene::new(&[CONFIGURATION]);
    let hook = scene.origin.join("hooks/pre-receive");
    // The default branch is protected; the side refs are not.
    std::fs::write(
        &hook,
        "#!/bin/sh\nwhile read -r old new name; do\n  case \"$name\" in refs/heads/main) echo protected >&2; exit 1 ;; esac\ndone\n",
    )
    .unwrap();
    std::fs::set_permissions(&hook, std::fs::Permissions::from_mode(0o755)).unwrap();
    let text = record("100", &[41]);
    let output = scene.run(&[(RECORD, &text)], None, 0);
    assert_eq!(code(&output), 1, "{output:?}");
    let said = stderr(&output);
    assert!(said.contains("did not reach the default branch"), "{said}");
    // The record's diff, with its id, is in the log.
    assert!(said.contains(&format!("+++ b/{RECORD}")), "{said}");
    assert!(said.contains("\"100\""), "{said}");
    let refs = side_refs(&scene);
    assert_eq!(refs.len(), 1, "{refs:?}");
    assert_eq!(refs[0].1, [RECORD]);
    assert!(said.contains(&refs[0].0), "{said}");
    // The worktree the publish used is gone.
    let worktrees = git(&scene.work, &["worktree", "list"]);
    assert_eq!(worktrees.lines().count(), 1, "{worktrees}");
}

#[test]
fn a_push_rejected_five_times_while_the_branch_moves_gives_up_and_keeps_the_record() {
    let scene = Scene::new(&[CONFIGURATION]);
    // Another run lands on main just before each of this job's pushes to it.
    let bin = scene.dir.path().join("racer");
    std::fs::create_dir_all(&bin).unwrap();
    let real = Command::new("sh")
        .args(["-c", "command -v git"])
        .output()
        .unwrap()
        .stdout;
    let real = String::from_utf8(real).unwrap().trim().to_owned();
    std::fs::write(
        bin.join("git"),
        format!(
            "#!/bin/sh\n\
             case \"$*\" in *'push origin HEAD:main'*)\n  \
             tree=$({real} --git-dir='{origin}' rev-parse 'main^{{tree}}')\n  \
             next=$({real} --git-dir='{origin}' -c user.name=o -c user.email=o@o commit-tree \"$tree\" -p main -m race)\n  \
             {real} --git-dir='{origin}' update-ref refs/heads/main \"$next\"\n  \
             echo raced >&2 ;;\n\
             esac\n\
             exec {real} \"$@\"\n",
            origin = scene.origin.display(),
        ),
    )
    .unwrap();
    std::fs::set_permissions(bin.join("git"), std::fs::Permissions::from_mode(0o755)).unwrap();
    let output = scene.run_on(&[(RECORD, &record("100", &[41]))], None, 0, Some(&bin));
    assert_eq!(code(&output), 1, "{output:?}");
    let said = stderr(&output);
    assert!(said.contains("rejected 5 times"), "{said}");
    assert_eq!(said.matches("raced").count(), 5, "{said}");
    assert!(scene.main(RECORD).is_none());
    assert_eq!(side_refs(&scene).len(), 1, "{said}");
}

#[test]
fn a_record_that_does_not_replay_is_unpublished_and_kept() {
    let base = record("100", &[41]);
    let scene = Scene::new(&[CONFIGURATION, (RECORD, &base)]);
    // Another run left a record that does not read: the replay fails.
    let output = scene.run(
        &[(RECORD, &record("300", &[41, 43]))],
        Some(&[(RECORD, "{not json")]),
        0,
    );
    assert_eq!(code(&output), 1, "{output:?}");
    let said = stderr(&output);
    assert!(said.contains("could not be replayed"), "{said}");
    assert!(said.contains("did not reach the default branch"), "{said}");
    assert_eq!(scene.main(RECORD).as_deref(), Some("{not json"));
    assert_eq!(side_refs(&scene).len(), 1, "{said}");
}

#[test]
fn the_cleanup_retires_on_the_tip_and_publishes_the_records_it_changed() {
    let theirs = record("200", &[42]);
    let scene = Scene::new(&[CONFIGURATION, (RECORD, &theirs)]);
    // The checkout is a pull request's, behind a tip that moved on.
    scene.advance(&[("README.md", "later\n")]);
    let tip = git(&scene.origin, &["rev-parse", "main"]);
    let output = scene.cleanup(Some("42"), 0);
    assert_eq!(code(&output), 0, "{output:?}");
    assert_eq!(
        scene.logged("args"),
        "deploy retire-staging --closed-unmerged 42"
    );
    assert_eq!(scene.logged("head"), tip);
    let (files, message) = scene.last_commit();
    assert_eq!(files, [RECORD]);
    assert_eq!(message, "ci: staging cleanup [skip ci]");
    assert!(scene.main(RECORD).is_none());
    assert_eq!(scene.main("README.md").unwrap(), "later\n");
}

#[test]
fn the_scheduled_cleanup_names_no_change_and_keeps_a_failed_retires_status() {
    let theirs = record("200", &[42]);
    let scene = Scene::new(&[CONFIGURATION, (RECORD, &theirs)]);
    let output = scene.cleanup(None, 1);
    assert_eq!(code(&output), 1, "{output:?}");
    assert_eq!(scene.logged("args"), "deploy retire-staging");
    // What the retire changed before it failed is still published.
    assert!(scene.main(RECORD).is_none());
}

/// A `git` on the returned directory that fails `git <args>` exactly and
/// runs every other command.
fn failing_git(scene: &Scene, args: &str) -> std::path::PathBuf {
    let bin = scene.dir.path().join("broken-overlay");
    std::fs::create_dir_all(&bin).unwrap();
    let real = Command::new("sh")
        .args(["-c", "command -v git"])
        .output()
        .unwrap()
        .stdout;
    let real = String::from_utf8(real).unwrap().trim().to_owned();
    std::fs::write(
        bin.join("git"),
        format!(
            "#!/bin/sh\n\
             if [ \"$*\" = '{args}' ]; then echo 'git failed' >&2; exit 1; fi\n\
             exec {real} \"$@\"\n"
        ),
    )
    .unwrap();
    std::fs::set_permissions(bin.join("git"), std::fs::Permissions::from_mode(0o755)).unwrap();
    bin
}

/// A deploy step that dies in the overlay, after it removed the records'
/// folders and before it restored them, never started its deploy: the
/// publish, which runs whatever the step's outcome, sends nothing, and the
/// default branch keeps every record. The markers an earlier job left in
/// the same checkout (a self-hosted runner) do not count: each job removes
/// them first.
#[test]
fn a_deploy_step_that_dies_in_the_overlay_publishes_nothing() {
    let scene = Scene::new(&[CONFIGURATION]);
    // An earlier job in this checkout published, and left its markers.
    let output = scene.run(&[(RECORD, &record("100", &[41]))], None, 0);
    assert_eq!(code(&output), 0, "{output:?}");
    let published = scene.main(RECORD).unwrap();
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let bin = failing_git(
        &scene,
        "checkout FETCH_HEAD -- .opentide/inflight/deployment",
    );
    let output = scene.run_on(&[], None, 0, Some(&bin));
    assert_ne!(code(&output), 0, "{output:?}");
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(said.contains("No deploy or retire started"), "{said}");
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
    assert_eq!(scene.main(RECORD).unwrap(), published);
    assert!(side_refs(&scene).is_empty());
}

/// GitLab's `deploy_staging`, twice in one checkout, as a runner that keeps
/// `.git/` runs it. The first job deploys and publishes in its `script`; its
/// `after_script` publishes nothing more. The second is cancelled during
/// its deploy: its `script` dies there, and its `after_script` publishes the
/// records the deploy wrote, whatever markers the first job left.
#[test]
fn gitlab_publishes_from_after_script_only_when_the_deploy_was_cancelled() {
    let scene = Scene::new(&[CONFIGURATION]);
    let first = record("100", &[41]);
    let (script, after) = scene.gitlab(&[(RECORD, &first)], false);
    assert_eq!(code(&script), 0, "{script:?}");
    assert_eq!(scene.main(RECORD).as_deref(), Some(first.as_str()));
    let published = git(&scene.origin, &["rev-parse", "main"]);
    assert_eq!(code(&after), 0, "{after:?}");
    assert!(!stderr(&after).contains("The job stopped"), "{after:?}");
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), published);

    let second = record("100", &[41, 43]);
    let (script, after) = scene.gitlab(&[(RECORD, &second)], true);
    assert!(!script.status.success(), "{script:?}");
    assert_eq!(code(&after), 0, "{after:?}");
    assert!(
        stderr(&after).contains("The job stopped after the staging deploy started"),
        "{after:?}"
    );
    assert_eq!(scene.main(RECORD).as_deref(), Some(second.as_str()));
}

/// A cleanup that stops before its retire started (here, its checkout of
/// the tip) publishes nothing, whatever markers an earlier cleanup left in
/// the same checkout.
#[test]
fn a_cleanup_that_stops_before_its_retire_publishes_nothing() {
    let theirs = record("200", &[42]);
    let scene = Scene::new(&[CONFIGURATION, (RECORD, &theirs)]);
    let output = scene.cleanup(Some("42"), 0);
    assert_eq!(code(&output), 0, "{output:?}");
    scene.advance(&[(RECORD, &record("300", &[43]))]);
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let bin = failing_git(&scene, "checkout -q --detach refs/remotes/origin/main");
    let output = scene.cleanup_on(Some("43"), 0, Some(&bin));
    assert_ne!(code(&output), 0, "{output:?}");
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(said.contains("No deploy or retire started"), "{said}");
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
    assert!(side_refs(&scene).is_empty());
}

/// The schedule asks the forge (#4412) and hands its answers to the retire,
/// from a file outside the working tree.
#[test]
fn the_scheduled_cleanup_passes_the_forges_answers_to_the_retire() {
    let theirs = record("200", &[42]);
    let scene = Scene::new(&[CONFIGURATION, (RECORD, &theirs)]);
    let answers = r#"{"github":{"42":"closed"}}"#;
    let output = scene.cleanup_asking(None, 0, Some(answers));
    assert_eq!(code(&output), 0, "{output:?}");
    let asked = scene.logged("asked");
    let file = asked
        .strip_prefix("deploy change-states --output ")
        .unwrap();
    assert!(file.contains(".git/"), "{file}");
    assert_eq!(
        scene.logged("args"),
        format!("deploy retire-staging --change-states {file}")
    );
    assert_eq!(scene.logged("read"), answers);
    assert!(
        !stderr(&output).contains("change_states_unanswered"),
        "{output:?}"
    );
}

/// A pull request's `closed` event names its own number: the forge is not
/// asked, so an answer that lags the event cannot refuse the retire.
#[test]
fn the_closed_event_does_not_ask_the_forge() {
    let theirs = record("200", &[42]);
    let scene = Scene::new(&[CONFIGURATION, (RECORD, &theirs)]);
    let output = scene.cleanup_asking(Some("42"), 0, Some(r#"{"github":{"42":"open"}}"#));
    assert_eq!(code(&output), 0, "{output:?}");
    assert!(!scene.dir.path().join("asked").exists());
    assert_eq!(
        scene.logged("args"),
        "deploy retire-staging --closed-unmerged 42"
    );
}
