//! The generated GitHub staging job's script, run against a bare `origin`:
//! it publishes the inflight records a staging deploy wrote to the default
//! branch, and nothing else (deployment-state CI requirement 9). The deploy
//! is a stand-in; the replay of a conflicting record is the real
//! `opentide deploy replay-state`. GitLab and Azure run the same script
//! (`scripts.sh.j2`'s `deploy_then_publish`).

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
        backtest: false,
        backtest_platforms: Vec::new(),
        backtest_credentials: IndexMap::new(),
        shared_tenants: Vec::new(),
        user_region: None,
    }
}

/// The deploy_staging step's script of the GitHub workflow `setup ci`
/// writes.
fn script() -> String {
    let text = render(&options()).unwrap();
    let document = opentide_schema::node::load(&text).unwrap();
    let root = Json::from_node(document.root_node().unwrap());
    let steps = root
        .get("jobs")
        .and_then(|jobs| jobs.get("deploy_staging"))
        .and_then(|job| job.get("steps"))
        .and_then(Json::as_array)
        .unwrap();
    steps
        .iter()
        .find(|step| {
            step.get("name")
                .and_then(Json::as_str)
                .is_some_and(|name| name.starts_with("Deploy staging"))
        })
        .and_then(|step| step.get("run"))
        .and_then(Json::as_str)
        .unwrap()
        .to_owned()
}

/// The staging_cleanup step's script of the GitHub staging cleanup workflow
/// `setup ci` writes beside the pipeline.
fn cleanup_script() -> String {
    let (_, text) = render_cleanup(&options()).unwrap().unwrap();
    let document = opentide_schema::node::load(&text).unwrap();
    let root = Json::from_node(document.root_node().unwrap());
    root.get("jobs")
        .and_then(|jobs| jobs.get("staging_cleanup"))
        .and_then(|job| job.get("steps"))
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .find(|step| {
            step.get("name")
                .and_then(Json::as_str)
                .is_some_and(|name| name.starts_with("Delete closed"))
        })
        .and_then(|step| step.get("run"))
        .and_then(Json::as_str)
        .unwrap()
        .to_owned()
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
                 \"deploy --strategy\") cat '{record}' > '{seen}' 2>/dev/null ; cp -R '{deployed}/.' . ; bash '{race}' ; exit {exit} ;;\n\
                 \"deploy replay-state\") exec '{real}' \"$@\" ;;\n\
                 esac\n\
                 echo \"unexpected: opentide $*\" >&2\n\
                 exit 99\n",
                deployed = deployed.display(),
                record = RECORD,
                seen = self.dir.path().join("seen").display(),
                race = race_script.display(),
                real = env!("CARGO_BIN_EXE_opentide-cli"),
            ),
        )
        .unwrap();
        std::fs::set_permissions(&stub, std::fs::Permissions::from_mode(0o755)).unwrap();
        Command::new("bash")
            .args(["-e", "-c", &script()])
            .current_dir(&self.work)
            .env(
                "PATH",
                format!("{}:{}", bin.display(), std::env::var("PATH").unwrap()),
            )
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("OPENTIDE_REPO_ROOT", &self.work)
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .output()
            .unwrap()
    }

    /// Runs the staging cleanup's step for the closed pull request
    /// *closed* (none: the schedule), with a stand-in `opentide deploy
    /// retire-staging` that logs its arguments and the commit it ran on,
    /// deletes the record, and exits *exit*, and a stand-in `opentide
    /// deploy change-states` that logs its arguments and writes *answers*
    /// to its `--output`, or fails when there are none.
    fn cleanup(&self, closed: Option<&str>, exit: i32) -> Output {
        self.cleanup_asking(closed, exit, None)
    }

    /// [`cleanup`](Self::cleanup), the forge answering *answers*.
    fn cleanup_asking(&self, closed: Option<&str>, exit: i32, answers: Option<&str>) -> Output {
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
        let mut command = Command::new("bash");
        command
            .args(["-e", "-c", &cleanup_script()])
            .current_dir(&self.work)
            .env(
                "PATH",
                format!("{}:{}", bin.display(), std::env::var("PATH").unwrap()),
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
    }

    fn logged(&self, name: &str) -> String {
        std::fs::read_to_string(self.dir.path().join(name))
            .unwrap()
            .trim()
            .to_owned()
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
    assert_eq!(said.matches("protected").count(), 1, "{said}");
    assert_eq!(git(&scene.origin, &["rev-parse", "main"]), before);
}

#[test]
fn an_ignored_record_folder_fails_and_publishes_nothing() {
    let scene = Scene::new(&[CONFIGURATION, (".gitignore", ".opentide/inflight/\n")]);
    let before = git(&scene.origin, &["rev-parse", "main"]);
    let output = scene.run(&[(RECORD, &record("100", &[41]))], None, 0);
    assert_eq!(code(&output), 1, "{output:?}");
    assert!(
        stderr(&output).contains("inflight_record_ignored"),
        "{}",
        stderr(&output)
    );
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
    // The forge could not be asked: the retire runs without its answers.
    assert!(
        scene
            .logged("asked")
            .starts_with("deploy change-states --output ")
    );
    assert!(
        stderr(&output).contains("change_states_unanswered"),
        "{output:?}"
    );
    assert_eq!(scene.logged("args"), "deploy retire-staging");
    // What the retire changed before it failed is still published.
    assert!(scene.main(RECORD).is_none());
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
