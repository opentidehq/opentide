//! The generated GitHub production job's steps, run against a bare `origin`:
//! the overlay takes the inflight records from the default-branch tip, and
//! the write-back commits what the fold changed in them (deployment-state
//! CI requirements 2 and 4). The deploy is a stand-in that folds by hand.
//! GitLab and Azure run the same scripts (`scripts.sh.j2`'s `overlay` and
//! `writeback`).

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
use opentide_compile::ci::{DriftOptions, Options, Provider, render};

const RECORD: &str = ".opentide/inflight/deployment/00000000-0000-4000-8003-000000000041.json";
const SHARD: &str = ".opentide/states/deployment/00000000-0000-4000-8003-000000000041.json";
const DUPLICATES: &str = ".opentide/inflight/deployment/00000000-0000-4000-8003-000000000042.json";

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

/// The production job's overlay step, deploy step and write-back step.
fn steps() -> [String; 3] {
    let text = render(&options()).unwrap();
    let document = opentide_schema::node::load(&text).unwrap();
    let root = Json::from_node(document.root_node().unwrap());
    let steps = root
        .get("jobs")
        .and_then(|jobs| jobs.get("deploy_production"))
        .and_then(|job| job.get("steps"))
        .and_then(Json::as_array)
        .unwrap();
    let run = |name: &str| {
        steps
            .iter()
            .find(|step| step.get("name").and_then(Json::as_str) == Some(name))
            .and_then(|step| step.get("run"))
            .and_then(Json::as_str)
            .unwrap()
            .to_owned()
    };
    [
        run("Use the default branch's deployment state"),
        run("Deploy"),
        run("Commit deployment write-backs"),
    ]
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

/// `origin` whose `main` moved on after the commit the job checks out: the
/// staging job published *published* there since.
struct Scene {
    dir: tempfile::TempDir,
    origin: PathBuf,
    seed: PathBuf,
    work: PathBuf,
}

impl Scene {
    fn new(published: &[(&str, &str)]) -> Self {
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
        put(&seed, "objects/rules/rule.yaml", "name: the merged rule\n");
        git(&seed, &["add", "-A"]);
        git(&seed, &["commit", "-q", "-m", "the merge"]);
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
        for (path, text) in published {
            put(&seed, path, text);
        }
        git(&seed, &["add", "-A"]);
        git(
            &seed,
            &[
                "commit",
                "-q",
                "-m",
                "ci: record staging deployment [skip ci]",
            ],
        );
        git(&seed, &["push", "-q", origin.to_str().unwrap(), "main"]);
        Self {
            dir,
            origin,
            seed,
            work,
        }
    }

    /// The job's three steps, with a stand-in `opentide` whose `RELEASE`
    /// deploy folds: it notes whether the record was there, binds the
    /// shard, and replaces the record's *path* with *folded* (deletes it
    /// when `None`).
    fn run(&self, path: &str, folded: Option<&str>) -> Vec<Output> {
        let fold = folded.map_or_else(
            || format!("rm -f '{path}'"),
            |text| format!("printf '%s' '{text}' > '{path}'"),
        );
        let fold = format!(
            "mkdir -p .opentide/states/deployment\n  \
             printf '%s' '{{\"id\": \"100\"}}' > '{SHARD}'\n  \
             {fold}"
        );
        self.steps(path, &fold, &[])
    }

    /// The job's three steps, the stand-in deploy running *fold* (shell
    /// lines) after noting whether *path* was there, and the staging job
    /// publishing *concurrent* to `main` after the deploy and before the
    /// write-back. `opentide deploy replay-state` is the real one.
    fn steps(&self, path: &str, fold: &str, concurrent: &[(&str, Option<&str>)]) -> Vec<Output> {
        let bin = self.dir.path().join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        let stub = bin.join("opentide");
        std::fs::write(
            &stub,
            format!(
                "#!/bin/bash\n\
                 case \"$*\" in\n\
                 *--dry-run*) exit 0 ;;\n\
                 'deploy replay-state '*) exec '{real}' \"$@\" ;;\n\
                 'deploy --strategy RELEASE'*)\n  \
                 if [ -f '{path}' ]; then echo seen > '{seen}'; fi\n  \
                 {fold}\n  \
                 exit 0 ;;\n\
                 esac\n\
                 echo \"unexpected: opentide $*\" >&2\n\
                 exit 99\n",
                seen = self.dir.path().join("seen").display(),
                real = env!("CARGO_BIN_EXE_opentide-cli"),
            ),
        )
        .unwrap();
        std::fs::set_permissions(&stub, std::fs::Permissions::from_mode(0o755)).unwrap();
        let step = |script: &str| {
            Command::new("bash")
                .args(["-e", "-c", script])
                .current_dir(&self.work)
                .env(
                    "PATH",
                    format!("{}:{}", bin.display(), std::env::var("PATH").unwrap()),
                )
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .output()
                .unwrap()
        };
        let [overlay, deploy, writeback] = steps();
        let mut outputs = vec![step(&overlay), step(&deploy)];
        if !concurrent.is_empty() {
            for (path, text) in concurrent {
                match text {
                    Some(text) => put(&self.seed, path, text),
                    None => std::fs::remove_file(self.seed.join(path)).unwrap(),
                }
            }
            git(&self.seed, &["add", "-A"]);
            git(
                &self.seed,
                &[
                    "commit",
                    "-q",
                    "-m",
                    "ci: record staging deployment [skip ci]",
                ],
            );
            git(
                &self.seed,
                &["push", "-q", self.origin.to_str().unwrap(), "main"],
            );
        }
        outputs.push(step(&writeback));
        outputs
    }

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

    fn seen(&self) -> bool {
        self.dir.path().join("seen").exists()
    }
}

fn succeeded(outputs: &[Output]) {
    for output in outputs {
        assert!(output.status.success(), "{output:?}");
    }
}

/// The fold moved the record's binding into the shard: the record the
/// staging job published after this commit was read, and its removal
/// reaches the default branch with the shard.
#[test]
fn a_folded_records_removal_reaches_the_default_branch() {
    let scene = Scene::new(&[(RECORD, "{\"published\": true}")]);
    succeeded(&scene.run(RECORD, None));
    assert!(scene.seen(), "the overlay did not bring the tip's record");
    assert_eq!(scene.main(SHARD).as_deref(), Some("{\"id\": \"100\"}"));
    assert_eq!(scene.main(RECORD), None);
}

/// The fold displaced a shard id into the record: the edited record is
/// committed, so the staging cleanup finds the id to delete.
#[test]
fn a_records_displaced_id_reaches_the_default_branch() {
    let scene = Scene::new(&[(DUPLICATES, "{\"published\": true}")]);
    let folded = "{\"displaced\": [\"90\"]}";
    succeeded(&scene.run(DUPLICATES, Some(folded)));
    assert!(scene.seen());
    assert_eq!(scene.main(DUPLICATES).as_deref(), Some(folded));
}

/// A staging job published the same record while production deployed: the
/// write-back's rebase conflicts on it, and the replay merges the record per
/// entry (this run's fold removed `m`, the staging job added `n`) rather
/// than keep either side's file.
#[test]
fn a_record_a_staging_job_publishes_meanwhile_is_merged_not_overwritten() {
    use opentide_workspace::MemoryFs;
    use opentide_workspace::state::inflight::{Change, FalcoRecord, Forge};
    use opentide_workspace::sysdig_falco::{Key, Kind};

    const FALCO: &str = ".opentide/inflight/sysdig-falco/eu3.json";
    let key = |name: &str| Key {
        kind: Kind::Macro,
        name: name.to_owned(),
        append: false,
    };
    let record = |entries: &[(&str, &str, u64)]| {
        let mut record = FalcoRecord::load(&MemoryFs::new(), Path::new("/ws"), "eu3").unwrap();
        for (name, id, number) in entries {
            let change = Change {
                forge: Forge::GitHub,
                number: *number,
                url: format!("https://example.test/{number}"),
                version: None,
                recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
                merged: false,
            };
            record.bind(&key(name), id, None, change).unwrap();
        }
        record.render().unwrap()
    };
    let scene = Scene::new(&[(FALCO, &record(&[("m", "7", 41)]))]);
    let outputs = scene.steps(
        FALCO,
        &format!("rm -f '{FALCO}'"),
        &[(FALCO, Some(&record(&[("m", "7", 41), ("n", "8", 42)])))],
    );
    succeeded(&outputs[..2]);
    let writeback = &outputs[2];
    let stderr = String::from_utf8_lossy(&writeback.stderr);
    // The rule write-back is dropped (there is none here) and the job fails
    // after publishing the replayed state, as on every conflicting rebase.
    assert!(!writeback.status.success(), "{writeback:?}");
    assert!(
        stderr.contains("pushing the deployment state alone"),
        "{stderr}"
    );
    let text = scene
        .main(FALCO)
        .expect("the record was overwritten by a delete");
    let merged = FalcoRecord::from_file(Path::new(FALCO), &text).unwrap();
    assert!(merged.get(&key("m")).is_none(), "{text}");
    assert_eq!(
        merged.get(&key("n")).map(|entry| entry.id.as_str()),
        Some("8")
    );
}
