//! The generated GitHub production job's steps, run against a bare `origin`:
//! the overlay takes the inflight records from the default-branch tip, and
//! the write-back commits what the fold changed in them (deployment-state
//! CI requirements 2 and 4), merging a record a staging job published
//! meanwhile through the real `opentide deploy replay-state` (requirement
//! 5). The deploy is a stand-in that folds by hand, and notes the forge's
//! answers it was given (`--change-states`, #4438).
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
        exclusions: false,
        exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
        backtest: false,
        backtest_platforms: Vec::new(),
        backtest_credentials: IndexMap::new(),
        shared_tenants: Vec::new(),
        user_region: None,
    }
}

/// The production job's overlay step, preview step (the forge's question
/// and the dry run), deploy step and write-back step.
fn steps() -> [String; 4] {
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
        run("Preview the deploy"),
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
        Self::with_base(&[], published)
    }

    /// As [`Scene::new`], the commit the job checks out also holding *base*.
    fn with_base(base: &[(&str, &str)], published: &[(&str, &str)]) -> Self {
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
        for (path, text) in base {
            put(&seed, path, text);
        }
        git(&seed, &["add", "-f", "-A"]);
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
        git(&seed, &["add", "-f", "-A"]);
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
        self.steps_asking(path, fold, concurrent, None)
    }

    /// [`Self::steps`], `opentide deploy change-states` writing *answers*
    /// as the forge's (failing, as a forge that cannot be asked, when
    /// `None`). The stand-in deploy notes its arguments (`args`) and copies
    /// the `--change-states` file it was given (`read`).
    fn steps_asking(
        &self,
        path: &str,
        fold: &str,
        concurrent: &[(&str, Option<&str>)],
        answers: Option<&str>,
    ) -> Vec<Output> {
        let bin = self.dir.path().join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        let stub = bin.join("opentide");
        std::fs::write(
            &stub,
            format!(
                "#!/bin/bash\n\
                 case \"$*\" in\n\
                 *--dry-run*)\n  \
                 echo \"$*\" > '{dry}'\n  \
                 if [ \"${{@: -2:1}}\" = --change-states ]; then cp \"${{@: -1}}\" '{dry_read}'; fi\n  \
                 exit 0 ;;\n\
                 'validate --strict '*) exit 0 ;;\n\
                 'deploy replay-state '*) exec '{real}' \"$@\" ;;\n\
                 'deploy change-states --output '*) {answer} ;;\n\
                 'deploy --strategy RELEASE'*)\n  \
                 echo \"$*\" > '{args}'\n  \
                 if [ \"${{@: -2:1}}\" = --change-states ]; then cp \"${{@: -1}}\" '{read}'; fi\n  \
                 if [ -f '{path}' ]; then echo seen > '{seen}'; fi\n  \
                 {fold}\n  \
                 exit 0 ;;\n\
                 esac\n\
                 echo \"unexpected: opentide $*\" >&2\n\
                 exit 99\n",
                seen = self.dir.path().join("seen").display(),
                real = env!("CARGO_BIN_EXE_opentide-cli"),
                args = self.dir.path().join("args").display(),
                dry = self.dir.path().join("dry").display(),
                dry_read = self.dir.path().join("dry_read").display(),
                read = self.dir.path().join("read").display(),
                answer = answers.map_or_else(
                    || "printf partial > \"$4\"; exit 1".to_owned(),
                    |answers| format!("printf '%s' '{answers}' > \"$4\"; exit 0"),
                ),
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
        let [overlay, preview, deploy, writeback] = steps();
        let mut outputs = vec![step(&overlay), step(&preview), step(&deploy)];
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

    /// What the stand-in deploy was given: its arguments, and the
    /// `--change-states` file's text when it was given one.
    fn deployed_with(&self) -> (String, Option<String>) {
        self.given("args", "read")
    }

    /// What the stand-in dry run was given, as [`Self::deployed_with`].
    fn previewed_with(&self) -> (String, Option<String>) {
        self.given("dry", "dry_read")
    }

    fn given(&self, args: &str, read: &str) -> (String, Option<String>) {
        let args = std::fs::read_to_string(self.dir.path().join(args)).unwrap();
        (
            args.trim().to_owned(),
            std::fs::read_to_string(self.dir.path().join(read)).ok(),
        )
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

const RULE: &str = "objects/rules/rule.yaml";
const FALCO: &str = ".opentide/inflight/sysdig-falco/eu3.json";
const PROMOTED: &str = "name: the merged rule\nstatus: production\n";

/// A shard binding the rule to *id* on SentinelOne `lab`, as deploy writes it.
fn shard(id: &str) -> String {
    use opentide_workspace::MemoryFs;
    use opentide_workspace::state::shard::{ExternalId, Shard};
    let mut shard = Shard::load(
        &MemoryFs::new(),
        Path::new("/ws"),
        "00000000-0000-4000-8003-000000000041",
    )
    .unwrap();
    shard
        .set("sentinel_one", "lab", &ExternalId::Text(id.to_owned()))
        .unwrap();
    shard.render().unwrap()
}

fn falco_key(name: &str) -> opentide_workspace::sysdig_falco::Key {
    opentide_workspace::sysdig_falco::Key {
        kind: opentide_workspace::sysdig_falco::Kind::Macro,
        name: name.to_owned(),
        append: false,
    }
}

/// The Falco record of `eu3` holding *entries* (name, id, change number).
fn falco_record(entries: &[(&str, &str, u64)]) -> String {
    use opentide_workspace::MemoryFs;
    use opentide_workspace::state::inflight::{Change, FalcoRecord, Forge};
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
        record.bind(&falco_key(name), id, None, change).unwrap();
    }
    record.render().unwrap()
}

/// The names the `eu3` Falco record on `main` holds.
fn falco_names(scene: &Scene) -> Vec<String> {
    let text = scene.main(FALCO).unwrap();
    let record =
        opentide_workspace::state::inflight::FalcoRecord::from_file(Path::new(FALCO), &text)
            .unwrap();
    record
        .entries
        .into_iter()
        .map(|entry| entry.key.name)
        .collect()
}

/// The stand-in deploy: binds the rule in its shard, promotes the rule file
/// and folds the Falco record's `m` away (the record is deleted).
fn deploy_and_fold() -> String {
    format!(
        "mkdir -p .opentide/states/deployment\n  \
         printf '%s' '{shard}' > '{SHARD}'\n  \
         printf '%s' '{PROMOTED}' > '{RULE}'\n  \
         rm -f '{FALCO}'",
        shard = shard("100"),
    )
}

/// A staging job published the same record while production deployed: the
/// write-back's rebase conflicts on it, and the replay merges the record per
/// entry (this run's fold removed `m`, the staging job added `n`) rather
/// than keep either side's file. No rule file conflicted, so the rule's
/// promotion is kept and the job succeeds.
#[test]
fn a_record_a_staging_job_publishes_meanwhile_is_merged_and_the_job_succeeds() {
    let scene = Scene::new(&[(FALCO, &falco_record(&[("m", "7", 41)]))]);
    let outputs = scene.steps(
        FALCO,
        &deploy_and_fold(),
        &[(
            FALCO,
            Some(&falco_record(&[("m", "7", 41), ("n", "8", 42)])),
        )],
    );
    succeeded(&outputs);
    assert!(scene.seen());
    assert_eq!(scene.main(SHARD), Some(shard("100")));
    assert_eq!(scene.main(RULE).as_deref(), Some(PROMOTED));
    assert_eq!(falco_names(&scene), ["n"]);
}

/// The same race, but the default branch also changed the promoted rule
/// file: the rule write-back is dropped and the job fails after publishing
/// the deployment state, the merged record with it.
#[test]
fn a_rule_file_the_default_branch_changed_meanwhile_drops_the_rule_write_back() {
    let scene = Scene::new(&[(FALCO, &falco_record(&[("m", "7", 41)]))]);
    let theirs = "name: the merged rule, edited\n";
    let outputs = scene.steps(
        FALCO,
        &deploy_and_fold(),
        &[
            (
                FALCO,
                Some(&falco_record(&[("m", "7", 41), ("n", "8", 42)])),
            ),
            (RULE, Some(theirs)),
        ],
    );
    succeeded(&outputs[..3]);
    let writeback = &outputs[3];
    assert!(!writeback.status.success(), "{writeback:?}");
    let stderr = String::from_utf8_lossy(&writeback.stderr);
    assert!(
        stderr.contains("pushing the deployment state alone"),
        "{stderr}"
    );
    assert_eq!(scene.main(SHARD), Some(shard("100")));
    assert_eq!(scene.main(RULE).as_deref(), Some(theirs));
    assert_eq!(falco_names(&scene), ["n"]);
}

/// `.opentide/inflight/` is in `.gitignore` though a record there is
/// tracked: the fold's deletion of the tracked record and the shard are
/// still committed and pushed, the record the fold created there is left
/// out, and the job fails with `inflight_record_ignored`.
#[test]
fn an_ignored_record_folder_never_blocks_the_state_commit() {
    let scene = Scene::with_base(
        &[(".gitignore", ".opentide/inflight/\n")],
        &[(FALCO, &falco_record(&[("m", "7", 41)]))],
    );
    let fold = format!(
        "{}\n  mkdir -p .opentide/inflight/deployment\n  printf '%s' '{{}}' > '{RECORD}'",
        deploy_and_fold()
    );
    let outputs = scene.steps(FALCO, &fold, &[]);
    succeeded(&outputs[..3]);
    let writeback = &outputs[3];
    assert!(!writeback.status.success(), "{writeback:?}");
    let stderr = String::from_utf8_lossy(&writeback.stderr);
    assert!(stderr.contains("inflight_record_ignored"), "{stderr}");
    assert_eq!(scene.main(SHARD), Some(shard("100")));
    assert_eq!(scene.main(RULE).as_deref(), Some(PROMOTED));
    assert_eq!(scene.main(FALCO), None);
    assert_eq!(scene.main(RECORD), None);
}

/// The production job asks the forge which recorded changes merged before
/// it deploys, and the RELEASE deploy reads the answers (#4438): pull request
/// 41 closed without merging, so its binding is never folded as merged,
/// however far the default branch's rule version went
/// (`deploy_adopt`'s `the_forges_answer_corrects_a_wrong_version_guess`).
#[test]
fn the_release_deploy_reads_the_forges_answers() {
    let scene = Scene::new(&[(RECORD, "{\"published\": true}")]);
    let answers = r#"{"github": {"41": "closed", "42": "merged"}}"#;
    let outputs = scene.steps_asking(RECORD, "", &[], Some(answers));
    succeeded(&outputs);
    let (args, read) = scene.deployed_with();
    assert!(
        args.starts_with("deploy --strategy RELEASE --prune --skip-unconfigured --change-states "),
        "{args}"
    );
    assert!(args.ends_with("opentide-change-states.json"), "{args}");
    assert_eq!(read.as_deref(), Some(answers));
    // The dry run, a step before, reads the same answers: the preview and
    // the deploy never disagree on who owns a name-keyed entry.
    let (dry, dry_read) = scene.previewed_with();
    assert!(
        dry.starts_with("deploy --dry-run --strategy RELEASE --prune --change-states "),
        "{dry}"
    );
    assert_eq!(dry_read.as_deref(), Some(answers));
    let stderr = String::from_utf8_lossy(&outputs[1].stderr);
    assert!(!stderr.contains("change_states_unanswered"), "{stderr}");
}

/// A forge that cannot be asked writes no answers: the deploy runs without
/// `--change-states`, so its fold falls back to the version guess, and the
/// step says so (`change_states_unanswered`) and still succeeds. The file
/// the failed question left is removed.
#[test]
fn a_forge_that_cannot_be_asked_leaves_the_fold_to_the_version_guess() {
    let scene = Scene::new(&[(RECORD, "{\"published\": true}")]);
    let outputs = scene.steps_asking(RECORD, "", &[], None);
    succeeded(&outputs);
    let (args, read) = scene.deployed_with();
    assert_eq!(
        args,
        "deploy --strategy RELEASE --prune --skip-unconfigured"
    );
    assert_eq!(read, None);
    assert_eq!(
        scene.previewed_with(),
        (
            "deploy --dry-run --strategy RELEASE --prune".to_owned(),
            None
        )
    );
    let stderr = String::from_utf8_lossy(&outputs[1].stderr);
    assert!(
        stderr.contains("change_states_unanswered: the forge was not asked which recorded changes merged; the RELEASE deploy runs without --change-states"),
        "{stderr}"
    );
    let left = scene.work.join(".git/opentide-change-states.json");
    assert!(!left.exists(), "{}", left.display());
}
