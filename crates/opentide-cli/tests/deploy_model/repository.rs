//! The git repository of a history: the default branch's tip in `main/`, and
//! `job/`, the checkout a CI job runs in.
//!
//! A job does with them what the pipeline `opentide setup ci github` writes
//! does (`crates/opentide-compile/tests/ci/github-default.yml`): it checks
//! out the commit that started it, lays the default branch's newest
//! deployment state over it, runs, and publishes the state it wrote to the
//! default branch.

use std::path::{Path, PathBuf};
use std::process::Command;

use super::isolate;
use super::rules::{Files, Rule};
use super::wire::copy_folder;

/// The folders of `.opentide` the jobs hand on through the default branch.
const STATE: [&str; 2] = [".opentide/states", ".opentide/inflight"];
/// The shards: what production deployed, a file a rule.
pub const SHARDS: &str = ".opentide/states/deployment";
/// The inflight records: what open pull requests deployed, a file a rule.
pub const RECORDS: &str = ".opentide/inflight/deployment";
const RULES: &str = "objects/rules";

/// The repository and its two checkouts, in a scratch folder.
pub struct Repository {
    folder: tempfile::TempDir,
}

impl Repository {
    /// A repository whose default branch holds the platform file *settings*
    /// of *platform* and no rule.
    pub fn new(platform: &str, settings: &str) -> Self {
        let repository = Self {
            folder: tempfile::tempdir().unwrap(),
        };
        let main = repository.main();
        write_settings(&main, platform, settings);
        std::fs::create_dir_all(main.join(RULES)).unwrap();
        std::fs::write(main.join(RULES).join(".gitkeep"), "").unwrap();
        git(&main, &["init", "-q", "-b", "main"]);
        repository.commit_main("the workspace");
        git(&main, &["worktree", "add", "-q", "--detach", "../job"]);
        repository
    }

    /// The default branch's checkout, always at its tip.
    pub fn main(&self) -> PathBuf {
        self.folder.path().join("main")
    }

    /// The CI runner's checkout.
    pub fn job(&self) -> PathBuf {
        self.folder.path().join("job")
    }

    /// Where a killed job's `.opentide` is kept.
    pub fn kept(&self) -> PathBuf {
        self.folder.path().join("kept")
    }

    /// The event file a job's `GITHUB_EVENT_PATH` names, holding *event*.
    pub fn event(&self, event: &serde_json::Value) -> String {
        self.write("event.json", event)
    }

    /// The file `--change-states` names, holding *states*.
    pub fn change_states(&self, states: &serde_json::Value) -> String {
        self.write("change-states.json", states)
    }

    fn write(&self, name: &str, value: &serde_json::Value) -> String {
        let path = self.folder.path().join(name);
        std::fs::write(&path, value.to_string()).unwrap();
        path.to_str().unwrap().to_owned()
    }

    /// Commits what `main/` holds to the default branch and fetches it:
    /// the new tip.
    pub fn commit_main(&self, message: &str) -> String {
        let main = self.main();
        commit(&main, message);
        git(&main, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
        head(&main)
    }

    /// The default branch's tip.
    pub fn tip(&self) -> String {
        head(&self.main())
    }

    /// Commits *files* as the branch *name*, cut from the default branch's
    /// tip: its commit.
    pub fn commit_branch(
        &self,
        name: &str,
        files: &Files,
        yaml: &dyn Fn(&Rule) -> String,
    ) -> String {
        let job = self.job();
        self.check_out("refs/remotes/origin/main");
        write_rules(&job, files, yaml);
        commit(&job, name);
        let branch = format!("refs/remotes/origin/{name}");
        git(&job, &["update-ref", &branch, "HEAD"]);
        head(&job)
    }

    /// Checks *commit* out in `job/`.
    pub fn check_out(&self, commit: &str) {
        git(&self.job(), &["reset", "-q", "--hard", commit]);
        self.lay_state_over();
    }

    /// Replaces the deployment state of `job/` with the default branch's.
    fn lay_state_over(&self) {
        for folder in STATE {
            copy_folder(&self.main().join(folder), &self.job().join(folder));
        }
    }

    /// Puts `job/`'s `.opentide` back as it was when the job was killed.
    pub fn back_to_the_kill(&self) {
        copy_folder(&self.kept(), &self.job().join(".opentide"));
    }

    /// Publishes the deployment state `job/` holds to the default branch.
    pub fn publish_state(&self, message: &str) {
        for folder in STATE {
            copy_folder(&self.job().join(folder), &self.main().join(folder));
        }
        self.commit_main(message);
    }

    /// Loses the deployment state: a commit that takes it out.
    pub fn lose_state(&self) {
        for folder in STATE {
            copy_folder(Path::new("/nowhere"), &self.main().join(folder));
        }
        self.commit_main("the deployment state is lost");
    }

    /// Writes *files* as the default branch's rules.
    pub fn write_main_rules(&self, files: &Files, yaml: &dyn Fn(&Rule) -> String) {
        write_rules(&self.main(), files, yaml);
    }

    /// Copies the rule files a job rewrote (promotion) to `main/`.
    pub fn take_job_rules(&self) {
        copy_folder(&self.job().join(RULES), &self.main().join(RULES));
    }

    /// Copies the default branch's rules to *workspace*.
    pub fn copy_main_rules(&self, workspace: &Path) {
        copy_folder(&self.main().join(RULES), &workspace.join(RULES));
    }

    /// The text of the default branch's rule file *name*.
    pub fn main_rule(&self, name: &str) -> String {
        std::fs::read_to_string(self.main().join(RULES).join(name)).unwrap()
    }

    /// The id the shard of the rule *uuid* binds on *tenant* of *platform*.
    pub fn shard_id(&self, uuid: &str, platform: &str, tenant: &str) -> Option<String> {
        let path = format!("{SHARDS}/{uuid}.json");
        let text = std::fs::read_to_string(self.main().join(path)).ok()?;
        let shard: serde_json::Value = serde_json::from_str(&text).unwrap();
        Some(super::world::id_of(
            shard["platforms"][platform].get(tenant)?,
        ))
    }

    /// The JSON files of a state folder of the default branch.
    pub fn records(&self, folder: &str) -> Vec<serde_json::Value> {
        let Ok(entries) = std::fs::read_dir(self.main().join(folder)) else {
            return Vec::new();
        };
        entries
            .map(|entry| std::fs::read_to_string(entry.unwrap().path()).unwrap())
            .map(|text| serde_json::from_str(&text).unwrap())
            .collect()
    }
}

/// Writes *settings* as the platform file of *platform* in *workspace*.
pub fn write_settings(workspace: &Path, platform: &str, settings: &str) {
    let platforms = workspace.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(platforms.join(format!("{platform}.toml")), settings).unwrap();
}

/// Makes *files* the only rules of *checkout*.
fn write_rules(checkout: &Path, files: &Files, yaml: &dyn Fn(&Rule) -> String) {
    let folder = checkout.join(RULES);
    std::fs::create_dir_all(&folder).unwrap();
    for entry in std::fs::read_dir(&folder).unwrap() {
        let path = entry.unwrap().path();
        if path
            .extension()
            .is_some_and(|extension| extension == "yaml")
        {
            std::fs::remove_file(path).unwrap();
        }
    }
    for rule in files.values() {
        std::fs::write(folder.join(rule.letter.file()), yaml(rule)).unwrap();
    }
}

fn commit(checkout: &Path, message: &str) {
    git(checkout, &["add", "-A"]);
    git(checkout, &["commit", "-q", "--allow-empty", "-m", message]);
}

fn head(checkout: &Path) -> String {
    git(checkout, &["rev-parse", "HEAD"])
}

fn git(checkout: &Path, args: &[&str]) -> String {
    let mut command = Command::new("git");
    command
        .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
        .args(["-c", "gc.auto=0", "-c", "maintenance.auto=false"])
        .args(["-c", "core.fsync=none"])
        .args(args)
        .current_dir(checkout);
    let output = isolate::command(&mut command).output().unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "git {args:?}: {error}");
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}
