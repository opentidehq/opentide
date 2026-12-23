//! #4359: a `RELEASE` push's dry run folds the inflight records in memory,
//! as the push's deploy folds them on disk, and every part of its plan reads
//! the folded state. Each test here runs the dry run in-process
//! ([`opentide_cli::run`]) and, where the plan is compared, the deploy
//! itself ([`deploy_send::run`]) on a copy of the same workspace against a
//! scripted Sysdig deployer that records what it is sent.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::{self, Args, Context, Lines};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::logging::Sink;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_cli::{Host, run};
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployOutcome, DeployRequest, Deployer, Operation, Platform,
    TenantContext,
};

/// A rule whose file is gone: only the inflight id record binds it.
const GONE: &str = "00000000-0000-4000-8359-000000000001";
/// A rule whose file is there, bound in its shard.
const KEPT: &str = "00000000-0000-4000-8359-000000000002";
/// The id the record of a merged pull request binds.
const RECORDED: &str = "52";

const SYSDIG: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
    description = \"d\"\n[tenants.setup]\nssl = true\nurl = \"https://s.example.org\"\n\
    api_token = \"$SYSDIG_TOKEN\"\npolicies = [{ id = 7 }]\n";

const SENTINEL: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n\
    [tenants.setup]\nssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \"soc\"\n\
    workspace_id = \"11111111-2222-4333-8444-555555555555\"\nazure_tenant_id = \
    \"contoso-tenant-id\"\nazure_subscription_id = \"sub-0001\"\nazure_client_id = \
    \"opentide-app-id\"\nazure_client_secret = \"$AZURE_CLIENT_SECRET\"\n";

/// A Sysdig rule file.
fn sysdig_rule(uuid: &str, status: &str) -> String {
    format!(
        "name: Rule {}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n\
         description: d\nconfigurations:\n  sysdig:\n    status: {status}\n    condition: \
         proc.name = y\n",
        uuid.rsplit('-').next().unwrap_or(uuid)
    )
}

/// A Sentinel rule file.
fn sentinel_rule(uuid: &str) -> String {
    sentinel_rule_at(uuid, "PRODUCTION")
}

/// A Sentinel rule file at *status*.
fn sentinel_rule_at(uuid: &str, status: &str) -> String {
    format!(
        "name: Sentinel rule\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n\
         description: d\nresponse:\n  alert_severity: High\nconfigurations:\n  sentinel:\n    status: {status}\n    query: \
         SecurityEvent\n    scheduling:\n      frequency: PT1H\n      lookback: PT1H\n    \
         alert:\n      create_incident: true\n    grouping:\n      event: SingleAlert\n      \
         alert:\n        enabled: false\n"
    )
}

/// Writes *text* at *path* under *ws*.
fn write(ws: &Path, path: &str, text: &str) {
    let path = ws.join(path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// Binds *uuid* to *id* on Sysdig's tenant `one` in its shard.
fn shard(ws: &Path, uuid: &str, id: &str) {
    write(
        ws,
        &format!(".opentide/states/deployment/{uuid}.json"),
        &format!(
            "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"sysdig\": {{\"one\": {{\"id\": \
             \"{id}\", \"name\": \"Rule\", \"policies\": []}}}}}}, \"schema\": \
             \"deployment.state::1.0\"}}\n"
        ),
    );
}

/// The inflight id record of *uuid*: *id* on Sysdig's tenant `one`, as pull
/// request 41 recorded it.
fn record(ws: &Path, uuid: &str, id: &str) {
    write(
        ws,
        &format!(".opentide/inflight/deployment/{uuid}.json"),
        &format!(
            "{{\"changes\": {{\"sysdig\": {{\"one\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{uuid}\", \"platforms\": {{\"sysdig\": {{\"one\": {{\"id\": \"{id}\", \"name\": \
             \"Rule\", \"policies\": []}}}}}}, \"schema\": \"inflight.deployment::1.0\"}}\n"
        ),
    );
}

/// A Sysdig workspace: [`KEPT`]'s file in production, bound to `9`, and the
/// record of [`GONE`], whose file is gone, binding [`RECORDED`].
fn orphaned() -> tempfile::TempDir {
    let ws = tempfile::tempdir().unwrap();
    write(
        ws.path(),
        ".opentide/configurations/platforms/sysdig.toml",
        SYSDIG,
    );
    write(
        ws.path(),
        "objects/rules/kept.yaml",
        &sysdig_rule(KEPT, "PRODUCTION"),
    );
    shard(ws.path(), KEPT, "9");
    record(ws.path(), GONE, RECORDED);
    ws
}

/// `--change-states`: pull request 41 merged, in a file of *forge*.
fn merged(forge: &Path) -> String {
    let path = forge.join("states.json");
    std::fs::write(&path, r#"{"github": {"41": "merged"}}"#).unwrap();
    path.to_str().unwrap().to_owned()
}

/// Runs git in *ws*, with no user configuration and none of its background
/// maintenance, whose files [`copy`] would find and lose (#4622).
fn git(ws: &Path, args: &[&str]) -> String {
    let output = isolate::command(&mut std::process::Command::new("git"))
        .args([
            "-c",
            "init.defaultBranch=main",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "maintenance.auto=false",
            "-c",
            "gc.auto=0",
        ])
        .args(args)
        .current_dir(ws)
        .envs([
            ("GIT_AUTHOR_NAME", "t"),
            ("GIT_AUTHOR_EMAIL", "t@opentide.invalid"),
            ("GIT_COMMITTER_NAME", "t"),
            ("GIT_COMMITTER_EMAIL", "t@opentide.invalid"),
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

/// A `RELEASE` push in GitHub Actions of *ws*'s last commit.
fn push(ws: &Path) -> Vec<(String, String)> {
    [
        ("GITHUB_ACTIONS", "true".to_owned()),
        ("GITHUB_EVENT_NAME", "push".to_owned()),
        ("GITHUB_REF", "refs/heads/main".to_owned()),
        ("OPENTIDE_DEFAULT_BRANCH", "main".to_owned()),
        ("GITHUB_SHA", "HEAD".to_owned()),
        ("GITHUB_WORKSPACE", ws.display().to_string()),
        ("SYSDIG_TOKEN", "secret".to_owned()),
        ("AZURE_CLIENT_SECRET", "secret".to_owned()),
    ]
    .into_iter()
    .map(|(key, value)| (key.to_owned(), value))
    .collect()
}

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl Buffer {
    fn text(&self) -> String {
        String::from_utf8(self.0.lock().unwrap().clone()).unwrap()
    }
}

/// What a dry run printed: its exit code, its `--json` document, its log.
struct Dry {
    exit_code: i32,
    document: Json,
    stderr: String,
}

/// `opentide --json deploy --dry-run` with *args* in *ws*, in *env*.
fn dry_run(ws: &Path, args: &[&str], env: &[(String, String)]) -> Dry {
    let mut words: Vec<String> = vec!["--json".into(), "deploy".into(), "--dry-run".into()];
    words.extend(args.iter().map(|arg| (*arg).to_owned()));
    let env = Env::from_pairs(isolate::env().into_iter().chain(env.iter().cloned()));
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let exit_code = run(&words, &env, &host, &mut out, &mut err);
    let stdout = String::from_utf8(out).unwrap();
    let document = Json::parse(&stdout).unwrap_or_else(|_| panic!("{stdout}{}", stderr.text()));
    Dry {
        exit_code,
        document,
        stderr: stderr.text(),
    }
}

/// Each `(uuid, action)` of the dry run's `changes`, and whether it is
/// `retired`.
fn planned(dry: &Dry) -> BTreeSet<(String, String, bool)> {
    let Some(Json::Array(changes)) = dry.document.get("changes") else {
        panic!("no changes in {}", dry.document.to_compact());
    };
    changes
        .iter()
        .map(|change| {
            (
                change
                    .get("uuid")
                    .and_then(Json::as_str)
                    .unwrap()
                    .to_owned(),
                change
                    .get("action")
                    .and_then(Json::as_str)
                    .unwrap()
                    .to_owned(),
                change.get("retired") == Some(&Json::Bool(true)),
            )
        })
        .collect()
}

/// One request the scripted deployer saw.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Seen {
    rule_id: String,
    operation: String,
}

/// A Sysdig deployer that records each request and answers it done, under
/// the id it was sent.
#[derive(Default)]
struct Recorder {
    seen: Mutex<Vec<Seen>>,
}

impl Deployer for Recorder {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.seen.lock().unwrap().push(Seen {
            rule_id: request.rule_id.clone(),
            operation: format!("{:?}", request.operation).to_lowercase(),
        });
        let remote = (request.operation != Operation::Delete).then(|| request.rule_id.clone());
        let operation = request.operation;
        Box::pin(async move { Ok(DeployOutcome::new(remote, operation)) })
    }
}

struct Forward(&'static Recorder);

impl Platform for Forward {
    fn id(&self) -> &'static str {
        "sysdig"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// The push's deploy with *args* in *ws*, in *env*, against a scripted Sysdig
/// tenant: what it sent, in order.
fn deploy(ws: &Path, args: &Args, env: &[(String, String)]) -> Vec<Seen> {
    let recorder: &'static Recorder = Box::leak(Box::default());
    let mut registry = Registry::new();
    registry.register(Box::new(Forward(recorder))).unwrap();
    let buffer = Buffer::default();
    let lines = Lines {
        sink: Arc::new(Mutex::new(buffer.clone())),
        console: Console {
            colour: Colour::None,
            width: None,
        },
        silent: false,
        quiet: false,
        progress: false,
        terminal: false,
        live: None,
    };
    let env = Env::from_pairs(isolate::env().into_iter().chain(env.iter().cloned()));
    let never = || false;
    let sent = deploy_send::run(
        args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry: &registry,
            lines,
            debug: false,
        },
    );
    assert_eq!(
        sent.result.status,
        opentide_cli::commands::result::Status::Completed,
        "{:?}\n{}",
        sent.result,
        buffer.text()
    );
    recorder.seen.lock().unwrap().clone()
}

/// What the deploy sent, as the dry run's `changes` name it: each id is
/// [`KEPT`]'s (`9`, its shard's) or [`GONE`]'s ([`RECORDED`], its record's),
/// and a request to [`GONE`], whose file is gone, is a retirement.
fn sent_as_planned(seen: &[Seen]) -> BTreeSet<(String, String, bool)> {
    seen.iter()
        .map(|seen| {
            let uuid = match seen.rule_id.as_str() {
                "9" => KEPT,
                RECORDED => GONE,
                other => panic!("an id no rule is bound to: {other}"),
            };
            (uuid.to_owned(), seen.operation.clone(), uuid == GONE)
        })
        .collect()
}

/// Every file under *ws* but `.git`, with its bytes.
fn files_of(ws: &Path) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    let mut files = std::collections::BTreeMap::new();
    let mut folders = vec![ws.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            if path.file_name().is_some_and(|name| name == ".git") {
                continue;
            }
            if path.is_dir() {
                folders.push(path);
            } else {
                files.insert(path.clone(), std::fs::read(&path).unwrap());
            }
        }
    }
    files
}

/// Copies *from* (a workspace, `.git` too) into a new folder.
fn copy(from: &Path) -> tempfile::TempDir {
    let to = tempfile::tempdir().unwrap();
    let status = std::process::Command::new("cp")
        .args([
            "-a",
            &format!("{}/.", from.display()),
            to.path().to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(status.success());
    to
}

/// B1: an `--all --prune` push retires a rule whose file is gone and whose
/// id only a merged pull request's record held, once the fold moved it into
/// the shard. The dry run plans that `delete` as the deploy sends it, lists
/// it under `retirable`'s absence (it is retired, not warned about), and
/// writes nothing.
#[test]
fn an_all_prune_dry_run_retires_what_the_fold_binds_as_the_deploy_does() {
    let forge = tempfile::tempdir().unwrap();
    let states = merged(forge.path());
    let ws = orphaned();
    let real = copy(ws.path());
    let env = push(ws.path());
    let before = files_of(ws.path());
    let dry = dry_run(
        ws.path(),
        &[
            "--strategy",
            "RELEASE",
            "--all",
            "--prune",
            "--change-states",
            &states,
        ],
        &env,
    );
    assert_eq!(
        dry.exit_code,
        0,
        "{}\n{}",
        dry.document.to_compact(),
        dry.stderr
    );
    let plan = planned(&dry);
    assert_eq!(
        plan,
        BTreeSet::from([
            (KEPT.to_owned(), "update".to_owned(), false),
            (GONE.to_owned(), "delete".to_owned(), true),
        ]),
        "{}",
        dry.document.to_compact()
    );
    assert_eq!(files_of(ws.path()), before);
    // The deploy, on the same workspace and tenant, sends that plan: the
    // update by the shard's id, the delete by the record's.
    let seen = deploy(
        real.path(),
        &Args {
            strategies: vec!["RELEASE".into()],
            all: true,
            prune: true,
            change_states: Some(states),
            ..Args::default()
        },
        &push(real.path()),
    );
    assert_eq!(seen.len(), 2, "{seen:?}");
    assert_eq!(sent_as_planned(&seen), plan);
}

/// B1, the same cause on a push that deletes the rule file (`Mode::Changes`):
/// the dry run reads the deleted rule's binding from the folded shard, and
/// plans the `delete` the deploy sends.
#[test]
fn a_prune_dry_run_of_a_push_that_deletes_a_rule_retires_it_as_the_deploy_does() {
    let forge = tempfile::tempdir().unwrap();
    let states = merged(forge.path());
    let ws = orphaned();
    write(
        ws.path(),
        "objects/rules/gone.yaml",
        &sysdig_rule(GONE, "PRODUCTION"),
    );
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "base"]);
    git(ws.path(), &["rm", "-q", "objects/rules/gone.yaml"]);
    git(ws.path(), &["commit", "-q", "-m", "delete"]);
    let real = copy(ws.path());
    let before = files_of(ws.path());
    let dry = dry_run(
        ws.path(),
        &[
            "--strategy",
            "RELEASE",
            "--prune",
            "--change-states",
            &states,
        ],
        &push(ws.path()),
    );
    assert_eq!(
        dry.exit_code,
        0,
        "{}\n{}",
        dry.document.to_compact(),
        dry.stderr
    );
    let plan = planned(&dry);
    assert_eq!(
        plan,
        BTreeSet::from([(GONE.to_owned(), "delete".to_owned(), true)]),
        "{}",
        dry.document.to_compact()
    );
    assert_eq!(files_of(ws.path()), before);
    let seen = deploy(
        real.path(),
        &Args {
            strategies: vec!["RELEASE".into()],
            prune: true,
            change_states: Some(states),
            ..Args::default()
        },
        &push(real.path()),
    );
    assert_eq!(
        seen,
        [Seen {
            rule_id: RECORDED.to_owned(),
            operation: "delete".to_owned(),
        }]
    );
    assert_eq!(sent_as_planned(&seen), plan);
}

/// B1, without `--prune`: what the push would retire is listed under
/// `retirable`, from the folded shard, and nothing is planned.
#[test]
fn an_all_dry_run_without_prune_lists_what_the_fold_binds_as_retirable() {
    let forge = tempfile::tempdir().unwrap();
    let states = merged(forge.path());
    let ws = orphaned();
    let dry = dry_run(
        ws.path(),
        &["--strategy", "RELEASE", "--all", "--change-states", &states],
        &push(ws.path()),
    );
    assert_eq!(
        dry.exit_code,
        0,
        "{}\n{}",
        dry.document.to_compact(),
        dry.stderr
    );
    let retirable = dry
        .document
        .get("retirable")
        .and_then(Json::as_array)
        .unwrap();
    assert_eq!(retirable.len(), 1, "{}", dry.document.to_compact());
    assert_eq!(
        retirable[0].get("uuid").and_then(Json::as_str),
        Some(GONE),
        "{}",
        dry.document.to_compact()
    );
    assert_eq!(
        planned(&dry),
        BTreeSet::from([(KEPT.to_owned(), "update".to_owned(), false)])
    );
}

/// S1: `--change-states` is read once. A pipe that answers its first reader
/// that the change merged gives the fold that answer, and the dry run plans
/// the `update` the deploy sends; a second read would hear the change is
/// open, leave the record unfolded and plan an `adopt`.
#[test]
fn a_change_states_pipe_is_read_once_and_folds() {
    let forge = tempfile::tempdir().unwrap();
    let ws = tempfile::tempdir().unwrap();
    write(
        ws.path(),
        ".opentide/configurations/platforms/sysdig.toml",
        SYSDIG,
    );
    write(
        ws.path(),
        "objects/rules/kept.yaml",
        &sysdig_rule(KEPT, "PRODUCTION"),
    );
    record(ws.path(), KEPT, RECORDED);
    let fifo = forge.path().join("states.fifo");
    let made = std::process::Command::new("mkfifo")
        .arg(&fifo)
        .status()
        .unwrap();
    assert!(made.success());
    {
        let fifo = fifo.clone();
        // The first reader that opens the pipe reads that the change merged;
        // each later one, a second after the one before it is done, that it
        // is still open. Each write blocks until a reader opens the pipe, so
        // a run that reads it once leaves the second write waiting, which
        // ends with the test's process (or with its folder: the write fails).
        std::thread::spawn(move || {
            let mut answer = r#"{"github": {"41": "merged"}}"#;
            while std::fs::write(&fifo, answer).is_ok() {
                answer = r#"{"github": {"41": "open"}}"#;
                std::thread::sleep(std::time::Duration::from_secs(1));
            }
        });
    }
    let dry = dry_run(
        ws.path(),
        &[
            "--strategy",
            "RELEASE",
            "--all",
            "--change-states",
            fifo.to_str().unwrap(),
        ],
        &push(ws.path()),
    );
    assert_eq!(
        dry.exit_code,
        0,
        "{}\n{}",
        dry.document.to_compact(),
        dry.stderr
    );
    assert_eq!(
        planned(&dry),
        BTreeSet::from([(KEPT.to_owned(), "update".to_owned(), false)]),
        "{}",
        dry.document.to_compact()
    );
}

/// S2: the fold's writes are planned over the promoted workspace. A push
/// that promotes a `STAGING` rule with a merged pull request's record plans
/// it promoted and as the `update` of the record's id; a scratch left over
/// the unpromoted disk would plan the rule as it was, which a `RELEASE` run
/// does not deploy.
#[test]
fn a_promoting_push_dry_run_plans_the_promoted_rule_from_the_folded_record() {
    let forge = tempfile::tempdir().unwrap();
    let states = merged(forge.path());
    let ws = tempfile::tempdir().unwrap();
    write(
        ws.path(),
        ".opentide/configurations/platforms/sysdig.toml",
        SYSDIG,
    );
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["commit", "-q", "--allow-empty", "-m", "base"]);
    write(
        ws.path(),
        "objects/rules/kept.yaml",
        &sysdig_rule(KEPT, "STAGING"),
    );
    record(ws.path(), KEPT, RECORDED);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "a staging rule"]);
    let before = files_of(ws.path());
    let dry = dry_run(
        ws.path(),
        &["--strategy", "RELEASE", "--change-states", &states],
        &push(ws.path()),
    );
    assert_eq!(
        dry.exit_code,
        0,
        "{}\n{}",
        dry.document.to_compact(),
        dry.stderr
    );
    assert_eq!(
        planned(&dry),
        BTreeSet::from([(KEPT.to_owned(), "update".to_owned(), false)]),
        "{}",
        dry.document.to_compact()
    );
    let Some(Json::Array(changes)) = dry.document.get("changes") else {
        unreachable!()
    };
    assert_eq!(
        changes[0].get("status").and_then(Json::as_str),
        Some("PRODUCTION"),
        "{}",
        dry.document.to_compact()
    );
    assert_eq!(files_of(ws.path()), before);
}

/// S2: a record the fold cannot fold fails its rule's preview only on the
/// platforms that keep an id, as the deploy fails it there. Sentinel keeps
/// none, so its preview of the same rule passes; the run still fails for
/// the record.
#[test]
fn an_unfolded_record_fails_no_preview_on_a_platform_that_keeps_no_id() {
    let forge = tempfile::tempdir().unwrap();
    let states = merged(forge.path());
    let ws = tempfile::tempdir().unwrap();
    write(
        ws.path(),
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    write(ws.path(), "objects/rules/s.yaml", &sentinel_rule(KEPT));
    write(
        ws.path(),
        &format!(".opentide/inflight/deployment/{KEPT}.json"),
        "{}",
    );
    let dry = dry_run(
        ws.path(),
        &["--strategy", "RELEASE", "--all", "--change-states", &states],
        &push(ws.path()),
    );
    assert_eq!(
        dry.exit_code,
        1,
        "{}\n{}",
        dry.document.to_compact(),
        dry.stderr
    );
    assert_eq!(
        dry.document
            .get("failure")
            .and_then(|failure| failure.get("code"))
            .and_then(Json::as_str),
        Some("inflight_fold_failed"),
        "{}",
        dry.document.to_compact()
    );
    let previews = dry
        .document
        .get("payloads")
        .and_then(|payloads| payloads.get("sentinel"))
        .and_then(Json::as_array)
        .unwrap();
    assert_eq!(previews.len(), 1, "{}", dry.document.to_compact());
    assert_eq!(
        previews[0].get("code"),
        None,
        "{}",
        dry.document.to_compact()
    );
    assert_ne!(
        previews[0].get("status").and_then(Json::as_str),
        Some("failed"),
        "{}",
        dry.document.to_compact()
    );
}

/// The dry run's log names what the deploy's fold would do, not what it did.
#[test]
fn the_dry_runs_log_says_what_the_fold_would_do() {
    let forge = tempfile::tempdir().unwrap();
    let states = merged(forge.path());
    let ws = orphaned();
    let mut env = push(ws.path());
    // The fold's events are at info: a debug run writes them.
    env.push(("OPENTIDE_DEBUG".to_owned(), "1".to_owned()));
    let dry = dry_run(
        ws.path(),
        &["--strategy", "RELEASE", "--all", "--change-states", &states],
        &env,
    );
    assert_eq!(dry.exit_code, 0, "{}", dry.stderr);
    assert!(dry.stderr.contains("inflight_would_fold"), "{}", dry.stderr);
    assert!(!dry.stderr.contains("inflight_folded"), "{}", dry.stderr);
}

/// S2: the fold reads the workspace before the promotion, as the deploy
/// folds before it promotes. A merged pull request's record holds the derived
/// address of a `STAGING` rule on Sentinel's `lab` (its uuid): unpromoted,
/// production does not deploy that address, so the fold leaves it to the
/// staging cleanup as a duplicate. Folded over the promoted workspace, the
/// rule would be production's and the address dropped.
#[test]
fn a_promoting_push_dry_run_folds_the_workspace_as_it_was_before_the_promotion() {
    let forge = tempfile::tempdir().unwrap();
    let states = merged(forge.path());
    let ws = tempfile::tempdir().unwrap();
    write(
        ws.path(),
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["commit", "-q", "--allow-empty", "-m", "base"]);
    write(
        ws.path(),
        "objects/rules/s.yaml",
        &sentinel_rule_at(KEPT, "STAGING"),
    );
    write(
        ws.path(),
        &format!(".opentide/inflight/deployment/{KEPT}.json"),
        &format!(
            "{{\"changes\": {{\"sentinel\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{KEPT}\", \"platforms\": {{\"sentinel\": {{\"lab\": \"{KEPT}\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    );
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "a staging rule"]);
    let before = files_of(ws.path());
    let mut env = push(ws.path());
    env.push(("OPENTIDE_DEBUG".to_owned(), "1".to_owned()));
    let dry = dry_run(
        ws.path(),
        &["--strategy", "RELEASE", "--change-states", &states],
        &env,
    );
    assert_eq!(
        dry.exit_code,
        0,
        "{}\n{}",
        dry.document.to_compact(),
        dry.stderr
    );
    let duplicate: Vec<&str> = dry
        .stderr
        .lines()
        .filter(|line| line.contains("inflight_would_duplicate"))
        .collect();
    assert_eq!(duplicate.len(), 1, "{}", dry.stderr);
    assert!(duplicate[0].contains(KEPT), "{}", dry.stderr);
    let folded: Vec<&str> = dry
        .stderr
        .lines()
        .filter(|line| line.contains("inflight_would_fold"))
        .collect();
    assert_eq!(folded.len(), 1, "{}", dry.stderr);
    assert!(
        folded[0].contains("\"outcome\":\"duplicate\""),
        "{}",
        dry.stderr
    );
    assert_eq!(files_of(ws.path()), before);
}
