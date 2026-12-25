//! Deployment-state row 3c, end to end: a run that cannot persist state (a
//! pull or merge request run, or a push without `RELEASE`) never deletes a
//! rule its shard binds on a tenant that accepts `RELEASE`. It skips the rule
//! with the warning `deployment_state_shard_kept`, sends nothing and leaves
//! the shard as it is, for the production run that commits it. This holds for
//! a rule whose status maps to `DELETION` and for a `--prune` retirement. On
//! a `PREVIEW`-only tenant the binding is that tenant's own state, and the
//! delete is sent; a run that persists state deletes and forgets the binding.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::{Buffer, Cli};
use isolate::git;

use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::{Args, Context, Lines, Sent, run};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::logging::{Config, LogLayer, subscriber};
use opentide_cli::redact::Redactor;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployFailure, DeployOutcome, DeployRequest, Deployer, Operation,
    Platform, TenantContext,
};

const UUID: &str = "00000000-0000-4000-8099-000000000501";
const OTHER: &str = "00000000-0000-4000-8099-000000000502";
const BOUND: &str = "1900000000000000042";
const KEPT_CODE: &str = "deployment_state_shard_kept";

const S1_SETUP: &str = "ssl = true\nurl = \"https://s1.invalid\"\naccount_id = 1001\napi_token = \
     \"$S1_API_TOKEN\"\n";

/// The pull request's CI, a push's CI.
const PULL_REQUEST: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "pull_request"),
];
const PUSH: &[(&str, &str)] = &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")];

/// A deployer of the platform `id` that records each request, and fails
/// each when `fails`.
struct Fake {
    id: &'static str,
    seen: Arc<Mutex<Vec<(String, Operation)>>>,
    calls: Arc<AtomicUsize>,
    /// Each request's row 3c warning code ([`DeployRequest::keep_bound`]).
    kept: Arc<Mutex<Vec<Option<String>>>>,
    /// Each request's body, as text.
    bodies: Arc<Mutex<Vec<String>>>,
    /// Each request's recorded Sysdig `replaces` id, if any.
    replaces: Arc<Mutex<Vec<Option<String>>>>,
    fails: bool,
}

impl Platform for Fake {
    fn id(&self) -> &'static str {
        self.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

impl Deployer for Fake {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.calls.fetch_add(1, Ordering::SeqCst);
        self.seen
            .lock()
            .unwrap()
            .push((request.rule_id.clone(), request.operation));
        self.kept.lock().unwrap().push(
            request
                .keep_bound
                .as_ref()
                .map(|warning| warning.code.clone()),
        );
        self.bodies
            .lock()
            .unwrap()
            .push(String::from_utf8_lossy(&request.body).into_owned());
        self.replaces.lock().unwrap().push(
            request
                .recorded
                .as_ref()
                .and_then(|recorded| recorded.replaces.as_ref())
                .map(|replaced| replaced.id.clone()),
        );
        let operation = request.operation;
        let fails = self.fails;
        Box::pin(async move {
            if fails {
                return Err(DeployError::rule(
                    DeployFailure::new("stand_in_refused", "the stand-in refused the delete")
                        .with_status(500),
                ));
            }
            Ok(DeployOutcome::new(None, operation))
        })
    }
}

fn rule(uuid: &str, status: &str) -> String {
    format!(
        "name: Rule {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sentinel_one:\n    status: {status}\n    \
         condition:\n      type: Single Event\n      single_event:\n        query: \
         src.process.name = 'cmd.exe'\n    response:\n      treat_as_threat: Malicious\n      \
         network_quarantine: false\n"
    )
}

/// A rule file of a block for another platform only: SentinelOne sends it
/// nothing, and the run has a rule file to read.
fn bystander(uuid: &str) -> String {
    format!(
        "name: Bystander\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sentinel:\n    status: DRAFT\n"
    )
}

fn bind(ws: &Path, uuid: &str) {
    let states = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{uuid}.json")),
        format!(
            "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \
             \"{BOUND}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
}

/// A workspace whose tenant `lab` has `strategies` (a TOML line, or none),
/// holding `rules`, with `UUID` bound to `BOUND` on it.
fn workspace(strategies: &str, rules: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel_one.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"lab\"\n\
             {strategies}\n[tenants.setup]\n{S1_SETUP}"
        ),
    )
    .unwrap();
    let rules_dir = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules_dir).unwrap();
    for (file, text) in rules {
        std::fs::write(rules_dir.join(file), text).unwrap();
    }
    bind(dir.path(), UUID);
    dir
}

struct Outcome {
    ws: tempfile::TempDir,
    sent: Sent,
    log: String,
    seen: Vec<(String, Operation)>,
    calls: usize,
    kept: Vec<Option<String>>,
    bodies: Vec<String>,
    replaces: Vec<Option<String>>,
    shard_before: String,
}

impl Outcome {
    fn shard(&self) -> String {
        std::fs::read_to_string(
            self.ws
                .path()
                .join(format!(".opentide/states/deployment/{UUID}.json")),
        )
        .unwrap_or_default()
    }

    /// The row of the rule `UUID`.
    fn row(&self) -> &Json {
        let Some(Json::Array(results)) = self.sent.result.get("results") else {
            panic!("no results in {:?}", self.sent.result)
        };
        results
            .iter()
            .find(|row| row.get("id").and_then(Json::as_str) == Some(UUID))
            .unwrap_or_else(|| panic!("no row of {UUID}: {results:?}"))
    }

    fn text(&self, key: &str) -> Option<&str> {
        self.row().get(key).and_then(Json::as_str)
    }

    /// The row says the delete was left for the production run.
    fn assert_kept(&self) {
        assert_eq!(self.calls, 0, "{:?}", self.seen);
        assert_eq!(self.text("status"), Some("skipped"));
        assert!(
            self.text("reason").is_some_and(|reason| {
                reason.contains(&format!("bound to sentinel_one id {BOUND}"))
                    && reason.contains("nothing was sent")
            }),
            "{:?}",
            self.row()
        );
        assert!(self.log.contains(KEPT_CODE), "{}", self.log);
        assert_eq!(
            self.sent.result.warnings,
            ["Some rules reported deployment warnings"]
        );
        assert_eq!(self.sent.result.status, Status::Completed);
        assert_eq!(self.sent.result.exit, ExitCode::Success);
        assert_eq!(self.shard(), self.shard_before);
    }

    /// The delete went to the tenant, and the binding is gone.
    fn assert_deleted(&self) {
        assert_eq!(self.seen, [(BOUND.to_owned(), Operation::Delete)]);
        assert_eq!(self.text("status"), Some("deployed"));
        assert_eq!(self.text("action"), Some("delete"));
        assert!(!self.log.contains(KEPT_CODE), "{}", self.log);
        assert_eq!(self.sent.result.warnings, Vec::<String>::new());
        assert_eq!(self.sent.result.exit, ExitCode::Success);
        assert!(!self.shard().contains(BOUND), "{}", self.shard());
    }
}

fn deploy(ws: tempfile::TempDir, place: &[(&str, &str)], args: &Args) -> Outcome {
    deploy_failing(ws, place, args, false)
}

/// [`deploy`], each request refused when *fails*.
fn deploy_failing(
    ws: tempfile::TempDir,
    place: &[(&str, &str)],
    args: &Args,
    fails: bool,
) -> Outcome {
    let seen = Arc::new(Mutex::new(Vec::new()));
    let calls = Arc::new(AtomicUsize::new(0));
    let kept = Arc::new(Mutex::new(Vec::new()));
    let bodies = Arc::new(Mutex::new(Vec::new()));
    let replaces = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    for id in ["sentinel_one", "sysdig", "harfanglab"] {
        registry
            .register(Box::new(Fake {
                id,
                seen: Arc::clone(&seen),
                calls: Arc::clone(&calls),
                kept: Arc::clone(&kept),
                bodies: Arc::clone(&bodies),
                replaces: Arc::clone(&replaces),
                fails,
            }))
            .unwrap();
    }
    let env = Env::from_pairs(
        place
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
            .chain(
                ["S1_API_TOKEN", "SYSDIG_TOKEN", "HARFANGLAB_API_TOKEN"]
                    .map(|name| (name.to_owned(), "token".to_owned())),
            ),
    );
    let shard_before = std::fs::read_to_string(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap_or_default();
    let captured = Buffer::default();
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        Arc::new(Mutex::new(captured.clone())),
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let sent = tracing::subscriber::with_default(subscriber(layer), || {
        let lines = Lines {
            sink: Arc::new(Mutex::new(Buffer::default())),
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
        run(
            args,
            &Context {
                repo: Some(ws.path().to_str().unwrap()),
                env: &env,
                cwd: ws.path(),
                proxy: None,
                interrupted: &|| false,
                now: jiff::Timestamp::from_second(0).unwrap(),
                registry: &registry,
                lines,
                debug: false,
            },
        )
    });
    let log = captured.text();
    let seen = seen.lock().unwrap().clone();
    Outcome {
        ws,
        sent,
        log,
        seen,
        calls: calls.load(Ordering::SeqCst),
        kept: kept.lock().unwrap().clone(),
        bodies: bodies.lock().unwrap().clone(),
        replaces: replaces.lock().unwrap().clone(),
        shard_before,
    }
}

/// `--strategy <strategy> --all` on SentinelOne.
fn all(strategy: &str) -> Args {
    Args {
        strategies: vec![strategy.into()],
        all: true,
        platform: Some("sentinel_one".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    }
}

const BOTH: &str = "strategies = [\"PREVIEW\", \"RELEASE\"]";

fn removed() -> Vec<(&'static str, String)> {
    vec![("a.yaml", rule(UUID, "REMOVED"))]
}

/// (a) A pull request's `RELEASE` run over a rule whose status maps to
/// `DELETION`, on a tenant accepting `RELEASE`: nothing is sent, the row is
/// skipped with the warning, the shard is untouched.
#[test]
fn a_pull_request_keeps_the_binding_of_a_deletion_on_a_release_tenant() {
    let run = deploy(workspace(BOTH, &removed()), PULL_REQUEST, &all("RELEASE"));
    run.assert_kept();
}

/// (b) On a `PREVIEW`-only tenant the binding is that tenant's own state: a
/// pull request's `PREVIEW --wide` run sends the delete and forgets it.
#[test]
fn a_pull_request_deletes_through_the_binding_on_a_preview_only_tenant() {
    let mut args = all("PREVIEW");
    args.wide = true;
    let run = deploy(
        workspace("strategies = [\"PREVIEW\"]", &removed()),
        PULL_REQUEST,
        &args,
    );
    run.assert_deleted();
}

/// (c) A tenant naming no strategies accepts `RELEASE`: kept as in (a).
#[test]
fn a_tenant_with_no_strategies_accepts_release_and_keeps_the_binding() {
    let run = deploy(workspace("", &removed()), PULL_REQUEST, &all("RELEASE"));
    run.assert_kept();
}

/// (c) The same for a push without `RELEASE`: `PREVIEW --wide` cannot
/// persist state, and the tenant takes `RELEASE`.
#[test]
fn a_preview_push_keeps_the_binding_on_a_tenant_with_no_strategies() {
    let mut args = all("PREVIEW");
    args.wide = true;
    let run = deploy(workspace("", &removed()), PUSH, &args);
    run.assert_kept();
}

fn orphaned() -> tempfile::TempDir {
    // The rule's file is gone; another rule's file is there, so the `--all`
    // run reads rules and the shard of `UUID` is an orphan.
    workspace(BOTH, &[("b.yaml", bystander(OTHER))])
}

fn pruning(strategy: &str) -> Args {
    let mut args = all(strategy);
    args.prune = true;
    args
}

/// (d) `--prune` needs a `RELEASE` run, which cannot persist state only as a
/// pull or merge request's: the retirement is skipped with the warning, the
/// shard untouched.
#[test]
fn a_pull_request_prune_keeps_the_binding_of_a_rule_whose_file_is_gone() {
    let run = deploy(orphaned(), PULL_REQUEST, &pruning("RELEASE"));
    run.assert_kept();
    assert_eq!(run.row().get("retired"), Some(&Json::Bool(true)));
}

/// (d) The same on a tenant with no strategies.
#[test]
fn a_pull_request_prune_keeps_the_binding_on_a_tenant_with_no_strategies() {
    let ws = workspace("", &[("b.yaml", bystander(OTHER))]);
    let run = deploy(ws, PULL_REQUEST, &pruning("RELEASE"));
    run.assert_kept();
}

/// (d) A push with `RELEASE` persists state: the retirement is sent and the
/// binding forgotten.
#[test]
fn a_push_prune_deletes_and_forgets_the_binding() {
    let run = deploy(orphaned(), PUSH, &pruning("RELEASE"));
    run.assert_deleted();
    assert_eq!(run.row().get("retired"), Some(&Json::Bool(true)));
}

/// (d) `--persist-state-externally` lets a pull request's run retire.
#[test]
fn a_pull_request_that_persists_state_itself_prunes() {
    let mut args = pruning("RELEASE");
    args.persist_state_externally = true;
    let run = deploy(orphaned(), PULL_REQUEST, &args);
    run.assert_deleted();
}

/// (e) A push's `RELEASE` run persists state: the delete is sent and the
/// binding removed.
#[test]
fn a_release_push_deletes_and_removes_the_binding() {
    let run = deploy(workspace(BOTH, &removed()), PUSH, &all("RELEASE"));
    run.assert_deleted();
}

/// (e) A local run persists state too.
#[test]
fn a_local_run_deletes_and_removes_the_binding() {
    let run = deploy(workspace(BOTH, &removed()), &[], &all("RELEASE"));
    run.assert_deleted();
}

/// (e) A pull request that commits the shards itself deletes.
#[test]
fn a_pull_request_that_persists_state_itself_deletes() {
    let mut args = all("RELEASE");
    args.persist_state_externally = true;
    let run = deploy(workspace(BOTH, &removed()), PULL_REQUEST, &args);
    run.assert_deleted();
}

/// Row 3c for a request that is sent: the bound rule's update carries
/// `keep_bound` exactly when the run may not change the binding, so a
/// deployer that would replace the bound rule (a Sysdig rename) keeps it.
#[test]
fn an_update_of_a_bound_rule_carries_keep_bound_only_where_row_3c_applies() {
    let production = || vec![("a.yaml", rule(UUID, "PRODUCTION"))];
    let kept = Some(KEPT_CODE.to_owned());
    for (strategies, place, strategy, expected) in [
        // A pull request, on a tenant that accepts RELEASE or names none.
        (BOTH, PULL_REQUEST, "RELEASE", kept.clone()),
        ("", PULL_REQUEST, "RELEASE", kept.clone()),
        // A PREVIEW-only tenant's binding is its own: a pull request may
        // change it (reached by PREVIEW --wide).
        ("strategies = [\"PREVIEW\"]", PULL_REQUEST, "PREVIEW", None),
        // A run that persists state may change it.
        (BOTH, PUSH, "RELEASE", None),
        (BOTH, &[][..], "RELEASE", None),
    ] {
        let mut args = all(strategy);
        args.wide = true;
        let run = deploy(workspace(strategies, &production()), place, &args);
        assert_eq!(
            run.seen,
            [(BOUND.to_owned(), Operation::Update)],
            "{strategies} {place:?}"
        );
        assert_eq!(
            run.kept,
            std::slice::from_ref(&expected),
            "{strategies} {place:?}"
        );
        assert_eq!(
            run.text("status"),
            Some("deployed"),
            "{strategies} {place:?}"
        );
        // The plain deployer answered without the warning, and the shard
        // still binds the rule.
        assert!(run.shard().contains(BOUND), "{}", run.shard());
    }
}

/// Pull request 41's CI, its change named as the inflight id record lists it.
const PR_41: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "pull_request"),
    (
        "INFLIGHT_CHANGE_JSON",
        r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#,
    ),
];

/// The record's list of *changes* (pull request numbers).
fn changes(numbers: &[u64]) -> String {
    let items: Vec<String> = numbers
        .iter()
        .map(|number| {
            format!(
                "{{\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \
                 \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/{number}\", \
                 \"version\": 1}}"
            )
        })
        .collect();
    format!("[{}]", items.join(", "))
}

/// Writes *uuid*'s inflight id record: *platform*'s tenant `lab` bound to
/// *binding* (JSON), held by the pull requests *numbers*.
fn write_record(
    ws: &Path,
    uuid: &str,
    platform: &str,
    binding: &str,
    numbers: &[u64],
) -> std::path::PathBuf {
    let record = ws.join(format!(".opentide/inflight/deployment/{uuid}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(
        &record,
        format!(
            "{{\"changes\": {{\"{platform}\": {{\"lab\": {}}}}}, \"object_uuid\": \"{uuid}\", \
             \"platforms\": {{\"{platform}\": {{\"lab\": {binding}}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n",
            changes(numbers)
        ),
    )
    .unwrap();
    record
}

/// *uuid* bound to `BOUND` on `lab` by its inflight id record alone, held by
/// the pull requests *numbers*; its shard gone.
fn bind_in_record(ws: &Path, uuid: &str, numbers: &[u64]) -> std::path::PathBuf {
    std::fs::remove_file(ws.join(format!(".opentide/states/deployment/{uuid}.json"))).unwrap();
    write_record(ws, uuid, "sentinel_one", &format!("\"{BOUND}\""), numbers)
}

/// A `PREVIEW`-only tenant holding the rule `UUID` only in its record, held
/// by *numbers*; its file is gone and another rule's file is there.
fn recorded_orphan(numbers: &[u64]) -> (tempfile::TempDir, std::path::PathBuf) {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    let record = bind_in_record(ws.path(), UUID, numbers);
    (ws, record)
}

/// #4350 (deployment-state 1.23): on a `PREVIEW`-only tenant the inflight id
/// record is that tenant's state. A pull request's `--prune` retires a rule
/// only its own record binding binds, by the record's id, and the record,
/// not the shard, forgets it (here the file goes, holding nothing more).
#[test]
fn a_pull_request_prune_retires_a_rule_only_its_record_binds() {
    let (ws, record) = recorded_orphan(&[41]);
    let run = deploy(ws, PR_41, &pruning("RELEASE"));
    assert_eq!(
        run.seen,
        [(BOUND.to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
    assert_eq!(run.bodies, [""]);
    assert_eq!(run.text("status"), Some("deployed"));
    assert_eq!(run.row().get("retired"), Some(&Json::Bool(true)));
    assert_eq!(run.sent.result.exit, ExitCode::Success);
    assert!(!record.exists());
    assert_eq!(run.shard(), "");
}

/// A delete the tenant refuses fails the retirement, and the record keeps
/// the binding for the next run.
#[test]
fn a_failed_retirement_keeps_the_record_binding() {
    let (ws, record) = recorded_orphan(&[41]);
    let before = std::fs::read_to_string(&record).unwrap();
    let run = deploy_failing(ws, PR_41, &pruning("RELEASE"), true);
    assert_eq!(run.seen, [(BOUND.to_owned(), Operation::Delete)]);
    assert_eq!(run.text("status"), Some("failed"));
    assert_eq!(run.sent.result.exit, ExitCode::Failure);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// B2: a record binding another open change lists too is that change's
/// staging copy as well: the run leaves it, and says so; the record is left
/// as it was.
#[test]
fn a_pull_request_prune_leaves_a_record_binding_another_change_holds_too() {
    let (ws, record) = recorded_orphan(&[41, 99]);
    let before = std::fs::read_to_string(&record).unwrap();
    let run = deploy(ws, PR_41, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    assert_eq!(run.sent.result.exit, ExitCode::Success);
    assert!(
        run.sent.result.warnings.iter().any(|warning| {
            warning.contains(&format!(
            "rule {UUID} has no file and the inflight id record binds it on sentinel_one tenant \
             \"lab\" for another pull or merge request, so this run does not retire it"
        ))
        }),
        "{:?}",
        run.sent.result.warnings
    );
}

/// B2: another change's own rule (pull request 99 added a file this
/// checkout does not hold) is not this run's to retire, nor to warn about.
#[test]
fn a_pull_request_prune_never_retires_another_changes_rule() {
    let (ws, record) = recorded_orphan(&[99]);
    let before = std::fs::read_to_string(&record).unwrap();
    let run = deploy(ws, PR_41, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    assert!(
        !run.sent.result.warnings.iter().any(|w| w.contains(UUID)),
        "{:?}",
        run.sent.result.warnings
    );
}

/// A pull request run whose CI metadata names no change records nothing,
/// and retires no record binding.
#[test]
fn a_pull_request_naming_no_change_retires_no_record_binding() {
    let (ws, record) = recorded_orphan(&[41]);
    let before = std::fs::read_to_string(&record).unwrap();
    let run = deploy(ws, PULL_REQUEST, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// A run that does not record reads the shard alone: a push's `--prune`
/// does not see the pull request's record, and retires nothing.
#[test]
fn a_push_prune_does_not_retire_what_only_a_record_binds() {
    let (ws, record) = recorded_orphan(&[41]);
    let before = std::fs::read_to_string(&record).unwrap();
    let run = deploy(ws, PUSH, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// Without `--prune`, a rule only this change's record binds is retirable;
/// the warning says the change's own `--prune` run or retire-staging retires
/// it, not a production run, which never reads the record.
#[test]
fn a_rule_only_this_changes_record_binds_is_retirable_by_this_change() {
    let (ws, _) = recorded_orphan(&[41]);
    let run = deploy(ws, PR_41, &all("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(
        run.sent.result.warnings,
        [format!(
            "1 rule deployed earlier has no rule file any more and is not retired from 1 \
             tenant: {UUID}; only this pull or merge request's inflight id record binds it, so \
             its own --strategy RELEASE run with --prune retires it, and opentide deploy \
             retire-staging does once the change closes (a production run never reads the \
             record)"
        )]
    );
}

/// Row 2 (S5): a record that does not read, for a rule no file and no shard
/// holds, refuses the retirement on every configured tenant of each
/// platform that keeps state, with the state's code; nothing is sent and the
/// record is left as it was.
#[test]
fn a_pull_request_prune_refuses_a_rule_whose_record_does_not_read() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap();
    let record = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{UUID}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(&record, "{}").unwrap();
    let run = deploy(ws, PR_41, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(run.text("status"), Some("failed"), "{:?}", run.row());
    assert_eq!(run.text("platform"), Some("sentinel_one"));
    assert_eq!(run.text("tenant"), Some("lab"));
    assert!(run.log.contains("deployment_state_shape"), "{}", run.log);
    assert_eq!(run.sent.result.exit, ExitCode::Failure);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), "{}");
    assert_eq!(run.shard(), "");
}

/// S8: where the shard and the record bind different ids, the shard's wins
/// (on a `PREVIEW`-only tenant, the delete goes through it); the record's id
/// is never sent.
#[test]
fn the_shards_id_wins_over_a_different_record_id() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    write_record(
        ws.path(),
        UUID,
        "sentinel_one",
        "\"1900000000000000099\"",
        &[41],
    );
    let run = deploy(ws, PR_41, &pruning("RELEASE"));
    assert_eq!(
        run.seen,
        [(BOUND.to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
}

/// Pull request 41's Sysdig tenant `lab`, accepting both strategies, with a
/// bystander rule; the rule `UUID`'s file is gone. Its shard binds Sysdig
/// rule `7`; its record binds rule `9`, which replaces `7` (a rename row 3c
/// kept), for pull request 41 alone.
fn sysdig_rename() -> (tempfile::TempDir, std::path::PathBuf) {
    let ws = workspace(BOTH, &[("b.yaml", bystander(OTHER))]);
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/sysdig.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n{BOTH}\n\
             [tenants.setup]\nssl = true\nurl = \"https://s.invalid\"\napi_token = \
             \"$SYSDIG_TOKEN\"\npolicies = [{{ id = 7 }}]\n"
        ),
    )
    .unwrap();
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
        format!(
            "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sysdig\": {{\"lab\": {{\"id\": \
             \"7\", \"name\": \"Old\", \"policies\": [7]}}}}}}, \"schema\": \
             \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let record = write_record(
        ws.path(),
        UUID,
        "sysdig",
        "{\"id\": \"9\", \"name\": \"New\", \"policies\": [7], \"replaces\": \"7\", \
         \"replaces_name\": \"Old\"}",
        &[41],
    );
    (ws, record)
}

/// B1: a pull request's `--prune` of a renamed Sysdig rule on a tenant that
/// accepts `RELEASE` deletes the rule its record binds, without the
/// `replaces` it records: the shard's rule `7`, which production deploys,
/// stays, with its binding, and the run warns `deployment_state_shard_kept`.
/// The record forgets its binding.
#[test]
fn a_pull_request_prune_of_a_sysdig_rename_keeps_the_shards_rule() {
    let (ws, record) = sysdig_rename();
    let mut args = pruning("RELEASE");
    args.platform = Some("sysdig".to_owned());
    let run = deploy(ws, PR_41, &args);
    assert_eq!(
        run.seen,
        [("9".to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
    assert_eq!(run.replaces, [None]);
    assert_eq!(run.text("status"), Some("deployed"));
    assert!(run.log.contains(KEPT_CODE), "{}", run.log);
    assert!(
        run.log.contains("leaves rule 7 and its binding"),
        "{}",
        run.log
    );
    assert_eq!(run.sent.result.exit, ExitCode::Success);
    assert_eq!(run.shard(), run.shard_before);
    assert!(!record.exists());
}

/// B1, the other side: on a `PREVIEW`-only tenant row 3c does not apply,
/// and the retirement carries the `replaces` the record names.
#[test]
fn a_pull_request_prune_of_a_sysdig_rename_on_a_preview_tenant_retires_both() {
    let (ws, _) = sysdig_rename();
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(&config, text.replace(BOTH, "strategies = [\"PREVIEW\"]")).unwrap();
    let mut args = pruning("RELEASE");
    args.platform = Some("sysdig".to_owned());
    let run = deploy(ws, PR_41, &args);
    assert_eq!(
        run.seen,
        [("9".to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
    assert_eq!(run.replaces, [Some("7".to_owned())]);
    assert!(!run.log.contains(KEPT_CODE), "{}", run.log);
}

/// A HarfangLab tenant `lab` (`PREVIEW` only) beside the SentinelOne one.
fn with_harfanglab(ws: &Path) {
    std::fs::write(
        ws.join(".opentide/configurations/platforms/harfanglab.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\nstrategies = \
         [\"PREVIEW\"]\n[tenants.setup]\nurl = \"https://hl.invalid\"\napi_token = \
         \"$HARFANGLAB_API_TOKEN\"\nyara_source_id = \"yara-src\"\n",
    )
    .unwrap();
}

/// B3: a HarfangLab record binding that is the rule's own UUID is a Sigma
/// rule's derived address: it is retired as a Sigma rule, by that UUID, and
/// the record forgets it only after the delete.
#[test]
fn a_harfanglab_record_binding_of_the_rules_uuid_is_retired_as_sigma() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap();
    with_harfanglab(ws.path());
    let record = write_record(ws.path(), UUID, "harfanglab", &format!("\"{UUID}\""), &[41]);
    let mut args = pruning("RELEASE");
    args.platform = Some("harfanglab".to_owned());
    let run = deploy(ws, PR_41, &args);
    assert_eq!(
        run.seen,
        [(UUID.to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
    assert_eq!(run.bodies, [r#"{"kind":"Sigma"}"#]);
    assert_eq!(run.text("status"), Some("deployed"));
    assert!(!record.exists());
}

/// B3: a failed Sigma delete keeps the record's binding.
#[test]
fn a_failed_sigma_retirement_keeps_the_record_binding() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap();
    with_harfanglab(ws.path());
    let record = write_record(ws.path(), UUID, "harfanglab", &format!("\"{UUID}\""), &[41]);
    let before = std::fs::read_to_string(&record).unwrap();
    let mut args = pruning("RELEASE");
    args.platform = Some("harfanglab".to_owned());
    let run = deploy_failing(ws, PR_41, &args, true);
    assert_eq!(run.bodies, [r#"{"kind":"Sigma"}"#]);
    assert_eq!(run.text("status"), Some("failed"));
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// *ws* as pull request 41's checkout: `main` holds what *ws* holds, and the
/// branch `feature` adds *file* (holding *text*) in one commit and deletes
/// it in the next, so the request's diff shows no rule file; `origin/main`
/// and `origin/feature` name both.
fn added_then_deleted(ws: &Path, file: &str, text: &str) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "base"]);
    git(ws, &["checkout", "-q", "-b", "feature"]);
    std::fs::write(ws.join("objects/rules").join(file), text).unwrap();
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "add"]);
    git(ws, &["rm", "-q", &format!("objects/rules/{file}")]);
    git(ws, &["commit", "-q", "-m", "delete"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "main"]);
    git(
        ws,
        &["update-ref", "refs/remotes/origin/feature", "feature"],
    );
}

/// Pull request 41's CI, with the branches its diff is drawn between.
const PR_41_DIFF: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "pull_request"),
    ("GITHUB_HEAD_REF", "feature"),
    ("GITHUB_BASE_REF", "main"),
    (
        "INFLIGHT_CHANGE_JSON",
        r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#,
    ),
];

/// `--strategy RELEASE --prune` on the changed rules of *platform*.
fn pruning_changes(platform: &str) -> Args {
    Args {
        strategies: vec!["RELEASE".into()],
        platform: Some(platform.to_owned()),
        keep_deprecated: Some(true),
        prune: true,
        ..Args::default()
    }
}

/// B4, the headline case of #4350, in a change-detection run: pull request
/// 41 added a rule, deployed it to a `PREVIEW`-only tenant (its record binds
/// it), then deleted the file. Its diff shows no rule file; its own record
/// binding says the rule was deployed, and the run retires it.
#[test]
fn a_change_detection_prune_retires_what_this_change_added_then_deleted() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    let record = bind_in_record(ws.path(), UUID, &[41]);
    added_then_deleted(ws.path(), "a.yaml", &rule(UUID, "STAGING"));
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("sentinel_one"));
    assert_eq!(
        run.seen,
        [(BOUND.to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
    assert_eq!(run.text("status"), Some("deployed"));
    assert_eq!(run.row().get("retired"), Some(&Json::Bool(true)));
    assert!(!record.exists());
}

/// #5396: the change then moved the rule to another workspace, whose run may
/// have adopted the copy the record binds: it is live, and not deleted.
#[test]
fn a_change_detection_prune_keeps_what_this_change_added_then_moved_to_another_workspace() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    let record = bind_in_record(ws.path(), UUID, &[41]);
    let text = rule(UUID, "STAGING");
    added_then_deleted(ws.path(), "a.yaml", &text);
    let other = ws.path().join("other/objects/rules");
    std::fs::create_dir_all(&other).unwrap();
    std::fs::write(other.join("a.yaml"), text).unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "move"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/feature", "feature"],
    );
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("sentinel_one"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert!(record.exists());
    assert!(
        (run.sent.result.warnings.iter())
            .any(|warning| warning.contains("is now in other/objects/rules/a.yaml")),
        "{:?}",
        run.sent.result.warnings
    );
}

/// A change-detection run whose diff does not read does not know which rules
/// it deleted: what this change's record binds is left too, and the run says
/// so.
#[test]
fn a_change_detection_prune_whose_diff_does_not_read_retires_no_record_binding() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    let record = bind_in_record(ws.path(), UUID, &[41]);
    let before = std::fs::read_to_string(&record).unwrap();
    // A file only the search for deleted rules reads, its old version lost.
    std::fs::create_dir_all(ws.path().join("objects/rules/team")).unwrap();
    std::fs::write(ws.path().join("objects/rules/team/old.yaml"), "a: 1\n").unwrap();
    added_then_deleted(ws.path(), "a.yaml", &rule(UUID, "STAGING"));
    git(ws.path(), &["rm", "-q", "objects/rules/team/old.yaml"]);
    git(ws.path(), &["commit", "-q", "-m", "tidy"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/feature", "feature"],
    );
    let blob = isolate::command(&mut std::process::Command::new("git"))
        .args(["rev-parse", "main:objects/rules/team/old.yaml"])
        .current_dir(ws.path())
        .output()
        .unwrap();
    assert!(blob.status.success(), "{blob:?}");
    let blob = String::from_utf8(blob.stdout).unwrap();
    let (folder, file) = blob.trim().split_at(2);
    std::fs::remove_file(ws.path().join(".git/objects").join(folder).join(file)).unwrap();
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("sentinel_one"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    assert!(
        (run.sent.result.warnings.iter()).any(|warning| warning
            .starts_with("cannot tell which rule files the run deleted, so none is retired: ")),
        "{:?}",
        run.sent.result.warnings
    );
}

/// B4 with B2: in a change-detection run, a record binding of another
/// change's rule is never retired, though no file holds the rule.
#[test]
fn a_change_detection_prune_never_retires_another_changes_record_binding() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    let record = bind_in_record(ws.path(), UUID, &[99]);
    let before = std::fs::read_to_string(&record).unwrap();
    added_then_deleted(
        ws.path(),
        "c.yaml",
        &bystander("00000000-0000-4000-8099-000000000503"),
    );
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("sentinel_one"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// A HarfangLab Sigma rule, `STAGING`.
fn sigma_rule(uuid: &str) -> String {
    format!(
        "name: Sigma {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\n\
         response:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    status: STAGING\n    \
         sigma:\n      logsource:\n        category: process_creation\n        product: windows\n      \
         selections:\n        - name: s\n          field: Image\n          value: x.exe\n      \
         condition: s\n"
    )
}

/// Pull request 41's checkout of a `PREVIEW`-only HarfangLab tenant `lab`
/// where its branch deleted the Sigma rule `UUID` (no shard); *record*
/// writes the rule's inflight id record, whose path it gives.
fn deleted_sigma_rule(
    record: impl Fn(&Path) -> std::path::PathBuf,
) -> (tempfile::TempDir, std::path::PathBuf) {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap();
    with_harfanglab(ws.path());
    std::fs::write(ws.path().join("objects/rules/a.yaml"), sigma_rule(UUID)).unwrap();
    let path = record(ws.path());
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "base"]);
    git(ws.path(), &["checkout", "-q", "-b", "feature"]);
    git(ws.path(), &["rm", "-q", "objects/rules/a.yaml"]);
    git(ws.path(), &["commit", "-q", "-m", "delete"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "main"],
    );
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/feature", "feature"],
    );
    (ws, path)
}

/// B3 in a change-detection run: a deleted Sigma rule whose record binds its
/// UUID on the tenant is retired once, as a Sigma rule, never as a YARA file
/// by that UUID; the record forgets it.
#[test]
fn a_deleted_sigma_rule_its_record_binds_is_retired_once_as_sigma() {
    let (ws, record) = deleted_sigma_rule(|ws| {
        write_record(ws, UUID, "harfanglab", &format!("\"{UUID}\""), &[41])
    });
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("harfanglab"));
    assert_eq!(
        run.seen,
        [(UUID.to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
    assert_eq!(run.bodies, [r#"{"kind":"Sigma"}"#]);
    assert!(!record.exists());
}

/// Re-review blocker: a deleted Sigma rule whose record binds its UUID for
/// this change and another is not retired at all, not by the record's
/// binding and not as the deleted block's Sigma rule: the other change's run,
/// or retire-staging, removes it.
#[test]
fn a_deleted_sigma_rule_another_change_holds_too_is_not_retired() {
    let (ws, record) = deleted_sigma_rule(|ws| {
        write_record(ws, UUID, "harfanglab", &format!("\"{UUID}\""), &[41, 99])
    });
    let before = std::fs::read_to_string(&record).unwrap();
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("harfanglab"));
    assert_eq!(run.calls, 0, "{:?}\n{}", run.seen, run.log);
    assert!(
        run.sent
            .result
            .warnings
            .iter()
            .any(|warning| warning.contains(&format!(
                "rule {UUID} has no file and the inflight id record binds it on harfanglab \
                 tenant \"lab\" for another pull or merge request"
            ))),
        "{:?}",
        run.sent.result.warnings
    );
    assert_eq!(run.sent.result.exit, ExitCode::Success);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// Re-review blocker, row 2: a deleted Sigma rule whose record does not read
/// is refused, and its Sigma rule is not deleted either.
#[test]
fn a_deleted_sigma_rule_whose_record_does_not_read_is_not_retired() {
    let (ws, record) = deleted_sigma_rule(|ws| {
        let record = ws.join(format!(".opentide/inflight/deployment/{UUID}.json"));
        std::fs::create_dir_all(record.parent().unwrap()).unwrap();
        std::fs::write(&record, "{}").unwrap();
        record
    });
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("harfanglab"));
    assert_eq!(run.calls, 0, "{:?}\n{}", run.seen, run.log);
    assert_eq!(run.text("status"), Some("failed"), "{:?}", run.row());
    assert!(run.log.contains("deployment_state_shape"), "{}", run.log);
    assert_eq!(run.sent.result.exit, ExitCode::Failure);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), "{}");
}

/// Re-review S2: a rule found by this change's record alone (no file, not in
/// the diff) whose shard binds the same id on a tenant that accepts
/// `RELEASE` is the shard's binding, which production deploys: row 3c keeps
/// it, and nothing is sent.
#[test]
fn a_record_orphan_the_shard_binds_too_is_kept_on_a_release_tenant() {
    let ws = workspace(BOTH, &[("b.yaml", bystander(OTHER))]);
    let shard_before = std::fs::read_to_string(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap();
    write_record(
        ws.path(),
        UUID,
        "sentinel_one",
        &format!("\"{BOUND}\""),
        &[41],
    );
    added_then_deleted(
        ws.path(),
        "c.yaml",
        &bystander("00000000-0000-4000-8099-000000000503"),
    );
    let run = deploy(ws, PR_41_DIFF, &pruning_changes("sentinel_one"));
    assert_eq!(run.calls, 0, "{:?}\n{}", run.seen, run.log);
    assert!(run.log.contains(KEPT_CODE), "{}", run.log);
    assert_eq!(run.shard(), shard_before);
}

/// Re-review nit: a record that is a symbolic link is not listed, as the
/// shards' listing skips one.
#[test]
fn a_record_that_is_a_symbolic_link_is_not_retired() {
    let (ws, record) = recorded_orphan(&[41]);
    let elsewhere = ws.path().join("record.json");
    std::fs::rename(&record, &elsewhere).unwrap();
    std::os::unix::fs::symlink(&elsewhere, &record).unwrap();
    let run = deploy(ws, PR_41, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}\n{}", run.seen, run.log);
}

/// `deploy --json` and *args* in *ws* through the command line, with *place*'s
/// CI: the exit code and the document.
fn dry_run(ws: &Path, args: &[&str], place: &[(&str, &str)]) -> (i32, Json, String) {
    let ran = Cli::at(ws)
        .envs(place)
        .run(&[&["--json", "deploy"], args].concat());
    let stdout = ran.stdout;
    let document = Json::parse(&stdout).unwrap_or_else(|error| panic!("{error:?}: {stdout}"));
    (ran.code, document, stdout)
}

/// The dry run's plan row of the rule `UUID`.
fn planned(document: &Json) -> Json {
    let Some(Json::Array(rows)) = document.get("changes") else {
        panic!("no changes: {document:?}")
    };
    rows.iter()
        .find(|row| row.get("uuid").and_then(Json::as_str) == Some(UUID))
        .unwrap_or_else(|| panic!("no row of {UUID}: {rows:?}"))
        .clone()
}

const DRY_PRUNE: &[&str] = &[
    "--strategy",
    "RELEASE",
    "--all",
    "--prune",
    "--keep-deprecated",
    "--dry-run",
];

/// S6 for B1: the dry run plans what the real run sends, the record's own
/// Sysdig rule deleted, not kept, and says the shard's rule stays.
#[test]
fn a_dry_run_plans_a_sysdig_renames_retirement_as_the_run_sends_it() {
    let (ws, _) = sysdig_rename();
    let mut args = DRY_PRUNE.to_vec();
    args.extend(["--platform", "sysdig"]);
    let (exit, document, stdout) = dry_run(ws.path(), &args, PR_41);
    assert_eq!(exit, 0, "{stdout}");
    let row = planned(&document);
    assert_eq!(row.get("action").and_then(Json::as_str), Some("delete"));
    assert_eq!(row.get("retired"), Some(&Json::Bool(true)));
    assert_eq!(row.get("kept"), None, "{row:?}");
    assert!(stdout.contains("leaves rule 7 and its binding"), "{stdout}");
}

/// S6 for row 2: a retirement refused for a record that does not read fails
/// the dry run as it fails the real run, the row marked `fails` with the
/// state's code.
#[test]
fn a_dry_run_fails_a_retirement_whose_record_does_not_read() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap();
    let record = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{UUID}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(&record, "{}").unwrap();
    let mut args = DRY_PRUNE.to_vec();
    args.extend(["--platform", "sentinel_one"]);
    let (exit, document, stdout) = dry_run(ws.path(), &args, PR_41);
    assert_eq!(exit, 1, "{stdout}");
    let row = planned(&document);
    assert_eq!(row.get("fails"), Some(&Json::Bool(true)), "{row:?}");
    assert_eq!(
        row.get("code").and_then(Json::as_str),
        Some("deployment_state_shape")
    );
    assert_eq!(
        document
            .get("failure")
            .and_then(|failure| failure.get("code"))
            .and_then(Json::as_str),
        Some("deployment_state_shape"),
        "{stdout}"
    );
}

/// *ws*'s rule `UUID` without its shard, and its inflight id record one that
/// does not read.
fn unreadable_record(ws: &Path, uuid: &str) {
    let _ = std::fs::remove_file(ws.join(format!(".opentide/states/deployment/{uuid}.json")));
    let record = ws.join(format!(".opentide/inflight/deployment/{uuid}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(&record, "{}").unwrap();
}

/// Re-review S3: a retirement refused for a record that does not read fails
/// the dry run only once the rest is planned: the Falco definitions the real
/// run still sends are in the plan.
#[test]
fn a_dry_run_with_a_refused_retirement_still_plans_the_definitions() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/sysdig.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n{BOTH}\n\
             [tenants.setup]\nssl = true\nurl = \"https://s.invalid\"\napi_token = \
             \"$SYSDIG_TOKEN\"\n\n[[lists]]\nname = \"ci_runners\"\ntenants = [\"lab\"]\n\
             items = [\"gitlab-runner\"]\n"
        ),
    )
    .unwrap();
    unreadable_record(ws.path(), UUID);
    let (exit, document, stdout) = dry_run(ws.path(), DRY_PRUNE, PR_41);
    assert_eq!(exit, 1, "{stdout}");
    let Some(Json::Array(rows)) = document.get("changes") else {
        panic!("no changes: {stdout}")
    };
    let list = rows
        .iter()
        .find(|row| row.get("name").and_then(Json::as_str) == Some("ci_runners"))
        .unwrap_or_else(|| panic!("no definition row: {rows:?}"));
    assert_eq!(list.get("kind").and_then(Json::as_str), Some("list"));
    assert_eq!(list.get("action").and_then(Json::as_str), Some("create"));
    assert_eq!(planned(&document).get("fails"), Some(&Json::Bool(true)));
}

/// Re-review S4: the dry run's bulk guard counts what the real run sends: a
/// retirement refused for a record that does not read sends nothing and is
/// not counted, so two of them on a tenant that allows one change do not
/// stop the plan.
#[test]
fn a_dry_run_does_not_count_refused_retirements_toward_the_bulk_guard() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[deployment]\nmax_changed_rules = 1\n",
    )
    .unwrap();
    unreadable_record(ws.path(), UUID);
    unreadable_record(ws.path(), "00000000-0000-4000-8099-000000000503");
    let mut args = DRY_PRUNE.to_vec();
    args.extend(["--platform", "sentinel_one"]);
    let (exit, document, stdout) = dry_run(ws.path(), &args, PR_41);
    assert_eq!(exit, 1, "{stdout}");
    let Some(Json::Array(rows)) = document.get("changes") else {
        panic!("no changes: {stdout}")
    };
    let refused = rows
        .iter()
        .filter(|row| row.get("fails") == Some(&Json::Bool(true)))
        .count();
    assert_eq!(refused, 2, "{rows:?}");
    assert_eq!(document.get("bulk"), None, "{stdout}");
    assert!(!stdout.contains("a real deploy would stop"), "{stdout}");
}

/// [`sysdig_rename`]'s workspace with the rule's file there, disabled under
/// the name `Newer`; its record's binding a tuning when *record_tuning*, or
/// no record at all.
fn sysdig_disabled_rename(record_tuning: Option<bool>) -> tempfile::TempDir {
    let (ws, record) = sysdig_rename();
    match record_tuning {
        None => std::fs::remove_file(&record).unwrap(),
        Some(false) => {}
        Some(true) => {
            let text = std::fs::read_to_string(&record).unwrap();
            // A tuning joins no policy.
            let tuning = text.replace(
                "\"name\": \"New\", \"policies\": [7]",
                "\"name\": \"New\", \"tuning\": true, \"policies\": []",
            );
            assert_ne!(tuning, text);
            std::fs::write(&record, tuning).unwrap();
        }
    }
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        format!(
            "name: Newer\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\n\
             response:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    schema: \
             platform::sysdig::1.0\n    status: DISABLED\n    condition: spawned_process and \
             container\n    tags: [container]\n    policies: [7]\n"
        ),
    )
    .unwrap();
    ws
}

const DRY_SYSDIG: &[&str] = &[
    "--strategy",
    "RELEASE",
    "--all",
    "--platform",
    "sysdig",
    "--keep-deprecated",
    "--dry-run",
];

/// #4549 (deployment-state row 3c): a pull request's dry run shows a disable
/// of a renamed rule `kept` where the real run writes nothing: the rule
/// replaced is the shard's, or a tuning the change made. A rule the change
/// made is disabled, so its row stays a replacement; so does every row of a
/// run that persists state itself.
#[test]
fn a_dry_run_keeps_a_sysdig_disable_only_where_the_run_writes_nothing() {
    for (record_tuning, persists, replaces) in [
        (None, false, None),
        (Some(true), false, None),
        (Some(false), false, Some("9")),
        (None, true, Some("7")),
    ] {
        let ws = sysdig_disabled_rename(record_tuning);
        let mut args = DRY_SYSDIG.to_vec();
        if persists {
            args.push("--persist-state-externally");
        }
        let (exit, document, stdout) = dry_run(ws.path(), &args, PR_41);
        assert_eq!(exit, 0, "{stdout}");
        let row = planned(&document);
        assert_eq!(row.get("action").and_then(Json::as_str), Some("disable"));
        assert_eq!(
            row.get("replaces").and_then(Json::as_str),
            replaces,
            "{stdout}"
        );
        let kept = replaces.is_none();
        assert_eq!(row.get("kept").is_some(), kept, "{stdout}");
        assert_eq!(row.get("policies").is_none(), kept, "{stdout}");
        let disabled = i64::from(!kept);
        assert_eq!(
            document
                .get("summary")
                .and_then(|summary| summary.get("disable")),
            Some(&Json::Int(disabled)),
            "{stdout}"
        );
        assert!(
            document
                .get("message")
                .and_then(Json::as_str)
                .unwrap()
                .contains(&format!(" {disabled} to disable")),
            "{stdout}"
        );
        if kept {
            assert!(
                row.get("reason")
                    .and_then(Json::as_str)
                    .unwrap()
                    .contains("keeps rule 7,"),
                "{stdout}"
            );
        }
    }
}

/// A Sysdig workspace whose shard binds rule 7 on `lab` (*binding*, its JSON
/// object), with no record, and whose rule's block is `DISABLED` with the
/// extra *block* lines (`append_to_rule`, `name`).
fn sysdig_disabled(binding: &str, block: &str) -> tempfile::TempDir {
    let (ws, record) = sysdig_rename();
    std::fs::remove_file(&record).unwrap();
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
        format!(
            "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sysdig\": {{\"lab\": \
             {binding}}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        format!(
            "name: Newer\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\n\
             response:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    schema: \
             platform::sysdig::1.0\n    status: DISABLED\n{block}    condition: \
             spawned_process and container\n    tags: [container]\n    policies: [7]\n"
        ),
    )
    .unwrap();
    ws
}

/// The plan row of [`UUID`] in a pull request's dry run of *ws*, and the
/// plan's `disable` count.
fn disable_planned(ws: &Path) -> (Json, Option<Json>) {
    let (exit, document, stdout) = dry_run(ws, DRY_SYSDIG, PR_41);
    assert_eq!(exit, 0, "{stdout}");
    let row = planned(&document);
    assert_eq!(row.get("action").and_then(Json::as_str), Some("disable"));
    let count = document
        .get("summary")
        .and_then(|summary| summary.get("disable"))
        .cloned();
    (row, count)
}

/// #4549 review: a tuning of the shard's under `DISABLEMENT`, not renamed, is
/// never disabled by such a run (its removal is a `DELETION` of the shard's
/// binding): the dry run shows it `kept`, and does not count it.
#[test]
fn a_dry_run_keeps_a_sysdig_tuning_to_disable() {
    let ws = sysdig_disabled(
        r#"{"id": "7", "name": "Old", "tuning": true, "policies": []}"#,
        "    append_to_rule: Old\n",
    );
    let (row, count) = disable_planned(ws.path());
    assert_eq!(row.get("kept"), Some(&Json::Bool(true)), "{row:?}");
    assert_eq!(row.get("replaces"), None, "{row:?}");
    assert_eq!(count, Some(Json::Int(0)));
}

/// #4549 review: the shard's binding carries a replacement of its own, 5
/// (`Old`), which production has not finished; a pull request renames the
/// block back to `Old` and disables it. The run takes rule 5 again and
/// disables it, which writes: the dry run shows a counted disable, not
/// `kept`.
#[test]
fn a_dry_run_counts_a_disable_back_under_the_name_the_shard_replaces() {
    let ws = sysdig_disabled(
        r#"{"id": "7", "name": "Newer", "policies": [7], "replaces": "5", "replaces_name": "Old"}"#,
        "    name: Old\n",
    );
    let (row, count) = disable_planned(ws.path());
    assert_eq!(row.get("kept"), None, "{row:?}");
    assert_eq!(count, Some(Json::Int(1)));
}

/// #4549 review: a pull request that commits the shards itself
/// (`--persist-state-externally`) deletes the bound rule ([`a_pull_request_that_persists_state_itself_deletes`]):
/// its dry run plans that delete, not `kept`, and counts it; without the flag
/// the dry run shows it `kept`.
#[test]
fn a_dry_run_keeps_a_delete_only_where_the_run_keeps_it() {
    for persists in [false, true] {
        let ws = workspace(BOTH, &removed());
        let mut args = vec![
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
            "--dry-run",
        ];
        if persists {
            args.push("--persist-state-externally");
        }
        let (exit, document, stdout) = dry_run(ws.path(), &args, PULL_REQUEST);
        assert_eq!(exit, 0, "{stdout}");
        let row = planned(&document);
        assert_eq!(row.get("action").and_then(Json::as_str), Some("delete"));
        assert_eq!(row.get("kept").is_some(), !persists, "{stdout}");
    }
}

/// #4549 review: the same for `--prune`'s retirement of a rule whose file is
/// gone ([`a_pull_request_that_persists_state_itself_prunes`]).
#[test]
fn a_dry_run_keeps_a_retirement_only_where_the_run_keeps_it() {
    for persists in [false, true] {
        let mut args = vec!["--strategy", "RELEASE", "--all", "--prune", "--dry-run"];
        if persists {
            args.push("--persist-state-externally");
        }
        let ws = orphaned();
        let (exit, document, stdout) = dry_run(ws.path(), &args, PULL_REQUEST);
        assert_eq!(exit, 0, "{stdout}");
        let row = planned(&document);
        assert_eq!(row.get("retired"), Some(&Json::Bool(true)), "{stdout}");
        assert_eq!(row.get("kept").is_some(), !persists, "{stdout}");
    }
}

/// Adds the `RELEASE` tenant `production` to *platform*'s, with *setup*.
fn beside(ws: &Path, platform: &str, setup: &str) {
    let config = ws.join(format!(
        ".opentide/configurations/platforms/{platform}.toml"
    ));
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        format!(
            "{text}\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n\
             [tenants.setup]\n{setup}"
        ),
    )
    .unwrap();
}

/// The shard of `UUID`: SentinelOne's *tenant* bound to *id*, none when the
/// tenant is empty.
fn bind_on(ws: &Path, tenant: &str, id: &str) {
    bind(ws, UUID);
    let shard = ws.join(format!(".opentide/states/deployment/{UUID}.json"));
    if tenant.is_empty() {
        std::fs::remove_file(shard).unwrap();
        return;
    }
    let text = std::fs::read_to_string(&shard).unwrap();
    std::fs::write(&shard, text.replace("lab", tenant).replace(BOUND, id)).unwrap();
}

/// A deletion on `lab`, which takes `PREVIEW` alone, beside `production`,
/// which takes `RELEASE`: the case, production's setup, the shard's tenant and
/// id, the pull requests whose record binds `lab` to `BOUND`, and what the
/// warning says when the rule stays (`None`: it is deleted).
type Shared = (
    &'static str,
    String,
    (&'static str, &'static str),
    &'static [u64],
    Option<&'static str>,
);

fn shared_backends() -> Vec<Shared> {
    const REACHES: &str = "tenant \"lab\" reaches the same backend as tenant \"production\"";
    const MAY: &str = "tenant \"lab\" may reach the same backend as tenant \"production\"";
    let same = S1_SETUP.to_owned();
    let apart = S1_SETUP.replace("1001", "2002");
    let unread = S1_SETUP.replace("1001", "\"$PROD_ACCOUNT\"");
    let on_production = ("production", BOUND);
    let another = ("production", "77");
    vec![
        (
            "its own shard binding",
            same.clone(),
            ("lab", BOUND),
            &[],
            Some(REACHES),
        ),
        (
            "an unresolved account",
            unread.clone(),
            ("lab", BOUND),
            &[],
            Some(MAY),
        ),
        ("another account", apart.clone(), ("lab", BOUND), &[], None),
        (
            "production's rule adopted",
            same.clone(),
            on_production,
            &[41],
            Some(REACHES),
        ),
        (
            "adopted, unresolved",
            unread.clone(),
            on_production,
            &[41],
            Some(MAY),
        ),
        (
            "nothing recorded",
            same.clone(),
            on_production,
            &[],
            Some(REACHES),
        ),
        ("a copy of its own", same.clone(), another, &[41], None),
        (
            "a copy of its own, unresolved",
            unread,
            another,
            &[41],
            None,
        ),
        (
            "a copy two changes hold",
            same,
            ("", ""),
            &[41, 42],
            Some(REACHES),
        ),
        ("another account's copy", apart, ("", ""), &[41], None),
    ]
}

/// The workspace of a [`shared_backends`] case, holding *rules*.
fn shared(case: &Shared, rules: &[(&str, String)]) -> tempfile::TempDir {
    let (_, setup, (tenant, id), changes, _) = case;
    let ws = workspace("strategies = [\"PREVIEW\"]", rules);
    beside(ws.path(), "sentinel_one", setup);
    bind_on(ws.path(), tenant, id);
    if !changes.is_empty() {
        write_record(
            ws.path(),
            UUID,
            "sentinel_one",
            &format!("\"{BOUND}\""),
            changes,
        );
    }
    ws
}

/// #4606: a `PREVIEW`-only tenant of the backend that another tenant takes
/// `RELEASE` on is production's too. A pull request's deletion there leaves
/// the rule whenever it may be production's, and the dry run says so; it
/// deletes on a backend of its own, and a copy the shard shows is not the
/// one production deploys.
#[test]
fn a_pull_request_keeps_productions_rule_on_a_backend_two_tenants_share() {
    for case in shared_backends() {
        let (name, .., kept) = &case;
        let mut args = all("PREVIEW");
        args.wide = true;
        let run = deploy(shared(&case, &removed()), PR_41, &args);
        match kept {
            Some(why) => {
                assert_eq!(run.calls, 0, "{name}: {:?}", run.seen);
                assert_eq!(run.text("status"), Some("skipped"), "{name}");
                let reason = run.text("reason").unwrap_or_default();
                assert!(reason.contains(why), "{name}: {reason}");
                assert!(!reason.contains("s1.invalid"), "{name}: {reason}");
                assert!(run.log.contains(KEPT_CODE), "{name}: {}", run.log);
                assert_eq!(run.sent.result.exit, ExitCode::Success, "{name}");
                assert_eq!(run.shard(), run.shard_before, "{name}");
            }
            None => {
                assert_eq!(run.seen, [(BOUND.to_owned(), Operation::Delete)], "{name}");
                assert!(!run.log.contains(KEPT_CODE), "{name}: {}", run.log);
            }
        }

        let ws = shared(&case, &removed());
        let words = ["--strategy", "PREVIEW", "--wide", "--all", "--dry-run"];
        let words = [
            &words[..],
            &["--platform", "sentinel_one", "--keep-deprecated"],
        ]
        .concat();
        let (exit, document, stdout) = dry_run(ws.path(), &words, PR_41);
        assert_eq!(exit, 0, "{name}: {stdout}");
        let row = planned(&document);
        assert_eq!(
            row.get("action").and_then(Json::as_str),
            Some("delete"),
            "{name}"
        );
        assert_eq!(
            row.get("kept").is_some(),
            kept.is_some(),
            "{name}: {stdout}"
        );
    }
}

/// #4606 for `--prune`: the retirement of a rule whose file is gone, by the
/// binding the shard or the record holds, is left on the same terms.
#[test]
fn a_pull_request_prune_keeps_productions_rule_on_a_backend_two_tenants_share() {
    let rules = [("b.yaml", bystander(OTHER))];
    for case in shared_backends() {
        let (name, _, (tenant, _), changes, kept) = &case;
        // Nothing binds the rule on `lab`, or another change holds it too:
        // not this run's to retire on any backend.
        if (*tenant != "lab" && changes.is_empty()) || changes.len() > 1 {
            continue;
        }
        let run = deploy(shared(&case, &rules), PR_41, &pruning("RELEASE"));
        let on_lab: Vec<_> = run.seen.iter().filter(|(id, _)| id == BOUND).collect();
        assert_eq!(on_lab.is_empty(), kept.is_some(), "{name}: {:?}", run.seen);
        assert_eq!(
            run.shard().contains(BOUND),
            run.shard_before.contains(BOUND) && kept.is_some(),
            "{name}"
        );

        let ws = shared(&case, &rules);
        let words = [DRY_PRUNE, &["--platform", "sentinel_one"]].concat();
        let (exit, document, stdout) = dry_run(ws.path(), &words, PR_41);
        assert_eq!(exit, 0, "{name}: {stdout}");
        let Some(Json::Array(rows)) = document.get("changes") else {
            panic!("{name}: {stdout}")
        };
        let row = rows
            .iter()
            .find(|row| row.get("tenant").and_then(Json::as_str) == Some("lab"))
            .unwrap_or_else(|| panic!("{name}: {stdout}"));
        assert_eq!(
            row.get("kept").is_some(),
            kept.is_some(),
            "{name}: {stdout}"
        );
    }
}

/// #4606: a pull request still updates production's rule through a tenant of
/// the same backend (single-tenant SIEMs are tuned so), and its deployer is
/// told to keep the rule: a rename makes another rule beside it.
#[test]
fn an_update_through_a_shared_backend_keeps_productions_rule_bound() {
    let rules = [("a.yaml", rule(UUID, "STAGING"))];
    for (setup, changes, kept) in [
        (S1_SETUP.to_owned(), &[41][..], true),
        (S1_SETUP.replace("1001", "2002"), &[41][..], false),
    ] {
        let case = ("", setup, ("production", BOUND), changes, None);
        let run = deploy(shared(&case, &rules), PR_41, &all("PREVIEW"));
        assert_eq!(run.seen.len(), 1, "{:?}\n{}", run.seen, run.log);
        assert_eq!(run.seen[0].0, BOUND);
        assert_ne!(run.seen[0].1, Operation::Delete);
        assert_eq!(
            run.kept,
            [kept.then(|| KEPT_CODE.to_owned())],
            "{changes:?}"
        );
        assert_eq!(run.shard(), run.shard_before);
    }
}

/// #4606 on Sysdig: a pull request's `--prune` of a rename it staged on a
/// `PREVIEW`-only tenant deletes its own rule and leaves the one it
/// replaces, which the shard binds for the tenant production deploys to.
#[test]
fn a_prune_of_a_sysdig_rename_keeps_productions_rule_on_a_shared_backend() {
    for (token, keeps) in [("$SYSDIG_TOKEN", true), ("$OTHER_TOKEN", true), ("", false)] {
        let (ws, record) = sysdig_rename();
        let config = ws
            .path()
            .join(".opentide/configurations/platforms/sysdig.toml");
        let text = std::fs::read_to_string(&config).unwrap();
        std::fs::write(&config, text.replace(BOTH, "strategies = [\"PREVIEW\"]")).unwrap();
        let url = if keeps {
            "https://s.invalid"
        } else {
            "https://elsewhere.invalid"
        };
        beside(
            ws.path(),
            "sysdig",
            &format!("url = \"{url}\"\napi_token = \"{token}\"\npolicies = [{{ id = 7 }}]\n"),
        );
        let shard = ws
            .path()
            .join(format!(".opentide/states/deployment/{UUID}.json"));
        let text = std::fs::read_to_string(&shard).unwrap();
        std::fs::write(&shard, text.replace("\"lab\"", "\"production\"")).unwrap();
        let mut args = pruning("RELEASE");
        args.platform = Some("sysdig".to_owned());
        let run = deploy(ws, PR_41, &args);
        assert_eq!(
            run.seen,
            [("9".to_owned(), Operation::Delete)],
            "{token}: {}",
            run.log
        );
        assert_eq!(run.replaces, [(!keeps).then(|| "7".to_owned())], "{token}");
        // Production's own retirement, on its tenant, is kept in any case.
        assert_eq!(
            run.log.contains("leaves rule 7 and its binding"),
            keeps,
            "{token}: {}",
            run.log
        );
        assert_eq!(run.shard(), run.shard_before);
        assert!(!record.exists());
    }
}

/// #4606 on Sysdig: while production has not finished a rename (the shard's
/// binding on `production` still replaces a rule), a pull request deletes no
/// rule its record holds on another tenant of that backend, whatever its id,
/// by a `--prune` or a `DELETION`; it does once production has finished, and
/// on another backend.
#[test]
fn a_pull_request_waits_for_productions_unfinished_sysdig_rename() {
    for (url, replaces, waits) in [
        ("https://s.invalid", true, true),
        ("https://s.invalid", false, false),
        ("https://elsewhere.invalid", true, false),
    ] {
        for deletion in [false, true] {
            let case = format!("{url} {replaces} {deletion}");
            let (mut ws, _) = sysdig_rename();
            if deletion {
                ws = sysdig_disabled_rename(None);
                let path = ws.path().join("objects/rules/a.yaml");
                let text = std::fs::read_to_string(&path).unwrap();
                std::fs::write(&path, text.replace("DISABLED", "REMOVED")).unwrap();
            }
            let config = ws
                .path()
                .join(".opentide/configurations/platforms/sysdig.toml");
            let text = std::fs::read_to_string(&config).unwrap();
            std::fs::write(&config, text.replace(BOTH, "strategies = [\"PREVIEW\"]")).unwrap();
            beside(
                ws.path(),
                "sysdig",
                &format!(
                    "url = \"{url}\"\napi_token = \"$SYSDIG_TOKEN\"\npolicies = [{{ id = 7 }}]\n"
                ),
            );
            let old = if replaces {
                ", \"replaces\": \"41\", \"replaces_name\": \"Older\""
            } else {
                ""
            };
            std::fs::write(
                ws.path()
                    .join(format!(".opentide/states/deployment/{UUID}.json")),
                format!(
                    "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sysdig\": {{\"production\": \
                     {{\"id\": \"42\", \"name\": \"Renamed\", \"policies\": [7]{old}}}}}}}, \
                     \"schema\": \"deployment.state::1.0\"}}\n"
                ),
            )
            .unwrap();
            let record = write_record(
                ws.path(),
                UUID,
                "sysdig",
                "{\"id\": \"9\", \"name\": \"New\", \"policies\": [7]}",
                &[41],
            );
            let mut args = if deletion {
                all("PREVIEW")
            } else {
                pruning("RELEASE")
            };
            args.platform = Some("sysdig".to_owned());
            args.wide = true;
            let run = deploy(ws, PR_41, &args);
            let on_lab = run.seen.iter().any(|(id, _)| id == "9");
            assert_eq!(
                on_lab, !waits,
                "{case}: {:?}\n{:?}\n{}",
                run.seen, run.sent.result, run.log
            );
            assert_eq!(record.exists(), waits, "{case}");
            assert_eq!(
                run.log.contains("production has not finished"),
                waits,
                "{case}: {}",
                run.log
            );
        }
    }
}

/// Row 3c's last case: a status-driven delete of a rule nothing binds, on a
/// platform that finds it by its marker, is left to the production run, whose
/// rule the marker may find.
#[test]
fn a_dry_run_keeps_a_delete_that_only_the_marker_would_find() {
    let ws = workspace(BOTH, &removed());
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{UUID}.json")),
    )
    .unwrap();
    let args = [
        "--strategy",
        "RELEASE",
        "--all",
        "--keep-deprecated",
        "--dry-run",
    ];
    let (exit, document, stdout) = dry_run(ws.path(), &args, PULL_REQUEST);
    assert_eq!(exit, 0, "{stdout}");
    let row = planned(&document);
    assert_eq!(row.get("action").and_then(Json::as_str), Some("delete"));
    assert_eq!(row.get("kept"), Some(&Json::Bool(true)), "{stdout}");
    let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
    assert!(reason.contains("by its marker"), "{stdout}");
}

/// `OPENTIDE_PERSIST_STATE_EXTERNALLY` says the run commits its state when it
/// holds a value: an empty one, as a CI template leaves it unset, does not.
#[test]
fn an_empty_persist_variable_keeps_the_delete_in_a_dry_run() {
    let args = [
        "--strategy",
        "RELEASE",
        "--all",
        "--keep-deprecated",
        "--dry-run",
    ];
    for (value, kept) in [("", true), ("1", false)] {
        let ws = workspace(BOTH, &removed());
        let mut place = PULL_REQUEST.to_vec();
        place.push(("OPENTIDE_PERSIST_STATE_EXTERNALLY", value));
        let (exit, document, stdout) = dry_run(ws.path(), &args, &place);
        assert_eq!(exit, 0, "{stdout}");
        assert_eq!(planned(&document).get("kept").is_some(), kept, "{stdout}");
    }
}

/// A pull request run says its change is unnamed only when it is: an event
/// file that names it is read.
#[test]
fn a_pull_request_run_reads_its_change_from_the_event_file() {
    let events = tempfile::tempdir().unwrap();
    let event = events.path().join("event.json");
    std::fs::write(
        &event,
        r#"{"pull_request": {"number": 41, "html_url": "https://github.com/o/r/pull/41"}}"#,
    )
    .unwrap();
    let mut place = PULL_REQUEST.to_vec();
    place.push(("GITHUB_EVENT_PATH", event.to_str().unwrap()));
    let named = deploy(workspace(BOTH, &removed()), &place, &all("RELEASE"));
    assert!(!named.log.contains("names no change"), "{}", named.log);
    named.assert_kept();
    let unnamed = deploy(workspace(BOTH, &removed()), PULL_REQUEST, &all("RELEASE"));
    assert!(unnamed.log.contains("names no change"), "{}", unnamed.log);
}
