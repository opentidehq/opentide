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

#[path = "common/isolate.rs"]
mod isolate;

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
    BoxFuture, DeployError, DeployOutcome, DeployRequest, Deployer, Operation, Platform,
    TenantContext,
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

/// A `sentinel_one` deployer that records each request.
struct Fake {
    seen: Arc<Mutex<Vec<(String, Operation)>>>,
    calls: Arc<AtomicUsize>,
    /// Each request's row 3c warning code ([`DeployRequest::keep_bound`]).
    kept: Arc<Mutex<Vec<Option<String>>>>,
}

impl Platform for Fake {
    fn id(&self) -> &'static str {
        "sentinel_one"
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
        let operation = request.operation;
        Box::pin(async move { Ok(DeployOutcome::new(None, operation)) })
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

struct Outcome {
    ws: tempfile::TempDir,
    sent: Sent,
    log: String,
    seen: Vec<(String, Operation)>,
    calls: usize,
    kept: Vec<Option<String>>,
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
    let seen = Arc::new(Mutex::new(Vec::new()));
    let calls = Arc::new(AtomicUsize::new(0));
    let kept = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Fake {
            seen: Arc::clone(&seen),
            calls: Arc::clone(&calls),
            kept: Arc::clone(&kept),
        }))
        .unwrap();
    let env = Env::from_pairs(
        place
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
            .chain([("S1_API_TOKEN".to_owned(), "token".to_owned())]),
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
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    let seen = seen.lock().unwrap().clone();
    Outcome {
        ws,
        sent,
        log,
        seen,
        calls: calls.load(Ordering::SeqCst),
        kept: kept.lock().unwrap().clone(),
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

/// *uuid* bound to `BOUND` on `lab` by its inflight id record alone (pull
/// request 41's), its shard gone.
fn bind_in_record(ws: &Path, uuid: &str) -> std::path::PathBuf {
    std::fs::remove_file(ws.join(format!(".opentide/states/deployment/{uuid}.json"))).unwrap();
    let record = ws.join(format!(".opentide/inflight/deployment/{uuid}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(
        &record,
        format!(
            "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{uuid}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \"{BOUND}\"}}}}, \
             \"schema\": \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    record
}

/// A `PREVIEW`-only tenant holding the rule `UUID` only in its record; its
/// file is gone and another rule's file is there.
fn recorded_orphan() -> (tempfile::TempDir, std::path::PathBuf) {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    let record = bind_in_record(ws.path(), UUID);
    (ws, record)
}

/// #4350 (deployment-state 1.23): on a `PREVIEW`-only tenant the inflight id
/// record is that tenant's state. A pull request's `--prune` retires a rule
/// only its record binds, by the record's id, and the record, not the shard,
/// forgets it (here the file goes, holding nothing more).
#[test]
fn a_pull_request_prune_retires_a_rule_only_its_record_binds() {
    let (ws, record) = recorded_orphan();
    let run = deploy(ws, PULL_REQUEST, &pruning("RELEASE"));
    assert_eq!(
        run.seen,
        [(BOUND.to_owned(), Operation::Delete)],
        "{}",
        run.log
    );
    assert_eq!(run.text("status"), Some("deployed"));
    assert_eq!(run.row().get("retired"), Some(&Json::Bool(true)));
    assert_eq!(run.sent.result.exit, ExitCode::Success);
    assert!(!record.exists());
    assert_eq!(run.shard(), "");
}

/// A run that does not record reads the shard alone: a push's `--prune`
/// does not see the pull request's record, and retires nothing.
#[test]
fn a_push_prune_does_not_retire_what_only_a_record_binds() {
    let (ws, record) = recorded_orphan();
    let before = std::fs::read_to_string(&record).unwrap();
    let run = deploy(ws, PUSH, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// Row 2: a record a pull request's run cannot read refuses the rule's
/// retirement with the state's code; nothing is sent and the record is
/// left as it was.
#[test]
fn a_pull_request_prune_refuses_a_rule_whose_record_does_not_read() {
    let ws = workspace(
        "strategies = [\"PREVIEW\"]",
        &[("b.yaml", bystander(OTHER))],
    );
    let record = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{UUID}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(&record, "{}").unwrap();
    let run = deploy(ws, PULL_REQUEST, &pruning("RELEASE"));
    assert_eq!(run.calls, 0, "{:?}", run.seen);
    assert_eq!(run.text("status"), Some("failed"), "{:?}", run.row());
    assert!(run.log.contains("deployment_state_shape"), "{}", run.log);
    assert_eq!(run.sent.result.exit, ExitCode::Failure);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), "{}");
    assert_eq!(run.shard(), run.shard_before);
}
