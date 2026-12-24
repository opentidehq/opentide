//! Find before create, end to end (#4228): `opentide deploy` over a fake
//! deployer registered under the built-in id `sentinel_one` whose platform
//! says it adopts by marker. A rule with no recorded id is looked up on the
//! tenant by its opentide marker: none found, it is created; one found, it is
//! adopted (the strategy's operation applied to it, its id recorded); several
//! found, the rule fails and nothing is written; a failed lookup fails the
//! rule and nothing is written. Each runs in a pull request, on a push and
//! locally, since planning no longer refuses an unpersisted create on a
//! platform that adopts.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::collections::VecDeque;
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
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, DeployError, DeployFailure,
    DeployOutcome, DeployRequest, Deployer, Operation, Platform, TenantContext,
};
use opentide_connectors::deploy::adopt::Sent as Answer;
use opentide_connectors::deploy::adopt::{self, Codes, Listing, Target};

const CODES: Codes = Codes {
    product: "SentinelOne",
    adopted: "sentinel_one_rule_adopted",
    duplicated: "sentinel_one_rule_duplicated",
    lookup_failed: "sentinel_one_rule_lookup_failed",
};

const UUID: &str = "00000000-0000-4000-8099-000000000401";
const CREATED: &str = "1900000000000000042";
const FOUND: &str = "1900000000000000007";
const OTHER: &str = "1900000000000000008";
const RECORDED: &str = "1900000000000000099";
/// A recorded id the tenant answers not found.
const GONE: &str = "1900000000000000066";
/// A rule the tenant stops answering for once it is written to.
const DOWN: &str = "1900000000000000055";
/// Another rule's, bound to it in its own shard.
const ELSEWHERE_UUID: &str = "00000000-0000-4000-8099-000000000402";

const ADOPTED_REASON: &str = "adopted: found on tenant by its opentide marker";

const S1_SETUP: &str = "ssl = true\nurl = \"https://s1.invalid\"\naccount_id = 1001\napi_token = \
     \"$S1_API_TOKEN\"\n";

/// What `apply` was asked: the target and the request's
/// (rule id, operation, adopt).
type Applied = (Target, (String, Operation, bool));

/// What the fake deployer saw: each field is one run's worth, shared by every
/// run on the fake.
#[derive(Default)]
struct Seen {
    /// Calls of `deploy`.
    calls: AtomicUsize,
    /// Reads of `drift`'s auditor.
    audits: AtomicUsize,
    /// Lookups by marker.
    lookups: AtomicUsize,
    /// The lookups' answers, in turn (`Ok(vec![])` once spent).
    answers: Mutex<VecDeque<Result<Listing, DeployError>>>,
    /// Each request's marker and the ids it says are bound elsewhere.
    marked: Mutex<Vec<(Option<String>, Vec<String>)>>,
    /// What `apply` was asked: the target and the request's
    /// (rule id, operation, adopt).
    applied: Mutex<Vec<Applied>>,
}

/// A platform registered as `sentinel_one` whose deployer is
/// [`adopt::deploy`] over scripted lookups.
struct Fake {
    adopts: bool,
    /// Whether it says it is a plugin (which never adopts).
    plugin: bool,
    seen: Arc<Seen>,
}

impl Platform for Fake {
    fn id(&self) -> &'static str {
        "sentinel_one"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn adopts_by_marker(&self) -> bool {
        self.adopts
    }

    fn is_plugin(&self) -> bool {
        self.plugin
    }

    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
}

/// The read-back `opentide drift` makes: the tenant does not hold `GONE`, and
/// holds anything else as the deploy would leave it.
impl Auditor for Fake {
    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.seen.audits.fetch_add(1, Ordering::SeqCst);
        let state = if request.rule_id == GONE {
            AuditState::Missing
        } else {
            AuditState::InSync
        };
        Box::pin(async move { Ok(Audit::without_held(state, Vec::new())) })
    }
}

impl Deployer for Fake {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        let seen = &self.seen;
        seen.calls.fetch_add(1, Ordering::SeqCst);
        seen.marked
            .lock()
            .unwrap()
            .push((request.uuid.clone(), request.bound_elsewhere.clone()));
        Box::pin(async move {
            let find = |_gone: Option<String>| async {
                seen.lookups.fetch_add(1, Ordering::SeqCst);
                seen.answers
                    .lock()
                    .unwrap()
                    .pop_front()
                    .unwrap_or_else(|| Ok(Listing::Complete(Vec::new())))
            };
            let apply = |target: Target| async move {
                seen.applied.lock().unwrap().push((
                    target.clone(),
                    (request.rule_id.clone(), request.operation, request.adopt),
                ));
                Ok(match target {
                    Target::Existing(id) if id == DOWN => {
                        return Err(DeployError::tenant(DeployFailure::new(
                            "sentinel_one_unreachable",
                            "the console went away",
                        )));
                    }
                    Target::Existing(id) if id == GONE => {
                        Answer::Gone(DeployOutcome::new(None, request.operation))
                    }
                    Target::Create => {
                        Answer::Done(DeployOutcome::new(Some(CREATED.into()), Operation::Create))
                    }
                    Target::Existing(_) if request.operation == Operation::Delete => {
                        Answer::Done(DeployOutcome::new(None, Operation::Delete))
                    }
                    // A create applied to a rule found is an update of it.
                    Target::Existing(id) if request.operation == Operation::Create => {
                        Answer::Done(DeployOutcome::new(Some(id), Operation::Update))
                    }
                    Target::Existing(id) => {
                        Answer::Done(DeployOutcome::new(Some(id), request.operation))
                    }
                })
            };
            adopt::deploy(&CODES, request, find, apply).await
        })
    }
}

/// A registry of the fake, and what it sees; `answers` are its lookups'.
fn fake(adopts: bool, answers: Vec<Result<Listing, DeployError>>) -> (Registry, Arc<Seen>) {
    let seen = Arc::new(Seen {
        answers: Mutex::new(answers.into()),
        ..Seen::default()
    });
    let mut registry = Registry::new();
    registry
        .register(Box::new(Fake {
            adopts,
            plugin: false,
            seen: Arc::clone(&seen),
        }))
        .unwrap();
    (registry, seen)
}

fn ids(found: &[&str]) -> Result<Listing, DeployError> {
    Ok(Listing::Complete(
        found.iter().map(|id| (*id).to_owned()).collect(),
    ))
}

fn listing_failed() -> Result<Listing, DeployError> {
    Err(DeployError::rule(DeployFailure::new(
        "sentinel_one_listing_failed",
        "the console refused the listing",
    )))
}

/// The three places a run happens: a pull request's CI, a push's, a laptop.
const PLACES: [(&str, &[(&str, &str)]); 3] = [
    (
        "pull request",
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    ),
    (
        "push",
        &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")],
    ),
    ("local", &[]),
];

fn env_of(place: &[(&str, &str)]) -> Env {
    Env::from_pairs(
        place
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
            .chain([("S1_API_TOKEN".to_owned(), "token".to_owned())]),
    )
}

fn rule(status: &str) -> String {
    format!(
        "name: Adopted rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Adopted.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sentinel_one:\n    status: {status}\n    \
         condition:\n      type: Single Event\n      single_event:\n        query: \
         src.process.name = 'cmd.exe'\n    response:\n      treat_as_threat: Malicious\n      \
         network_quarantine: false\n"
    )
}

/// A workspace of one SentinelOne rule of `status`, with `recorded` as the id
/// its shard keeps for the tenant `lab`, if any.
fn workspace(status: &str, recorded: Option<&str>) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel_one.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"lab\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n{S1_SETUP}"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(rules.join("a.yaml"), rule(status)).unwrap();
    if let Some(id) = recorded {
        let state_dir = dir.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&state_dir).unwrap();
        std::fs::write(
            state_dir.join(format!("{UUID}.json")),
            format!(
                "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \
                 \"{id}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
            ),
        )
        .unwrap();
    }
    dir
}

/// What the run wrote on stderr.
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

/// `deploy --platform sentinel_one --strategy <strategy> --all` in `ws`.
fn deploy(ws: &Path, strategy: &str, env: &Env, registry: &Registry) -> (Sent, String, String) {
    deploy_with(ws, args_of(strategy), env, registry)
}

/// `deploy --platform sentinel_one --strategy <strategy> --all`'s options.
fn args_of(strategy: &str) -> Args {
    Args {
        strategies: vec![strategy.into()],
        all: true,
        platform: Some("sentinel_one".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    }
}

/// [`deploy`] with *args*: its result, what it printed and its log lines.
fn deploy_with(ws: &Path, args: Args, env: &Env, registry: &Registry) -> (Sent, String, String) {
    deploy_logging(ws, args, env, registry, false)
}

/// [`deploy_with`] under `--debug` (*debug*), which logs the `INFO` lines too.
fn deploy_logging(
    ws: &Path,
    args: Args,
    env: &Env,
    registry: &Registry,
    debug: bool,
) -> (Sent, String, String) {
    let captured = Buffer::default();
    let layer = LogLayer::new(
        Config {
            debug,
            quiet: false,
            json_lines: true,
        },
        Arc::new(Mutex::new(captured.clone())),
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let (sent, stderr) = tracing::subscriber::with_default(subscriber(layer), || {
        deploy_in(ws, &args, env, registry)
    });
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    (sent, stderr, log)
}

fn deploy_in(ws: &Path, args: &Args, env: &Env, registry: &Registry) -> (Sent, String) {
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
    let sent = run(
        args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env,
            cwd: ws,
            proxy: None,
            interrupted: &|| false,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry,
            lines,
            debug: false,
        },
    );
    let stderr = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
    (sent, stderr)
}

fn results(sent: &Sent) -> &[Json] {
    let Json::Array(results) = sent
        .result
        .get("results")
        .unwrap_or_else(|| panic!("no results in {:?}", sent.result))
    else {
        panic!("results is no array")
    };
    results
}

/// The only row of the run.
fn row(sent: &Sent) -> &Json {
    let [row] = results(sent) else {
        panic!("not one row: {:?}", results(sent))
    };
    row
}

fn text<'a>(row: &'a Json, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

fn shard(ws: &Path) -> String {
    std::fs::read_to_string(ws.join(format!(".opentide/states/deployment/{UUID}.json")))
        .unwrap_or_default()
}

/// The requests the fake applied, as (target, rule id, operation, adopt).
fn applied(seen: &Seen) -> Vec<Applied> {
    seen.applied.lock().unwrap().clone()
}

fn request_of(operation: Operation, adopt: bool) -> (String, Operation, bool) {
    (UUID.to_owned(), operation, adopt)
}

/// One run of `deploy` in `place`, over a fake that answers its lookups with
/// `answers`.
struct Run {
    ws: tempfile::TempDir,
    sent: Sent,
    stderr: String,
    log: String,
    seen: Arc<Seen>,
}

fn run_in(
    place: &[(&str, &str)],
    (strategy, status, recorded): (&str, &str, Option<&str>),
    (adopts, answers): (bool, Vec<Result<Listing, DeployError>>),
) -> Run {
    let ws = workspace(status, recorded);
    let (registry, seen) = fake(adopts, answers);
    let (sent, stderr, log) = deploy(ws.path(), strategy, &env_of(place), &registry);
    Run {
        ws,
        sent,
        stderr,
        log,
        seen,
    }
}

impl Run {
    fn lookups(&self) -> usize {
        self.seen.lookups.load(Ordering::SeqCst)
    }

    fn calls(&self) -> usize {
        self.seen.calls.load(Ordering::SeqCst)
    }

    fn row(&self) -> &Json {
        row(&self.sent)
    }

    fn shard(&self) -> String {
        shard(self.ws.path())
    }

    /// The id the shard records for the rule on the tenant, if any.
    fn recorded(&self) -> Option<String> {
        let shard = self.shard();
        let (_, after) = shard.split_once("\"lab\": \"")?;
        let (id, _) = after.split_once('"')?;
        Some(id.to_owned())
    }
}

fn assert_exit(run: &Run, status: Status, exit: ExitCode, place: &str) {
    assert_eq!(run.sent.result.status, status, "{place}");
    assert_eq!(run.sent.result.exit, exit, "{place}");
}

/// deployment 1.20: a pull request's deletion of a rule no shard binds, on a
/// tenant that accepts RELEASE, is never looked for by marker, since it could
/// find the default branch's rule. Nothing is sent, the rule is skipped with
/// `deployment_state_shard_kept`, and the run succeeds.
fn assert_kept_for_production(run: &Run, place: &str) {
    assert_eq!((run.lookups(), run.calls()), (0, 0), "{place}");
    assert_eq!(applied(&run.seen), [], "{place}");
    let row = run.row();
    assert_eq!(text(row, "status"), Some("skipped"), "{place}");
    let reason = text(row, "reason").unwrap();
    assert!(
        reason.contains("by its marker") && reason.contains("nothing was sent"),
        "{place}: {reason}"
    );
    assert!(
        run.log.contains("deployment_state_shard_kept"),
        "{place}: {}",
        run.log
    );
    assert_eq!(run.shard(), "", "{place}");
    assert_exit(run, Status::Completed, ExitCode::Success, place);
}

/// A rule with no id whose lookup finds none is created, after one lookup,
/// and the id the tenant returned is recorded.
#[test]
fn a_rule_the_tenant_does_not_hold_is_created_after_one_lookup() {
    for (place, env) in PLACES {
        let run = run_in(env, ("PREVIEW", "STAGING", None), (true, vec![ids(&[])]));
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [(Target::Create, request_of(Operation::Create, true))],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("create"), "{place}");
        assert_eq!(text(row, "external_id"), Some(CREATED), "{place}");
        assert_eq!(row.get("adopted"), None, "{place}");
        assert_eq!(text(row, "reason"), None, "{place}");
        assert_eq!(text(row, "error"), None, "{place}");
        assert_eq!(run.recorded().as_deref(), Some(CREATED), "{place}");
        assert_exit(&run, Status::Completed, ExitCode::Success, place);
        assert_eq!(run.sent.result.summary.get("create"), Some(&Json::Int(1)));
        assert!(!run.log.contains("sentinel_one_rule_adopted"), "{place}");
    }
}

/// The same under RELEASE, for a rule whose status RELEASE deploys.
#[test]
fn a_release_run_creates_the_rule_the_tenant_does_not_hold_too() {
    for (place, env) in PLACES {
        let run = run_in(env, ("RELEASE", "PRODUCTION", None), (true, vec![ids(&[])]));
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [(Target::Create, request_of(Operation::Create, true))],
            "{place}"
        );
        assert_eq!(text(run.row(), "status"), Some("deployed"), "{place}");
        assert_eq!(text(run.row(), "action"), Some("create"), "{place}");
        assert_eq!(run.recorded().as_deref(), Some(CREATED), "{place}");
    }
}

/// One rule on the tenant carries the marker: it is updated, not created,
/// its id is recorded, the row says so and the log names the adoption.
#[test]
fn a_rule_the_tenant_holds_by_its_marker_is_adopted_and_its_id_recorded() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", None),
            (true, vec![ids(&[FOUND])]),
        );
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [(
                Target::Existing(FOUND.into()),
                request_of(Operation::Create, true)
            )],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("update"), "{place}");
        assert_eq!(row.get("adopted"), Some(&Json::Bool(true)), "{place}");
        assert_eq!(text(row, "reason"), Some(ADOPTED_REASON), "{place}");
        assert_eq!(text(row, "external_id"), Some(FOUND), "{place}");
        assert_eq!(text(row, "error"), None, "{place}");
        assert_eq!(run.recorded().as_deref(), Some(FOUND), "{place}");
        assert_exit(&run, Status::Completed, ExitCode::Success, place);
        assert_eq!(
            run.sent.result.summary.get("update"),
            Some(&Json::Int(1)),
            "{place}"
        );
        assert_eq!(
            run.sent.result.summary.get("create"),
            Some(&Json::Int(0)),
            "{place}"
        );
        assert!(
            run.stderr.contains(ADOPTED_REASON),
            "{place}: {}",
            run.stderr
        );
        assert!(
            run.log.contains("sentinel_one_rule_adopted"),
            "{place}: {}",
            run.log
        );
        assert!(run.log.contains(FOUND), "{place}: {}", run.log);
    }
}

/// Two rules carry the marker: the rule fails naming both, nothing is applied
/// or recorded.
#[test]
fn a_marker_two_rules_carry_fails_the_rule_and_writes_nothing() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", None),
            (true, vec![ids(&[FOUND, OTHER])]),
        );
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(applied(&run.seen), [], "{place}");
        let row = run.row();
        assert_eq!(text(row, "status"), Some("failed"), "{place}");
        let error = text(row, "error").unwrap();
        assert!(
            error.starts_with("sentinel_one_rule_duplicated: "),
            "{place}: {error}"
        );
        assert!(
            error.contains(&format!("{FOUND}, {OTHER}")),
            "{place}: {error}"
        );
        assert_eq!(row.get("adopted"), None, "{place}");
        assert_eq!(run.shard(), "", "{place}");
        assert_exit(&run, Status::Failed, ExitCode::Failure, place);
        assert_eq!(
            run.sent.result.summary.get("failed"),
            Some(&Json::Int(1)),
            "{place}"
        );
    }
}

/// A lookup that fails never becomes a create.
#[test]
fn a_failed_lookup_fails_the_rule_and_creates_nothing() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", None),
            (true, vec![listing_failed()]),
        );
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(applied(&run.seen), [], "{place}");
        let row = run.row();
        assert_eq!(text(row, "status"), Some("failed"), "{place}");
        let error = text(row, "error").unwrap();
        assert!(
            error.starts_with("sentinel_one_rule_lookup_failed: "),
            "{place}: {error}"
        );
        assert!(
            error.contains("the console refused the listing"),
            "{place}: {error}"
        );
        assert_eq!(run.shard(), "", "{place}");
        assert_exit(&run, Status::Failed, ExitCode::Failure, place);
    }
}

/// A disable finds the rule by its marker and disables it, recording its id.
#[test]
fn a_disablement_adopts_the_rule_it_finds_and_records_its_id() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("RELEASE", "DISABLED", None),
            (true, vec![ids(&[FOUND])]),
        );
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [(
                Target::Existing(FOUND.into()),
                request_of(Operation::Disable, true)
            )],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("disable"), "{place}");
        assert_eq!(row.get("adopted"), Some(&Json::Bool(true)), "{place}");
        assert_eq!(text(row, "reason"), Some(ADOPTED_REASON), "{place}");
        assert_eq!(text(row, "external_id"), Some(FOUND), "{place}");
        assert_eq!(run.recorded().as_deref(), Some(FOUND), "{place}");
        assert_exit(&run, Status::Completed, ExitCode::Success, place);
        assert_eq!(
            run.sent.result.summary.get("disable"),
            Some(&Json::Int(1)),
            "{place}"
        );
    }
}

/// A delete finds the rule by its marker and deletes it, recording nothing;
/// a pull request's leaves it to the production run.
#[test]
fn a_deletion_adopts_the_rule_it_finds_and_records_nothing() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("RELEASE", "REMOVED", None),
            (true, vec![ids(&[FOUND])]),
        );
        if place == "pull request" {
            assert_kept_for_production(&run, place);
            continue;
        }
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [(
                Target::Existing(FOUND.into()),
                request_of(Operation::Delete, true)
            )],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("delete"), "{place}");
        assert_eq!(row.get("adopted"), Some(&Json::Bool(true)), "{place}");
        assert_eq!(text(row, "reason"), Some(ADOPTED_REASON), "{place}");
        assert_eq!(run.recorded(), None, "{place}");
        assert_exit(&run, Status::Completed, ExitCode::Success, place);
        assert_eq!(
            run.sent.result.summary.get("delete"),
            Some(&Json::Int(1)),
            "{place}"
        );
    }
}

/// A disable or a delete that finds no rule carrying the marker has nothing to
/// act on: the rule is skipped with a warning, as a rule with no id always
/// was; nothing is applied and the run does not fail. A pull request's
/// delete does not look ([`assert_kept_for_production`]).
#[test]
fn a_disablement_or_deletion_that_finds_nothing_is_skipped_with_a_warning() {
    for (place, env) in PLACES {
        for (status, verb) in [("DISABLED", "disable"), ("REMOVED", "delete")] {
            let run = run_in(env, ("RELEASE", status, None), (true, vec![ids(&[])]));
            let at = format!("{place} {status}");
            if place == "pull request" && status == "REMOVED" {
                assert_kept_for_production(&run, &at);
                continue;
            }
            assert_eq!((run.lookups(), run.calls()), (1, 1), "{at}");
            assert_eq!(applied(&run.seen), [], "{at}");
            let row = run.row();
            assert_eq!(text(row, "status"), Some("skipped"), "{at}");
            assert_eq!(text(row, "error"), None, "{at}");
            let reason = text(row, "reason").unwrap();
            assert!(
                reason.starts_with(&format!(
                    "rule {UUID}: it has no SentinelOne id recorded for this tenant, and no rule \
                     there carries its opentide marker, so there is nothing to {verb}."
                )),
                "{at}: {reason}"
            );
            assert_eq!(row.get("adopted"), None, "{at}");
            assert_eq!(run.shard(), "", "{at}");
            assert_exit(&run, Status::Completed, ExitCode::Success, &at);
            assert_eq!(
                run.sent.result.summary.get(verb),
                Some(&Json::Int(0)),
                "{at}"
            );
            assert_eq!(
                run.sent.result.summary.get("skipped"),
                Some(&Json::Int(1)),
                "{at}"
            );
        }
    }
}

/// A rule with a recorded id is updated by it: no lookup, no adoption.
#[test]
fn a_rule_with_a_recorded_id_is_updated_by_it_without_a_lookup() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", Some(RECORDED)),
            (true, vec![ids(&[FOUND])]),
        );
        assert_eq!((run.lookups(), run.calls()), (0, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [(
                Target::Existing(RECORDED.into()),
                (RECORDED.to_owned(), Operation::Update, false)
            )],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("update"), "{place}");
        assert_eq!(row.get("adopted"), None, "{place}");
        assert_eq!(text(row, "reason"), None, "{place}");
        assert_eq!(run.recorded().as_deref(), Some(RECORDED), "{place}");
        assert!(!run.log.contains("sentinel_one_rule_adopted"), "{place}");
    }
}

/// A platform that does not adopt keeps refusing a create it cannot persist
/// in CI, before the deployer is called, and creates locally with no lookup.
#[test]
fn a_platform_that_does_not_adopt_keeps_its_refusal_and_never_looks_up() {
    for (place, env) in PLACES {
        let run = run_in(env, ("PREVIEW", "STAGING", None), (false, Vec::new()));
        assert_eq!(run.lookups(), 0, "{place}");
        if place == "local" {
            assert_eq!(run.calls(), 1, "{place}");
            assert_eq!(
                applied(&run.seen),
                [(Target::Create, request_of(Operation::Create, false))]
            );
            assert_eq!(text(run.row(), "status"), Some("deployed"), "{place}");
            assert_eq!(text(run.row(), "external_id"), Some(CREATED), "{place}");
            assert_eq!(run.row().get("adopted"), None, "{place}");
            assert_eq!(run.recorded().as_deref(), Some(CREATED), "{place}");
            assert_exit(&run, Status::Completed, ExitCode::Success, place);
        } else {
            assert_eq!(run.calls(), 0, "{place}");
            assert_eq!(applied(&run.seen), [], "{place}");
            let row = run.row();
            assert_eq!(text(row, "status"), Some("failed"), "{place}");
            let error = text(row, "error").unwrap();
            assert!(
                error.starts_with(&format!(
                    "rule {UUID} has no sentinel_one id for tenant \"lab\", and this "
                )),
                "{place}: {error}"
            );
            assert!(
                error.contains("The create was refused before any vendor call."),
                "{place}: {error}"
            );
            assert_eq!(run.shard(), "", "{place}");
            assert_exit(&run, Status::Failed, ExitCode::Failure, place);
        }
    }
}

/// A plugin that declares the lookup still never adopts: its pull-request
/// create is refused before any vendor call, as a platform that does not
/// adopt is.
#[test]
fn a_plugin_that_says_it_adopts_keeps_its_refusal_and_never_looks_up() {
    let ws = workspace("STAGING", None);
    let seen = Arc::new(Seen::default());
    let mut registry = Registry::new();
    registry
        .register(Box::new(Fake {
            adopts: true,
            plugin: true,
            seen: Arc::clone(&seen),
        }))
        .unwrap();
    let (sent, _, _) = deploy(ws.path(), "PREVIEW", &env_of(PLACES[0].1), &registry);
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 0);
    assert_eq!(seen.calls.load(Ordering::SeqCst), 0);
    let row = row(&sent);
    assert_eq!(text(row, "status"), Some("failed"));
    assert!(
        text(row, "error")
            .unwrap()
            .contains("The create was refused before any vendor call."),
        "{row:?}"
    );
    assert_eq!(row.get("adopted"), None);
    assert_eq!(shard(ws.path()), "");
}

/// An adopted rule's id is kept: the next run updates it by that id.
#[test]
fn a_rerun_updates_the_adopted_rule_by_its_recorded_id_without_a_lookup() {
    for (place, env) in PLACES {
        let ws = workspace("STAGING", None);
        let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
        let (first, _, _) = deploy(ws.path(), "PREVIEW", &env_of(env), &registry);
        assert_eq!(text(row(&first), "reason"), Some(ADOPTED_REASON), "{place}");
        assert_eq!(seen.lookups.load(Ordering::SeqCst), 1, "{place}");

        let (second, _, log) = deploy(ws.path(), "PREVIEW", &env_of(env), &registry);
        assert_eq!(seen.lookups.load(Ordering::SeqCst), 1, "{place}");
        assert_eq!(seen.calls.load(Ordering::SeqCst), 2, "{place}");
        assert_eq!(
            applied(&seen),
            [
                (
                    Target::Existing(FOUND.into()),
                    request_of(Operation::Create, true)
                ),
                (
                    Target::Existing(FOUND.into()),
                    (FOUND.to_owned(), Operation::Update, false)
                ),
            ],
            "{place}"
        );
        let row = row(&second);
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("update"), "{place}");
        assert_eq!(row.get("adopted"), None, "{place}");
        // An update that keeps the id carries none.
        assert_eq!(text(row, "external_id"), None, "{place}");
        assert!(!log.contains("sentinel_one_rule_adopted"), "{place}");
        assert!(shard(ws.path()).contains(FOUND), "{place}");
    }
}

/// The log line of `code`, parsed.
fn line_of(log: &str, code: &str) -> serde_json::Value {
    let line = log
        .lines()
        .find(|line| line.contains(&format!("\"{code}\"")))
        .unwrap_or_else(|| panic!("no {code} in {log}"));
    serde_json::from_str(line).unwrap()
}

/// The adoption is a WARNING-level log record naming the platform, tenant,
/// id and rule, which does not raise the run's warnings: a run that adopts
/// and raises nothing else completes and exits 0, with no `warnings`.
#[test]
fn an_adoption_is_logged_at_warning_and_leaves_the_exit_code_alone() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", None),
            (true, vec![ids(&[FOUND])]),
        );
        let line = line_of(&run.log, "sentinel_one_rule_adopted");
        assert_eq!(line["level"], "warning", "{place}: {line}");
        assert_eq!(line["platform"], "sentinel_one", "{place}: {line}");
        assert_eq!(line["tenant"], "lab", "{place}: {line}");
        assert_eq!(line["rule_id"], FOUND, "{place}: {line}");
        assert_eq!(line["uuid"], UUID, "{place}: {line}");
        assert_eq!(
            run.log
                .lines()
                .filter(|line| line.contains("sentinel_one_rule_adopted"))
                .count(),
            1,
            "{place}: logged once: {}",
            run.log
        );
        assert_exit(&run, Status::Completed, ExitCode::Success, place);
        assert_eq!(run.sent.result.get("warnings"), None, "{place}");
    }
}

/// `--debug` logs the events of a rule's deploy too. The adoption's is its
/// warning, so it is not logged a second time among them.
#[test]
fn a_debug_run_logs_an_adoption_once() {
    for (place, env) in PLACES {
        let ws = workspace("STAGING", None);
        let (registry, _) = fake(true, vec![ids(&[FOUND])]);
        let (_, _, log) =
            deploy_logging(ws.path(), args_of("PREVIEW"), &env_of(env), &registry, true);
        let adopted: Vec<&str> = (log.lines())
            .filter(|line| line.contains("\"sentinel_one_rule_adopted\""))
            .collect();
        assert_eq!(adopted.len(), 1, "{place}: {log}");
        assert!(adopted[0].contains("\"warning\""), "{place}: {log}");
    }
}

/// #4323: a tenant that fails after the rule was adopted still leaves the
/// adoption in the log, since its id is recorded.
#[test]
fn an_adoption_the_tenant_then_fails_on_is_logged_and_recorded() {
    let run = run_in(
        &[],
        ("PREVIEW", "STAGING", None),
        (true, vec![ids(&[DOWN])]),
    );
    let line = line_of(&run.log, "sentinel_one_rule_adopted");
    assert_eq!(line["level"], "warning", "{line}");
    assert_eq!(line["rule_id"], DOWN, "{line}");
    assert_eq!(
        run.log
            .lines()
            .filter(|line| line.contains("sentinel_one_rule_adopted"))
            .count(),
        1,
        "{}",
        run.log
    );
    assert_eq!(run.recorded().as_deref(), Some(DOWN));
    assert!(run.log.contains("the console went away"), "{}", run.log);
}

/// A listing that stopped at its page cap is a failed lookup, never "none":
/// nothing is created.
#[test]
fn a_capped_listing_fails_the_rule_and_creates_nothing() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", None),
            (true, vec![Ok(Listing::Capped { read: 10_000 })]),
        );
        assert_eq!(applied(&run.seen), [], "{place}");
        let row = run.row();
        assert_eq!(text(row, "status"), Some("failed"), "{place}");
        let error = text(row, "error").unwrap();
        assert!(
            error.starts_with("sentinel_one_rule_lookup_failed: "),
            "{place}: {error}"
        );
        assert_eq!(run.shard(), "", "{place}");
        assert_exit(&run, Status::Failed, ExitCode::Failure, place);
    }
}

/// Each request on a platform that adopts carries the rule's marker and the
/// ids other rules' shards bind on the tenant; a rule bound to another is
/// never adopted, so the rule is created.
#[test]
fn an_id_another_rule_binds_is_never_adopted() {
    for (place, env) in PLACES {
        let ws = workspace("STAGING", None);
        let state_dir = ws.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&state_dir).unwrap();
        std::fs::write(
            state_dir.join(format!("{ELSEWHERE_UUID}.json")),
            format!(
                "{{\"object_uuid\": \"{ELSEWHERE_UUID}\", \"platforms\": {{\"sentinel_one\": \
                 {{\"lab\": \"{OTHER}\", \"other\": \"{FOUND}\"}}}}, \"schema\": \
                 \"deployment.state::1.0\"}}\n"
            ),
        )
        .unwrap();
        let (registry, seen) = fake(true, vec![ids(&[OTHER])]);
        let (sent, _, _) = deploy(ws.path(), "PREVIEW", &env_of(env), &registry);
        // Only the tenant's own binding is excluded, not another tenant's.
        assert_eq!(
            *seen.marked.lock().unwrap(),
            [(Some(UUID.to_owned()), vec![OTHER.to_owned()])],
            "{place}"
        );
        assert_eq!(
            applied(&seen),
            [(Target::Create, request_of(Operation::Create, true))],
            "{place}"
        );
        assert_eq!(text(row(&sent), "action"), Some("create"), "{place}");
        assert_eq!(row(&sent).get("adopted"), None, "{place}");
    }
}

/// Row 3b (#4507): the tenant answers not found for the recorded rule and
/// still lists it. In every run the rule fails, nothing else is written and
/// its recorded id is kept.
#[test]
fn a_recorded_rule_that_is_still_listed_fails_and_keeps_its_id_in_every_run() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", Some(GONE)),
            (true, vec![ids(&[GONE, FOUND])]),
        );
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [(
                Target::Existing(GONE.into()),
                (GONE.to_owned(), Operation::Update, false)
            )],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("failed"), "{place}");
        assert_eq!(row.get("adopted"), None, "{place}");
        assert!(shard(run.ws.path()).contains(GONE), "{place}");
        assert!(!shard(run.ws.path()).contains(FOUND), "{place}");
    }
}

/// Row 3b: the recorded rule is gone. In every run, the rule is looked up by
/// its marker: one found is adopted and replaces the
/// stale id; none found, the rule is created again.
#[test]
fn a_recorded_rule_that_is_gone_is_adopted_or_created_again_in_every_run() {
    for (place, env) in PLACES {
        let run = run_in(
            env,
            ("PREVIEW", "STAGING", Some(GONE)),
            (true, vec![ids(&[FOUND])]),
        );
        assert_eq!((run.lookups(), run.calls()), (1, 1), "{place}");
        assert_eq!(
            applied(&run.seen),
            [
                (
                    Target::Existing(GONE.into()),
                    (GONE.to_owned(), Operation::Update, false)
                ),
                (
                    Target::Existing(FOUND.into()),
                    (GONE.to_owned(), Operation::Update, false)
                ),
            ],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("update"), "{place}");
        assert_eq!(row.get("adopted"), Some(&Json::Bool(true)), "{place}");
        assert_eq!(run.recorded().as_deref(), Some(FOUND), "{place}");
        assert_exit(&run, Status::Completed, ExitCode::Success, place);

        let run = run_in(
            env,
            ("PREVIEW", "STAGING", Some(GONE)),
            (true, vec![ids(&[])]),
        );
        assert_eq!(
            applied(&run.seen),
            [
                (
                    Target::Existing(GONE.into()),
                    (GONE.to_owned(), Operation::Update, false)
                ),
                (Target::Create, (GONE.to_owned(), Operation::Update, false)),
            ],
            "{place}"
        );
        let row = run.row();
        assert_eq!(text(row, "status"), Some("deployed"), "{place}");
        assert_eq!(text(row, "action"), Some("create"), "{place}");
        assert_eq!(row.get("adopted"), None, "{place}");
        assert_eq!(run.recorded().as_deref(), Some(CREATED), "{place}");
    }
}

/// Row 3b (#4695): the recorded rule to disable is gone. One found by its
/// marker is disabled; with none, there is nothing to disable, and the rule
/// is never created again: `external_id_missing`, the stale id forgotten.
#[test]
fn a_disablement_of_a_recorded_rule_that_is_gone_creates_nothing() {
    for (place, env) in PLACES {
        let gone = (
            Target::Existing(GONE.into()),
            (GONE.to_owned(), Operation::Disable, false),
        );
        let run = run_in(
            env,
            ("RELEASE", "DISABLED", Some(GONE)),
            (true, vec![ids(&[])]),
        );
        assert_eq!(applied(&run.seen), std::slice::from_ref(&gone), "{place}");
        let row = run.row();
        assert_eq!(text(row, "status"), Some("skipped"), "{place}: {row:?}");
        assert!(run.log.contains("external_id_missing"), "{place}");
        assert_eq!(run.shard(), "", "{place}");
        assert_exit(&run, Status::Completed, ExitCode::Success, place);

        let run = run_in(
            env,
            ("RELEASE", "DISABLED", Some(GONE)),
            (true, vec![ids(&[FOUND])]),
        );
        let found = (
            Target::Existing(FOUND.into()),
            (GONE.to_owned(), Operation::Disable, false),
        );
        assert_eq!(applied(&run.seen), [gone, found], "{place}");
        assert_eq!(text(run.row(), "status"), Some("deployed"), "{place}");
        assert_eq!(run.recorded().as_deref(), Some(FOUND), "{place}");
    }
}

/// `opentide drift fix --to tenant --yes` in `ws`, over `registry`.
fn drift_fix(ws: &Path, registry: &Registry) -> opentide_cli::commands::Report {
    use opentide_cli::commands::drift_fix::{Args, Context, Direction, NoPolicy, To, run_with};
    let env = env_of(&[]);
    let never = || false;
    let repo = ws.to_str().unwrap().to_owned();
    let lines = Lines {
        sink: Arc::new(Mutex::new(Buffer::default())),
        console: Console {
            colour: Colour::None,
            width: None,
        },
        silent: true,
        quiet: true,
        progress: false,
        terminal: false,
        live: None,
    };
    run_with(
        &Args {
            to: Some(To::Direction(Direction::Tenant)),
            yes: true,
            ..Args::default()
        },
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            lines,
            debug: false,
        },
        registry,
        Some(&NoPolicy),
    )
}

/// `drift fix` of a rule whose recorded id the tenant no longer holds takes
/// the deploy's adopt path: the marker lookup finds one rule, it is updated,
/// the fix's deploy row says adopted and the shard records the found id.
#[test]
fn drift_fix_adopts_the_rule_it_finds_when_the_recorded_one_is_gone() {
    let ws = workspace("STAGING", Some(GONE));
    let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
    let report = drift_fix(ws.path(), &registry);
    let data = &report.outcome.data;
    let Some(Json::Array(fixes)) = data.get("fixes") else {
        panic!("no fixes in {data:?}")
    };
    let [fix] = &fixes[..] else {
        panic!("not one fix: {fixes:?}")
    };
    assert_eq!(text(fix, "state"), Some("missing"), "{fix:?}");
    assert_eq!(text(fix, "action"), Some("deploy"), "{fix:?}");
    assert_eq!(text(fix, "result"), Some("applied"), "{fix:?}");
    let Some(Json::Array(rows)) = fix.get("deploy") else {
        panic!("no deploy rows in {fix:?}")
    };
    let [row] = &rows[..] else {
        panic!("not one deploy row: {rows:?}")
    };
    assert_eq!(text(row, "status"), Some("deployed"), "{row:?}");
    assert_eq!(row.get("adopted"), Some(&Json::Bool(true)), "{row:?}");
    assert_eq!(text(row, "reason"), Some(ADOPTED_REASON), "{row:?}");
    assert_eq!(text(row, "external_id"), Some(FOUND), "{row:?}");
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 1);
    assert_eq!(
        applied(&seen).last(),
        Some(&(
            Target::Existing(FOUND.into()),
            (GONE.to_owned(), Operation::Update, false)
        ))
    );
    assert!(shard(ws.path()).contains(FOUND), "{}", shard(ws.path()));
    assert!(!shard(ws.path()).contains(GONE), "{}", shard(ws.path()));
}

/// A rule with no recorded id is `not_deployed` to `drift fix`: reported,
/// never deployed, never looked up, whatever the platform adopts by.
#[test]
fn drift_fix_never_adopts_a_rule_with_no_recorded_id() {
    let ws = workspace("STAGING", None);
    let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
    let report = drift_fix(ws.path(), &registry);
    let data = &report.outcome.data;
    let Some(Json::Array(fixes)) = data.get("fixes") else {
        panic!("no fixes in {data:?}")
    };
    let [fix] = &fixes[..] else {
        panic!("not one fix: {fixes:?}")
    };
    assert_eq!(text(fix, "state"), Some("not_deployed"), "{fix:?}");
    assert_eq!(text(fix, "action"), Some("report"), "{fix:?}");
    assert_eq!(text(fix, "result"), Some("reported"), "{fix:?}");
    assert_eq!(text(fix, "reason_code"), Some("not_deployed"), "{fix:?}");
    assert_eq!(fix.get("deploy"), None, "{fix:?}");
    assert_eq!(seen.calls.load(Ordering::SeqCst), 0);
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 0);
    assert_eq!(seen.audits.load(Ordering::SeqCst), 0);
    assert_eq!(applied(&seen), []);
    assert_eq!(shard(ws.path()), "");
}

/// Drift reads nothing for a rule to disable or delete that has no recorded
/// id, on a platform that adopts as on any other (#3477): the plan keeps its
/// `disable` or `delete`, never `adopt`, so drift skips it.
#[test]
fn drift_skips_a_removal_with_no_recorded_id_on_an_adopting_platform() {
    for status in ["DISABLED", "REMOVED"] {
        let ws = workspace(status, None);
        let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
        let report = drift_fix(ws.path(), &registry);
        let data = &report.outcome.data;
        assert_eq!(
            data.get("findings"),
            Some(&Json::Array(Vec::new())),
            "{status}"
        );
        assert_eq!(
            data.get("fixes"),
            Some(&Json::Array(Vec::new())),
            "{status}"
        );
        let summary = data.get("summary").unwrap();
        assert_eq!(summary.get("objects"), Some(&Json::Int(0)), "{status}");
        assert_eq!(summary.get("not_deployed"), Some(&Json::Int(0)), "{status}");
        assert_eq!(seen.calls.load(Ordering::SeqCst), 0, "{status}");
        assert_eq!(seen.lookups.load(Ordering::SeqCst), 0, "{status}");
        assert_eq!(seen.audits.load(Ordering::SeqCst), 0, "{status}");
    }
}

/// A deployment state file that cannot be read may bind the rule a lookup
/// finds: the lookup fails rather than adopt it, and nothing is written.
#[test]
fn an_unreadable_shard_fails_the_lookup_rather_than_adopt() {
    let ws = workspace("STAGING", None);
    let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
    let dir = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(format!("{other}.json")), "{ not json").unwrap();
    let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
    let (sent, _, _) = deploy(ws.path(), "PREVIEW", &env_of(PLACES[0].1), &registry);
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 1);
    assert_eq!(applied(&seen), []);
    let row = row(&sent);
    assert_eq!(text(row, "status"), Some("failed"), "{row:?}");
    let error = text(row, "error").unwrap();
    assert!(
        error.contains(&format!("{other}.json that cannot be read as a shard")),
        "{error}"
    );
    assert_eq!(row.get("adopted"), None);
    assert!(!shard(ws.path()).contains(FOUND));
}

/// The inflight id record of the rule, binding `lab` to `id` for pull
/// request 41 at `version`.
fn write_record(ws: &Path, id: &str, version: u64) -> std::path::PathBuf {
    let dir = ws.join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{UUID}.json"));
    std::fs::write(
        &path,
        format!(
            "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": {version}}}]}}}}, \"object_uuid\": \
             \"{UUID}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \"{id}\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    path
}

const PUSH: &[(&str, &str)] = &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")];

/// A RELEASE push run folds the record before it plans: the default branch
/// holds the rule at the change's version, so the change merged (the forge
/// not asked), its binding moves into the shard and the record goes; the
/// rule is then updated by that id, with no lookup.
#[test]
fn a_release_push_folds_a_merged_binding_into_the_shard_before_it_deploys() {
    let ws = workspace("PRODUCTION", None);
    let record = write_record(ws.path(), FOUND, 1);
    let (registry, seen) = fake(true, vec![]);
    let (sent, _, _) = deploy(ws.path(), "RELEASE", &env_of(PUSH), &registry);
    assert!(!record.exists());
    assert!(shard(ws.path()).contains(FOUND), "{}", shard(ws.path()));
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 0);
    assert_eq!(
        applied(&seen),
        [(
            Target::Existing(FOUND.into()),
            (FOUND.to_owned(), Operation::Update, false)
        )]
    );
    assert_eq!(text(row(&sent), "status"), Some("deployed"));
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// A change at a version the default branch does not hold yet has not
/// merged: its binding stays in the record and the shard is not written.
#[test]
fn a_binding_no_merged_change_holds_stays_in_the_record() {
    let ws = workspace("PRODUCTION", None);
    let record = write_record(ws.path(), FOUND, 2);
    let before = std::fs::read_to_string(&record).unwrap();
    let (registry, _) = fake(true, vec![ids(&[])]);
    deploy(ws.path(), "RELEASE", &env_of(PUSH), &registry);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    assert!(!shard(ws.path()).contains(FOUND), "{}", shard(ws.path()));
}

/// Without the forge, a merged binding never displaces the shard's other
/// id: the shard keeps it, and the record's id goes to `duplicates`.
#[test]
fn without_the_forge_a_merged_binding_never_displaces_the_shards() {
    let ws = workspace("PRODUCTION", Some(RECORDED));
    let record = write_record(ws.path(), FOUND, 1);
    let (registry, _) = fake(true, vec![]);
    deploy(ws.path(), "RELEASE", &env_of(PUSH), &registry);
    assert!(shard(ws.path()).contains(RECORDED));
    let left: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
    assert_eq!(
        left["duplicates"]["sentinel_one"]["lab"],
        serde_json::json!([FOUND])
    );
    assert_eq!(left["platforms"], serde_json::json!({}));
}

/// Only a RELEASE run on a push folds: a pull request run, a push without
/// RELEASE and a local run leave the record as it is.
#[test]
fn only_a_release_push_folds() {
    for (place, env, strategy) in [
        ("pull request", PLACES[0].1, "RELEASE"),
        ("push", PUSH, "PREVIEW"),
        ("local", &[][..], "RELEASE"),
    ] {
        let ws = workspace(
            if strategy == "RELEASE" {
                "PRODUCTION"
            } else {
                "STAGING"
            },
            None,
        );
        let record = write_record(ws.path(), FOUND, 1);
        let before = std::fs::read_to_string(&record).unwrap();
        let (registry, _) = fake(true, vec![ids(&[]), ids(&[])]);
        deploy(ws.path(), strategy, &env_of(env), &registry);
        assert_eq!(std::fs::read_to_string(&record).unwrap(), before, "{place}");
    }
}

/// The forge's answer, through `--change-states`, is what displaces: a
/// binding whose change merged replaces the shard's, which goes under
/// `displaced` for the staging cleanup, and the run updates the rule by the
/// staging id.
#[test]
fn a_change_the_forge_says_merged_displaces_the_shards_binding() {
    let ws = workspace("PRODUCTION", Some(RECORDED));
    let record = write_record(ws.path(), FOUND, 1);
    let states = ws.path().join("states.json");
    std::fs::write(&states, r#"{"github": {"41": "merged"}}"#).unwrap();
    let (registry, seen) = fake(true, vec![]);
    let args = Args {
        change_states: Some(states.to_str().unwrap().to_owned()),
        ..args_of("RELEASE")
    };
    let (sent, _, log) = deploy_with(ws.path(), args, &env_of(PUSH), &registry);
    assert!(shard(ws.path()).contains(FOUND), "{}", shard(ws.path()));
    assert!(!shard(ws.path()).contains(RECORDED));
    let left: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
    assert_eq!(
        left["displaced"]["sentinel_one"]["lab"],
        serde_json::json!([RECORDED])
    );
    assert!(log.contains("inflight_displaced"), "{log}");
    assert_eq!(
        applied(&seen),
        [(
            Target::Existing(FOUND.into()),
            (FOUND.to_owned(), Operation::Update, false)
        )]
    );
    assert_eq!(text(row(&sent), "status"), Some("deployed"));
}

/// A change the file says is open or closed is not merged, whatever the
/// version says: its binding stays in the record and the shard is kept.
#[test]
fn a_change_the_forge_says_is_not_merged_never_folds() {
    for state in ["open", "closed"] {
        let ws = workspace("PRODUCTION", None);
        let record = write_record(ws.path(), FOUND, 1);
        let states = ws.path().join("states.json");
        std::fs::write(&states, format!(r#"{{"github": {{"41": "{state}"}}}}"#)).unwrap();
        let (registry, _) = fake(true, vec![ids(&[])]);
        let args = Args {
            change_states: Some(states.to_str().unwrap().to_owned()),
            ..args_of("RELEASE")
        };
        deploy_with(ws.path(), args, &env_of(PUSH), &registry);
        assert!(!shard(ws.path()).contains(FOUND), "{state}");
        let left = std::fs::read_to_string(&record).unwrap();
        assert!(left.contains(FOUND), "{state}: {left}");
    }
}

/// The version guess is wrong for a change that closed without merging
/// while the default branch reached its rule version through another (pull
/// requests 41 and 42 both bump the rule; only 42 merges): without the
/// forge, the fold takes 41 for merged and moves its binding into the
/// shard. The forge's answer, which the generated production job now
/// passes (#4438), corrects it: 41 is closed, its binding stays in the
/// record for the staging cleanup, and the shard is not written.
#[test]
fn the_forges_answer_corrects_a_wrong_version_guess() {
    let guessed = workspace("PRODUCTION", None);
    write_record(guessed.path(), FOUND, 1);
    let (registry, _) = fake(true, vec![]);
    deploy(guessed.path(), "RELEASE", &env_of(PUSH), &registry);
    assert!(shard(guessed.path()).contains(FOUND), "the guess folded 41");

    let answered = workspace("PRODUCTION", None);
    let record = write_record(answered.path(), FOUND, 1);
    let states = answered.path().join("states.json");
    std::fs::write(&states, r#"{"github": {"41": "closed", "42": "merged"}}"#).unwrap();
    let (registry, _) = fake(true, vec![ids(&[])]);
    let args = Args {
        change_states: Some(states.to_str().unwrap().to_owned()),
        ..args_of("RELEASE")
    };
    deploy_with(answered.path(), args, &env_of(PUSH), &registry);
    assert!(
        !shard(answered.path()).contains(FOUND),
        "{}",
        shard(answered.path())
    );
    let left: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
    assert_eq!(
        left["platforms"]["sentinel_one"]["lab"],
        serde_json::json!(FOUND)
    );
}

/// A `--change-states` file that cannot be read, or is not of the shape,
/// fails the run before anything is folded or sent.
#[test]
fn a_change_states_file_that_cannot_be_used_fails_the_run() {
    for (text, says) in [
        (None, "could not be read"),
        (Some(r#"{"bitbucket": {}}"#), "`bitbucket` is not a forge"),
        (
            Some(r#"{"github": {"41": "completed"}}"#),
            "`github.41` is \"completed\"",
        ),
    ] {
        let ws = workspace("PRODUCTION", None);
        let record = write_record(ws.path(), FOUND, 1);
        let states = ws.path().join("states.json");
        if let Some(text) = text {
            std::fs::write(&states, text).unwrap();
        }
        let (registry, seen) = fake(true, vec![]);
        let args = Args {
            change_states: Some(states.to_str().unwrap().to_owned()),
            ..args_of("RELEASE")
        };
        let (sent, _, _) = deploy_with(ws.path(), args, &env_of(PUSH), &registry);
        assert_eq!(sent.result.status, Status::Failed);
        assert_eq!(sent.result.exit, ExitCode::Failure);
        let message = sent.result.message.clone().unwrap_or_default();
        assert!(message.contains(says), "{message}");
        assert_eq!(seen.calls.load(Ordering::SeqCst), 0);
        assert!(record.exists());
        assert_eq!(shard(ws.path()), "");
    }
}

/// A record that cannot be folded fails its rule, with
/// `inflight_fold_failed`, and the run; the record is left as it was.
#[test]
fn a_record_that_cannot_be_folded_fails_its_rule_and_the_run() {
    let ws = workspace("PRODUCTION", None);
    let dir = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    let record = dir.join(format!("{UUID}.json"));
    std::fs::write(&record, "{ not json").unwrap();
    let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
    let (sent, _, log) = deploy(ws.path(), "RELEASE", &env_of(PUSH), &registry);
    assert_eq!(applied(&seen), []);
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 0);
    let row = row(&sent);
    assert_eq!(text(row, "status"), Some("failed"), "{row:?}");
    let error = text(row, "error").unwrap_or_default();
    assert!(error.contains("could not be folded"), "{error}");
    assert!(log.contains("inflight_fold_failed"), "{log}");
    assert_eq!(sent.result.status, Status::Failed);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(std::fs::read_to_string(&record).unwrap(), "{ not json");
    assert_eq!(shard(ws.path()), "");
}

/// Only the rule of a record that cannot be folded fails: the other rules
/// deploy, and the run fails, even when that rule is not one it deploys.
#[test]
fn a_record_that_cannot_be_folded_fails_the_run_but_not_the_other_rules() {
    let ws = workspace("PRODUCTION", None);
    let dir = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(format!("{ELSEWHERE_UUID}.json")), "{ not json").unwrap();
    let record = write_record(ws.path(), FOUND, 1);
    let (registry, seen) = fake(true, vec![]);
    let (sent, _, log) = deploy(ws.path(), "RELEASE", &env_of(PUSH), &registry);
    assert!(!record.exists());
    assert_eq!(
        applied(&seen),
        [(
            Target::Existing(FOUND.into()),
            (FOUND.to_owned(), Operation::Update, false)
        )]
    );
    assert_eq!(text(row(&sent), "status"), Some("deployed"));
    assert!(log.contains("inflight_fold_failed"), "{log}");
    assert_eq!(sent.result.status, Status::Failed);
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// A RELEASE push whose commit changed no rule file deploys nothing, yet a
/// record the fold could not fold still fails it: exit 1, the record named
/// in `--json`'s `inflight_fold_failed`, rather than skipped with exit 0
/// and the failure only in the log. No `--all`: the run reads the push's
/// own diff.
#[test]
fn a_push_that_deploys_nothing_still_fails_on_a_record_it_could_not_fold() {
    let ws = workspace("PRODUCTION", None);
    let dir = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(format!("{UUID}.json")), "{ not json").unwrap();
    let git = |args: &[&str]| {
        let output = isolate::command(&mut std::process::Command::new("git"))
            .args([
                "-c",
                "init.defaultBranch=main",
                "-c",
                "commit.gpgsign=false",
            ])
            .args(args)
            .current_dir(ws.path())
            .envs([
                ("GIT_AUTHOR_NAME", "t"),
                ("GIT_AUTHOR_EMAIL", "t@opentide.invalid"),
                ("GIT_COMMITTER_NAME", "t"),
                ("GIT_COMMITTER_EMAIL", "t@opentide.invalid"),
            ])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    };
    git(&["init", "-q"]);
    git(&["add", "-A"]);
    git(&["commit", "-q", "-m", "base"]);
    std::fs::write(ws.path().join("README.md"), "Notes.\n").unwrap();
    git(&["add", "README.md"]);
    git(&["commit", "-q", "-m", "docs only"]);
    let root = ws.path().display().to_string();
    let env = env_of(&[
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "push"),
        ("GITHUB_REF", "refs/heads/main"),
        ("OPENTIDE_DEFAULT_BRANCH", "main"),
        ("GITHUB_SHA", "HEAD"),
        ("GITHUB_WORKSPACE", root.as_str()),
    ]);
    let (registry, seen) = fake(true, vec![]);
    let args = Args {
        all: false,
        ..args_of("RELEASE")
    };
    let (sent, _, log) = deploy_with(ws.path(), args, &env, &registry);
    assert_eq!(seen.calls.load(Ordering::SeqCst), 0);
    assert!(log.contains("inflight_fold_failed"), "{log}");
    assert_eq!(sent.result.status, Status::Failed);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("inflight_fold_failed")
    );
    let failed = sent
        .result
        .data
        .get("inflight_fold_failed")
        .and_then(|records| records.as_array())
        .cloned()
        .unwrap_or_default();
    assert_eq!(failed.len(), 1, "{:?}", sent.result.data);
    assert_eq!(
        failed[0].get("object_uuid").and_then(|uuid| uuid.as_str()),
        Some(UUID)
    );
}

/// A pull request's CI whose event file names pull request 41: the run
/// records its bindings in the inflight id record (deployment-state 1.23).
fn pull_request_41(events: &Path) -> Env {
    let event = events.join("event.json");
    std::fs::write(
        &event,
        "{\"pull_request\": {\"number\": 41, \"html_url\": \
         \"https://github.com/o/r/pull/41\"}}",
    )
    .unwrap();
    env_of(&[
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_EVENT_PATH", event.to_str().unwrap()),
        ("GITHUB_BASE_REF", "main"),
    ])
}

/// Makes `origin/main`, the branch pull request 41 targets, one that holds
/// another rule and not `UUID`'s: production does not deploy that one.
fn target_branch_without_the_rule(ws: &Path) {
    let git = |args: &[&str]| {
        let output = isolate::command(&mut std::process::Command::new("git"))
            .args(["-c", "user.name=t", "-c", "user.email=t@opentide.invalid"])
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .current_dir(ws)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    };
    let other = ws.join("objects/rules/other.yaml");
    std::fs::write(
        &other,
        "name: Other\nmetadata:\n  uuid: 00000000-0000-4000-8099-0000000000fe\n",
    )
    .unwrap();
    git(&["init", "-q"]);
    git(&[
        "add",
        ".opentide/configurations",
        "objects/rules/other.yaml",
    ]);
    git(&["commit", "-q", "-m", "tip"]);
    git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
    std::fs::remove_file(other).unwrap();
}

/// The rule's inflight id record, parsed, if there is one.
fn inflight_record(ws: &Path) -> Option<serde_json::Value> {
    let text =
        std::fs::read_to_string(ws.join(format!(".opentide/inflight/deployment/{UUID}.json")))
            .ok()?;
    Some(serde_json::from_str(&text).unwrap())
}

/// The record's binding for `lab` and the numbers of the changes that hold
/// it, with the version each deployed.
fn inflight_binding(ws: &Path) -> Option<(String, Vec<(u64, u64)>)> {
    let record = inflight_record(ws)?;
    let id = record["platforms"]["sentinel_one"]["lab"]
        .as_str()?
        .to_owned();
    let changes = record["changes"]["sentinel_one"]["lab"]
        .as_array()?
        .iter()
        .map(|change| {
            assert_eq!(change["platform"], "github");
            assert_eq!(
                change["url"],
                format!("https://github.com/o/r/pull/{}", change["number"])
            );
            assert!(
                change["recorded_at"]
                    .as_str()
                    .is_some_and(|at| at.ends_with("+00:00"))
            );
            assert_eq!(change.get("merged"), None);
            (
                change["number"].as_u64().unwrap(),
                change["version"].as_u64().unwrap(),
            )
        })
        .collect();
    Some((id, changes))
}

/// A pull request run that knows its change binds what it creates or adopts
/// in the inflight id record, never the shard, and says the id as it does
/// when it writes the shard.
#[test]
fn a_pull_request_run_records_what_it_creates_or_adopts_in_the_inflight_record() {
    for (found, id) in [(&[][..], CREATED), (&[FOUND][..], FOUND)] {
        let events = tempfile::tempdir().unwrap();
        let ws = workspace("STAGING", None);
        let (registry, seen) = fake(true, vec![ids(found)]);
        let (sent, _, log) = deploy(
            ws.path(),
            "PREVIEW",
            &pull_request_41(events.path()),
            &registry,
        );
        assert_eq!(seen.lookups.load(Ordering::SeqCst), 1, "{id}");
        assert_eq!(text(row(&sent), "status"), Some("deployed"), "{id}");
        assert_eq!(text(row(&sent), "external_id"), Some(id), "{id}");
        assert_eq!(sent.result.exit, ExitCode::Success, "{id}");
        assert_eq!(shard(ws.path()), "", "{id}");
        assert_eq!(
            inflight_binding(ws.path()),
            Some((id.to_owned(), vec![(41, 1)])),
            "{id}"
        );
        assert_eq!(
            inflight_record(ws.path()).unwrap()["schema"],
            "inflight.deployment::1.0"
        );
        // An adoption is still said at warning.
        assert_eq!(
            log.contains("sentinel_one_rule_adopted"),
            id == FOUND,
            "{id}"
        );
    }
}

/// The next run of the pull request reads the record after the shard: it
/// updates the rule by the record's id without a lookup, and the binding
/// keeps one entry for the change.
#[test]
fn a_pull_request_rerun_updates_by_the_records_id_without_a_lookup() {
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_41(events.path());
    let ws = workspace("STAGING", None);
    let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
    deploy(ws.path(), "PREVIEW", &env, &registry);
    let (second, _, _) = deploy(ws.path(), "PREVIEW", &env, &registry);
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 1);
    assert_eq!(
        applied(&seen).last(),
        Some(&(
            Target::Existing(FOUND.into()),
            (FOUND.to_owned(), Operation::Update, false)
        ))
    );
    assert_eq!(text(row(&second), "action"), Some("update"));
    assert_eq!(text(row(&second), "status"), Some("deployed"));
    assert_eq!(
        inflight_binding(ws.path()),
        Some((FOUND.to_owned(), vec![(41, 1)]))
    );
    assert_eq!(shard(ws.path()), "");
}

/// A deletion in a pull request run goes through the record's binding, with
/// no lookup, and removes it: the record, holding nothing else, goes.
#[test]
fn a_pull_request_deletion_goes_through_the_records_binding_and_removes_it() {
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_41(events.path());
    let ws = workspace("STAGING", None);
    target_branch_without_the_rule(ws.path());
    let (registry, seen) = fake(true, vec![ids(&[])]);
    deploy(ws.path(), "PREVIEW", &env, &registry);
    assert_eq!(
        inflight_binding(ws.path()).map(|(id, _)| id).as_deref(),
        Some(CREATED)
    );
    std::fs::write(ws.path().join("objects/rules/a.yaml"), rule("REMOVED")).unwrap();
    let (removed, _, _) = deploy(ws.path(), "RELEASE", &env, &registry);
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 1);
    assert_eq!(
        applied(&seen).last(),
        Some(&(
            Target::Existing(CREATED.into()),
            (CREATED.to_owned(), Operation::Delete, false)
        ))
    );
    assert_eq!(text(row(&removed), "action"), Some("delete"));
    assert_eq!(text(row(&removed), "status"), Some("deployed"));
    assert_eq!(removed.result.exit, ExitCode::Success);
    assert_eq!(inflight_record(ws.path()), None);
    assert_eq!(shard(ws.path()), "");
}

/// The shard's binding wins over the record's: the run updates the shard's
/// id and leaves both files as they were.
#[test]
fn the_shards_binding_wins_over_the_records() {
    let events = tempfile::tempdir().unwrap();
    let ws = workspace("STAGING", Some(RECORDED));
    let dir = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    let record = format!(
        "{{\n  \"changes\": {{\n    \"sentinel_one\": {{\n      \"lab\": [\n        {{\n          \
         \"number\": 7,\n          \"platform\": \"github\",\n          \"recorded_at\": \
         \"2026-12-21T10:15:00+00:00\",\n          \"url\": \"https://github.com/o/r/pull/7\",\n          \
         \"version\": 1\n        }}\n      ]\n    }}\n  }},\n  \"object_uuid\": \"{UUID}\",\n  \
         \"platforms\": {{\n    \"sentinel_one\": {{\n      \"lab\": \"{FOUND}\"\n    }}\n  }},\n  \
         \"schema\": \"inflight.deployment::1.0\"\n}}\n"
    );
    std::fs::write(dir.join(format!("{UUID}.json")), &record).unwrap();
    let shard_before = shard(ws.path());
    let (registry, seen) = fake(true, vec![]);
    let (sent, _, _) = deploy(
        ws.path(),
        "PREVIEW",
        &pull_request_41(events.path()),
        &registry,
    );
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 0);
    assert_eq!(
        applied(&seen),
        [(
            Target::Existing(RECORDED.into()),
            (RECORDED.to_owned(), Operation::Update, false)
        )]
    );
    assert_eq!(text(row(&sent), "status"), Some("deployed"));
    assert_eq!(shard(ws.path()), shard_before);
    assert_eq!(
        std::fs::read_to_string(dir.join(format!("{UUID}.json"))).unwrap(),
        record
    );
}

/// A pull request run on Azure Pipelines records its change under the forge
/// that hosts the repository: GitHub's pull request, by its number and not
/// GitHub's internal id, or Azure Repos'. The rerun reads the record: it
/// updates the rule it created, with no lookup.
#[test]
fn an_azure_pipelines_run_records_the_pull_request_of_the_repositorys_host() {
    for (provider, repository, number, platform, url) in [
        (
            "GitHub",
            "o/r",
            "41",
            "github",
            "https://github.com/o/r/pull/41",
        ),
        (
            "TfsGit",
            "rules",
            "",
            "azure",
            "https://dev.azure.com/org/Detection/_git/rules/pullrequest/903",
        ),
    ] {
        let env = env_of(&[
            ("TF_BUILD", "True"),
            ("BUILD_REASON", "PullRequest"),
            ("BUILD_REPOSITORY_PROVIDER", provider),
            ("BUILD_REPOSITORY_NAME", repository),
            ("SYSTEM_COLLECTIONURI", "https://dev.azure.com/org/"),
            ("SYSTEM_TEAMPROJECT", "Detection"),
            ("SYSTEM_PULLREQUEST_PULLREQUESTID", "903"),
            ("SYSTEM_PULLREQUEST_PULLREQUESTNUMBER", number),
        ]);
        let ws = workspace("STAGING", None);
        let (registry, _) = fake(true, vec![ids(&[])]);
        let shard_before = shard(ws.path());
        deploy(ws.path(), "PREVIEW", &env, &registry);
        let record = inflight_record(ws.path()).unwrap();
        assert_eq!(
            record["platforms"]["sentinel_one"]["lab"], CREATED,
            "{provider}"
        );
        let changes = record["changes"]["sentinel_one"]["lab"].as_array().unwrap();
        assert_eq!(changes.len(), 1, "{provider}: {changes:?}");
        assert_eq!(changes[0]["platform"], platform, "{provider}");
        assert_eq!(
            changes[0]["number"],
            if platform == "github" { 41 } else { 903 },
            "{provider}"
        );
        assert_eq!(changes[0]["url"], url, "{provider}");
        assert_eq!(shard(ws.path()), shard_before, "{provider}");

        let (registry, seen) = fake(true, vec![ids(&[])]);
        deploy(ws.path(), "PREVIEW", &env, &registry);
        assert_eq!(seen.lookups.load(Ordering::SeqCst), 0, "{provider}");
        assert_eq!(
            applied(&seen),
            [(
                Target::Existing(CREATED.into()),
                (CREATED.to_owned(), Operation::Update, false)
            )],
            "{provider}"
        );
    }
}

/// A push run and a local run never write the record, even with an event
/// file: they write the shard as before.
#[test]
fn only_a_pull_request_run_writes_the_record() {
    for (place, extra) in [
        (
            "push",
            &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")][..],
        ),
        ("local", &[][..]),
    ] {
        let events = tempfile::tempdir().unwrap();
        let event = events.path().join("event.json");
        std::fs::write(
            &event,
            "{\"pull_request\": {\"number\": 41, \"html_url\": \"u\"}}",
        )
        .unwrap();
        let mut pairs = extra.to_vec();
        pairs.push(("GITHUB_EVENT_PATH", event.to_str().unwrap()));
        let ws = workspace("STAGING", None);
        let (registry, _) = fake(true, vec![ids(&[])]);
        deploy(ws.path(), "PREVIEW", &env_of(&pairs), &registry);
        assert_eq!(inflight_record(ws.path()), None, "{place}");
        assert!(shard(ws.path()).contains(CREATED), "{place}");
    }
}

/// Another rule's inflight id record binds an id on the tenant: no run
/// adopts it, whichever file binds it. Ids under a record's `displaced` or
/// `duplicates`, which the staging cleanup deletes, are never adopted, by
/// their own rule either; another tenant's are not excluded.
#[test]
fn an_id_another_rules_record_binds_or_a_record_retires_is_never_adopted() {
    for (place, env) in PLACES {
        let ws = workspace("STAGING", None);
        let dir = ws.path().join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&dir).unwrap();
        let change = "[{\"number\": 7, \"platform\": \"github\", \"recorded_at\": \
                      \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/7\", \
                      \"version\": 1}]";
        std::fs::write(
            dir.join(format!("{ELSEWHERE_UUID}.json")),
            format!(
                "{{\"changes\": {{\"sentinel_one\": {{\"lab\": {change}, \"other\": {change}}}}}, \
                 \"object_uuid\": \"{ELSEWHERE_UUID}\", \"platforms\": {{\"sentinel_one\": \
                 {{\"lab\": \"{OTHER}\", \"other\": \"{FOUND}\"}}}}, \"schema\": \
                 \"inflight.deployment::1.0\"}}\n"
            ),
        )
        .unwrap();
        std::fs::write(
            dir.join(format!("{UUID}.json")),
            format!(
                "{{\"changes\": {{}}, \"displaced\": {{\"sentinel_one\": {{\"lab\": \
                 [\"{GONE}\"]}}}}, \"object_uuid\": \"{UUID}\", \"platforms\": {{}}, \"schema\": \
                 \"inflight.deployment::1.0\"}}\n"
            ),
        )
        .unwrap();
        let (registry, seen) = fake(true, vec![ids(&[OTHER, GONE])]);
        let (sent, _, _) = deploy(ws.path(), "PREVIEW", &env_of(env), &registry);
        assert_eq!(
            *seen.marked.lock().unwrap(),
            [(
                Some(UUID.to_owned()),
                vec![OTHER.to_owned(), GONE.to_owned()]
            )],
            "{place}"
        );
        assert_eq!(text(row(&sent), "action"), Some("create"), "{place}");
        assert_eq!(row(&sent).get("adopted"), None, "{place}");
    }
}

/// An inflight id record that cannot be read may bind the rule found: the
/// lookup fails, as for an unreadable shard.
#[test]
fn an_unreadable_record_fails_the_lookup_rather_than_adopt() {
    let ws = workspace("STAGING", None);
    let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
    let dir = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(format!("{other}.json")), "{ not json").unwrap();
    let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
    let (sent, _, _) = deploy(ws.path(), "PREVIEW", &env_of(PLACES[0].1), &registry);
    assert_eq!(applied(&seen), []);
    let row = row(&sent);
    assert_eq!(text(row, "status"), Some("failed"), "{row:?}");
    let error = text(row, "error").unwrap();
    assert!(
        error.contains(&format!(
            "{other}.json that cannot be read as an inflight id record"
        )),
        "{error}"
    );
    assert!(!shard(ws.path()).contains(FOUND));
}

/// The inflight id record of the rule, binding `lab` to `id` for the pull
/// requests *numbers*.
fn record_held_by(ws: &Path, id: &str, numbers: &[u64]) -> std::path::PathBuf {
    let changes: Vec<String> = numbers
        .iter()
        .map(|number| {
            format!(
                "{{\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \
                 \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/{number}\", \
                 \"version\": 1}}"
            )
        })
        .collect();
    let path = write_record(ws, id, 1);
    let text = std::fs::read_to_string(&path).unwrap();
    let (head, tail) = text.split_once("\"lab\": [").unwrap();
    let (_, tail) = tail.split_once(']').unwrap();
    std::fs::write(
        &path,
        format!("{head}\"lab\": [{}]{tail}", changes.join(", ")),
    )
    .unwrap();
    path
}

/// deployment 1.20, on a tenant that accepts RELEASE in a pull request run:
/// a `DELETION` of the copy the inflight id record binds for this change
/// alone deletes it, and when the tenant answers that copy gone, the rule is
/// not then looked up by its marker (which could find the default branch's
/// rule): the delete is done, nothing else is sent, and the record forgets the
/// id. A binding another pull request lists too is not deleted at all: it is
/// skipped with `deployment_state_shard_kept` and stays in the record.
#[test]
fn a_pull_request_deletion_deletes_only_its_own_copy_and_never_looks_it_up_once_gone() {
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_41(events.path());

    let ws = workspace("REMOVED", None);
    target_branch_without_the_rule(ws.path());
    let record = record_held_by(ws.path(), GONE, &[41]);
    let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
    let (sent, _, log) = deploy(ws.path(), "RELEASE", &env, &registry);
    assert_eq!(seen.lookups.load(Ordering::SeqCst), 0, "{log}");
    assert_eq!(
        applied(&seen),
        [(
            Target::Existing(GONE.into()),
            (GONE.to_owned(), Operation::Delete, false)
        )],
        "{log}"
    );
    assert_eq!(sent.result.exit, ExitCode::Success, "{log}");
    assert!(!log.contains("deployment_state_shard_kept"), "{log}");
    let left = std::fs::read_to_string(&record).unwrap_or_default();
    assert!(!left.contains(GONE), "{left}");

    for numbers in [&[40][..], &[40, 41][..]] {
        let ws = workspace("REMOVED", None);
        let record = record_held_by(ws.path(), GONE, numbers);
        let (registry, seen) = fake(true, vec![ids(&[FOUND])]);
        let (sent, _, log) = deploy(ws.path(), "RELEASE", &env, &registry);
        assert_eq!(seen.calls.load(Ordering::SeqCst), 0, "{numbers:?}: {log}");
        let row = row(&sent);
        assert_eq!(text(row, "status"), Some("skipped"), "{numbers:?}");
        let reason = text(row, "reason").unwrap_or_default();
        assert!(
            reason.contains(GONE) && reason.contains("another pull or merge request"),
            "{numbers:?}: {reason}"
        );
        assert!(log.contains("deployment_state_shard_kept"), "{log}");
        assert_eq!(sent.result.exit, ExitCode::Success, "{log}");
        assert!(std::fs::read_to_string(&record).unwrap().contains(GONE));
    }
}
