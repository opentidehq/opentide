//! `opentide drift fix` through the CLI flow: the `deploy-bodies` workspace
//! cut to the two rules of Datadog that have bindings (`…0002`, deployed
//! disabled, and `…0003`, to delete, on two tenants), each read back through
//! a scripted auditor and sent through a scripted deployer. Held: the
//! resolution of each finding (direction, `--to`, `--only`, the policy seam),
//! that a dry run sends nothing, that a fix sends exactly the drifted objects
//! of the tenant through the deploy, and the exit code of each outcome.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/output_schema.rs"]
mod output_schema;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::Lines;
use opentide_cli::commands::drift::Args as DriftArgs;
use opentide_cli::commands::drift::{Expected, Finding};
use opentide_cli::commands::drift_fix::{
    Args, Context, Direction, NoPolicy, Policy, Resolved, To, outcome, resolve, run_with,
    run_with_fs,
};
use opentide_cli::commands::drift_fix_repository::{
    Sent as Falco, allow_list, apply_write_back, stage,
};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, DeployError, DeployOutcome,
    DeployRequest, Deployer, Held, Operation, Platform, TenantContext, deploying,
};
use opentide_connectors::drift::{Difference, Kind};
use opentide_connectors::{ConnectorError, Registry};

const DISABLED: &str = "00000000-0000-4000-8051-000000000002";
const REMOVED: &str = "00000000-0000-4000-8051-000000000003";

/// A Datadog whose reads are scripted by remote id and whose deploys are
/// recorded (tenant, rule id, operation), the `fail` tenant's refused.
/// What the deployer was asked: tenant, rule id, operation.
type Sent = Arc<Mutex<Vec<(String, String, Operation)>>>;

struct Scripted {
    sent: Sent,
    fail: Option<&'static str>,
    unreadable: bool,
    /// The query the disabled rule's tenant holds, which differs at
    /// `queries[0].query`, instead of the two fields of `changed`.
    query: Option<&'static str>,
    /// The lingering rule's tenant holds it with a difference: a tenant fix.
    c_drifts: bool,
    /// The disabled rule's tenant no longer holds it.
    gone: bool,
    /// Ctrl-C comes once the third read has been answered.
    interrupt: Option<Arc<std::sync::atomic::AtomicBool>>,
    answered: std::sync::atomic::AtomicUsize,
}

impl Scripted {
    fn new() -> (Self, Sent) {
        let sent = Arc::new(Mutex::new(Vec::new()));
        (
            Self {
                sent: Arc::clone(&sent),
                fail: None,
                unreadable: false,
                query: None,
                c_drifts: false,
                gone: false,
                interrupt: None,
                answered: std::sync::atomic::AtomicUsize::new(0),
            },
            sent,
        )
    }
}

fn changed(path: &str) -> Difference {
    Difference {
        path: path.into(),
        kind: Kind::Changed,
        expected: Some(Json::Bool(false)),
        observed: Some(Json::Bool(true)),
    }
}

impl Auditor for Scripted {
    fn audit<'a>(
        &'a self,
        _: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        if let Some(flag) = &self.interrupt
            && self
                .answered
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst)
                + 1
                >= 3
        {
            flag.store(true, std::sync::atomic::Ordering::SeqCst);
        }
        let audit = if self.unreadable {
            Err(AuditError::answered(403))
        } else {
            match request.rule_id.as_str() {
                "abc-123-eu" if self.gone => {
                    Ok(Audit::without_held(AuditState::Missing, Vec::new()))
                }
                // Disabled by hand on eu: two fields differ.
                "abc-123-eu" => match self.query {
                    Some(query) => Ok(Audit::without_held(
                        AuditState::Drifted,
                        vec![Difference {
                            path: "queries[0].query".into(),
                            kind: Kind::Changed,
                            expected: Some(Json::str("source:cloudtrail")),
                            observed: Some(Json::str(query)),
                        }],
                    )
                    .with_held(Json::object([(
                        "queries",
                        Json::Array(vec![Json::object([("query", Json::str(query))])]),
                    )]))),
                    None => Ok(Audit::without_held(
                        AuditState::Drifted,
                        vec![changed("isEnabled"), changed("message")],
                    )
                    .with_held(Json::object([
                        ("isEnabled", Json::Bool(true)),
                        ("message", Json::str("held message")),
                    ]))),
                },
                "abc-456-eu" if self.c_drifts => Ok(Audit::without_held(
                    AuditState::Drifted,
                    vec![changed("message")],
                )),
                "abc-456-eu" => Ok(Audit::without_held(AuditState::InSync, Vec::new())),
                // Still on us although its status deletes it.
                "abc-456-us" => Ok(Audit::without_held(AuditState::Lingering, Vec::new())),
                _ => Err(AuditError::answered(404)),
            }
        };
        Box::pin(async move { audit })
    }
}

impl Deployer for Scripted {
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        let tenant = cx.tenant.label.tenant.clone();
        self.sent.lock().unwrap().push((
            tenant.clone(),
            request.rule_id.clone(),
            request.operation,
        ));
        let refused = self.fail == Some(tenant.as_str());
        deploying(async move {
            if refused {
                Err(ConnectorError::refused(
                    "datadog",
                    &tenant,
                    None,
                    "PUT https://x failed with HTTP 400 BadRequest: no",
                    None,
                ))
            } else {
                Ok(DeployOutcome::new(None, request.operation))
            }
        })
    }
}

impl Platform for Scripted {
    fn id(&self) -> &'static str {
        "datadog"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

/// The value at a `/`-separated path of keys and list indexes; `null` when
/// there is none.
fn at<'a>(value: &'a Json, path: &str) -> &'a Json {
    static NULL: Json = Json::Null;
    path.split('/').fold(value, |value, step| {
        let next = match step.parse::<usize>() {
            Ok(index) => value.as_array().and_then(|items| items.get(index)),
            Err(_) => value.get(step),
        };
        next.unwrap_or(&NULL)
    })
}

fn registry(platform: Scripted) -> Registry {
    let mut registry = Registry::new();
    registry.register(Box::new(platform)).unwrap();
    registry
}

/// The `deploy-bodies` workspace without the rules that were never deployed.
fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let from =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-bodies");
    copy(&from, dir.path());
    for never_deployed in ["a-differs", "d-new-value", "e-then"] {
        std::fs::remove_file(
            dir.path()
                .join(format!("objects/rules/datadog-{never_deployed}.yaml")),
        )
        .unwrap();
    }
    dir
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn env() -> Env {
    Env::from_pairs([
        ("DATADOG_EU_API_KEY", "key-eu-secret-1"),
        ("DATADOG_EU_APP_KEY", "app-eu-secret-1"),
        ("DATADOG_US_API_KEY", "key-us-secret-1"),
        ("DATADOG_US_APP_KEY", "app-us-secret-1"),
    ])
}

fn fix(
    ws: &Path,
    args: &Args,
    registry: &Registry,
    policy: &dyn Policy,
) -> opentide_cli::commands::Report {
    fix_with(ws, args, registry, Some(policy))
}

/// [`fix`] with the policy of the workspace's `drift.toml` (`None`).
fn fix_with(
    ws: &Path,
    args: &Args,
    registry: &Registry,
    policy: Option<&dyn Policy>,
) -> opentide_cli::commands::Report {
    let env = env();
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    let lines = Lines {
        sink: Arc::new(Mutex::new(std::io::sink())),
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
    output_schema::checked(run_with(
        args,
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
        policy,
    ))
}

/// [`fix`] with Ctrl-C pressed once the scripted tenant has answered its reads.
fn fix_interrupted(
    ws: &Path,
    args: &Args,
    mut platform: Scripted,
) -> opentide_cli::commands::Report {
    let flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    platform.interrupt = Some(Arc::clone(&flag));
    let env = env();
    let pressed = || flag.load(std::sync::atomic::Ordering::SeqCst);
    let repo = ws.to_string_lossy().into_owned();
    let lines = Lines {
        sink: Arc::new(Mutex::new(std::io::sink())),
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
    output_schema::checked(run_with(
        args,
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &pressed,
            now: jiff::Timestamp::from_second(0).unwrap(),
            lines,
            debug: false,
        },
        &registry(platform),
        Some(&NoPolicy),
    ))
}

fn args(to: Option<To>) -> Args {
    Args {
        to,
        ..Args::default()
    }
}

fn to_tenant() -> Option<To> {
    Some(To::Direction(Direction::Tenant))
}

fn to_repository() -> Option<To> {
    Some(To::Direction(Direction::Repository))
}

/// (tenant, uuid, direction, action, result) of each fix.
fn fixes(report: &opentide_cli::commands::Report) -> Vec<[String; 5]> {
    report.outcome.data["fixes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let text = |key: &str| {
                row.get(key)
                    .and_then(Json::as_str)
                    .unwrap_or("-")
                    .to_owned()
            };
            [
                text("tenant"),
                text("uuid"),
                text("direction"),
                text("action"),
                text("result"),
            ]
        })
        .collect()
}

fn code(report: &opentide_cli::commands::Report) -> Option<&str> {
    report
        .outcome
        .failure
        .as_ref()
        .map(|failure| failure.code.as_str())
}

fn row(tenant: &str, uuid: &str, direction: &str, action: &str, result: &str) -> [String; 5] {
    [tenant, uuid, direction, action, result].map(str::to_owned)
}

#[test]
fn a_dry_run_toward_the_tenant_plans_each_drifted_object_and_sends_nothing() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let report = fix(
        ws.path(),
        &args(to_tenant()),
        &registry(platform),
        &NoPolicy,
    );
    assert_eq!(report.outcome.status, Status::Other("planned".into()));
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert!(report.outcome.failure.is_none());
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "tenant", "deploy", "planned"),
            row("us", REMOVED, "tenant", "delete", "planned"),
        ]
    );
    // The plural of `fix` is `fixes`.
    assert_eq!(
        report.outcome.message,
        "2 fixes planned; nothing was written (pass --yes to apply)"
    );
    assert!(sent.lock().unwrap().is_empty(), "a dry run sends nothing");
    // The comparison's own document is there, with the direction of each
    // difference.
    assert_eq!(
        at(
            &report.outcome.data["findings"],
            "0/differences/1/direction"
        ),
        &Json::str("tenant")
    );
}

#[test]
fn yes_sends_exactly_the_drifted_objects_of_each_tenant_through_the_deploy() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let mut yes = args(to_tenant());
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    assert_eq!(
        report.outcome.status,
        Status::Passed,
        "{:?}",
        report.outcome
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    // The rule in sync on eu and the one never bound on us are not sent.
    let mut sent = sent.lock().unwrap().clone();
    sent.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(
        sent.iter()
            .map(|(tenant, _, operation)| (tenant.as_str(), *operation))
            .collect::<Vec<_>>(),
        vec![("eu", Operation::Disable), ("us", Operation::Delete)]
    );
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "tenant", "deploy", "applied"),
            row("us", REMOVED, "tenant", "delete", "applied"),
        ]
    );
    assert_eq!(
        report.outcome.message,
        "2 fixes applied, 0 findings left out"
    );
    // A tenant fix carries the deploy's own rows.
    let deploy = at(&report.outcome.data["fixes"], "0/deploy/0");
    assert_eq!(at(deploy, "status"), &Json::str("deployed"));
    assert_eq!(at(deploy, "id"), &Json::str(DISABLED));
    assert_eq!(at(deploy, "tenant"), &Json::str("eu"));
}

#[test]
fn a_failed_deploy_fails_the_run_and_leaves_the_tenants_after_it_alone() {
    let ws = workspace();
    let (mut platform, sent) = Scripted::new();
    platform.fail = Some("eu");
    let mut yes = args(to_tenant());
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    assert_eq!(report.outcome.status, Status::Failed);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), Some("drift_fix_failed"));
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "tenant", "deploy", "failed"),
            row("us", REMOVED, "tenant", "delete", "not_attempted"),
        ]
    );
    let rows = &report.outcome.data["fixes"];
    // A deploy that never started is not a failure: it says why.
    assert_eq!(
        at(rows, "1/reason"),
        &Json::str("not attempted after a failure")
    );
    assert_eq!(
        at(rows, "1/reason_code"),
        &Json::str("stopped_after_failure")
    );
    assert!(
        at(rows, "0/reason").as_str().unwrap().contains("HTTP 400"),
        "{rows:?}"
    );
    // Only eu was tried.
    assert_eq!(sent.lock().unwrap().len(), 1);
}

#[test]
fn without_a_direction_nothing_is_fixed_and_every_finding_is_unresolved() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let mut yes = args(None);
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    assert_eq!(report.outcome.status, Status::Issues);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), Some("drift_unresolved"));
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "-", "report", "no_direction"),
            row("us", REMOVED, "-", "report", "no_direction"),
        ]
    );
    assert!(sent.lock().unwrap().is_empty());
}

#[test]
fn to_report_lists_without_fixing_and_does_not_exit_one() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let mut yes = args(Some(To::Report));
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    assert_eq!(report.outcome.status, Status::Passed);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "-", "report", "reported"),
            row("us", REMOVED, "-", "report", "reported"),
        ]
    );
    assert!(sent.lock().unwrap().is_empty());
}

#[test]
fn an_unreadable_object_makes_the_run_incomplete_before_anything_unresolved() {
    let ws = workspace();
    let (mut platform, sent) = Scripted::new();
    platform.unreadable = true;
    let mut yes = args(None);
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    assert_eq!(code(&report), Some("drift_incomplete"));
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert!(fixes(&report).is_empty(), "nothing read, nothing resolved");
    assert!(sent.lock().unwrap().is_empty());
    // `--to report` never passes an incomplete run either.
    let (mut platform, _) = Scripted::new();
    platform.unreadable = true;
    let report = fix(
        ws.path(),
        &args(Some(To::Report)),
        &registry(platform),
        &NoPolicy,
    );
    assert_eq!(code(&report), Some("drift_incomplete"));
}

#[test]
fn a_run_that_compares_nothing_is_skipped() {
    let ws = workspace();
    let report = fix(ws.path(), &args(to_tenant()), &Registry::new(), &NoPolicy);
    assert_eq!(report.outcome.status, Status::Skipped);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
}

/// The workspace with Datadog's one tenant `eu` (a block that serves one
/// tenant is written whole) and a message the disabled rule's block sets.
fn single_tenant_workspace() -> tempfile::TempDir {
    let dir = workspace();
    let path = dir
        .path()
        .join(".opentide/configurations/platforms/datadog.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    let eu = text.split("[[tenants]]\nname = \"us\"").next().unwrap();
    std::fs::write(&path, eu).unwrap();
    // A message the block sets: without one Datadog derives it from the
    // query, so editing the query would change it too.
    let rule = dir.path().join(DISABLED_FILE);
    let text = std::fs::read_to_string(&rule).unwrap();
    std::fs::write(
        &rule,
        text.replace(
            "    status: DISABLED\n",
            "    status: DISABLED\n    message: A fixed message\n",
        ),
    )
    .unwrap();
    dir
}

const DISABLED_FILE: &str = "objects/rules/datadog-b-disabled.yaml";

#[test]
fn a_field_the_repository_cannot_hold_is_not_expressible_with_its_code_and_names_every_field() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let mut yes = args(to_repository());
    yes.compare.tenants = vec!["eu".into()];
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    // Both differences are the tenant's own state and the message the
    // repository does not hold: neither is written, and the run is unresolved.
    assert_eq!(report.outcome.status, Status::Issues);
    assert_eq!(code(&report), Some("drift_unresolved"));
    let row = at(&report.outcome.data["fixes"], "0");
    assert_eq!(at(row, "direction"), &Json::str("repository"));
    assert_eq!(at(row, "action"), &Json::str("write_back"));
    assert_eq!(at(row, "result"), &Json::str("not_expressible"));
    assert_eq!(at(row, "reason_code"), &Json::str("enabled_state"));
    let reason = at(row, "reason").as_str().unwrap();
    // `message` is at a path Datadog's profile marks secret: counted, never
    // named, and nothing of the tenant's text is echoed.
    assert!(reason.contains("`isEnabled`"), "{reason}");
    assert!(
        !reason.contains("`message`") && !reason.contains("held message"),
        "{reason}"
    );
    assert!(
        reason.contains("1 field at a path that holds a secret"),
        "{reason}"
    );
    assert_eq!(at(row, "files"), &Json::Array(Vec::new()));
    assert!(sent.lock().unwrap().is_empty());
}

#[test]
fn a_dry_run_plans_the_write_back_and_writes_nothing_and_yes_writes_it_first() {
    let ws = single_tenant_workspace();
    let file = ws.path().join(DISABLED_FILE);
    let before = std::fs::read_to_string(&file).unwrap();
    let (mut platform, sent) = Scripted::new();
    platform.query = Some("source:cloudtrail @evt.name:Other");
    let mut dry = args(to_repository());
    dry.compare.tenants = vec!["eu".into()];
    let report = fix(ws.path(), &dry, &registry(platform), &NoPolicy);
    assert_eq!(
        report.outcome.status,
        Status::Other("planned".into()),
        "{:?}",
        report.outcome.failure
    );
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "repository", "write_back", "planned")]
    );
    let files = at(&report.outcome.data["fixes"], "0/files");
    assert_eq!(at(files, "0/path"), &Json::str(DISABLED_FILE));
    assert!(
        at(files, "0/paths")
            .as_array()
            .unwrap()
            .contains(&Json::str("configurations.datadog.queries[0].query"))
    );
    assert_eq!(
        std::fs::read_to_string(&file).unwrap(),
        before,
        "a dry run writes nothing"
    );
    // --yes writes the file, and bumps the object.
    let (mut platform, sent_yes) = Scripted::new();
    platform.query = Some("source:cloudtrail @evt.name:Other");
    let mut yes = dry.clone();
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    assert_eq!(
        report.outcome.status,
        Status::Passed,
        "{:?}",
        report.outcome.failure
    );
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "repository", "write_back", "applied")]
    );
    assert_eq!(report.outcome.message, "1 fix applied, 0 findings left out");
    let after = std::fs::read_to_string(&file).unwrap();
    assert!(
        after.contains("query: source:cloudtrail @evt.name:Other"),
        "{after}"
    );
    assert!(
        after.contains("version: 2") && after.contains("modified: 1970-01-01"),
        "{after}"
    );
    assert!(sent.lock().unwrap().is_empty() && sent_yes.lock().unwrap().is_empty());
}

/// A policy that sends the query to the repository and everything else
/// (a finding with no difference named) to the tenant.
struct QueryHome;

impl Policy for QueryHome {
    fn direction(&self, _: &str, _: &str, _: &str, path: Option<&str>) -> Option<Direction> {
        match path {
            Some("queries[0].query") => Some(Direction::Repository),
            _ => Some(Direction::Tenant),
        }
    }
}

#[test]
fn a_write_back_the_gate_refuses_is_drift_fix_invalid_and_no_deploy_starts() {
    let ws = single_tenant_workspace();
    let file = ws.path().join(DISABLED_FILE);
    let before = std::fs::read_to_string(&file).unwrap();
    for yes in [false, true] {
        let (mut platform, sent) = Scripted::new();
        // A query the engine's parser refuses: the text round-trips, and
        // `opentide validate` fails on it.
        platform.query = Some("source:cloudtrail @a:(( OR");
        // A second drifted object resolves to the tenant: its deploy is held.
        platform.c_drifts = true;
        let mut run = args(None);
        run.compare.tenants = vec!["eu".into()];
        run.yes = yes;
        let report = fix(ws.path(), &run, &registry(platform), &QueryHome);
        assert_eq!(
            code(&report),
            Some("drift_fix_invalid"),
            "yes={yes}: {:?}",
            report.outcome.failure
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(report.outcome.status, Status::Failed);
        // The write-back the gate refused is `not_attempted`, as is the tenant
        // fix that follows it; the run's code stays `drift_fix_invalid`.
        let rows = report.outcome.data["fixes"].as_array().unwrap();
        let write = rows
            .iter()
            .find(|row| at(row, "action") == &Json::str("write_back"))
            .unwrap();
        assert_eq!(at(write, "result"), &Json::str("not_attempted"));
        assert_eq!(at(write, "reason_code"), &Json::str("write_back_invalid"));
        let why = at(write, "reason").as_str().unwrap();
        assert!(why.contains("would fail `opentide validate`"), "{why}");
        // What it would have written is still listed.
        assert_eq!(at(write, "files/0/path"), &Json::str(DISABLED_FILE));
        let message = &report.outcome.failure.as_ref().unwrap().message;
        assert!(message.contains("It breaks validation"), "{message}");
        assert!(
            message.contains("Datadog disabled on one tenant"),
            "{message}"
        );
        let deploys: Vec<&Json> = rows
            .iter()
            .filter(|row| at(row, "action") != &Json::str("write_back"))
            .collect();
        assert!(!deploys.is_empty(), "a deploy is held back: {rows:?}");
        for deploy in deploys {
            assert_eq!(
                at(deploy, "result"),
                &Json::str("not_attempted"),
                "{deploy:?}"
            );
            assert_eq!(at(deploy, "reason_code"), &Json::str("write_back_invalid"));
        }
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            before,
            "nothing is written"
        );
        assert!(sent.lock().unwrap().is_empty(), "no deploy started");
    }
}

/// A row the gate's refusal leaves alone is one it would not have written.
#[test]
fn a_finding_that_writes_nothing_keeps_its_result_when_the_gate_refuses_the_rest() {
    let ws = single_tenant_workspace();
    let (mut platform, _) = Scripted::new();
    platform.query = Some("source:cloudtrail @a:(( OR");
    // The other rule's tenant differs only at a field its block does not set.
    platform.c_drifts = true;
    let mut run = args(to_repository());
    run.compare.tenants = vec!["eu".into()];
    let report = fix(ws.path(), &run, &registry(platform), &NoPolicy);
    assert_eq!(code(&report), Some("drift_fix_invalid"));
    let results: Vec<(&str, &str)> = report.outcome.data["fixes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            (
                at(row, "uuid").as_str().unwrap(),
                at(row, "result").as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        results,
        [(DISABLED, "not_attempted"), (REMOVED, "not_expressible")]
    );
}

#[test]
fn with_delete_a_rule_the_tenant_no_longer_holds_loses_its_platform_block() {
    let ws = single_tenant_workspace();
    let file = ws.path().join(DISABLED_FILE);
    // A second platform block: the rule keeps a configuration without this one.
    let other = "  sentinel:\n    enabled: true\n    status: PRODUCTION\n    query: SecurityEvent\n    \
                 scheduling:\n      frequency: PT1H\n      lookback: PT2H\n    alert:\n      \
                 title: Kept\n    grouping:\n      event: SingleAlert\n      alert:\n        \
                 enabled: false\n";
    let before = std::fs::read_to_string(&file).unwrap() + other;
    std::fs::write(&file, &before).unwrap();
    let (mut platform, sent) = Scripted::new();
    platform.gone = true;
    let mut yes = args(to_repository());
    yes.compare.tenants = vec!["eu".into()];
    yes.delete = true;
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "repository", "write_back", "applied")],
        "{:?}",
        report.outcome.failure
    );
    let (kept, _) = before.split_once("  datadog:\n").unwrap();
    let expected = format!("{kept}{other}")
        .replace("  version: 1\n", "  version: 2\n")
        .replace("modified: 2026-01-02", "modified: 1970-01-01");
    assert_eq!(std::fs::read_to_string(&file).unwrap(), expected);
    assert!(sent.lock().unwrap().is_empty());
}

/// A policy of fixed answers, by path.
struct ByPath(Vec<(&'static str, Option<Direction>)>);

impl Policy for ByPath {
    fn direction(
        &self,
        kind: &str,
        platform: &str,
        tenant: &str,
        path: Option<&str>,
    ) -> Option<Direction> {
        assert_eq!((kind, platform), ("rule", "datadog"));
        let _ = tenant;
        self.0
            .iter()
            .find(|(wanted, _)| Some(*wanted) == path)
            .and_then(|(_, direction)| *direction)
    }
}

#[test]
fn differences_that_resolve_to_both_directions_are_a_conflict_and_nothing_is_fixed() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let policy = ByPath(vec![
        ("isEnabled", Some(Direction::Tenant)),
        ("message", Some(Direction::Repository)),
    ]);
    let mut yes = args(None);
    yes.yes = true;
    yes.compare.tenants = vec!["eu".into()];
    let report = fix(ws.path(), &yes, &registry(platform), &policy);
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "-", "report", "conflict")]
    );
    assert_eq!(code(&report), Some("drift_unresolved"));
    assert!(sent.lock().unwrap().is_empty());
    // The difference's own direction is still shown.
    let differences = at(&report.outcome.data["findings"], "0/differences");
    assert_eq!(at(differences, "0/direction"), &Json::str("tenant"));
    assert_eq!(at(differences, "1/direction"), &Json::str("repository"));
}

#[test]
fn a_difference_the_policy_reports_is_ignored_when_the_others_agree() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let policy = ByPath(vec![
        ("isEnabled", Some(Direction::Tenant)),
        ("message", None),
    ]);
    let mut yes = args(None);
    yes.yes = true;
    yes.compare.tenants = vec!["eu".into()];
    let report = fix(ws.path(), &yes, &registry(platform), &policy);
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "tenant", "deploy", "applied")]
    );
    assert_eq!(sent.lock().unwrap().len(), 1);
    assert_eq!(
        at(
            &report.outcome.data["findings"],
            "0/differences/1/direction"
        ),
        &Json::Null
    );
}

#[test]
fn to_wins_over_the_policy() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let policy = ByPath(vec![
        ("isEnabled", Some(Direction::Repository)),
        ("message", Some(Direction::Repository)),
    ]);
    let mut yes = args(to_tenant());
    yes.yes = true;
    yes.compare.tenants = vec!["eu".into()];
    let report = fix(ws.path(), &yes, &registry(platform), &policy);
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "tenant", "deploy", "applied")]
    );
    assert_eq!(sent.lock().unwrap().len(), 1);
}

#[test]
fn only_leaves_the_other_direction_out_without_making_the_run_unresolved() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    // eu's rule resolves to the repository, us's to the tenant.
    struct ByTenant;
    impl Policy for ByTenant {
        fn direction(&self, _: &str, _: &str, tenant: &str, _: Option<&str>) -> Option<Direction> {
            Some(if tenant == "eu" {
                Direction::Repository
            } else {
                Direction::Tenant
            })
        }
    }
    let mut yes = args(None);
    yes.only = Some(Direction::Tenant);
    yes.yes = true;
    let report = fix(ws.path(), &yes, &registry(platform), &ByTenant);
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "repository", "write_back", "excluded"),
            row("us", REMOVED, "tenant", "delete", "applied"),
        ]
    );
    assert_eq!(report.outcome.status, Status::Passed);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(sent.lock().unwrap().len(), 1);
    // Excluded, the write-back that does not exist yet does not refuse --yes.
}

#[test]
fn the_markdown_report_says_what_was_written() {
    let ws = workspace();
    let (platform, _) = Scripted::new();
    let mut dry = args(to_tenant());
    dry.compare.format = Some("markdown".into());
    dry.compare.output = Some("fix.md".into());
    let report = fix(ws.path(), &dry, &registry(platform), &NoPolicy);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    let text = std::fs::read_to_string(ws.path().join("fix.md")).unwrap();
    assert!(text.starts_with("<!-- opentide-drift -->\n"), "{text}");
    assert!(text.contains("## Fixes"), "{text}");
    assert!(
        text.contains("| datadog/eu | tenant | deploy | planned |"),
        "{text}"
    );
    assert!(text.contains("A dry run: nothing was written"), "{text}");
    assert!(
        text.find("## Fixes").unwrap() < text.find("A dry run: nothing was written").unwrap(),
        "the footer is last: {text}"
    );
    let _ = DriftArgs::default();
}

#[test]
fn a_markdown_report_of_an_applied_run_counts_what_was_deployed() {
    let ws = workspace();
    let (platform, _) = Scripted::new();
    let mut yes = args(to_tenant());
    yes.yes = true;
    yes.compare.format = Some("markdown".into());
    let report = fix(ws.path(), &yes, &registry(platform), &NoPolicy);
    // Without `--output` the report is the whole of stdout.
    let text = report.whole_stdout.expect("a report on stdout");
    assert_eq!(
        text.lines().find(|line| line.contains("Generated by")),
        Some("_Generated by `opentide drift fix` 9.9.9. 2 objects deployed to tenants._"),
        "{text}"
    );
    assert!(!text.contains("A dry run"), "{text}");
}

#[test]
fn a_json_report_is_the_runs_own_document() {
    let ws = workspace();
    let (platform, _) = Scripted::new();
    let mut dry = args(to_tenant());
    dry.compare.format = Some("json".into());
    let report = fix(ws.path(), &dry, &registry(platform), &NoPolicy);
    let text = report.whole_stdout.expect("a report on stdout");
    assert_eq!(
        Json::parse(&text).unwrap(),
        Json::Object(report.outcome.data.clone())
    );
    assert!(report.body.is_empty());
}

#[test]
fn a_report_that_cannot_be_written_is_a_usage_error() {
    let ws = workspace();
    let (platform, _) = Scripted::new();
    let mut dry = args(to_tenant());
    dry.compare.format = Some("json".into());
    // A directory is where the file would go.
    dry.compare.output = Some("objects".into());
    let report = fix(ws.path(), &dry, &registry(platform), &NoPolicy);
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(code(&report), Some("output_not_written"));
    assert!(
        report
            .outcome
            .message
            .starts_with("objects could not be written: "),
        "{}",
        report.outcome.message
    );
}

// ---- the policy of the workspace's drift.toml

/// Writes the workspace's `drift.toml`.
fn policy_file(ws: &Path, text: &str) {
    let folder = ws.join(".opentide/configurations");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("drift.toml"), text).unwrap();
}

#[test]
fn drift_fix_resolves_each_finding_as_the_workspaces_policy_says() {
    let ws = workspace();
    policy_file(
        ws.path(),
        "[[policy]]\nkind = \"rule\"\nplatform = \"datadog\"\ntenant = \"eu\"\n\
         direction = \"tenant\"\n[[policy]]\nkind = \"rule\"\nplatform = \"datadog\"\n\
         tenant = \"us\"\ndirection = \"repository\"\n",
    );
    let (platform, sent) = Scripted::new();
    let report = fix_with(ws.path(), &args(None), &registry(platform), None);
    // eu toward the tenant, us toward the repository: no `--to`.
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "tenant", "deploy", "planned"),
            // A lingering object is only reported toward the repository.
            row("us", REMOVED, "repository", "report", "reported"),
        ]
    );
    assert!(sent.lock().unwrap().is_empty());
    // And the file is absent: every finding has no direction, as it was.
    let bare = workspace();
    let (platform, _) = Scripted::new();
    let report = fix_with(bare.path(), &args(None), &registry(platform), None);
    assert!(
        fixes(&report)
            .iter()
            .all(|fix| fix[2] == "-" && fix[4] == "no_direction")
    );
}

#[test]
fn a_field_rule_of_the_policy_gives_a_difference_its_own_direction() {
    let ws = workspace();
    policy_file(
        ws.path(),
        "default = \"tenant\"\n[[policy]]\nkind = \"rule\"\nfields = [\"message\"]\n\
         direction = \"repository\"\n",
    );
    let (platform, _) = Scripted::new();
    let mut only_eu = args(None);
    only_eu.compare.tenants = vec!["eu".into()];
    let report = fix_with(ws.path(), &only_eu, &registry(platform), None);
    let differences = at(&report.outcome.data["findings"], "0/differences");
    assert_eq!(at(differences, "0/direction"), &Json::str("tenant"));
    assert_eq!(at(differences, "1/direction"), &Json::str("repository"));
    // Both directions on one object: nothing is fixed.
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "-", "report", "conflict")]
    );
}

#[test]
fn to_still_wins_over_the_workspaces_policy() {
    let ws = workspace();
    policy_file(ws.path(), "default = \"repository\"\n");
    let (platform, _) = Scripted::new();
    let report = fix_with(ws.path(), &args(to_tenant()), &registry(platform), None);
    assert!(fixes(&report).iter().all(|fix| fix[2] == "tenant"));
}

#[test]
fn the_default_of_the_policy_reaches_every_finding_no_rule_matches() {
    let ws = workspace();
    policy_file(ws.path(), "default = \"tenant\"\n");
    let (platform, _) = Scripted::new();
    let report = fix_with(ws.path(), &args(None), &registry(platform), None);
    // Rules take the default.
    assert!(fixes(&report).iter().all(|fix| fix[2] == "tenant"));
}

#[test]
fn drift_reports_each_difference_under_the_policy() {
    use opentide_cli::commands::drift;
    let ws = workspace();
    policy_file(
        ws.path(),
        "[[policy]]\nkind = \"rule\"\nfields = [\"message\"]\ndirection = \"repository\"\n\
         [[policy]]\nkind = \"rule\"\nfields = [\"isEnabled\"]\ndirection = \"tenant\"\n",
    );
    let env = env();
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let (platform, _) = Scripted::new();
    let compare = drift::Args {
        tenants: vec!["eu".into()],
        ..drift::Args::default()
    };
    let report = drift::run_with(
        &compare,
        &drift::Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &registry(platform),
    );
    let differences = at(&report.outcome.data["findings"], "0/differences");
    assert_eq!(at(differences, "0/direction"), &Json::str("tenant"));
    assert_eq!(at(differences, "1/direction"), &Json::str("repository"));
}

#[test]
fn only_with_to_report_is_a_usage_error() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let mut with_only = args(Some(To::Report));
    with_only.only = Some(Direction::Tenant);
    let report = fix(ws.path(), &with_only, &registry(platform), &NoPolicy);
    assert_eq!(code(&report), Some("usage_error"));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert!(sent.lock().unwrap().is_empty());
    // `--only` with a direction is fine.
    let (platform, _) = Scripted::new();
    let mut fine = args(to_tenant());
    fine.only = Some(Direction::Tenant);
    let report = fix(ws.path(), &fine, &registry(platform), &NoPolicy);
    assert_eq!(code(&report), None);
}

#[test]
fn an_invalid_policy_stops_a_run_with_to_as_well() {
    let ws = workspace();
    policy_file(ws.path(), "mode = 1\n");
    for to in [to_tenant(), to_repository(), Some(To::Report), None] {
        let (platform, sent) = Scripted::new();
        let report = fix_with(ws.path(), &args(to), &registry(platform), None);
        assert_eq!(code(&report), Some("drift_policy_invalid"), "{to:?}");
        assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{to:?}");
        // Nothing was read or sent for it.
        assert!(sent.lock().unwrap().is_empty(), "{to:?}");
    }
}

/// A rule of the `datadog` platform on `eu`, as drift reports it.
fn eu_finding(
    uuid: &str,
    state: &'static str,
    differences: Vec<Difference>,
    held: Option<Json>,
) -> Finding {
    tenant_finding("eu", uuid, state, differences, held)
}

fn tenant_finding(
    tenant: &str,
    uuid: &str,
    state: &'static str,
    differences: Vec<Difference>,
    held: Option<Json>,
) -> Finding {
    Finding {
        expected: Expected {
            platform: "datadog".into(),
            tenant: tenant.into(),
            uuid: uuid.into(),
            name: "r".into(),
            status: String::new(),
            action: "update".into(),
            body: Json::Null,
            compiled: None,
            kind: "rule",
            key: None,
            policies: None,
        },
        remote_id: Some("abc".into()),
        state,
        differences,
        reason: None,
        info: Vec::new(),
        inflight: None,
        held: held.map(Held::new),
        compiled_exclusions: false,
    }
}

#[test]
fn a_write_back_that_fails_to_land_is_failed_and_holds_every_deploy_back() {
    let ws = single_tenant_workspace();
    let file = ws.path().join(DISABLED_FILE);
    let query = "source:cloudtrail @evt.name:Other";
    let findings = vec![
        eu_finding(
            DISABLED,
            "drifted",
            vec![Difference {
                path: "queries[0].query".into(),
                kind: Kind::Changed,
                expected: None,
                observed: None,
            }],
            Some(Json::object([(
                "queries",
                Json::Array(vec![Json::object([("query", Json::str(query))])]),
            )])),
        ),
        eu_finding(REMOVED, "lingering", Vec::new(), None),
    ];
    let mut run = args(None);
    run.yes = true;
    let mut fixes = resolve(&findings, &run, &QueryHome);
    let env = env();
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let cx = Context {
        repo: Some(&repo),
        env: &env,
        cwd: ws.path(),
        proxy: None,
        version: "9.9.9",
        interrupted: &never,
        now: jiff::Timestamp::from_second(0).unwrap(),
        lines: Lines {
            sink: Arc::new(Mutex::new(std::io::sink())),
            console: Console {
                colour: Colour::None,
                width: None,
            },
            silent: true,
            quiet: true,
            progress: false,
            terminal: false,
            live: None,
        },
        debug: false,
    };
    let mut staged = stage(&run, &cx, &QueryHome, &findings, &mut fixes).unwrap();
    assert!(staged.invalid.is_none());
    // Someone edits the rule between the plan and the write.
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, format!("{text}# edited meanwhile\n")).unwrap();
    apply_write_back(&mut staged, &mut fixes, &opentide_workspace::OsFs);
    allow_list(&run, &findings, &mut fixes, &staged, &Falco::default());
    let write = &fixes[0];
    assert_eq!(write.result, Resolved::Failed);
    assert_eq!(write.reason_code.as_deref(), Some("workspace_changed"));
    assert!(write.files.is_empty(), "only what was written is listed");
    // The deploy of the other finding does not start, and is not `failed`.
    assert_eq!(fixes[1].result, Resolved::NotAttempted);
    assert_eq!(fixes[1].reason_code.as_deref(), Some("write_back_failed"));
    // The run's code is the write-back's own.
    let (_, _, failure, _) = outcome(&run, &findings, &fixes, staged.invalid.as_deref());
    assert_eq!(failure.unwrap().code, "drift_fix_failed");
    assert!(
        std::fs::read_to_string(&file)
            .unwrap()
            .ends_with("# edited meanwhile\n")
    );
}

#[test]
fn a_partly_expressible_finding_the_gate_refuses_is_not_attempted_and_names_what_was_refused() {
    let ws = single_tenant_workspace();
    let diff = |path: &str| Difference {
        path: path.into(),
        kind: Kind::Changed,
        expected: None,
        observed: None,
    };
    let findings = vec![eu_finding(
        DISABLED,
        "drifted",
        vec![diff("queries[0].query"), diff("isEnabled")],
        Some(Json::object([
            (
                "queries",
                Json::Array(vec![Json::object([(
                    "query",
                    Json::str("source:cloudtrail @a:(( OR"),
                )])]),
            ),
            ("isEnabled", Json::Bool(true)),
        ])),
    )];
    let run = args(to_repository());
    let mut fixes = resolve(&findings, &run, &NoPolicy);
    let env = env();
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let cx = Context {
        repo: Some(&repo),
        env: &env,
        cwd: ws.path(),
        proxy: None,
        version: "9.9.9",
        interrupted: &never,
        now: jiff::Timestamp::from_second(0).unwrap(),
        lines: Lines {
            sink: Arc::new(Mutex::new(std::io::sink())),
            console: Console {
                colour: Colour::None,
                width: None,
            },
            silent: true,
            quiet: true,
            progress: false,
            terminal: false,
            live: None,
        },
        debug: false,
    };
    let staged = stage(&run, &cx, &NoPolicy, &findings, &mut fixes).unwrap();
    assert!(staged.invalid.is_some());
    let fix = &fixes[0];
    // `not_attempted` wins over `not_expressible`; the refused field is still
    // named, and the files it would have written are listed.
    assert_eq!(fix.result, Resolved::NotAttempted);
    assert_eq!(fix.reason_code.as_deref(), Some("write_back_invalid"));
    assert!(fix.reason.as_deref().unwrap().contains("`isEnabled`"));
    assert_eq!(fix.files[0].path, DISABLED_FILE);
}

#[test]
fn ctrl_c_before_a_deploy_starts_is_not_attempted_and_the_run_is_unresolved_not_failed() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let mut yes = args(to_tenant());
    yes.yes = true;
    let report = fix_interrupted(ws.path(), &yes, platform);
    let rows = &report.outcome.data["fixes"];
    for index in ["0", "1"] {
        assert_eq!(
            at(rows, &format!("{index}/result")),
            &Json::str("not_attempted")
        );
        assert_eq!(
            at(rows, &format!("{index}/reason_code")),
            &Json::str("interrupted")
        );
    }
    assert_eq!(code(&report), Some("drift_unresolved"));
    assert!(sent.lock().unwrap().is_empty());
}

/// The disk, except that a write fails: a write-back that does not land.
struct FailingDisk;

impl opentide_workspace::FileSystem for FailingDisk {
    fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
        opentide_workspace::OsFs.read(path)
    }
    fn kind(&self, path: &Path) -> std::io::Result<opentide_workspace::fs::EntryKind> {
        opentide_workspace::OsFs.kind(path)
    }
    fn read_dir(&self, path: &Path) -> std::io::Result<Vec<opentide_workspace::fs::DirEntry>> {
        opentide_workspace::OsFs.read_dir(path)
    }
    fn resolve(&self, path: &Path) -> std::path::PathBuf {
        opentide_workspace::OsFs.resolve(path)
    }
}

impl opentide_workspace::WriteFs for FailingDisk {
    fn replace(&self, _: &Path, _: &[u8], _: &[u8]) -> Result<(), opentide_workspace::WriteError> {
        Err(opentide_workspace::WriteError::Io(std::io::Error::other(
            "disk full",
        )))
    }
    fn rename_file(&self, from: &Path, to: &Path) -> std::io::Result<()> {
        opentide_workspace::OsFs.rename_file(from, to)
    }
    fn same_file(&self, a: &Path, b: &Path) -> bool {
        opentide_workspace::OsFs.same_file(a, b)
    }
    fn write_durable(&self, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        opentide_workspace::OsFs.write_durable(path, bytes)
    }
    fn remove_durable(&self, path: &Path) -> std::io::Result<()> {
        opentide_workspace::OsFs.remove_durable(path)
    }
}

/// `run_with_fs` over the single-tenant workspace: the disabled rule's query
/// goes to the repository, and the lingering rule's tenant fix deploys.
fn mixed_run(
    ws: &Path,
    platform: Scripted,
    fs: &dyn opentide_workspace::WriteFs,
) -> opentide_cli::commands::Report {
    let env = env();
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    let mut yes = args(None);
    yes.yes = true;
    run_with_fs(
        &yes,
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            lines: Lines {
                sink: Arc::new(Mutex::new(std::io::sink())),
                console: Console {
                    colour: Colour::None,
                    width: None,
                },
                silent: true,
                quiet: true,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        },
        &registry(platform),
        Some(&QueryHome),
        fs,
    )
}

#[test]
fn the_write_back_comes_first_and_one_that_fails_to_land_holds_every_deploy_back() {
    let ws = single_tenant_workspace();
    let file = ws.path().join(DISABLED_FILE);
    let before = std::fs::read_to_string(&file).unwrap();
    // The write fails: the tenant fix that follows it never starts, and the
    // scripted tenant receives nothing.
    let (mut platform, sent) = Scripted::new();
    platform.query = Some("source:cloudtrail @evt.name:Other");
    platform.c_drifts = true;
    let report = mixed_run(ws.path(), platform, &FailingDisk);
    let rows = report.outcome.data["fixes"].as_array().unwrap();
    let write = rows
        .iter()
        .find(|row| at(row, "action") == &Json::str("write_back"))
        .unwrap();
    assert_eq!(at(write, "result"), &Json::str("failed"));
    assert_eq!(at(write, "reason_code"), &Json::str("write_failed"));
    let deploy = rows
        .iter()
        .find(|row| at(row, "action") != &Json::str("write_back"))
        .unwrap();
    assert_eq!(
        at(deploy, "result"),
        &Json::str("not_attempted"),
        "{rows:?}"
    );
    assert_eq!(at(deploy, "reason_code"), &Json::str("write_back_failed"));
    assert_eq!(code(&report), Some("drift_fix_failed"));
    assert!(sent.lock().unwrap().is_empty(), "no deploy started");
    assert_eq!(std::fs::read_to_string(&file).unwrap(), before);
    // The same run on the disk: written, then deployed.
    let (mut platform, sent) = Scripted::new();
    platform.query = Some("source:cloudtrail @evt.name:Other");
    platform.c_drifts = true;
    let report = mixed_run(ws.path(), platform, &opentide_workspace::OsFs);
    assert_eq!(code(&report), None, "{:?}", report.outcome.failure);
    assert!(
        std::fs::read_to_string(&file)
            .unwrap()
            .contains("@evt.name:Other")
    );
    assert_eq!(sent.lock().unwrap().len(), 1, "the deploy started");
}

/// The steps of a run on *findings* by hand: resolve, stage the write-back
/// and, when *yes*, apply it through *fs*.
fn staged_run(
    ws: &Path,
    findings: &[Finding],
    yes: bool,
    policy: &dyn Policy,
    fs: &dyn opentide_workspace::WriteFs,
) -> (
    Vec<opentide_cli::commands::drift_fix::Fix>,
    opentide_cli::commands::drift_fix_repository::Staged,
) {
    let mut run = args(None);
    run.yes = yes;
    let mut fixes = resolve(findings, &run, policy);
    let env = env();
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    let cx = Context {
        repo: Some(&repo),
        env: &env,
        cwd: ws,
        proxy: None,
        version: "9.9.9",
        interrupted: &never,
        now: jiff::Timestamp::from_second(0).unwrap(),
        lines: Lines {
            sink: Arc::new(Mutex::new(std::io::sink())),
            console: Console {
                colour: Colour::None,
                width: None,
            },
            silent: true,
            quiet: true,
            progress: false,
            terminal: false,
            live: None,
        },
        debug: false,
    };
    let mut staged = stage(&run, &cx, policy, findings, &mut fixes).unwrap();
    if yes {
        apply_write_back(&mut staged, &mut fixes, fs);
    }
    (fixes, staged)
}

fn diff(path: &str) -> Difference {
    Difference {
        path: path.into(),
        kind: Kind::Changed,
        expected: None,
        observed: None,
    }
}

/// Two tenants of one block, both held at `cases[0].condition` as `a > 9` and
/// at the query as two different texts.
fn two_tenant_findings() -> Vec<Finding> {
    ["a > 8", "a > 9"]
        .into_iter()
        .zip(["eu", "us"])
        .map(|(condition, tenant)| {
            tenant_finding(
                tenant,
                DISABLED,
                "drifted",
                vec![diff("cases[0].condition")],
                Some(Json::object([(
                    "cases",
                    Json::Array(vec![Json::object([("condition", Json::str(condition))])]),
                )])),
            )
        })
        .collect()
}

#[test]
fn two_findings_writing_one_field_differently_are_both_not_expressible_in_either_order() {
    let ws = single_tenant_workspace();
    let mut findings = two_tenant_findings();
    findings[1].expected.tenant = "eu".into();
    // Both also agree on the query, which each still writes.
    for finding in &mut findings {
        finding.differences.push(diff("queries[0].query"));
        finding.held = Some(Held::new(Json::object([
            (
                "queries",
                Json::Array(vec![Json::object([(
                    "query",
                    Json::str("source:cloudtrail @evt.name:Other"),
                )])]),
            ),
            (
                "cases",
                finding
                    .held
                    .as_ref()
                    .and_then(|held| held.json().get("cases"))
                    .cloned()
                    .unwrap_or(Json::Null),
            ),
        ])));
    }
    let (fixes, _) = staged_run(
        ws.path(),
        &findings,
        false,
        &QueryAndConditionHome,
        &opentide_workspace::OsFs,
    );
    // Neither finding writes the field they disagree on, in either order.
    for fixes in [
        &fixes,
        &staged_run(
            ws.path(),
            &findings.iter().rev().cloned().collect::<Vec<_>>(),
            false,
            &QueryAndConditionHome,
            &opentide_workspace::OsFs,
        )
        .0,
    ] {
        for fix in fixes {
            assert_eq!(fix.result, Resolved::NotExpressible, "{fix:?}");
            assert_eq!(fix.reason_code.as_deref(), Some("two_findings_one_field"));
            // Partly expressible: the query is still written.
            assert_eq!(fix.files.len(), 1, "{fix:?}");
            let paths = &fix.files[0].paths;
            assert!(
                paths.iter().any(|p| p.ends_with("queries[0].query")),
                "{paths:?}"
            );
            assert!(
                !paths.iter().any(|p| p.ends_with("cases[0].condition")),
                "{paths:?}"
            );
        }
    }
    // Two tenants of one block holding different values: neither is written.
    let ws = workspace();
    let (fixes, _) = staged_run(
        ws.path(),
        &two_tenant_findings(),
        false,
        &QueryAndConditionHome,
        &opentide_workspace::OsFs,
    );
    for fix in &fixes {
        assert_eq!(fix.result, Resolved::NotExpressible, "{fix:?}");
        assert!(
            matches!(fix.reason_code.as_deref(), Some("shared_block")),
            "{fix:?}"
        );
        assert!(fix.files.is_empty());
    }
}

/// Sends every difference to the repository.
struct QueryAndConditionHome;

impl Policy for QueryAndConditionHome {
    fn direction(&self, _: &str, _: &str, _: &str, _: Option<&str>) -> Option<Direction> {
        Some(Direction::Repository)
    }
}

#[test]
fn a_failed_write_wins_over_not_expressible_and_a_partly_expressible_finding_lists_its_files() {
    let ws = single_tenant_workspace();
    let finding = eu_finding(
        DISABLED,
        "drifted",
        vec![diff("queries[0].query"), diff("isEnabled")],
        Some(Json::object([
            (
                "queries",
                Json::Array(vec![Json::object([(
                    "query",
                    Json::str("source:cloudtrail @evt.name:Other"),
                )])]),
            ),
            ("isEnabled", Json::Bool(true)),
        ])),
    );
    // Planned: the query is written, `isEnabled` never is; the finding is
    // `not_expressible` and lists what it writes.
    let (fixes, _) = staged_run(
        ws.path(),
        std::slice::from_ref(&finding),
        false,
        &QueryAndConditionHome,
        &opentide_workspace::OsFs,
    );
    assert_eq!(fixes[0].result, Resolved::NotExpressible);
    assert_eq!(fixes[0].reason_code.as_deref(), Some("enabled_state"));
    assert_eq!(fixes[0].files[0].path, DISABLED_FILE);
    // The write fails: `failed` wins, with the failure's own code, and
    // nothing is listed as written.
    let (fixes, _) = staged_run(
        ws.path(),
        &[finding],
        true,
        &QueryAndConditionHome,
        &FailingDisk,
    );
    assert_eq!(fixes[0].result, Resolved::Failed);
    assert_eq!(fixes[0].reason_code.as_deref(), Some("write_failed"));
    assert!(fixes[0].files.is_empty());
}

/// The disk, except that the second write fails and so does every put back:
/// the file written first keeps the new text.
struct SecondWriteFails(std::sync::atomic::AtomicUsize);

impl opentide_workspace::FileSystem for SecondWriteFails {
    fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
        opentide_workspace::OsFs.read(path)
    }
    fn kind(&self, path: &Path) -> std::io::Result<opentide_workspace::fs::EntryKind> {
        opentide_workspace::OsFs.kind(path)
    }
    fn read_dir(&self, path: &Path) -> std::io::Result<Vec<opentide_workspace::fs::DirEntry>> {
        opentide_workspace::OsFs.read_dir(path)
    }
    fn resolve(&self, path: &Path) -> std::path::PathBuf {
        opentide_workspace::OsFs.resolve(path)
    }
}

impl opentide_workspace::WriteFs for SecondWriteFails {
    fn replace(
        &self,
        path: &Path,
        before: &[u8],
        after: &[u8],
    ) -> Result<(), opentide_workspace::WriteError> {
        if self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst) == 0 {
            return opentide_workspace::OsFs.replace(path, before, after);
        }
        Err(opentide_workspace::WriteError::Io(std::io::Error::other(
            format!("no space left on {}", path.display()),
        )))
    }
    fn rename_file(&self, from: &Path, to: &Path) -> std::io::Result<()> {
        opentide_workspace::OsFs.rename_file(from, to)
    }
    fn same_file(&self, a: &Path, b: &Path) -> bool {
        opentide_workspace::OsFs.same_file(a, b)
    }
    fn write_durable(&self, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        opentide_workspace::OsFs.write_durable(path, bytes)
    }
    fn remove_durable(&self, path: &Path) -> std::io::Result<()> {
        opentide_workspace::OsFs.remove_durable(path)
    }
}

#[test]
fn a_file_that_cannot_be_put_back_stays_in_the_row_and_the_reason_names_no_path() {
    let ws = single_tenant_workspace();
    let removed = ws.path().join("objects/rules/datadog-c-removed.yaml");
    let text = std::fs::read_to_string(&removed).unwrap();
    std::fs::write(
        &removed,
        text.replace("    status: ", "    message: A fixed message\n    status: "),
    )
    .unwrap();
    let query = |text: &str| {
        Some(Json::object([(
            "queries",
            Json::Array(vec![Json::object([("query", Json::str(text))])]),
        )]))
    };
    let findings = vec![
        eu_finding(
            DISABLED,
            "drifted",
            vec![diff("queries[0].query")],
            query("source:cloudtrail @evt.name:One"),
        ),
        eu_finding(
            REMOVED,
            "drifted",
            vec![diff("queries[0].query")],
            query("source:cloudtrail @evt.name:Two"),
        ),
    ];
    let disk = SecondWriteFails(std::sync::atomic::AtomicUsize::new(0));
    let (fixes, _) = staged_run(ws.path(), &findings, true, &QueryHome, &disk);
    for fix in &fixes {
        assert_eq!(fix.result, Resolved::Failed, "{fix:?}");
        assert_eq!(fix.reason_code.as_deref(), Some("write_failed"));
        let reason = fix.reason.as_deref().unwrap();
        // The workspace's own path and the OS's text are not repeated.
        let root = ws.path().to_string_lossy();
        assert!(!reason.contains(root.as_ref()), "{reason}");
        assert!(!reason.contains("no space left"), "{reason}");
    }
    // The first file was written and could not be put back: it holds the new
    // text, and its row says so. The second never changed.
    assert_eq!(fixes[0].files.len(), 1, "{:?}", fixes[0]);
    assert_eq!(fixes[0].files[0].path, DISABLED_FILE);
    assert!(fixes[1].files.is_empty(), "{:?}", fixes[1]);
    let first = std::fs::read_to_string(ws.path().join(DISABLED_FILE)).unwrap();
    assert!(first.contains("evt.name:One"), "{first}");
}

/// `drift fix` refuses a `--tenant` no platform in scope configures, as
/// `drift` does: it would otherwise fix nothing and exit 0.
#[test]
fn a_tenant_no_platform_in_scope_configures_is_a_usage_error() {
    let ws = workspace();
    for to in [to_tenant(), to_repository()] {
        let (platform, sent) = Scripted::new();
        let args = Args {
            compare: DriftArgs {
                tenants: vec!["usa".to_owned()],
                ..DriftArgs::default()
            },
            ..args(to)
        };
        let report = fix(ws.path(), &args, &registry(platform), &NoPolicy);
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        let failure = report.outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, "usage_invalid_value");
        assert_eq!(failure.argument.as_deref(), Some("--tenant"));
        assert_eq!(failure.suggestion.as_deref(), Some("us"));
        assert!(sent.lock().unwrap().is_empty(), "nothing was sent");
    }
}
