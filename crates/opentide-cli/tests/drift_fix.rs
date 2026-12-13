//! `opentide drift fix` through the CLI flow: the `deploy-bodies` workspace
//! cut to the two rules of Datadog that have bindings (`…0002`, deployed
//! disabled, and `…0003`, to delete, on two tenants), each read back through
//! a scripted auditor and sent through a scripted deployer. Held: the
//! resolution of each finding (direction, `--to`, `--only`, the policy seam),
//! that a dry run sends nothing, that a fix sends exactly the drifted objects
//! of the tenant through the deploy, and the exit code of each outcome.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::Lines;
use opentide_cli::commands::drift::Args as DriftArgs;
use opentide_cli::commands::drift::Finding;
use opentide_cli::commands::drift_fix::{
    Args, Context, Direction, NoPolicy, NoWriteBack, Policy, Resolved, To, WriteBack,
    WriteBackPlan, WrittenFile, run_with,
};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, DeployError, DeployOutcome,
    DeployRequest, Deployer, Operation, Platform, TenantContext, deploying,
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
}

impl Scripted {
    fn new() -> (Self, Sent) {
        let sent = Arc::new(Mutex::new(Vec::new()));
        (
            Self {
                sent: Arc::clone(&sent),
                fail: None,
                unreadable: false,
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
        let audit = if self.unreadable {
            Err(AuditError::answered(403))
        } else {
            match request.rule_id.as_str() {
                // Disabled by hand on eu: two fields differ.
                "abc-123-eu" => Ok(Audit {
                    state: AuditState::Drifted,
                    differences: vec![changed("isEnabled"), changed("message")],
                }),
                "abc-456-eu" => Ok(Audit {
                    state: AuditState::InSync,
                    differences: Vec::new(),
                }),
                // Still on us although its status deletes it.
                "abc-456-us" => Ok(Audit {
                    state: AuditState::Lingering,
                    differences: Vec::new(),
                }),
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
    writer: &dyn WriteBack,
) -> opentide_cli::commands::Report {
    fix_with(ws, args, registry, Some(policy), writer)
}

/// [`fix`] with the policy of the workspace's `drift.toml` (`None`).
fn fix_with(
    ws: &Path,
    args: &Args,
    registry: &Registry,
    policy: Option<&dyn Policy>,
    writer: &dyn WriteBack,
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
    run_with(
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
            json: true,
            debug: false,
        },
        registry,
        policy,
        writer,
    )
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
        &NoWriteBack,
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
    let report = fix(
        ws.path(),
        &yes,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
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
    let report = fix(
        ws.path(),
        &yes,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
    assert_eq!(report.outcome.status, Status::Failed);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), Some("drift_fix_failed"));
    assert_eq!(
        fixes(&report),
        vec![
            row("eu", DISABLED, "tenant", "deploy", "failed"),
            row("us", REMOVED, "tenant", "delete", "failed"),
        ]
    );
    let rows = &report.outcome.data["fixes"];
    assert_eq!(
        at(rows, "1/reason"),
        &Json::str("not attempted after a failure")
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
    let report = fix(
        ws.path(),
        &yes,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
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
    let report = fix(
        ws.path(),
        &yes,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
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
    let report = fix(
        ws.path(),
        &yes,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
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
        &NoWriteBack,
    );
    assert_eq!(code(&report), Some("drift_incomplete"));
}

#[test]
fn a_run_that_compares_nothing_is_skipped() {
    let ws = workspace();
    let report = fix(
        ws.path(),
        &args(to_tenant()),
        &Registry::new(),
        &NoPolicy,
        &NoWriteBack,
    );
    assert_eq!(report.outcome.status, Status::Skipped);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
}

/// A write-back engine that is there, to see what the run asks of it.
struct Engine {
    asked: Mutex<Vec<(String, bool)>>,
}

impl WriteBack for Engine {
    fn available(&self) -> bool {
        true
    }

    fn plan(&self, finding: &Finding, delete: bool) -> WriteBackPlan {
        self.asked
            .lock()
            .unwrap()
            .push((finding.expected.uuid.clone(), delete));
        WriteBackPlan {
            result: Resolved::Planned,
            files: vec![WrittenFile {
                path: "objects/rules/datadog-b-disabled.yaml".into(),
                paths: vec!["configurations.datadog.query".into()],
            }],
        }
    }
}

#[test]
fn toward_the_repository_a_dry_run_plans_a_write_back_and_yes_is_refused_before_any_write() {
    let ws = workspace();
    let (platform, sent) = Scripted::new();
    let mut dry = args(to_repository());
    dry.compare.tenants = vec!["eu".into()];
    let report = fix(
        ws.path(),
        &dry,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
    assert_eq!(report.outcome.status, Status::Other("planned".into()));
    assert_eq!(
        fixes(&report),
        vec![row("eu", DISABLED, "repository", "write_back", "planned")]
    );
    assert_eq!(
        at(&report.outcome.data["fixes"], "0/files"),
        &Json::Array(Vec::new())
    );
    // With --yes: a usage error, exit 2, nothing sent.
    let (platform, sent2) = Scripted::new();
    let mut yes = dry.clone();
    yes.yes = true;
    let report = fix(
        ws.path(),
        &yes,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(code(&report), Some("usage_error"));
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(message.contains("not available yet"), "{message}");
    assert!(sent.lock().unwrap().is_empty() && sent2.lock().unwrap().is_empty());
}

#[test]
fn a_write_back_engine_that_is_there_plans_the_files_and_the_run_asks_it_once_per_finding() {
    let ws = workspace();
    let (platform, _) = Scripted::new();
    let engine = Engine {
        asked: Mutex::new(Vec::new()),
    };
    let mut dry = args(to_repository());
    dry.compare.tenants = vec!["eu".into()];
    let report = fix(ws.path(), &dry, &registry(platform), &NoPolicy, &engine);
    assert_eq!(
        at(&report.outcome.data["fixes"], "0/files/0/path"),
        &Json::str("objects/rules/datadog-b-disabled.yaml")
    );
    assert_eq!(
        at(&report.outcome.data["fixes"], "0/files/0/paths/0"),
        &Json::str("configurations.datadog.query")
    );
    assert_eq!(
        *engine.asked.lock().unwrap(),
        vec![(DISABLED.to_owned(), false)]
    );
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
    let report = fix(ws.path(), &yes, &registry(platform), &policy, &NoWriteBack);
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
    let report = fix(ws.path(), &yes, &registry(platform), &policy, &NoWriteBack);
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
    let report = fix(ws.path(), &yes, &registry(platform), &policy, &NoWriteBack);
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
    let report = fix(
        ws.path(),
        &yes,
        &registry(platform),
        &ByTenant,
        &NoWriteBack,
    );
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
    let report = fix(
        ws.path(),
        &dry,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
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
    let report = fix_with(
        ws.path(),
        &args(None),
        &registry(platform),
        None,
        &NoWriteBack,
    );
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
    let report = fix_with(
        bare.path(),
        &args(None),
        &registry(platform),
        None,
        &NoWriteBack,
    );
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
    let report = fix_with(ws.path(), &only_eu, &registry(platform), None, &NoWriteBack);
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
    let report = fix_with(
        ws.path(),
        &args(to_tenant()),
        &registry(platform),
        None,
        &NoWriteBack,
    );
    assert!(fixes(&report).iter().all(|fix| fix[2] == "tenant"));
}

#[test]
fn the_default_of_the_policy_reaches_every_finding_no_rule_matches() {
    let ws = workspace();
    policy_file(ws.path(), "default = \"tenant\"\n");
    let (platform, _) = Scripted::new();
    let report = fix_with(
        ws.path(),
        &args(None),
        &registry(platform),
        None,
        &NoWriteBack,
    );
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
    let report = fix(
        ws.path(),
        &with_only,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
    assert_eq!(code(&report), Some("usage_error"));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert!(sent.lock().unwrap().is_empty());
    // `--only` with a direction is fine.
    let (platform, _) = Scripted::new();
    let mut fine = args(to_tenant());
    fine.only = Some(Direction::Tenant);
    let report = fix(
        ws.path(),
        &fine,
        &registry(platform),
        &NoPolicy,
        &NoWriteBack,
    );
    assert_eq!(code(&report), None);
}

#[test]
fn an_invalid_policy_stops_a_run_with_to_as_well() {
    let ws = workspace();
    policy_file(ws.path(), "mode = 1\n");
    for to in [to_tenant(), to_repository(), Some(To::Report), None] {
        let (platform, sent) = Scripted::new();
        let report = fix_with(
            ws.path(),
            &args(to),
            &registry(platform),
            None,
            &NoWriteBack,
        );
        assert_eq!(code(&report), Some("drift_policy_invalid"), "{to:?}");
        assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{to:?}");
        // Nothing was read or sent for it.
        assert!(sent.lock().unwrap().is_empty(), "{to:?}");
    }
}
