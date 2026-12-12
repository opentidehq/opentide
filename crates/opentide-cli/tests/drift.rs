//! `opentide drift` through the CLI flow (#drift): the dry run's plan
//! of the `deploy-bodies` workspace (one Datadog rule to create, one to
//! disable, one to delete, on two tenants, with vendor ids in deployment
//! state), each rule read back through a scripted auditor, and the report's
//! states, document, Markdown and exit code. The connectors' own reads and
//! comparisons are held by their unit tests, each against its deploy's
//! read-before-write (`opentide_connectors::drift`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::connector::{
    Audit, AuditRequest, AuditState, Auditor, BoxFuture, Expect, Platform, TenantContext,
};
use opentide_connectors::drift::{Difference, Kind};
use opentide_connectors::{ConnectorError, Registry};

/// A Datadog whose reads are scripted by remote id, and which keeps every
/// request it was asked.
struct Scripted {
    asked: Arc<Mutex<Vec<Asked>>>,
}

/// One read the scripted platform was asked for: tenant, remote id, what is
/// expected, disabled, the body.
type Asked = (String, String, Expect, bool, Json);

impl Auditor for Scripted {
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, ConnectorError>> {
        self.asked.lock().unwrap().push((
            cx.tenant.label.tenant.clone(),
            request.rule_id.clone(),
            request.expect,
            request.disabled,
            request.body.clone(),
        ));
        let audit = match request.rule_id.as_str() {
            "abc-123-eu" => Ok(Audit {
                state: AuditState::Drifted,
                differences: vec![Difference {
                    path: "isEnabled".into(),
                    kind: Kind::Changed,
                    expected: Some(Json::Bool(false)),
                    observed: Some(Json::Bool(true)),
                }],
            }),
            "abc-456-eu" => Ok(Audit {
                state: AuditState::InSync,
                differences: Vec::new(),
            }),
            "abc-456-us" => Ok(Audit {
                state: AuditState::Lingering,
                differences: Vec::new(),
            }),
            other => Err(ConnectorError::refused(
                "datadog",
                "?",
                format!("unexpected id {other}"),
                None,
            )),
        };
        Box::pin(async move { audit })
    }
}

impl Platform for Scripted {
    fn id(&self) -> &'static str {
        "datadog"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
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

fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let from =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-bodies");
    copy(&from, dir.path());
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
        ("DATADOG_EU_API_KEY", "k"),
        ("DATADOG_EU_APP_KEY", "k"),
        ("DATADOG_US_API_KEY", "k"),
        ("DATADOG_US_APP_KEY", "k"),
    ])
}

fn run(ws: &Path, args: &Args, registry: &Registry) -> opentide_cli::commands::Report {
    let env = env();
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    run_with(
        args,
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
        },
        registry,
    )
}

fn states(report: &opentide_cli::commands::Report) -> Vec<(String, String, String)> {
    report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let text = |key: &str| at(row, key).as_str().unwrap_or_default().to_owned();
            (text("tenant"), text("uuid"), text("state"))
        })
        .collect()
}

#[test]
fn each_rule_is_read_back_by_the_id_a_deploy_addresses_and_reported() {
    let ws = workspace();
    let asked = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Scripted {
            asked: Arc::clone(&asked),
        }))
        .unwrap();
    let report = run(ws.path(), &Args::default(), &registry);
    let asked: Vec<(String, String, Expect, bool)> = asked
        .lock()
        .unwrap()
        .iter()
        .map(|(tenant, id, expect, disabled, _)| (tenant.clone(), id.clone(), *expect, *disabled))
        .collect();
    assert_eq!(
        asked,
        vec![
            ("eu".into(), "abc-123-eu".into(), Expect::Present, true),
            ("eu".into(), "abc-456-eu".into(), Expect::Absent, false),
            ("us".into(), "abc-456-us".into(), Expect::Absent, false),
        ]
    );
    // The rule to create has no vendor id on either tenant: never deployed.
    assert_eq!(
        states(&report),
        vec![
            (
                "eu".into(),
                "00000000-0000-4000-8051-000000000001".into(),
                "not_deployed".into()
            ),
            (
                "eu".into(),
                "00000000-0000-4000-8051-000000000002".into(),
                "drifted".into()
            ),
            (
                "eu".into(),
                "00000000-0000-4000-8051-000000000004".into(),
                "not_deployed".into()
            ),
            (
                "eu".into(),
                "00000000-0000-4000-8051-000000000005".into(),
                "not_deployed".into()
            ),
            (
                "us".into(),
                "00000000-0000-4000-8051-000000000001".into(),
                "not_deployed".into()
            ),
            (
                "us".into(),
                "00000000-0000-4000-8051-000000000003".into(),
                "lingering".into()
            ),
            (
                "us".into(),
                "00000000-0000-4000-8051-000000000004".into(),
                "not_deployed".into()
            ),
            (
                "us".into(),
                "00000000-0000-4000-8051-000000000005".into(),
                "not_deployed".into()
            ),
        ]
    );
    assert_eq!(report.outcome.status, Status::Issues);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(
        report
            .outcome
            .failure
            .as_ref()
            .map(|failure| failure.code.as_str()),
        Some("drift_found")
    );
    assert_eq!(
        *at(&report.outcome.data["summary"], "in_sync"),
        Json::from(1usize)
    );
    assert_eq!(
        *at(&report.outcome.data["summary"], "rules"),
        Json::from(9usize)
    );
    let drifted = at(&report.outcome.data["findings"], "1");
    assert_eq!(*at(drifted, "expect"), Json::str("disabled"));
    assert_eq!(*at(drifted, "differences/0/path"), Json::str("isEnabled"));
}

#[test]
fn the_markdown_report_is_written_for_an_issue_and_drift_can_be_allowed() {
    let ws = workspace();
    let mut registry = Registry::new();
    registry
        .register(Box::new(Scripted {
            asked: Arc::new(Mutex::new(Vec::new())),
        }))
        .unwrap();
    let args = Args {
        format: Some("markdown".into()),
        output: Some("drift.md".into()),
        allow_drift: true,
        ..Args::default()
    };
    let report = run(ws.path(), &args, &registry);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(report.outcome.status, Status::Issues);
    let text = std::fs::read_to_string(ws.path().join("drift.md")).unwrap();
    assert!(
        text.starts_with("<!-- opentide-drift -->\n# opentide drift: 8 rules out of step"),
        "{text}"
    );
    assert!(text.contains("## Changed on the tenant (1)"), "{text}");
    assert!(
        text.contains("| `isEnabled` | changed | `false` | `true` |"),
        "{text}"
    );
    assert!(text.contains("## Never recorded as deployed (6)"), "{text}");
}

#[test]
fn a_platform_without_read_back_is_unsupported_never_a_pass() {
    let ws = workspace();
    let report = run(ws.path(), &Args::default(), &Registry::new());
    assert_eq!(report.outcome.status, Status::Skipped);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        *at(&report.outcome.data["summary"], "unsupported"),
        Json::from(9usize)
    );
    assert_eq!(
        *at(&report.outcome.data["platforms"], "0/supported"),
        Json::Bool(false)
    );
}

#[test]
fn an_unknown_format_is_a_usage_error() {
    let ws = workspace();
    let args = Args {
        format: Some("html".into()),
        ..Args::default()
    };
    let report = run(ws.path(), &args, &Registry::new());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
}
