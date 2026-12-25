//! `opentide drift` through the CLI flow (#drift): the dry run's plan
//! of the `deploy-bodies` workspace (one Datadog rule to create, one to
//! disable, one to delete, on two tenants, with vendor ids in deployment
//! state), each rule read back through a scripted auditor, and the report's
//! states, document, Markdown and exit code. The connectors' own reads and
//! comparisons are held by their unit tests, each against its deploy's
//! read-before-write (`opentide_connectors::drift`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/output_schema.rs"]
mod output_schema;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, Expect, Held, Platform,
    TenantContext,
};
use opentide_connectors::drift::{Difference, Kind};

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
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.asked.lock().unwrap().push((
            cx.tenant.label.tenant.clone(),
            request.rule_id.clone(),
            request.expect,
            request.disabled,
            request.body.clone(),
        ));
        let audit = match request.rule_id.as_str() {
            "abc-123-eu" => Ok(Audit {
                found: None,
                state: AuditState::Drifted,
                held: None,
                differences: vec![Difference {
                    path: "isEnabled".into(),
                    kind: Kind::Changed,
                    expected: Some(Json::Bool(false)),
                    observed: Some(Json::Bool(true)),
                }],
            }),
            "abc-456-eu" => Ok(Audit {
                found: None,
                state: AuditState::InSync,
                held: None,
                differences: Vec::new(),
            }),
            "abc-456-us" => Ok(Audit {
                found: None,
                state: AuditState::Lingering,
                held: None,
                differences: Vec::new(),
            }),
            _ => Err(AuditError::answered(403)),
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

/// A Datadog whose every read fails with `error`, and one whose rule
/// `abc-123-eu` differs in a value that names the tenant.
struct Failing {
    error: AuditError,
    leaking: bool,
}

impl Auditor for Failing {
    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let audit = if self.leaking && request.rule_id == "abc-123-eu" {
            Ok(Audit {
                found: None,
                state: AuditState::Drifted,
                // The unmasked body a write-back reads: it holds a secret
                // and must reach no report.
                held: Some(Held::new(Json::object([(
                    "message",
                    Json::str("held-body-secret-77 key-eu-secret-1"),
                )]))),
                differences: vec![Difference {
                    path: "message".into(),
                    kind: Kind::Changed,
                    expected: Some(Json::str("page @slack-soc-eu")),
                    observed: Some(Json::str(
                        "tenant datadoghq.eu key key-eu-secret-1 region:eu $DATADOG_EU_API_KEY",
                    )),
                }],
            })
        } else {
            Err(self.error)
        };
        Box::pin(async move { audit })
    }
}

impl Platform for Failing {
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
        ("DATADOG_EU_API_KEY", "key-eu-secret-1"),
        ("DATADOG_EU_APP_KEY", "app-eu-secret-1"),
        ("DATADOG_US_API_KEY", "key-us-secret-1"),
        ("DATADOG_US_APP_KEY", "app-us-secret-1"),
    ])
}

fn run(ws: &Path, args: &Args, registry: &Registry) -> opentide_cli::commands::Report {
    let env = env();
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    output_schema::checked(run_with(
        args,
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        registry,
    ))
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
        *at(&report.outcome.data["summary"], "objects"),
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
        text.starts_with("<!-- opentide-drift -->\n# opentide drift: 8 objects out of step"),
        "{text}"
    );
    assert!(text.contains("## Changed on the tenant (1)"), "{text}");
    assert!(
        text.contains("| `isEnabled` | changed | `false` | `true` |"),
        "{text}"
    );
    assert!(text.contains("## Never recorded as deployed (6)"), "{text}");
}

/// `--format json` prints the document alone, indented, as the whole of
/// stdout; with `--output` it is the file's text, and the run prints the
/// text body (one line per rule not in sync) and names the file. `text`, the
/// default, prints the body only.
#[test]
fn the_json_format_is_the_document_on_stdout_or_in_the_output_file() {
    let ws = workspace();
    let mut registry = Registry::new();
    registry
        .register(Box::new(Scripted {
            asked: Arc::new(Mutex::new(Vec::new())),
        }))
        .unwrap();
    let json = Args {
        format: Some("json".into()),
        ..Args::default()
    };
    let report = run(ws.path(), &json, &registry);
    let document = Json::Object(report.outcome.data.clone());
    assert_eq!(
        report.whole_stdout.as_deref(),
        Some(opentide_cli::json::document_text(&document, true).as_str())
    );
    assert!(report.body.is_empty(), "{:?}", report.body);
    assert_eq!(*at(&document, "summary/drifted"), Json::from(1usize));

    let written = Args {
        output: Some("drift.json".into()),
        ..json
    };
    let report = run(ws.path(), &written, &registry);
    assert_eq!(report.whole_stdout, None);
    assert!(!report.body.is_empty());
    let path = ws.path().join("drift.json");
    assert_eq!(
        *at(&Json::Object(report.outcome.data.clone()), "output"),
        Json::str(path.to_string_lossy().as_ref())
    );
    let mut document = report.outcome.data.clone();
    document.shift_remove("output");
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        opentide_cli::json::document_text(&Json::Object(document), true)
    );

    let text = Args {
        format: Some("text".into()),
        ..Args::default()
    };
    let report = run(ws.path(), &text, &registry);
    assert_eq!(report.whole_stdout, None);
    assert!(!report.body.is_empty());
}

/// A rule file that does not load stops the run before anything is read: the
/// plan fails, so drift exits 2 with the file and the cause, never a pass over
/// the rules it could not compare, and no tenant is asked.
#[test]
fn a_rule_file_that_does_not_load_stops_the_run() {
    let ws = workspace();
    std::fs::write(
        ws.path().join("objects/rules/broken.yaml"),
        "name: [never closed\n",
    )
    .unwrap();
    let asked = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Scripted {
            asked: Arc::clone(&asked),
        }))
        .unwrap();
    let report = run(ws.path(), &Args::default(), &registry);
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.code, "yaml_parse");
    assert!(
        failure
            .message
            .starts_with("drift needs the deploy plan: objects/rules/broken.yaml:2:1: "),
        "{}",
        failure.message
    );
    assert!(asked.lock().unwrap().is_empty());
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

fn failing(error: AuditError, leaking: bool) -> Registry {
    let mut registry = Registry::new();
    registry
        .register(Box::new(Failing { error, leaking }))
        .unwrap();
    registry
}

fn reasons(report: &opentide_cli::commands::Report) -> Vec<(String, String)> {
    report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| *at(row, "state") == Json::str("unreadable"))
        .map(|row| {
            (
                at(row, "remote_id").as_str().unwrap().to_owned(),
                at(row, "reason").as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

#[test]
fn a_failed_read_is_its_class_and_status_never_the_vendors_text() {
    let ws = workspace();
    for (error, reason) in [
        (AuditError::answered(503), "tenant unavailable (HTTP 503)"),
        (AuditError::answered(400), "refused (HTTP 400)"),
    ] {
        let report = run(ws.path(), &Args::default(), &failing(error, false));
        assert_eq!(
            reasons(&report),
            vec![
                ("abc-123-eu".to_owned(), reason.to_owned()),
                ("abc-456-eu".to_owned(), reason.to_owned()),
                ("abc-456-us".to_owned(), reason.to_owned()),
            ]
        );
        // The rules that were never deployed are drift; the ones that could
        // not be read are not compared.
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            *at(&report.outcome.data["summary"], "unreadable"),
            Json::from(3usize)
        );
        assert_eq!(
            *at(&report.outcome.data["summary"], "not_deployed"),
            Json::from(6usize)
        );
        // Nothing explains a `not_deployed` object but its state.
        for row in report.outcome.data["findings"].as_array().unwrap() {
            if *at(row, "state") == Json::str("not_deployed") {
                assert_eq!(*at(row, "reason"), Json::Null);
            }
        }
    }
}

/// A Datadog that counts its reads and fails each with `error`.
struct Counting {
    error: AuditError,
    calls: Arc<Mutex<Vec<String>>>,
}

impl Auditor for Counting {
    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.calls.lock().unwrap().push(request.rule_id.clone());
        let error = self.error;
        Box::pin(async move { Err(error) })
    }
}

impl Platform for Counting {
    fn id(&self) -> &'static str {
        "datadog"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
}

fn counting(error: AuditError) -> (Registry, Arc<Mutex<Vec<String>>>) {
    let calls = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Counting {
            error,
            calls: Arc::clone(&calls),
        }))
        .unwrap();
    (registry, calls)
}

/// A failure of the tenant (it cannot be reached, it answers no one, its
/// credentials are refused, its route is not found) marks that rule and the
/// rest of the tenant `not_reached`, and no further request is made to it.
/// A refusal of one read does not.
#[test]
fn a_failure_of_the_tenant_ends_its_reads_and_one_of_the_rule_does_not() {
    use opentide_connectors::connector::AuditFailure;
    let ws = workspace();
    for class in [
        AuditFailure::Unreachable,
        AuditFailure::Timeout,
        AuditFailure::Authentication,
        AuditFailure::Credentials,
        AuditFailure::Setup,
        AuditFailure::Route,
        AuditFailure::Cancelled,
    ] {
        let (registry, calls) = counting(AuditError::new(class));
        let report = run(ws.path(), &Args::default(), &registry);
        // One read of each tenant: eu stops at its first rule.
        assert_eq!(
            *calls.lock().unwrap(),
            vec!["abc-123-eu".to_owned(), "abc-456-us".to_owned()],
            "{class:?}"
        );
        // The rules left unread are counted, not dropped.
        let summary = &report.outcome.data["summary"];
        assert_eq!(*at(summary, "not_reached"), Json::from(3usize), "{class:?}");
        assert_eq!(*at(summary, "objects"), Json::from(9usize), "{class:?}");
        assert_eq!(*at(summary, "unreadable"), Json::from(0usize), "{class:?}");
        let reasons: Vec<&str> = report.outcome.data["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| *at(row, "state") == Json::str("not_reached"))
            .map(|row| at(row, "reason").as_str().unwrap())
            .collect();
        assert_eq!(reasons.len(), 3);
        assert!(
            reasons.iter().all(|reason| *reason == reasons[0]),
            "{reasons:?}"
        );
        // Each is addressed by the id deployment state records, the one that
        // failed and the ones left unread alike.
        let ids: Vec<&str> = report.outcome.data["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| *at(row, "state") == Json::str("not_reached"))
            .map(|row| at(row, "remote_id").as_str().unwrap_or("<null>"))
            .collect();
        assert_eq!(ids, ["abc-123-eu", "abc-456-eu", "abc-456-us"], "{class:?}");
    }
    // A refusal of the read does not stop the tenant: every rule is read.
    for error in [
        AuditError::answered(400),
        AuditError::answered(503),
        AuditError::new(AuditFailure::Unreadable),
        AuditError::new(AuditFailure::Crashed),
    ] {
        let (registry, calls) = counting(error);
        let report = run(ws.path(), &Args::default(), &registry);
        assert_eq!(calls.lock().unwrap().len(), 3, "{error:?}");
        assert_eq!(
            *at(&report.outcome.data["summary"], "unreadable"),
            Json::from(3usize),
            "{error:?}"
        );
    }
}

#[test]
fn a_tenants_identifiers_are_masked_in_every_value_a_report_prints() {
    let ws = workspace();
    let report = run(
        ws.path(),
        &Args::default(),
        &failing(AuditError::answered(403), true),
    );
    let drifted = report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| *at(row, "state") == Json::str("drifted"))
        .unwrap();
    // The tenant's identifier keys, resolved (the site, the key), are masked;
    // a tag is not an identifier, and the name of a variable is not a value.
    assert_eq!(
        *at(drifted, "differences/0/expected"),
        Json::str("page @slack-soc-eu")
    );
    assert_eq!(
        *at(drifted, "differences/0/observed"),
        Json::str("tenant <redacted> key <redacted> region:eu $DATADOG_EU_API_KEY")
    );
    // The difference carries no direction (no policy, no `--to`) and is not
    // expressible: Datadog's `message` has no reverse mapping.
    assert_eq!(*at(drifted, "differences/0/direction"), Json::Null);
    assert_eq!(*at(drifted, "differences/0/expressible"), Json::Bool(false));
    assert_eq!(*at(drifted, "kind"), Json::str("rule"));
    // The body the tenant held reaches no part of the report, however it is
    // printed: the document, its Markdown and text forms, the warnings, and
    // the finding itself under `Debug`.
    let ws = workspace();
    let markdown = Args {
        format: Some("markdown".into()),
        ..Args::default()
    };
    let md = run(
        ws.path(),
        &markdown,
        &failing(AuditError::answered(403), true),
    );
    let mut printed = vec![
        Json::Object(report.outcome.data.clone()).to_compact(),
        format!("{:?}", report.outcome.data),
        format!("{:?}", report.body),
        format!("{:?}", report.warnings),
        format!("{:?}", md.whole_stdout),
        format!("{:?}", md.body),
        format!("{:?}", md.warnings),
    ];
    let env = env();
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let comparison = opentide_cli::commands::drift::compare(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &failing(AuditError::answered(403), true),
    )
    .unwrap();
    assert!(
        comparison
            .findings
            .iter()
            .any(|finding| finding.held.is_some())
    );
    for finding in &comparison.findings {
        printed.push(format!("{finding:?}"));
        printed.push(format!("{finding:#?}"));
    }
    for printed in printed {
        assert!(!printed.contains("held-body-secret-77"), "{printed}");
    }
}

#[test]
fn the_document_counts_objects_and_names_the_kinds_compared() {
    let ws = workspace();
    let report = run(ws.path(), &Args::default(), &Registry::new());
    assert_eq!(
        *at(&report.outcome.data["summary"], "objects"),
        Json::from(9usize)
    );
    assert_eq!(*at(&report.outcome.data["summary"], "rules"), Json::Null);
    assert_eq!(
        *at(&report.outcome.data["platforms"], "0/kinds"),
        Json::Array(vec![Json::str("rule")])
    );
}

#[test]
fn a_kind_that_is_not_registered_is_a_usage_error_naming_the_registered_ones() {
    let ws = workspace();
    for kinds in [vec!["macro"], vec!["rule", "macro"], vec!["Rule"]] {
        let args = Args {
            kinds: kinds.iter().map(|kind| (*kind).to_owned()).collect(),
            ..Args::default()
        };
        let report = run(ws.path(), &args, &Registry::new());
        assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{kinds:?}");
        let failure = report.outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, "usage_invalid_choice");
        assert_eq!(failure.argument.as_deref(), Some("--kind"));
        assert!(
            failure.message.starts_with(
                "--kind must be one of the registered kinds (rule, sysdig_falco_definition, \
                     sysdig_policy_membership, sysdig_policy_name, splunk_search_macro), not "
            ),
            "{}",
            failure.message
        );
    }
    // `rule`, once or repeated, is the registered kind.
    for kinds in [vec!["rule"], vec!["rule", "rule"]] {
        let args = Args {
            kinds: kinds.iter().map(|kind| (*kind).to_owned()).collect(),
            ..Args::default()
        };
        let report = run(ws.path(), &args, &Registry::new());
        assert_eq!(report.outcome.status, Status::Skipped, "{kinds:?}");
    }
}

#[test]
fn a_run_that_is_not_a_comparison_exits_2_never_with_drifts_code() {
    // A report that cannot be written: `--output` is a directory.
    let ws = workspace();
    let args = Args {
        format: Some("markdown".into()),
        output: Some(".".into()),
        ..Args::default()
    };
    let report = run(ws.path(), &args, &Registry::new());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(
        report
            .outcome
            .failure
            .as_ref()
            .map(|failure| failure.code.as_str()),
        Some("output_not_written")
    );
    // A workspace whose configuration does not load.
    let broken = workspace();
    let config = broken
        .path()
        .join(".opentide/configurations/platforms/datadog.toml");
    std::fs::write(&config, "[platform\nenabled = true\n").unwrap();
    let report = run(broken.path(), &Args::default(), &Registry::new());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(report.outcome.status, Status::Failed);
}

/// A Datadog whose read of `abc-123-eu` is `drifted` with no field the
/// profile identified, and whose other reads are `in_sync`.
struct Unexplained;

impl Auditor for Unexplained {
    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let state = if request.rule_id == "abc-123-eu" {
            AuditState::Drifted
        } else {
            AuditState::InSync
        };
        Box::pin(async move {
            Ok(Audit {
                found: None,
                state,
                held: None,
                differences: Vec::new(),
            })
        })
    }
}

impl Platform for Unexplained {
    fn id(&self) -> &'static str {
        "datadog"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
}

#[test]
fn a_rule_the_deploy_would_rewrite_with_no_field_identified_says_so() {
    let ws = workspace();
    let mut registry = Registry::new();
    registry.register(Box::new(Unexplained)).unwrap();
    let args = Args {
        format: Some("markdown".into()),
        output: Some("drift.md".into()),
        ..Args::default()
    };
    let report = run(ws.path(), &args, &registry);
    let drifted = report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| *at(row, "state") == Json::str("drifted"))
        .unwrap();
    assert_eq!(*at(drifted, "differences"), Json::Array(Vec::new()));
    assert_eq!(
        *at(drifted, "notes"),
        Json::Array(vec![Json::str("no_field_identified")])
    );
    assert_eq!(*at(drifted, "inflight"), Json::Null);
    // The other findings carry no note.
    let other = at(&report.outcome.data["findings"], "0");
    assert_eq!(*at(other, "notes"), Json::Array(Vec::new()));
    let text = std::fs::read_to_string(ws.path().join("drift.md")).unwrap();
    assert!(
        text.contains("The next deploy would rewrite it; no differing field was identified."),
        "{text}"
    );
}

#[test]
fn allow_drift_never_makes_a_run_that_could_not_read_an_object_a_pass() {
    let ws = workspace();
    let failing = |error| failing(error, true);
    // Drift and unread objects, without --allow-drift: drift is the verdict.
    let report = run(
        ws.path(),
        &Args::default(),
        &failing(AuditError::answered(403)),
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(report.outcome.status, Status::Issues);
    assert_eq!(report.outcome.failure.as_ref().unwrap().code, "drift_found");
    // With it: the unread objects decide, exit 1.
    let allow = Args {
        allow_drift: true,
        ..Args::default()
    };
    let report = run(ws.path(), &allow, &failing(AuditError::answered(403)));
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(report.outcome.status, Status::Failed);
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().code,
        "drift_incomplete"
    );
    assert_eq!(
        report.outcome.message,
        "2 objects could not be read back, and 7 objects out of step with the repository"
    );
}

#[test]
fn allow_drift_with_every_object_compared_exits_0_and_still_names_the_drift() {
    let ws = workspace();
    let mut registry = Registry::new();
    registry.register(Box::new(Unexplained)).unwrap();
    let allow = Args {
        allow_drift: true,
        ..Args::default()
    };
    let report = run(ws.path(), &allow, &registry);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(report.outcome.status, Status::Issues);
    // `failure` is null at exit 0 (the envelope's contract): the drift is in
    // `status` and `message`.
    assert_eq!(report.outcome.failure, None);
    assert_eq!(
        report.outcome.message,
        "7 objects out of step with the repository"
    );
}

#[test]
fn a_strategy_that_is_neither_preview_nor_release_is_refused() {
    let ws = workspace();
    let args = Args {
        strategies: vec!["STAGING".into()],
        ..Args::default()
    };
    let report = run(ws.path(), &args, &Registry::new());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(report.outcome.status, Status::Failed);
    // Either of the two, alone or together, is a run.
    for strategies in [vec!["RELEASE"], vec!["PREVIEW", "RELEASE"]] {
        let args = Args {
            strategies: strategies.iter().map(|s| (*s).to_owned()).collect(),
            ..Args::default()
        };
        let report = run(ws.path(), &args, &Registry::new());
        assert_eq!(report.outcome.status, Status::Skipped, "{strategies:?}");
    }
}

#[test]
fn the_summary_counts_inflight_and_a_plan_failure_keeps_its_own_code() {
    let ws = workspace();
    let report = run(ws.path(), &Args::default(), &Registry::new());
    assert_eq!(
        *at(&report.outcome.data["summary"], "inflight"),
        Json::from(0usize)
    );
    // A dry run that fails: exit 2, and the code the dry run gives it.
    let args = Args {
        strategies: vec!["STAGING".into()],
        ..Args::default()
    };
    let report = run(ws.path(), &args, &Registry::new());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let failure = report.outcome.failure.as_ref().unwrap();
    assert!(failure.code.starts_with("usage_"), "{}", failure.code);
    assert_eq!(failure.argument.as_deref(), Some("--strategy"));
    // A rule file that does not read keeps its own code.
    let broken = workspace();
    std::fs::write(
        broken.path().join("objects/rules/broken.yaml"),
        "- not\n- a mapping\n",
    )
    .unwrap();
    let report = run(broken.path(), &Args::default(), &Registry::new());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(report.outcome.failure.as_ref().unwrap().code, "yaml_parse");
}

#[test]
fn several_platforms_are_the_union_and_a_repeat_counts_once() {
    let ws = workspace();
    let compare = |platforms: &[&str]| {
        let args = Args {
            platforms: platforms.iter().map(|name| (*name).to_owned()).collect(),
            ..Args::default()
        };
        run(ws.path(), &args, &Registry::new())
    };
    let objects = |report: &opentide_cli::commands::Report| {
        at(&report.outcome.data["summary"], "objects").clone()
    };
    let all = compare(&[]);
    assert_eq!(objects(&all), Json::from(9usize));
    // The platform given twice is compared once.
    assert_eq!(objects(&compare(&["datadog", "datadog"])), objects(&all));
    // A second platform adds its objects and takes none of the first's away;
    // the workspace has no Sentinel rule to add.
    let union = compare(&["datadog", "sentinel"]);
    assert_eq!(objects(&union), objects(&all));
    assert_eq!(
        union.outcome.data["platforms"],
        all.outcome.data["platforms"]
    );
    // The platform not named is not compared.
    let other = compare(&["sentinel", "splunk"]);
    assert_eq!(objects(&other), Json::from(0usize));
}

/// The `deploy-bodies` workspace with Sentinel and Elastic rules beside its
/// Datadog ones, and a Defender rule that does not compile (its schedule is
/// missing), on a tenant whose credential is not set.
fn three_platform_workspace() -> tempfile::TempDir {
    let ws = workspace();
    let tenants =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-tenants");
    let rules = ws.path().join("objects/rules");
    let configs = ws.path().join(".opentide/configurations/platforms");
    for (config, rule) in [
        ("sentinel", "sentinel-a-create"),
        ("elastic", "elastic-a-create"),
        ("microsoft_defender", "microsoft-defender-a-create"),
    ] {
        std::fs::copy(
            tenants.join(format!(".opentide/configurations/platforms/{config}.toml")),
            configs.join(format!("{config}.toml")),
        )
        .unwrap();
        std::fs::copy(
            tenants.join(format!("objects/rules/{rule}.yaml")),
            rules.join(format!("{rule}.yaml")),
        )
        .unwrap();
    }
    let broken = rules.join("microsoft-defender-a-create.yaml");
    let text = std::fs::read_to_string(&broken).unwrap();
    let mut broken_text = String::new();
    for line in text.lines() {
        if !matches!(line.trim_start(), "schedule:" | "frequency: 1H") {
            broken_text.push_str(line);
            broken_text.push('\n');
        }
    }
    std::fs::write(&broken, broken_text).unwrap();
    ws
}

#[test]
fn the_dry_run_plans_only_the_platforms_asked_for() {
    let ws = three_platform_workspace();
    let compare = |platforms: &[&str]| {
        let args = Args {
            platforms: platforms.iter().map(|name| (*name).to_owned()).collect(),
            ..Args::default()
        };
        run(ws.path(), &args, &Registry::new())
    };
    let named = |report: &opentide_cli::commands::Report| -> Vec<String> {
        let mut found: Vec<String> = report.outcome.data["findings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| at(row, "platform").as_str().unwrap_or_default().to_owned())
            .collect();
        found.sort();
        found.dedup();
        found
    };
    let report = compare(&["sentinel", "datadog"]);
    assert_eq!(
        report.outcome.failure.as_ref().map(|f| &f.code),
        None,
        "{:?}",
        report.outcome
    );
    assert_ne!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(named(&report), ["datadog", "sentinel"]);
    // The platform not asked for is not planned: no warning names it.
    let text = format!("{:?}", report.outcome);
    assert!(!text.contains("DEFENDER_CLIENT_SECRET"), "{text}");
    // Every platform is planned when none is named, the broken one with it: the filter is the dry
    // run's, not the report's (its rule is reported not compiled, #4223).
    assert_eq!(
        named(&compare(&[])),
        ["datadog", "elastic", "microsoft_defender", "sentinel"]
    );
    assert_eq!(named(&compare(&["elastic"])), ["elastic"]);
}

/// A rule that does not compile, where no finding can carry it, stops the run as a failed plan,
/// exit 2, never `passed` or `skipped` (#4223): on a platform with no tenant, or left out by
/// `--kind`.
#[test]
fn a_rule_not_compiled_that_no_finding_carries_fails_the_plan() {
    let tenantless = three_platform_workspace();
    let config = tenantless
        .path()
        .join(".opentide/configurations/platforms/microsoft_defender.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let (platform, _) = text.split_once("[[tenants]]").unwrap();
    std::fs::write(&config, platform).unwrap();
    let report = run(tenantless.path(), &Args::default(), &Registry::new());
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Usage,
        "{:?}",
        report.outcome
    );
    assert_ne!(report.outcome.status, Status::Passed);
    let filtered = three_platform_workspace();
    let report = run(
        filtered.path(),
        &Args {
            kinds: vec!["sysdig_policy_membership".into()],
            ..Args::default()
        },
        &Registry::new(),
    );
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Usage,
        "{:?}",
        report.outcome
    );
    assert_ne!(report.outcome.status, Status::Skipped);
}

/// A rule refused before it was planned (`external_id_in_rule`) beside one that does not
/// compile fails the plan, exit 2: only rules that did not compile let the comparison run.
#[test]
fn a_refused_rule_beside_one_not_compiled_fails_the_plan() {
    let ws = three_platform_workspace();
    let refused = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../tests/golden/fixtures/deploy-tenants/objects/rules/microsoft-defender-a-create.yaml",
    ))
    .unwrap()
    .replace("0000000000d1", "0000000000d2")
    .replace(
        "    status: STAGING\n",
        "    status: STAGING\n    rule_id: 7\n",
    );
    std::fs::write(ws.path().join("objects/rules/refused.yaml"), refused).unwrap();
    let report = run(ws.path(), &Args::default(), &Registry::new());
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Usage,
        "{:?}",
        report.outcome
    );
}

/// A rule that does not compile for its platform is reported on each of its tenants as not
/// compiled, with the compiler's code, and every other rule is still read back (#4223): the run is
/// never in sync with it, and exits 1, not 2.
#[test]
fn a_rule_that_does_not_compile_is_reported_and_the_rest_is_compared() {
    let ws = three_platform_workspace();
    let asked = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Scripted {
            asked: Arc::clone(&asked),
        }))
        .unwrap();
    let report = run(ws.path(), &Args::default(), &registry);
    // Never a pass: exit 1, as drift found (which the scripted tenant also reports) or as
    // incomplete, never exit 2.
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Failure,
        "{:?}",
        report.outcome
    );
    assert_ne!(report.outcome.status, Status::Passed);
    assert!(
        matches!(
            report
                .outcome
                .failure
                .as_ref()
                .map(|failure| failure.code.as_str()),
            Some("drift_found" | "drift_incomplete")
        ),
        "{:?}",
        report.outcome.failure
    );
    let rows = report.outcome.data["findings"].as_array().unwrap();
    let defender: Vec<(&str, &str)> = rows
        .iter()
        .filter(|row| at(row, "platform").as_str() == Some("microsoft_defender"))
        .map(|row| {
            (
                at(row, "state").as_str().unwrap(),
                at(row, "reason").as_str().unwrap(),
            )
        })
        .collect();
    assert!(!defender.is_empty());
    // The compiler's message, with the rule's file, is a warning: the reason is fixed.
    let warnings = format!("{:?}", report.warnings);
    assert!(
        warnings.contains("objects/rules/microsoft-defender-a-create.yaml: rule not compiled"),
        "{warnings}"
    );
    for (state, reason) in &defender {
        assert_eq!(*state, "unreadable");
        assert!(reason.starts_with("rule not compiled ("), "{reason}");
        assert!(reason.ends_with(')'), "{reason}");
    }
    // The Datadog rules were read back exactly as in a run that plans Datadog alone.
    let on = |rows: &[Json], platform: &str| -> Vec<Json> {
        rows.iter()
            .filter(|row| at(row, "platform").as_str() == Some(platform))
            .cloned()
            .collect()
    };
    let alone = run(
        ws.path(),
        &Args {
            platforms: vec!["datadog".into()],
            ..Args::default()
        },
        &registry,
    );
    let datadog = on(rows, "datadog");
    assert!(!datadog.is_empty());
    assert_eq!(
        datadog,
        on(
            alone.outcome.data["findings"].as_array().unwrap(),
            "datadog"
        )
    );
    assert!(!asked.lock().unwrap().is_empty());
}

/// A `--tenant` that no platform in scope configures is a usage error, as it
/// is for `opentide query` and `backtest`, not a run that compares nothing
/// and passes.
#[test]
fn a_tenant_no_platform_in_scope_configures_is_a_usage_error() {
    let ws = workspace();
    let cases: [(&[&str], &str, Option<&str>); 2] = [
        (&[], "usa", Some("us")),
        // Configured, but not for the platform in scope.
        (&["sentinel"], "eu", None),
    ];
    for (platforms, tenant, suggestion) in cases {
        let args = Args {
            platforms: platforms.iter().map(|name| (*name).to_owned()).collect(),
            tenants: vec![tenant.to_owned()],
            ..Args::default()
        };
        let report = run(ws.path(), &args, &Registry::new());
        assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{tenant}");
        let failure = report.outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, "usage_invalid_value", "{tenant}");
        assert_eq!(failure.argument.as_deref(), Some("--tenant"), "{tenant}");
        assert_eq!(failure.suggestion.as_deref(), suggestion, "{tenant}");
        assert!(failure.message.contains(tenant), "{}", failure.message);
    }
    // A configured tenant is compared, whatever its platform's name.
    let args = Args {
        tenants: vec!["eu".to_owned()],
        ..Args::default()
    };
    let report = run(ws.path(), &args, &Registry::new());
    assert_ne!(report.outcome.exit_code, ExitCode::Usage);
}

/// A Datadog whose read, or the notes read after it, panics.
struct Panicking {
    in_notes: bool,
}

impl Auditor for Panicking {
    fn audit<'a>(
        &'a self,
        _: TenantContext<'a>,
        _: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let in_notes = self.in_notes;
        Box::pin(async move {
            assert!(in_notes, "a read that panics");
            Ok(Audit::without_held(
                AuditState::Drifted,
                vec![Difference {
                    path: "isEnabled".into(),
                    kind: Kind::Changed,
                    expected: Some(Json::Bool(false)),
                    observed: Some(Json::Bool(true)),
                }],
            ))
        })
    }

    fn notes<'a>(
        &'a self,
        _: TenantContext<'a>,
        _: &'a AuditRequest,
    ) -> BoxFuture<'a, Vec<&'static str>> {
        Box::pin(async { panic!("notes that panic") })
    }
}

impl Platform for Panicking {
    fn id(&self) -> &'static str {
        "datadog"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
}

/// Each distinct (state, reason) of the findings.
fn outcomes(report: &opentide_cli::commands::Report) -> Vec<(String, String)> {
    let mut rows: Vec<(String, String)> = report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let text = |key: &str| at(row, key).as_str().unwrap_or_default().to_owned();
            (text("state"), text("reason"))
        })
        .collect();
    rows.sort();
    rows.dedup();
    rows
}

#[test]
fn a_read_that_panics_is_an_unreadable_object_and_notes_that_panic_are_none() {
    let ws = workspace();
    let check = |in_notes: bool| {
        let mut registry = Registry::new();
        registry.register(Box::new(Panicking { in_notes })).unwrap();
        run(ws.path(), &Args::default(), &registry)
    };
    let row = |state: &str, reason: &str| (state.to_owned(), reason.to_owned());
    assert_eq!(
        outcomes(&check(false)),
        [
            row("not_deployed", ""),
            row("unreadable", "read stopped unexpectedly")
        ]
    );
    // The verdict stands, with no note beside it.
    let report = check(true);
    assert_eq!(
        outcomes(&report),
        [row("drifted", ""), row("not_deployed", "")]
    );
    for found in report.outcome.data["findings"].as_array().unwrap() {
        assert_eq!(
            found.get("notes"),
            Some(&Json::Array(Vec::new())),
            "{found:?}"
        );
    }
}

#[test]
fn ctrl_c_before_a_tenant_is_opened_leaves_its_rules_not_reached() {
    let ws = workspace();
    let env = env();
    let pressed = || true;
    let repo = ws.path().to_string_lossy().into_owned();
    let mut registry = Registry::new();
    registry
        .register(Box::new(Panicking { in_notes: false }))
        .unwrap();
    let report = output_schema::checked(run_with(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &pressed,
            now: jiff::Timestamp::now(),
        },
        &registry,
    ));
    assert_eq!(
        outcomes(&report),
        [("not_reached".to_owned(), "interrupted".to_owned())]
    );
}

#[test]
fn a_record_of_applied_exclusions_that_does_not_read_is_a_warning() {
    let ws = workspace();
    let platform = Panicking { in_notes: true };
    // A directory is where the record of the drifted rule would be.
    let uuid = "00000000-0000-4000-8051-000000000002";
    std::fs::create_dir_all(opentide_workspace::state::exclusions::path(ws.path(), uuid)).unwrap();
    let mut registry = Registry::new();
    registry.register(Box::new(platform)).unwrap();
    let report = run(ws.path(), &Args::default(), &registry);
    let said: Vec<&String> = report
        .warnings
        .iter()
        .filter(|warning| warning.contains("applied exclusions"))
        .collect();
    assert!(
        said.iter().any(|warning| warning.starts_with(
            "Datadog disabled on one tenant: its record of applied exclusions does not read: "
        )),
        "{:?}",
        report.warnings
    );
}
