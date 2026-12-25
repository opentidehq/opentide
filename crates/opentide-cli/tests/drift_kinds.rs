//! `opentide drift` over the objects of Sysdig that are not rules, through a
//! scripted read-back (`KindAuditor`): how a failed read ends the tenant's
//! reads or does not. The connectors' own reads are held by their unit tests
//! (`opentide_connectors::sysdig::kinds`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, AuditState, Auditor, BoxFuture, KindAuditor,
    KindFinding, KindRequest, Platform, TenantContext,
};

/// A Sysdig whose every read of an object other than a rule fails with
/// `error`, and which keeps the policy of each read it was asked.
struct Failing {
    error: AuditError,
    asked: Arc<Mutex<Vec<i64>>>,
}

impl KindAuditor for Failing {
    fn audit_kind<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a KindRequest,
    ) -> BoxFuture<'a, Result<Vec<KindFinding>, AuditError>> {
        let policy = request
            .input
            .get("policy")
            .and_then(Json::as_i64)
            .unwrap_or_default();
        self.asked.lock().unwrap().push(policy);
        let error = self.error;
        Box::pin(async move { Err(error) })
    }
}

impl Platform for Failing {
    fn id(&self) -> &'static str {
        "sysdig"
    }

    fn kind_auditor(&self) -> Option<&dyn KindAuditor> {
        Some(self)
    }
}

/// A Sysdig whose read of an object other than a rule panics.
struct Panicking;

impl KindAuditor for Panicking {
    fn audit_kind<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a KindRequest,
    ) -> BoxFuture<'a, Result<Vec<KindFinding>, AuditError>> {
        Box::pin(async { panic!("a read that panics") })
    }
}

impl Platform for Panicking {
    fn id(&self) -> &'static str {
        "sysdig"
    }

    fn kind_auditor(&self) -> Option<&dyn KindAuditor> {
        Some(self)
    }
}

/// A Sysdig that holds every policy under the name the repository gives it.
struct InSync;

impl KindAuditor for InSync {
    fn audit_kind<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a KindRequest,
    ) -> BoxFuture<'a, Result<Vec<KindFinding>, AuditError>> {
        let key = Json::object([(
            "policy_id",
            Json::str(
                request
                    .input
                    .get("policy")
                    .and_then(Json::as_i64)
                    .unwrap_or_default()
                    .to_string(),
            ),
        )]);
        Box::pin(async move {
            Ok(vec![KindFinding {
                key,
                remote_id: None,
                audit: Audit {
                    found: None,
                    state: AuditState::InSync,
                    held: None,
                    differences: Vec::new(),
                },
                notes: Vec::new(),
            }])
        })
    }
}

impl Platform for InSync {
    fn id(&self) -> &'static str {
        "sysdig"
    }

    fn kind_auditor(&self) -> Option<&dyn KindAuditor> {
        Some(self)
    }
}

/// A workspace with Sysdig on, one tenant `eu3` and two policies (7 and 8)
/// the setup names, and Datadog on with a tenant of its own.
fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sysdig.toml"),
        "[platform]\nenabled = true\nname = \"Sysdig\"\n\n[[tenants]]\nname = \"eu3\"\n\
         [tenants.setup]\nurl = \"https://sysdig.invalid\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\n\
         [[tenants.setup.policies]]\nid = 7\nname = \"Managed detections\"\n\n\
         [[tenants.setup.policies]]\nid = 8\nname = \"Tunings\"\n",
    )
    .unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    dir
}

fn run(ws: &Path, args: &Args, registry: &Registry) -> opentide_cli::commands::Report {
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN", "sysdig-stand-in-token-0123")]);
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
            now: jiff::Timestamp::now(),
        },
        registry,
    )
}

fn names() -> Args {
    Args {
        kinds: vec!["sysdig_policy_name".to_owned()],
        ..Args::default()
    }
}

fn failing(error: AuditError) -> (Registry, Arc<Mutex<Vec<i64>>>) {
    let asked = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Failing {
            error,
            asked: Arc::clone(&asked),
        }))
        .unwrap();
    (registry, asked)
}

fn count(report: &opentide_cli::commands::Report, state: &str) -> Json {
    report.outcome.data["summary"]
        .get(state)
        .unwrap_or_else(|| panic!("no {state} in the summary"))
        .clone()
}

/// A failure of the tenant marks that object and the rest of the tenant
/// `not_reached` and sends no further read to it; a refusal of one read, an
/// unreadable answer and a crash are the object's, and the next is read.
#[test]
fn a_failure_of_the_tenant_ends_the_reads_of_its_kinds_and_one_of_the_object_does_not() {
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
        let (registry, asked) = failing(AuditError::new(class));
        let report = run(ws.path(), &names(), &registry);
        assert_eq!(*asked.lock().unwrap(), vec![7], "{class:?}");
        assert_eq!(count(&report, "objects"), Json::from(2usize), "{class:?}");
        assert_eq!(
            count(&report, "not_reached"),
            Json::from(2usize),
            "{class:?}"
        );
        assert_eq!(
            count(&report, "unreadable"),
            Json::from(0usize),
            "{class:?}"
        );
    }
    for error in [
        AuditError::answered(400),
        AuditError::answered(503),
        AuditError::new(AuditFailure::Unreadable),
        AuditError::new(AuditFailure::Crashed),
    ] {
        let (registry, asked) = failing(error);
        let report = run(ws.path(), &names(), &registry);
        assert_eq!(*asked.lock().unwrap(), vec![7, 8], "{error:?}");
        assert_eq!(
            count(&report, "unreadable"),
            Json::from(2usize),
            "{error:?}"
        );
        assert_eq!(
            count(&report, "not_reached"),
            Json::from(0usize),
            "{error:?}"
        );
    }
}

/// The kinds of Sysdig are read when no platform is named or Sysdig is, and
/// not when only another is.
#[test]
fn the_kinds_of_sysdig_follow_the_platforms_the_run_names() {
    let ws = workspace();
    for (platforms, read) in [
        (vec![], true),
        (vec!["sysdig"], true),
        (vec!["datadog", "sysdig"], true),
        (vec!["datadog"], false),
    ] {
        let mut registry = Registry::new();
        registry.register(Box::new(InSync)).unwrap();
        let args = Args {
            platforms: platforms.iter().map(|name| (*name).to_owned()).collect(),
            ..names()
        };
        let report = run(ws.path(), &args, &registry);
        assert_eq!(
            count(&report, "objects"),
            Json::from(if read { 2usize } else { 0 }),
            "{platforms:?}"
        );
        assert_eq!(
            count(&report, "in_sync"),
            Json::from(if read { 2usize } else { 0 }),
            "{platforms:?}"
        );
    }
}

/// A Sysdig that holds every policy under the name the repository gives it
/// and counts the runs it was told to begin.
struct Counting {
    begun: Arc<AtomicUsize>,
}

impl Auditor for Counting {
    fn begin_run(&self) {
        self.begun.fetch_add(1, Ordering::SeqCst);
    }

    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        Box::pin(async { Err(AuditError::new(AuditFailure::Crashed)) })
    }
}

impl KindAuditor for Counting {
    fn audit_kind<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a KindRequest,
    ) -> BoxFuture<'a, Result<Vec<KindFinding>, AuditError>> {
        InSync.audit_kind(cx, request)
    }
}

impl Platform for Counting {
    fn id(&self) -> &'static str {
        "sysdig"
    }

    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }

    fn kind_auditor(&self) -> Option<&dyn KindAuditor> {
        Some(self)
    }
}

/// A run that reads only the objects of Sysdig that are not rules, with no
/// Sysdig rule to begin the run, begins it before any tenant is read: once,
/// so that the tenant is read afresh and not twice over.
#[test]
fn a_run_of_kinds_alone_begins_the_sysdig_run_once() {
    let ws = workspace();
    let begun = Arc::new(AtomicUsize::new(0));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Counting {
            begun: Arc::clone(&begun),
        }))
        .unwrap();
    let report = run(ws.path(), &names(), &registry);
    assert_eq!(count(&report, "in_sync"), Json::from(2usize));
    assert_eq!(begun.load(Ordering::SeqCst), 1);
}

/// A run that reads a Sysdig rule and the objects of Sysdig that are not
/// rules begins the Sysdig run once, as the rule's read: the objects' reads
/// do not begin it again, which would forget what the rule's read read.
#[test]
fn a_run_of_a_sysdig_rule_and_its_kinds_begins_the_sysdig_run_once() {
    let ws = workspace();
    std::fs::write(
        ws.path().join("objects/rules/shell.yaml"),
        "name: Shell in a container\nmetadata:\n  uuid: 00000000-0000-4000-8099-000000000310\n  \
         schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
         tlp: clear\ndescription: Alerts.\nresponse:\n  alert_severity: High\nconfigurations:\n  \
         sysdig:\n    schema: platform::sysdig::1.1\n    status: PRODUCTION\n    \
         condition: spawned_process and container\n",
    )
    .unwrap();
    let begun = Arc::new(AtomicUsize::new(0));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Counting {
            begun: Arc::clone(&begun),
        }))
        .unwrap();
    let args = Args {
        kinds: vec!["rule".to_owned(), "sysdig_policy_name".to_owned()],
        ..Args::default()
    };
    let report = run(ws.path(), &args, &registry);
    // The rule is planned (and, with no id recorded, not deployed), and the
    // two policies were read.
    assert_eq!(count(&report, "not_deployed"), Json::from(1usize));
    assert_eq!(count(&report, "in_sync"), Json::from(2usize));
    assert_eq!(begun.load(Ordering::SeqCst), 1);
}

#[test]
fn a_read_of_a_policy_name_that_panics_leaves_it_unreadable() {
    let ws = workspace();
    let mut registry = Registry::new();
    registry.register(Box::new(Panicking)).unwrap();
    let report = run(ws.path(), &names(), &registry);
    let reasons: Vec<(String, String)> = report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let text = |key: &str| {
                row.get(key)
                    .and_then(Json::as_str)
                    .unwrap_or_default()
                    .to_owned()
            };
            (text("state"), text("reason"))
        })
        .collect();
    // Each of the two policies the setup names.
    let stopped = (
        "unreadable".to_owned(),
        "read stopped unexpectedly".to_owned(),
    );
    assert_eq!(reasons, [stopped.clone(), stopped]);
}

/// A Sysdig with no read-back of anything.
struct NoReadBack;

impl Platform for NoReadBack {
    fn id(&self) -> &'static str {
        "sysdig"
    }
}

/// The (state, reason) of each finding.
fn outcomes(report: &opentide_cli::commands::Report) -> Vec<(String, String)> {
    report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let text = |key: &str| {
                row.get(key)
                    .and_then(Json::as_str)
                    .unwrap_or_default()
                    .to_owned()
            };
            (text("state"), text("reason"))
        })
        .collect()
}

#[test]
fn objects_a_platform_cannot_read_back_are_unsupported() {
    let ws = workspace();
    let mut registry = Registry::new();
    registry.register(Box::new(NoReadBack)).unwrap();
    let report = run(ws.path(), &names(), &registry);
    let unsupported = ("unsupported".to_owned(), String::new());
    assert_eq!(outcomes(&report), [unsupported.clone(), unsupported]);
}

#[test]
fn ctrl_c_leaves_the_objects_of_a_tenant_not_reached() {
    let ws = workspace();
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN", "sysdig-stand-in-token-0123")]);
    let pressed = || true;
    let repo = ws.path().to_string_lossy().into_owned();
    let (registry, asked) = failing(AuditError::answered(500));
    let report = run_with(
        &names(),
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
    );
    let stopped = ("not_reached".to_owned(), "interrupted".to_owned());
    assert_eq!(outcomes(&report), [stopped.clone(), stopped]);
    assert!(asked.lock().unwrap().is_empty());
}

#[test]
fn a_policy_without_a_name_label_has_nothing_to_compare() {
    let ws = workspace();
    let path = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    let first = "[[tenants.setup.policies]]\nid = 7\n";
    std::fs::write(
        &path,
        text.replace(
            first,
            &format!("[[tenants.setup.policies]]\nid = 9\n\n{first}"),
        ),
    )
    .unwrap();
    let (registry, asked) = failing(AuditError::answered(404));
    let report = run(ws.path(), &names(), &registry);
    assert_eq!(outcomes(&report).len(), 2, "{report:?}");
    assert_eq!(*asked.lock().unwrap(), [7, 8]);
}
