//! Deploy verification (RFC 0034, #4039) through the CLI flow: a scripted
//! platform whose deployer takes every write and whose auditor answers each
//! read-back as the test says, so each verdict, the window, `--strict` and
//! the rows of the document are held without a tenant. The platforms' own
//! comparisons are held by `deploy_verify_platforms.rs` (their real `audit`
//! against the held bodies of the drift parity fixtures).

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::Buffer;

use std::collections::{HashMap, VecDeque};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::commands::deploy_send::{Args, Context, Lines, Pace, Sent, run};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, DeployError, DeployEvent,
    DeployOutcome, DeployRequest, Deployer, Expect, Operation, Platform, TenantContext, deploying,
};
use opentide_connectors::drift::{Difference, Kind};
use opentide_connectors::{ConnectorError, Registry};

const A: &str = "00000000-0000-4000-8099-000000000001";
const B: &str = "00000000-0000-4000-8099-000000000002";
const C: &str = "00000000-0000-4000-8099-000000000003";

/// What a scripted read answers.
#[derive(Clone, Debug)]
enum Answer {
    InSync,
    Drifted(Vec<Difference>),
    Missing,
    Lingering,
    Fail(AuditError),
}

/// A platform whose deployer takes every write (or refuses the rules named
/// in `refuse`) and whose auditor answers the reads of each rule in turn
/// (the last answer is kept), when it has one.
struct Stand {
    id: &'static str,
    audits: bool,
    /// The rule ids written, with their operations.
    writes: Mutex<Vec<(String, Operation)>>,
    /// The reads: rule id, whether the rule was expected gone.
    reads: Mutex<Vec<(String, bool)>>,
    answers: Mutex<HashMap<String, VecDeque<Answer>>>,
    refuse: Vec<String>,
    begun: AtomicUsize,
    /// Run once, on the first write: what changes while the run sends.
    meanwhile: Mutex<Option<Box<dyn FnOnce() + Send>>>,
    /// The id the tenant gives a written rule.
    gives: Option<&'static str>,
    /// What each write says it did.
    events: Vec<DeployEvent>,
    /// The expected body of each read.
    expected: Mutex<Vec<Json>>,
}

impl Stand {
    fn new(id: &'static str, audits: bool) -> Self {
        Self {
            id,
            audits,
            writes: Mutex::default(),
            reads: Mutex::default(),
            answers: Mutex::default(),
            refuse: Vec::new(),
            begun: AtomicUsize::new(0),
            meanwhile: Mutex::default(),
            gives: None,
            events: Vec::new(),
            expected: Mutex::default(),
        }
    }

    /// The reads of *rule* answer *answers* in turn.
    fn answering(self, rule: &str, answers: Vec<Answer>) -> Self {
        self.answers
            .lock()
            .unwrap()
            .insert(rule.to_owned(), answers.into());
        self
    }

    fn reads_of(&self, rule: &str) -> usize {
        self.reads
            .lock()
            .unwrap()
            .iter()
            .filter(|(id, _)| id == rule)
            .count()
    }
}

struct Forward(&'static Stand);

impl Deployer for Stand {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.writes
            .lock()
            .unwrap()
            .push((request.rule_id.clone(), request.operation));
        let refused = self.refuse.contains(&request.rule_id);
        let meanwhile = self.meanwhile.lock().unwrap().take();
        if let Some(meanwhile) = meanwhile {
            meanwhile();
        }
        deploying(async move {
            if refused {
                Err(ConnectorError::Refused {
                    platform: "splunk".into(),
                    tenant: "lab".into(),
                    message: "refused".into(),
                    detail: None,
                    status: Some(400),
                })
            } else {
                let id = self.gives.map(str::to_owned);
                let mut done = DeployOutcome::new(id, request.operation);
                done.events.clone_from(&self.events);
                Ok(done)
            }
        })
    }
}

impl Auditor for Stand {
    fn begin_run(&self) {
        self.begun.fetch_add(1, Ordering::SeqCst);
    }

    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.reads
            .lock()
            .unwrap()
            .push((request.rule_id.clone(), request.expect == Expect::Absent));
        self.expected.lock().unwrap().push(request.body.clone());
        let answer = {
            let mut answers = self.answers.lock().unwrap();
            match answers.get_mut(&request.rule_id) {
                Some(queue) if queue.len() > 1 => queue.pop_front().unwrap(),
                Some(queue) => queue.front().cloned().unwrap_or(Answer::InSync),
                None => Answer::InSync,
            }
        };
        let audit = match answer {
            Answer::InSync => Ok(Audit::without_held(AuditState::InSync, Vec::new())),
            Answer::Drifted(differences) => {
                Ok(Audit::without_held(AuditState::Drifted, differences))
            }
            Answer::Missing => Ok(Audit::without_held(AuditState::Missing, Vec::new())),
            Answer::Lingering => Ok(Audit::without_held(AuditState::Lingering, Vec::new())),
            Answer::Fail(error) => Err(error),
        };
        Box::pin(async move { audit })
    }
}

impl Platform for Forward {
    fn id(&self) -> &str {
        self.0.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }

    fn auditor(&self) -> Option<&dyn Auditor> {
        self.0.audits.then_some(self.0 as &dyn Auditor)
    }
}

fn registry(stand: Stand) -> (Registry, &'static Stand) {
    let stand: &'static Stand = Box::leak(Box::new(stand));
    let mut registry = Registry::new();
    registry.register(Box::new(Forward(stand))).unwrap();
    (registry, stand)
}

fn difference(path: &str, expected: &str, observed: &str) -> Difference {
    Difference {
        path: path.into(),
        kind: Kind::Changed,
        expected: Some(Json::str(expected)),
        observed: Some(Json::str(observed)),
    }
}

/// A rule file of one platform block.
fn rule(name: &str, uuid: &str, block: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  created: \
         2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: {name}.\nresponse:\n  \
         alert_severity: High\nconfigurations:\n{block}"
    )
}

const SPLUNK_SETUP: &str = "url = \"splunk.invalid\"\ntoken = \"token\"\n";
const SPLUNK_BLOCK: &str = "  splunk:\n    status: STAGING\n    query: index=main\n";

/// A workspace whose `platform` has the tenant `lab`, taking PREVIEW and
/// RELEASE runs, and the rules `rules` (file, name, uuid, block).
fn workspace(platform: &str, setup: &str, rules: &[(&str, &str, &str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join(format!("{platform}.toml")),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"lab\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n{setup}"
        ),
    )
    .unwrap();
    let rules_dir = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules_dir).unwrap();
    for (file, name, uuid, block) in rules {
        std::fs::write(rules_dir.join(file), rule(name, uuid, block)).unwrap();
    }
    dir
}

fn splunk_three() -> tempfile::TempDir {
    workspace(
        "splunk",
        SPLUNK_SETUP,
        &[
            ("a.yaml", "First", A, SPLUNK_BLOCK),
            ("b.yaml", "Second", B, SPLUNK_BLOCK),
            ("c.yaml", "Third", C, SPLUNK_BLOCK),
        ],
    )
}

/// A sending run of every rule of `platform`, verified.
fn args(platform: &str) -> Args {
    Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some(platform.to_owned()),
        keep_deprecated: Some(true),
        verify: true,
        ..Args::default()
    }
}

/// A pace that records each wait it is asked for instead of sleeping.
fn recording() -> (Pace, Arc<Mutex<Vec<Duration>>>) {
    let waited = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&waited);
    (
        Pace::new(move |wait| sink.lock().unwrap().push(wait)),
        waited,
    )
}

fn deploy(ws: &Path, args: &Args, registry: &Registry) -> (Sent, String) {
    deploy_interrupted(ws, args, registry, &|| false)
}

fn deploy_interrupted(
    ws: &Path,
    args: &Args,
    registry: &Registry,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> (Sent, String) {
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    deploy_in(ws, args, registry, &env, interrupted)
}

fn deploy_in(
    ws: &Path,
    args: &Args,
    registry: &Registry,
    env: &Env,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> (Sent, String) {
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
            interrupted,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry,
            lines,
            debug: false,
        },
    );
    let text = buffer.text();
    (sent, text)
}

/// The result rows, by rule name.
fn rows(sent: &Sent) -> Vec<Json> {
    sent.result
        .get("results")
        .and_then(Json::as_array)
        .unwrap()
        .clone()
}

fn row<'a>(rows: &'a [Json], name: &str) -> &'a Json {
    rows.iter()
        .find(|row| row.get("name").and_then(Json::as_str) == Some(name))
        .unwrap()
}

fn verification_counts(sent: &Sent) -> [i64; 4] {
    let counts = sent.result.summary.get("verification").unwrap();
    ["verified", "unverified", "unreadable", "unsupported"]
        .map(|key| counts.get(key).and_then(Json::as_i64).unwrap())
}

#[test]
fn every_written_rule_the_tenant_holds_as_sent_is_verified() {
    let ws = splunk_three();
    let (registry, stand) = registry(Stand::new("splunk", true));
    let (sent, text) = deploy(ws.path(), &args("splunk"), &registry);
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert!(
        sent.result.warnings.is_empty(),
        "{:?}",
        sent.result.warnings
    );
    let rows = rows(&sent);
    assert_eq!(rows.len(), 3);
    for row in &rows {
        assert_eq!(row.get("status").and_then(Json::as_str), Some("deployed"));
        assert_eq!(row.get("verified"), Some(&Json::Bool(true)), "{row:?}");
        assert_eq!(
            row.get("verification").and_then(Json::as_str),
            Some("verified")
        );
        assert!(row.get("differences").is_none());
        assert!(row.get("verify_reason").is_none());
    }
    assert_eq!(verification_counts(&sent), [3, 0, 0, 0]);
    // One write and one read each, and the auditor began the run once.
    assert_eq!(stand.writes.lock().unwrap().len(), 3);
    assert_eq!(stand.reads.lock().unwrap().len(), 3);
    assert_eq!(stand.begun.load(Ordering::SeqCst), 1);
    assert!(text.contains("Verifying 3 rules"), "{text}");
    for name in ["First", "Second", "Third"] {
        assert!(
            text.lines()
                .any(|line| line.starts_with(&format!("  ✓ {name} "))
                    && line.ends_with("· verified")),
            "{text}"
        );
    }
}

#[test]
fn a_rule_the_tenant_does_not_hold_is_a_warning_and_is_never_written_again() {
    let ws = splunk_three();
    let drifted = Answer::Drifted(vec![difference("query", "index=main", "index=other")]);
    let (registry, stand) = registry(Stand::new("splunk", true).answering(B, vec![drifted]));
    let (pace, waited) = recording();
    let args = Args {
        pace,
        ..args("splunk")
    };
    let (sent, text) = deploy(ws.path(), &args, &registry);
    // A warning, not a failure.
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert_eq!(sent.result.failure.code, None);
    let rows = rows(&sent);
    let second = row(&rows, "Second");
    assert_eq!(
        second.get("status").and_then(Json::as_str),
        Some("deployed")
    );
    assert_eq!(second.get("verified"), Some(&Json::Bool(false)));
    assert_eq!(
        second.get("verification").and_then(Json::as_str),
        Some("unverified")
    );
    let differences = second.get("differences").and_then(Json::as_array).unwrap();
    assert_eq!(differences.len(), 1);
    assert_eq!(
        differences[0].get("path").and_then(Json::as_str),
        Some("query")
    );
    assert_eq!(
        differences[0].get("observed").and_then(Json::as_str),
        Some("index=other")
    );
    assert!(second.get("verify_reason").is_none());
    assert_eq!(row(&rows, "First").get("verified"), Some(&Json::Bool(true)));
    assert_eq!(verification_counts(&sent), [2, 1, 0, 0]);
    let [warning] = &sent.result.warnings[..] else {
        panic!("{:?}", sent.result.warnings)
    };
    assert!(
        warning.starts_with("deploy_unverified: 1 rule was "),
        "{warning}"
    );
    assert!(warning.contains("Second (splunk / lab)"), "{warning}");
    assert!(text.contains("! Second deployed · unverified"), "{text}");
    assert!(text.contains("differs: query"), "{text}");
    // The rejected rule alone is read again, 1, 2, 4, 8 and 15 s apart, and
    // nothing is written a second time.
    let seconds: Vec<u64> = waited
        .lock()
        .unwrap()
        .iter()
        .map(Duration::as_secs)
        .collect();
    assert_eq!(seconds, [1, 2, 4, 8, 15]);
    assert_eq!(stand.reads_of(B), 6);
    assert_eq!(stand.reads_of(A), 1);
    assert_eq!(stand.reads_of(C), 1);
    assert_eq!(stand.writes.lock().unwrap().len(), 3);
    // Each pass begins the run again: the first, and one for each re-read.
    assert_eq!(stand.begun.load(Ordering::SeqCst), 6);
}

#[test]
fn a_rule_that_is_missing_or_lingering_or_has_no_field_says_why() {
    let ws = splunk_three();
    let (registry, _) = registry(
        Stand::new("splunk", true)
            .answering(A, vec![Answer::Missing])
            .answering(B, vec![Answer::Drifted(Vec::new())]),
    );
    let args = Args {
        pace: recording().0,
        ..args("splunk")
    };
    let (sent, _) = deploy(ws.path(), &args, &registry);
    let rows = rows(&sent);
    let reason = |name: &str| {
        row(&rows, name)
            .get("verify_reason")
            .and_then(Json::as_str)
            .map(str::to_owned)
    };
    assert_eq!(reason("First").as_deref(), Some("missing"));
    assert_eq!(reason("Second").as_deref(), Some("no_field_identified"));
    assert_eq!(reason("Third"), None);
    assert_eq!(verification_counts(&sent), [1, 2, 0, 0]);
}

#[test]
fn strict_fails_a_run_with_an_unverified_rule() {
    let ws = splunk_three();
    let (registry, _) = registry(Stand::new("splunk", true).answering(C, vec![Answer::Missing]));
    let args = Args {
        strict: true,
        pace: recording().0,
        ..args("splunk")
    };
    let (sent, text) = deploy(ws.path(), &args, &registry);
    assert_eq!(sent.result.status, Status::Failed, "{text}");
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("deploy_unverified")
    );
    assert_eq!(sent.report().outcome.exit_code, ExitCode::Failure);
    // The writes stand, and the rows still say so.
    let rows = rows(&sent);
    assert_eq!(
        row(&rows, "Third").get("status").and_then(Json::as_str),
        Some("deployed")
    );
    assert!(
        sent.result
            .message
            .as_deref()
            .unwrap()
            .starts_with("Deployment verification failed (1 unverified)"),
        "{:?}",
        sent.result.message
    );
}

#[test]
fn a_read_that_fails_is_unreadable_never_verified_and_is_not_read_again() {
    let ws = splunk_three();
    let (registry, stand) = registry(
        Stand::new("splunk", true).answering(A, vec![Answer::Fail(AuditError::answered(422))]),
    );
    let (pace, waited) = recording();
    let (sent, text) = deploy(
        ws.path(),
        &Args {
            pace,
            ..args("splunk")
        },
        &registry,
    );
    assert_eq!(sent.result.exit, ExitCode::Success, "{text}");
    let rows = rows(&sent);
    let first = row(&rows, "First");
    assert_eq!(first.get("verified"), Some(&Json::Null));
    assert_eq!(
        first.get("verification").and_then(Json::as_str),
        Some("unreadable")
    );
    assert_eq!(
        first.get("verify_reason").and_then(Json::as_str),
        Some("refused (HTTP 422)")
    );
    assert_eq!(verification_counts(&sent), [2, 0, 1, 0]);
    let [warning] = &sent.result.warnings[..] else {
        panic!("{:?}", sent.result.warnings)
    };
    assert!(
        warning.starts_with("verify_unreadable: 1 rule "),
        "{warning}"
    );
    assert!(
        text.contains("! First deployed · unreadable (refused (HTTP 422))"),
        "{text}"
    );
    // A failed read is final: no window.
    assert!(waited.lock().unwrap().is_empty());
    assert_eq!(stand.reads_of(A), 1);

    // `--strict` turns it into `verify_unreadable`, not `deploy_unverified`.
    let (registry, _) = self::registry(
        Stand::new("splunk", true).answering(A, vec![Answer::Fail(AuditError::answered(422))]),
    );
    let strict = Args {
        strict: true,
        ..args("splunk")
    };
    let (sent, _) = deploy(ws.path(), &strict, &registry);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("verify_unreadable")
    );
}

#[test]
fn a_platform_with_no_read_back_is_unsupported_and_never_fails_strict() {
    let ws = splunk_three();
    let (registry, stand) = registry(Stand::new("splunk", false));
    let strict = Args {
        strict: true,
        ..args("splunk")
    };
    let (sent, text) = deploy(ws.path(), &strict, &registry);
    assert_eq!(sent.result.exit, ExitCode::Success, "{text}");
    assert_eq!(sent.result.status, Status::Completed);
    let rows = rows(&sent);
    for row in &rows {
        assert_eq!(row.get("verified"), Some(&Json::Null));
        assert_eq!(
            row.get("verification").and_then(Json::as_str),
            Some("unsupported")
        );
    }
    assert_eq!(verification_counts(&sent), [0, 0, 0, 3]);
    let [warning] = &sent.result.warnings[..] else {
        panic!("{:?}", sent.result.warnings)
    };
    assert!(
        warning.starts_with("verify_unsupported: 3 rules on splunk"),
        "{warning}"
    );
    assert!(text.contains("· First deployed · not verifiable"), "{text}");
    assert!(stand.reads.lock().unwrap().is_empty());
}

#[test]
fn a_rule_the_tenant_comes_to_hold_within_the_window_is_verified() {
    let ws = splunk_three();
    // B is rejected twice, then held; the other rules are read once.
    let stale = Answer::Drifted(vec![difference("query", "index=main", "index=old")]);
    let (registry, stand) = registry(
        Stand::new("splunk", true).answering(B, vec![stale.clone(), stale, Answer::InSync]),
    );
    let (pace, waited) = recording();
    let (sent, text) = deploy(
        ws.path(),
        &Args {
            pace,
            ..args("splunk")
        },
        &registry,
    );
    assert!(
        sent.result.warnings.is_empty(),
        "{:?}",
        sent.result.warnings
    );
    let rows = rows(&sent);
    assert_eq!(
        row(&rows, "Second").get("verified"),
        Some(&Json::Bool(true))
    );
    assert_eq!(verification_counts(&sent), [3, 0, 0, 0]);
    let seconds: Vec<u64> = waited
        .lock()
        .unwrap()
        .iter()
        .map(Duration::as_secs)
        .collect();
    assert_eq!(seconds, [1, 2], "{text}");
    assert_eq!(stand.reads_of(B), 3);
    assert_eq!(stand.reads_of(A), 1);
    assert_eq!(stand.writes.lock().unwrap().len(), 3);
}

#[test]
fn ctrl_c_stops_the_waiting_and_leaves_the_rule_unreadable() {
    let ws = splunk_three();
    let (registry, stand) =
        registry(Stand::new("splunk", true).answering(B, vec![Answer::Missing]));
    let pressed = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&pressed);
    let waited = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&waited);
    // Ctrl-C comes during the first wait.
    let pace = Pace::new(move |_| {
        counted.fetch_add(1, Ordering::SeqCst);
        flag.store(true, Ordering::SeqCst);
    });
    let watch = Arc::clone(&pressed);
    let (sent, _) = deploy_interrupted(
        ws.path(),
        &Args {
            pace,
            ..args("splunk")
        },
        &registry,
        &move || watch.load(Ordering::SeqCst),
    );
    assert_eq!(waited.load(Ordering::SeqCst), 1);
    assert_eq!(stand.reads_of(B), 1);
    let rows = rows(&sent);
    let second = row(&rows, "Second");
    assert_eq!(second.get("verified"), Some(&Json::Null));
    assert_eq!(
        second.get("verify_reason").and_then(Json::as_str),
        Some("interrupted")
    );
    assert_eq!(verification_counts(&sent), [2, 0, 1, 0]);
}

#[test]
fn no_verify_reads_nothing_and_the_rows_say_null() {
    let ws = splunk_three();
    let (registry, stand) = registry(Stand::new("splunk", true));
    let off = Args {
        verify: false,
        ..args("splunk")
    };
    let (sent, text) = deploy(ws.path(), &off, &registry);
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert!(stand.reads.lock().unwrap().is_empty());
    assert_eq!(stand.begun.load(Ordering::SeqCst), 0);
    assert_eq!(stand.writes.lock().unwrap().len(), 3);
    for row in rows(&sent) {
        assert_eq!(row.get("verified"), Some(&Json::Null));
        assert!(row.get("verification").is_none());
    }
    assert!(sent.result.summary.get("verification").is_none());
    assert!(sent.result.warnings.is_empty());
    assert!(!text.contains("Verifying"), "{text}");
}

#[test]
fn a_rule_that_failed_is_not_read_and_the_others_are() {
    let ws = splunk_three();
    let mut stand = Stand::new("splunk", true);
    // Splunk's deployer is addressed by the rule's name.
    stand.refuse = vec!["Second".to_owned()];
    let (registry, stand) = registry(stand);
    let (sent, text) = deploy(ws.path(), &args("splunk"), &registry);
    assert_eq!(sent.result.status, Status::Failed, "{text}");
    let rows = rows(&sent);
    assert_eq!(
        row(&rows, "Second").get("status").and_then(Json::as_str),
        Some("failed")
    );
    assert_eq!(row(&rows, "Second").get("verified"), Some(&Json::Null));
    assert!(row(&rows, "Second").get("verification").is_none());
    assert_eq!(stand.reads_of(B), 0);
    assert_eq!(stand.reads_of(A), 1);
    assert_eq!(stand.reads_of(C), 1);
    assert_eq!(verification_counts(&sent), [2, 0, 0, 0]);
}

#[test]
fn a_difference_names_no_identifier_of_the_tenant() {
    let ws = splunk_three();
    let leaking = Answer::Drifted(vec![difference(
        "query",
        "index=main",
        "search on splunk.invalid with token",
    )]);
    let (registry, _) = registry(Stand::new("splunk", true).answering(A, vec![leaking]));
    let (sent, text) = deploy(
        ws.path(),
        &Args {
            pace: recording().0,
            ..args("splunk")
        },
        &registry,
    );
    let rows = rows(&sent);
    let observed = row(&rows, "First")
        .get("differences")
        .and_then(Json::as_array)
        .unwrap()[0]
        .get("observed")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    assert!(!observed.contains("splunk.invalid"), "{observed}");
    assert!(!text.contains("splunk.invalid"), "{text}");
}

/// A Sentinel One rule to delete, whose id deployment state holds before the
/// run and drops with the delete.
#[test]
fn a_delete_is_verified_absent_under_the_id_state_held_before_the_run() {
    const S1_SETUP: &str =
        "ssl = true\nurl = \"https://s1.invalid\"\naccount_id = 1001\napi_token = \"token\"\n";
    let block = "  sentinel_one:\n    status: REMOVED\n    condition:\n      type: Single Event\n      \
                 single_event:\n        query: src.process.name = 'cmd.exe'\n    response:\n      \
                 treat_as_threat: Malicious\n      network_quarantine: false\n";
    let ws = workspace("sentinel_one", S1_SETUP, &[("a.yaml", "Gone", A, block)]);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{A}.json")),
        format!(
            "{{\"object_uuid\": \"{A}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \"4242\"}}}}, \
             \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let (registry, stand) =
        registry(Stand::new("sentinel_one", true).answering("4242", vec![Answer::Lingering]));
    let (pace, waited) = recording();
    let (sent, text) = deploy(
        ws.path(),
        &Args {
            pace,
            ..args("sentinel_one")
        },
        &registry,
    );
    let rows = rows(&sent);
    assert_eq!(
        rows[0].get("action").and_then(Json::as_str),
        Some("delete"),
        "{text}"
    );
    // The id was read before the delete dropped it, and the rule was expected
    // gone.
    assert!(
        !states.join(format!("{A}.json")).exists()
            || !std::fs::read_to_string(states.join(format!("{A}.json")))
                .unwrap()
                .contains("4242")
    );
    assert_eq!(stand.reads.lock().unwrap()[0], ("4242".to_owned(), true));
    // It lingers: unverified, with the reason, after the whole window.
    assert_eq!(rows[0].get("verified"), Some(&Json::Bool(false)));
    assert_eq!(
        rows[0].get("verify_reason").and_then(Json::as_str),
        Some("lingering")
    );
    assert_eq!(waited.lock().unwrap().len(), 5);
    assert_eq!(stand.writes.lock().unwrap().len(), 1);

    // Gone from the tenant: verified.
    let ws = workspace("sentinel_one", S1_SETUP, &[("a.yaml", "Gone", A, block)]);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{A}.json")),
        format!(
            "{{\"object_uuid\": \"{A}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \"4242\"}}}}, \
             \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let (registry, stand) = self::registry(Stand::new("sentinel_one", true));
    let (sent, text) = deploy(ws.path(), &args("sentinel_one"), &registry);
    assert_eq!(rows_verified(&sent), [Some(true)], "{text}");
    assert_eq!(stand.reads.lock().unwrap().len(), 1);
}

/// #4647: a pull request's run keeps a rule's id in the inflight id record,
/// not in the shard, and its rules are read back under that id.
#[test]
fn a_pull_requests_rule_is_verified_under_the_id_its_record_holds() {
    const S1_SETUP: &str =
        "url = \"https://s1.invalid\"\naccount_id = 1001\napi_token = \"token\"\n";
    let block = "  sentinel_one:\n    status: STAGING\n    condition:\n      type: Single Event\n      \
                 single_event:\n        query: src.process.name = 'cmd.exe'\n    response:\n      \
                 treat_as_threat: Malicious\n      network_quarantine: false\n";
    let ws = workspace("sentinel_one", S1_SETUP, &[("a.yaml", "Staged", A, block)]);
    let records = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&records).unwrap();
    std::fs::write(
        records.join(format!("{A}.json")),
        format!(
            "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \"{A}\", \
             \"platforms\": {{\"sentinel_one\": {{\"lab\": \"4242\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    let event = ws.path().join("event.json");
    std::fs::write(
        &event,
        "{\"pull_request\": {\"number\": 41, \"html_url\": \"https://github.com/o/r/pull/41\"}}",
    )
    .unwrap();
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_EVENT_PATH", event.to_str().unwrap()),
    ]);
    let (registry, stand) = registry(Stand::new("sentinel_one", true));
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        ..args("sentinel_one")
    };
    let (sent, text) = deploy_in(ws.path(), &args, &registry, &env, &|| false);
    assert_eq!(rows_verified(&sent), [Some(true)], "{text}");
    assert_eq!(
        *stand.reads.lock().unwrap(),
        [("4242".to_owned(), false)],
        "{text}"
    );
}

fn rows_verified(sent: &Sent) -> Vec<Option<bool>> {
    rows(sent)
        .iter()
        .map(|row| row.get("verified").and_then(Json::as_bool))
        .collect()
}

#[test]
fn a_failure_of_the_tenant_ends_its_reads_and_leaves_every_rule_unreadable() {
    let ws = splunk_three();
    let (registry, stand) = registry(
        Stand::new("splunk", true).answering(A, vec![Answer::Fail(AuditError::answered(403))]),
    );
    let (sent, _) = deploy(ws.path(), &args("splunk"), &registry);
    assert_eq!(verification_counts(&sent), [0, 0, 3, 0]);
    // One read: no further request goes to a tenant that refused the first.
    assert_eq!(stand.reads.lock().unwrap().len(), 1);
    for row in rows(&sent) {
        assert_eq!(
            row.get("verify_reason").and_then(Json::as_str),
            Some("credentials refused (HTTP 403)")
        );
    }
}

/// A run a rule failed keeps its failure under `--strict`: an unverified
/// rule is a warning beside it, not the reason the run failed.
#[test]
fn strict_keeps_the_failure_of_a_run_that_already_failed() {
    let ws = splunk_three();
    let mut stand = Stand::new("splunk", true).answering(C, vec![Answer::Missing]);
    stand.refuse = vec!["Second".to_owned()];
    let (registry, _) = registry(stand);
    let args = Args {
        strict: true,
        pace: recording().0,
        ..args("splunk")
    };
    let (sent, text) = deploy(ws.path(), &args, &registry);
    assert_eq!(sent.result.status, Status::Failed, "{text}");
    assert_eq!(sent.result.failure.code.as_deref(), Some("issues_found"));
    assert!(
        sent.result
            .message
            .as_deref()
            .unwrap()
            .starts_with("Deployment failed"),
        "{:?}",
        sent.result.message
    );
    assert!(
        sent.result
            .warnings
            .iter()
            .any(|warning| warning.starts_with("deploy_unverified: ")),
        "{:?}",
        sent.result.warnings
    );
}

/// The rows' verification and the reason of each.
fn read_backs(sent: &Sent) -> Vec<(String, String)> {
    rows(sent)
        .iter()
        .map(|row| {
            let text = |key| {
                row.get(key)
                    .and_then(Json::as_str)
                    .unwrap_or_default()
                    .to_owned()
            };
            (text("verification"), text("verify_reason"))
        })
        .collect()
}

/// A rule file that stops reading while the run sends: the expected bodies
/// cannot be compiled, and each row says so instead of being verified.
#[test]
fn bodies_that_cannot_be_compiled_after_the_writes_are_unreadable() {
    let ws = splunk_three();
    let file = ws.path().join("objects/rules/b.yaml");
    let stand = Stand::new("splunk", true);
    *stand.meanwhile.lock().unwrap() = Some(Box::new(move || {
        std::fs::write(file, "- not a rule\n").unwrap();
    }));
    let (registry, stand) = registry(stand);
    let (sent, text) = deploy(ws.path(), &args("splunk"), &registry);
    assert!(stand.reads.lock().unwrap().is_empty(), "{text}");
    let read = read_backs(&sent);
    assert_eq!(read.len(), 3, "{text}");
    assert!(
        read.iter().all(|(verdict, reason)| verdict == "unreadable"
            && reason.starts_with("the expected bodies could not be compiled: ")
            && reason.ends_with(B)),
        "{read:?}"
    );
}

/// The stop bound an update left on the rule is part of what the rule is
/// expected to be, not a difference.
#[test]
fn a_stop_bound_the_run_kept_is_expected_of_the_rule() {
    let block = "  crowdstrike:\n    schema: platform::crowdstrike::1.0\n    status: STAGING\n    \
                 schedule:\n      frequency: 1h\n      lookback: 2h\n    query: 'aid=*'\n    \
                 details:\n      trigger: verbose\n      outcome: detection\n";
    let ws = workspace(
        "crowdstrike",
        "api = \"EU-1\"\nclient_id = \"id\"\nclient_secret = \"secret\"\ncustomer_id = \
         \"0123456789ABCDEF-12\"\n",
        &[("a.yaml", "Kept", A, block)],
    );
    let mut stand = Stand::new("crowdstrike", true);
    stand.gives = Some("cs-1");
    let mut kept = DeployEvent::new(opentide_connectors::crowdstrike::STOP_BOUND_KEPT);
    kept.fields = vec![("stop_on".to_owned(), "2027-01-01T00:00:00Z".to_owned())];
    stand.events = vec![kept];
    let (registry, stand) = registry(stand);
    let (sent, text) = deploy(ws.path(), &args("crowdstrike"), &registry);
    assert_eq!(verification_counts(&sent), [1, 0, 0, 0], "{text}");
    let expected = stand.expected.lock().unwrap();
    let body = expected[0].to_compact();
    assert!(
        body.contains("\"stop_on\":\"2027-01-01T00:00:00Z\""),
        "{body}"
    );
}
