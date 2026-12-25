//! `opentide exclusions hygiene` through the CLI flow: a Sentinel workspace of
//! two released rules with exclusions, each read back through a scripted
//! auditor and sent through a scripted deployer. Held: what is stale, that a
//! re-arm sends exactly the stale rules and creates none, the record it leaves,
//! the exit code and status of each outcome, the clean-up of the files and the
//! report grouped by owner.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/output_schema.rs"]
mod output_schema;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::Lines;
use opentide_cli::commands::exclusions_hygiene::{Args, Context, run_with};
use opentide_cli::commands::result::ExitCode;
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

const ONE: &str = "00000000-0000-4000-8047-0000000000a1";
const TWO: &str = "00000000-0000-4000-8047-0000000000a2";

/// What the deployer was asked: rule id and operation.
type Sent = Arc<Mutex<Vec<(String, Operation)>>>;

struct Scripted {
    sent: Sent,
    /// The rule the tenant does not hold.
    missing: Option<&'static str>,
    /// The deploy of this rule is refused.
    refused: Option<&'static str>,
    /// Every held rule has another query than the repository's.
    drifted: bool,
}

impl Auditor for Scripted {
    fn audit<'a>(
        &'a self,
        _: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let audit = if self.missing == Some(request.rule_id.as_str()) {
            Ok(Audit::without_held(AuditState::Missing, Vec::new()))
        } else if self.drifted {
            Ok(Audit::without_held(
                AuditState::Drifted,
                vec![Difference {
                    path: "properties.query".into(),
                    kind: Kind::Changed,
                    expected: None,
                    observed: None,
                }],
            ))
        } else {
            Ok(Audit::without_held(AuditState::InSync, Vec::new()))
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
        self.sent
            .lock()
            .unwrap()
            .push((request.rule_id.clone(), request.operation));
        let refused = self.refused == Some(request.rule_id.as_str());
        deploying(async move {
            if refused {
                Err(ConnectorError::refused(
                    "sentinel",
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
        "sentinel"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

fn scripted() -> (Scripted, Sent) {
    let sent = Sent::default();
    (
        Scripted {
            sent: Arc::clone(&sent),
            missing: None,
            refused: None,
            drifted: false,
        },
        sent,
    )
}

fn rule(uuid: &str, name: &str, status: &str, exclusions: &str) -> String {
    format!(
        "# {name}\nname: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A rule.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sentinel:\n    status: {status}\n    \
         query: |\n      SecurityEvent\n      | take 1\n    scheduling:\n      frequency: PT1H\n      \
         lookback: PT2H\n    alert:\n      title: {name}\n    grouping:\n      event: SingleAlert\n      \
         alert:\n        enabled: false\n{exclusions}"
    )
}

fn entry(name: &str, owner: &str, expires: &str) -> String {
    format!(
        "      - name: {name}\n        reason: Known\n        owner: {owner}\n        expires: \
         {expires}\n        match: [{{field: Computer, is: {name}.lab}}]\n"
    )
}

/// Two released rules: `One` with an entry that applies and one that expired,
/// `Two` with an entry that applies.
fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../tests/golden/fixtures/deploy-tenants/.opentide/configurations/platforms/sentinel.toml",
    );
    std::fs::copy(from, platforms.join("sentinel.toml")).unwrap();
    write_rule(
        dir.path(),
        "one",
        &rule(
            ONE,
            "One",
            "PRODUCTION",
            &format!(
                "    exclusions:\n{}{}",
                entry("scanner", "soc", "2027-01-10"),
                entry("old", "net", "2026-12-01")
            ),
        ),
    );
    write_rule(
        dir.path(),
        "two",
        &rule(
            TWO,
            "Two",
            "PRODUCTION",
            &format!("    exclusions:\n{}", entry("backup", "soc", "2029-01-01")),
        ),
    );
    dir
}

fn write_rule(root: &Path, stem: &str, text: &str) {
    let folder = root.join("objects/rules");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join(format!("{stem}.yaml")), text).unwrap();
}

fn env() -> Env {
    Env::from_pairs([
        ("SENTINEL_CLIENT_SECRET", "a-stand-in-secret"),
        ("AZURE_CLIENT_SECRET", "a-stand-in-secret"),
    ])
}

/// A run on 2026-12-23.
fn hygiene(ws: &Path, args: &Args, platform: Scripted) -> opentide_cli::commands::Report {
    let mut registry = Registry::new();
    registry.register(Box::new(platform)).unwrap();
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
            now: "2026-12-23T00:30:00Z".parse().unwrap(),
            lines,
            debug: false,
        },
        &registry,
    ))
}

fn rearm() -> Args {
    Args {
        rearm: true,
        ..Args::default()
    }
}

fn data<'a>(report: &'a opentide_cli::commands::Report, key: &str) -> &'a Json {
    report.outcome.data.get(key).unwrap()
}

/// `(rule, result, differences)` of each target.
fn targets(report: &opentide_cli::commands::Report) -> Vec<(String, String, Vec<String>)> {
    data(report, "targets")
        .as_array()
        .unwrap()
        .iter()
        .map(|target| {
            let text = |key: &str| target.get(key).and_then(Json::as_str).unwrap().to_owned();
            let differences = target
                .get("differences")
                .and_then(Json::as_array)
                .unwrap()
                .iter()
                .map(|difference| {
                    format!(
                        "{} {}",
                        difference.get("name").and_then(Json::as_str).unwrap(),
                        difference.get("change").and_then(Json::as_str).unwrap()
                    )
                })
                .collect();
            (text("rule"), text("result"), differences)
        })
        .collect()
}

fn outcome(report: &opentide_cli::commands::Report) -> (String, ExitCode) {
    (
        report.outcome.status.as_str().to_owned(),
        report.outcome.exit_code,
    )
}

fn status(name: &str, code: ExitCode) -> (String, ExitCode) {
    (name.to_owned(), code)
}

fn record(ws: &Path, uuid: &str) -> String {
    std::fs::read_to_string(ws.join(format!(".opentide/states/exclusions/{uuid}.json")))
        .unwrap_or_default()
}

fn row(rule: &str, result: &str, differences: &[&str]) -> (String, String, Vec<String>) {
    (
        rule.to_owned(),
        result.to_owned(),
        differences.iter().map(|d| (*d).to_owned()).collect(),
    )
}

#[test]
fn without_rearm_a_stale_target_is_reported_and_nothing_is_written() {
    let ws = workspace();
    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &Args::default(), platform);
    assert_eq!(outcome(&report), status("stale", ExitCode::Failure));
    assert_eq!(
        targets(&report),
        vec![
            row("One", "stale", &["scanner added"]),
            row("Two", "stale", &["backup added"]),
        ]
    );
    assert!(sent.lock().unwrap().is_empty());
    assert_eq!(record(ws.path(), ONE), "");
}

#[test]
fn a_rearm_deploys_every_stale_rule_and_the_next_run_passes() {
    let ws = workspace();
    let before = std::fs::read_to_string(ws.path().join("objects/rules/one.yaml")).unwrap();
    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&report), status("passed", ExitCode::Success));
    let mut deployed = sent.lock().unwrap().clone();
    deployed.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(
        deployed,
        vec![
            (ONE.to_owned(), Operation::Update),
            (TWO.to_owned(), Operation::Update)
        ]
    );
    assert!(record(ws.path(), ONE).contains("\"scanner\""));
    assert!(!record(ws.path(), ONE).contains("\"old\""));
    // A re-arm never rewrites a rule file.
    assert_eq!(
        std::fs::read_to_string(ws.path().join("objects/rules/one.yaml")).unwrap(),
        before
    );
    let (platform, sent) = scripted();
    let again = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&again), status("passed", ExitCode::Success));
    assert!(targets(&again).is_empty());
    assert!(sent.lock().unwrap().is_empty());
}

#[test]
fn a_rule_the_tenant_does_not_hold_is_left_and_not_created() {
    let ws = workspace();
    let (mut platform, sent) = scripted();
    platform.missing = Some(TWO);
    let report = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&report), status("rearm_failed", ExitCode::Failure));
    assert_eq!(
        targets(&report),
        vec![
            row("One", "rearmed", &["scanner added"]),
            row("Two", "left", &["backup added"]),
        ]
    );
    assert_eq!(sent.lock().unwrap().len(), 1);
    assert_eq!(data(&report, "open_issue"), &Json::Bool(true));
}

#[test]
fn a_refused_deploy_is_rearm_failed_with_the_platforms_words() {
    let ws = workspace();
    let (mut platform, _) = scripted();
    platform.refused = Some(ONE);
    let report = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&report), status("rearm_failed", ExitCode::Failure));
    let failed = data(&report, "targets").as_array().unwrap()[0].clone();
    assert_eq!(failed.get("result").and_then(Json::as_str), Some("failed"));
    let error = failed.get("error").and_then(Json::as_str).unwrap();
    assert!(error.contains("BadRequest"), "{error}");
}

#[test]
fn more_than_max_changed_rules_needs_allow_bulk() {
    let ws = workspace();
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[deployment]\nmax_changed_rules = 1\n",
    )
    .unwrap();
    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&report), status("rearm_failed", ExitCode::Failure));
    assert!(sent.lock().unwrap().is_empty());
    let (platform, sent) = scripted();
    let allowed = Args {
        allow_bulk: true,
        ..rearm()
    };
    let report = hygiene(ws.path(), &allowed, platform);
    assert_eq!(outcome(&report), status("passed", ExitCode::Success));
    assert_eq!(sent.lock().unwrap().len(), 2);
}

#[test]
fn an_expired_entry_on_a_rule_no_release_run_reaches_is_left() {
    let ws = workspace();
    let (platform, _) = scripted();
    hygiene(ws.path(), &rearm(), platform);
    // The scanner entry expires, and the rule leaves production.
    let path = ws.path().join("objects/rules/one.yaml");
    let text = std::fs::read_to_string(&path)
        .unwrap()
        .replace("2027-01-10", "2026-12-20")
        .replace("status: PRODUCTION", "status: STAGING");
    std::fs::write(&path, text).unwrap();
    // The record holds the date the entry had when it was applied.
    let record_path = ws
        .path()
        .join(format!(".opentide/states/exclusions/{ONE}.json"));
    let recorded = record(ws.path(), ONE).replace("2027-01-10", "2026-12-20");
    std::fs::write(record_path, recorded).unwrap();
    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&report), status("rearm_failed", ExitCode::Failure));
    assert_eq!(
        targets(&report),
        vec![row("One", "left", &["scanner expired"])]
    );
    assert!(sent.lock().unwrap().is_empty());
    let tenant = data(&report, "targets").as_array().unwrap()[0]
        .get("tenant")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    let named = format!("sentinel/{tenant}/{ONE}");
    let error = data(&report, "targets").as_array().unwrap()[0]
        .get("error")
        .and_then(Json::as_str)
        .unwrap();
    assert!(error.contains(&format!("--forget \"{named}\"")), "{error}");

    // A name that is no such target writes nothing, a good one beside it
    // included.
    let before = record(ws.path(), ONE);
    let forget = |names: &[&str]| Args {
        forget: names.iter().map(|name| (*name).to_owned()).collect(),
        ..rearm()
    };
    let other = format!("sentinel/nobody/{ONE}");
    let refused = hygiene(ws.path(), &forget(&[&named, &other]), scripted().0);
    assert_eq!(outcome(&refused), status("error", ExitCode::Usage));
    assert_eq!(record(ws.path(), ONE), before);

    // The person removed it on the tenant: the record lets it go, and the
    // next run has nothing left.
    let cleared = hygiene(ws.path(), &forget(&[&named]), scripted().0);
    assert_eq!(outcome(&cleared), status("passed", ExitCode::Success));
    assert!(targets(&cleared).is_empty());
    assert_eq!(
        data(&cleared, "forgotten").as_array().unwrap()[0]
            .get("target")
            .and_then(Json::as_str),
        Some(named.as_str())
    );
    let (platform, sent) = scripted();
    let after = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&after), status("passed", ExitCode::Success));
    assert!(sent.lock().unwrap().is_empty());
}

/// A record a deploy still corrects is the deploy's to write.
#[test]
fn a_target_a_deploy_reaches_is_not_forgotten() {
    let ws = workspace();
    let (platform, _) = scripted();
    hygiene(ws.path(), &rearm(), platform);
    let path = ws.path().join("objects/rules/one.yaml");
    let text = std::fs::read_to_string(&path)
        .unwrap()
        .replace("2027-01-10", "2026-12-20");
    std::fs::write(&path, text).unwrap();
    let recorded = record(ws.path(), ONE).replace("2027-01-10", "2026-12-20");
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/exclusions/{ONE}.json")),
        &recorded,
    )
    .unwrap();
    let stale = hygiene(ws.path(), &Args::default(), scripted().0);
    let tenant = data(&stale, "targets").as_array().unwrap()[0]
        .get("tenant")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    let args = Args {
        forget: vec![format!("sentinel/{tenant}/{ONE}")],
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    assert_eq!(outcome(&report), status("error", ExitCode::Usage));
    assert_eq!(record(ws.path(), ONE), recorded);
}

#[test]
fn a_record_that_does_not_read_is_an_error_and_nothing_is_rearmed() {
    let ws = workspace();
    let folder = ws.path().join(".opentide/states/exclusions");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join(format!("{ONE}.json")), "{").unwrap();
    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&report), status("error", ExitCode::Usage));
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().code,
        "exclusion_state_unreadable"
    );
    assert!(sent.lock().unwrap().is_empty());
}

#[test]
fn allow_bulk_without_rearm_is_a_usage_error() {
    let ws = workspace();
    let args = Args {
        allow_bulk: true,
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    assert_eq!(outcome(&report), status("error", ExitCode::Usage));
}

#[test]
fn the_report_groups_entries_by_owner() {
    let ws = workspace();
    let args = Args {
        format: Some("markdown".into()),
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    let owners = |key: &str| -> Vec<(String, Vec<String>)> {
        data(&report, key)
            .as_array()
            .unwrap()
            .iter()
            .map(|group| {
                (
                    group
                        .get("owner")
                        .and_then(Json::as_str)
                        .unwrap()
                        .to_owned(),
                    group
                        .get("entries")
                        .and_then(Json::as_array)
                        .unwrap()
                        .iter()
                        .map(|e| e.get("name").and_then(Json::as_str).unwrap().to_owned())
                        .collect(),
                )
            })
            .collect()
    };
    let one = |owner: &str, name: &str| (owner.to_owned(), vec![name.to_owned()]);
    // 2027-01-10 is 18 days away: outside warn_before (14 days).
    assert_eq!(owners("expiring"), Vec::new());
    assert_eq!(owners("over_lifetime"), vec![one("soc", "backup")]);
    assert_eq!(owners("expired"), vec![one("net", "old")]);
    let markdown = report.whole_stdout.clone().unwrap();
    assert!(
        markdown.starts_with("<!-- opentide-exclusions -->\n"),
        "{markdown}"
    );
    assert!(markdown.contains("## Expired: `net`"), "{markdown}");
    assert!(
        markdown.contains("- `old` in `One` on sentinel, expires 2026-12-01"),
        "{markdown}"
    );
}

#[test]
fn remove_expired_edits_the_rules_and_the_file_and_keeps_the_rest() {
    let ws = workspace();
    let file = ws.path().join(".opentide/configurations/exclusions.toml");
    std::fs::write(
        &file,
        "# Shared entries.\n[[exclusions]]\nname = \"gone\"\nreason = \"r\"\nowner = \"soc\"\n\
         expires = 2026-01-01\n[exclusions.conditions]\nrules = [\"00000000-0000-4000-8047-0000000000a1\"]\n\
         [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"a\"\n\n\
         [[exclusions]]\nname = \"kept\"\nreason = \"r\"\nowner = \"soc\"\nexpires = 2027-01-01\n\
         [exclusions.conditions]\nrules = [\"00000000-0000-4000-8047-0000000000a1\"]\n\
         [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"b\"\n",
    )
    .unwrap();
    let rule = ws.path().join("objects/rules/one.yaml");
    let before = std::fs::read_to_string(&rule).unwrap();
    let args = Args {
        remove_expired: true,
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    assert_eq!(
        std::fs::read_to_string(&rule).unwrap(),
        before.replace(&entry("old", "net", "2026-12-01"), "")
    );
    let edited = std::fs::read_to_string(&file).unwrap();
    assert!(!edited.contains("gone"), "{edited}");
    assert!(edited.contains("name = \"kept\""), "{edited}");
    assert!(edited.starts_with("# Shared entries.\n"), "{edited}");
    assert!(report.warnings.is_empty(), "{:?}", report.warnings);
    let removed = data(&report, "removed").as_array().unwrap();
    assert_eq!(removed.len(), 2);
}

/// `opentide drift` at `now`, over a tenant whose query differs: per rule, the
/// finding's notes and whether its query is expressible.
fn drift_at(ws: &Path, now: &str) -> Vec<(String, Vec<String>, bool)> {
    use opentide_cli::commands::drift;
    let (mut platform, _) = scripted();
    platform.drifted = true;
    let mut registry = Registry::new();
    registry.register(Box::new(platform)).unwrap();
    let env = env();
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    let report = output_schema::checked(drift::run_with(
        &drift::Args::default(),
        &drift::Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: now.parse().unwrap(),
        },
        &registry,
    ));
    let mut found: Vec<(String, Vec<String>, bool)> = data(&report, "findings")
        .as_array()
        .unwrap()
        .iter()
        .map(|finding| {
            let notes = finding
                .get("notes")
                .and_then(Json::as_array)
                .unwrap()
                .iter()
                .map(|note| note.as_str().unwrap().to_owned())
                .collect();
            let difference = &finding.get("differences").and_then(Json::as_array).unwrap()[0];
            (
                finding.get("name").and_then(Json::as_str).unwrap().into(),
                notes,
                difference.get("expressible").is_some_and(Json::is_true),
            )
        })
        .collect();
    found.sort();
    found
}

#[test]
fn drift_notes_an_exclusion_that_expired_on_the_runs_date() {
    let ws = workspace();
    let (platform, _) = scripted();
    hygiene(ws.path(), &rearm(), platform);
    let found = |notes: &[&str]| {
        let notes: Vec<String> = notes.iter().map(|note| (*note).to_owned()).collect();
        vec![
            ("One".to_owned(), notes, false),
            ("Two".to_owned(), Vec::new(), false),
        ]
    };
    // The last day of `scanner`, then the day after.
    assert_eq!(drift_at(ws.path(), "2027-01-10T23:59:59Z"), found(&[]));
    assert_eq!(
        drift_at(ws.path(), "2027-01-11T00:00:00Z"),
        found(&["exclusion_expired"])
    );
}
