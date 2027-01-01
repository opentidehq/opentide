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
use std::sync::atomic::{AtomicUsize, Ordering};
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
    /// The platform it stands in for.
    id: &'static str,
    sent: Sent,
    /// The rule the tenant does not hold.
    missing: Option<&'static str>,
    /// The deploy of this rule is refused.
    refused: Option<&'static str>,
    /// Every held rule has another query than the repository's.
    drifted: bool,
    /// The rules read back.
    audited: Arc<AtomicUsize>,
}

impl Auditor for Scripted {
    fn audit<'a>(
        &'a self,
        _: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.audited.fetch_add(1, Ordering::SeqCst);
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
        self.id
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
            id: "sentinel",
            sent: Arc::clone(&sent),
            missing: None,
            refused: None,
            drifted: false,
            audited: Arc::default(),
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
    hygiene_over(ws, args, &registry, &|| false)
}

fn hygiene_over(
    ws: &Path,
    args: &Args,
    registry: &Registry,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> opentide_cli::commands::Report {
    let env = env();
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
            interrupted,
            now: "2026-12-23T00:30:00Z".parse().unwrap(),
            lines,
            debug: false,
        },
        registry,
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
    // One rule's refusal is not the other's.
    assert_eq!(
        targets(&report)[1],
        row("Two", "rearmed", &["backup added"])
    );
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
    // No rule has a row of its own: each says why the run sent none.
    for target in data(&report, "targets").as_array().unwrap() {
        let error = target.get("error").and_then(Json::as_str).unwrap();
        assert!(error.contains("max_changed_rules"), "{error}");
    }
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

fn failure(report: &opentide_cli::commands::Report) -> (&str, &str) {
    let failure = report.outcome.failure.as_ref().unwrap();
    (failure.code.as_str(), failure.message.as_str())
}

fn edit_rule(ws: &Path, stem: &str, from: &str, to: &str) {
    let path = ws.join(format!("objects/rules/{stem}.yaml"));
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains(from), "{from} is not in {text}");
    std::fs::write(path, text.replace(from, to)).unwrap();
}

/// Writes `uuid`'s record of one entry applied on `platform`'s `tenant`.
fn applied(ws: &Path, uuid: &str, platform: &str, tenant: &str, name: &str, expires: &str) {
    use opentide_workspace::state::exclusions::{Applied, Source, write};
    write(
        &opentide_workspace::fs::OsFs,
        ws,
        uuid,
        platform,
        tenant,
        vec![Applied {
            digest: format!("sha256:{}", "0".repeat(64)),
            expires: Some(expires.into()),
            name: name.into(),
            source: Source::Rule,
        }],
    )
    .unwrap();
}

#[test]
fn a_run_that_cannot_judge_says_why_and_sends_nothing() {
    type Break = fn(&Path);
    let ws_file: Break = |ws| {
        std::fs::write(
            ws.join(".opentide/configurations/exclusions.toml"),
            "[[exclusions]]\nname = \"nameless owner\"\n",
        )
        .unwrap();
    };
    let state_is_a_file: Break = |ws| {
        std::fs::create_dir_all(ws.join(".opentide/states")).unwrap();
        std::fs::write(ws.join(".opentide/states/exclusions"), "").unwrap();
    };
    let drift_policy: Break = |ws| {
        std::fs::write(
            ws.join(".opentide/configurations/drift.toml"),
            "default = \"both\"\n",
        )
        .unwrap();
    };
    for (break_it, code, message) in [
        (ws_file, "exclusion_invalid", "exclusions.toml: "),
        (
            state_is_a_file,
            "exclusion_state_unreadable",
            ".opentide/states/exclusions/ does not read: ",
        ),
        (
            drift_policy,
            "drift_policy_invalid",
            ".opentide/configurations/drift.toml:1:11: default must be report, tenant or \
             repository, not \"both\"",
        ),
    ] {
        let ws = workspace();
        break_it(ws.path());
        let (platform, sent) = scripted();
        let report = hygiene(ws.path(), &rearm(), platform);
        assert_eq!(outcome(&report), status("error", ExitCode::Usage), "{code}");
        assert_eq!(report.outcome.command, "exclusions hygiene", "{code}");
        let (found, why) = failure(&report);
        assert_eq!(found, code);
        assert!(why.starts_with(message), "{why}");
        assert!(sent.lock().unwrap().is_empty(), "{code}");
    }
}

#[test]
fn a_format_that_is_not_one_of_the_three_is_refused() {
    let ws = workspace();
    let args = Args {
        format: Some("sarif".into()),
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    assert_eq!(outcome(&report), status("error", ExitCode::Usage));
    assert_eq!(
        failure(&report),
        (
            "usage_invalid_choice",
            "--format must be one of text, markdown, json, not sarif"
        )
    );
}

#[test]
fn outside_a_workspace_the_command_says_there_is_none() {
    let dir = tempfile::tempdir().unwrap();
    let report = hygiene(dir.path(), &Args::default(), scripted().0);
    assert_eq!(outcome(&report), status("error", ExitCode::Usage));
    let (code, message) = failure(&report);
    assert_eq!(code, "workspace_not_found");
    assert!(message.starts_with("No workspace at "), "{message}");
}

/// Only `<uuid>.json` files are records; any other file beside them is passed
/// over, wherever it sorts, and the records after it are still read.
#[test]
fn a_file_beside_the_records_is_not_read_as_one() {
    let ws = workspace();
    hygiene(ws.path(), &rearm(), scripted().0);
    let folder = ws.path().join(".opentide/states/exclusions");
    std::fs::write(folder.join(".gitkeep"), "").unwrap();
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::ffi::OsStrExt as _;
        let name = std::ffi::OsStr::from_bytes(b".\xff.json");
        std::fs::write(folder.join(name), "{").unwrap();
    }
    let report = hygiene(ws.path(), &Args::default(), scripted().0);
    assert_eq!(outcome(&report), status("passed", ExitCode::Success));
    assert_eq!(targets(&report), Vec::new());
}

/// A record of a platform the workspace does not deploy to is not the job's,
/// and a record with nothing expired leaves a rule that left production alone.
#[test]
fn a_record_no_deploy_reaches_is_listed_only_for_an_expired_entry() {
    let ws = workspace();
    let (platform, _) = scripted();
    hygiene(ws.path(), &rearm(), platform);
    applied(ws.path(), TWO, "splunk", "lab", "gone", "2026-01-01");
    edit_rule(ws.path(), "one", "status: PRODUCTION", "status: STAGING");
    edit_rule(ws.path(), "one", "2026-12-01", "2029-01-01");
    let recorded = record(ws.path(), ONE);
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/exclusions/{ONE}.json")),
        recorded.replace("2026-12-01", "2029-01-01"),
    )
    .unwrap();
    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &rearm(), platform);
    assert_eq!(outcome(&report), status("passed", ExitCode::Success));
    assert_eq!(targets(&report), Vec::new());
    assert!(sent.lock().unwrap().is_empty());
}

#[test]
fn entries_that_do_not_compile_are_a_stale_target_with_the_reason() {
    let ws = workspace();
    edit_rule(
        ws.path(),
        "two",
        "match: [{field: Computer, is: backup.lab}]",
        "match: [{field: Computer, near: backup.lab}]",
    );
    let report = hygiene(ws.path(), &Args::default(), scripted().0);
    let two = data(&report, "targets").as_array().unwrap()[1].clone();
    assert_eq!(two.get("rule").and_then(Json::as_str), Some("Two"));
    assert_eq!(two.get("result").and_then(Json::as_str), Some("stale"));
    assert_eq!(two.get("differences"), Some(&Json::Array(Vec::new())));
    let error = two.get("error").and_then(Json::as_str).unwrap();
    assert!(error.contains("near"), "{error}");
}

/// Its tenants cannot be worked out, so an expired entry it still holds is not
/// one `--forget` may drop.
#[test]
fn a_rule_whose_status_is_unknown_is_warned_about_and_not_judged() {
    let ws = workspace();
    hygiene(ws.path(), &rearm(), scripted().0);
    edit_rule(ws.path(), "one", "status: PRODUCTION", "status: SHIPPED");
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/exclusions/{ONE}.json")),
        record(ws.path(), ONE).replace("2027-01-10", "2026-12-20"),
    )
    .unwrap();
    let report = hygiene(ws.path(), &Args::default(), scripted().0);
    assert_eq!(
        targets(&report),
        vec![row("One", "left", &["scanner expired"])]
    );
    let error = data(&report, "targets").as_array().unwrap()[0]
        .get("error")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    assert!(
        error.ends_with("Remove the exclusion there by hand"),
        "{error}"
    );
    assert_eq!(report.warnings.len(), 1, "{:?}", report.warnings);
    assert!(
        report.warnings[0].starts_with("One: its exclusions were not judged: ")
            && report.warnings[0].contains("SHIPPED"),
        "{:?}",
        report.warnings
    );
}

#[test]
fn a_rule_that_cannot_be_read_back_is_failed_with_the_reason() {
    struct Unreadable;
    impl Auditor for Unreadable {
        fn audit<'a>(
            &'a self,
            _: TenantContext<'a>,
            _: &'a AuditRequest,
        ) -> BoxFuture<'a, Result<Audit, AuditError>> {
            use opentide_connectors::connector::AuditFailure;
            Box::pin(async { Err(AuditError::new(AuditFailure::Refused)) })
        }
    }
    impl Platform for Unreadable {
        fn id(&self) -> &'static str {
            "sentinel"
        }
        fn auditor(&self) -> Option<&dyn Auditor> {
            Some(self)
        }
    }
    let ws = workspace();
    let mut registry = Registry::new();
    registry.register(Box::new(Unreadable)).unwrap();
    let report = hygiene_over(ws.path(), &rearm(), &registry, &|| false);
    assert_eq!(outcome(&report), status("rearm_failed", ExitCode::Failure));
    assert_eq!(
        targets(&report),
        vec![
            row("One", "failed", &["scanner added"]),
            row("Two", "failed", &["backup added"]),
        ]
    );
    let error = data(&report, "targets").as_array().unwrap()[0]
        .get("error")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    assert_eq!(error, "refused");
}

/// Ctrl-C between the read-back and the deploy: nothing is sent.
#[test]
fn an_interrupted_rearm_sends_nothing_and_says_so_on_each_target() {
    let ws = workspace();
    let (platform, sent) = scripted();
    let audited = Arc::clone(&platform.audited);
    let mut registry = Registry::new();
    registry.register(Box::new(platform)).unwrap();
    let report = hygiene_over(ws.path(), &rearm(), &registry, &|| {
        audited.load(Ordering::SeqCst) == 2
    });
    assert_eq!(outcome(&report), status("rearm_failed", ExitCode::Failure));
    for target in data(&report, "targets").as_array().unwrap() {
        assert_eq!(target.get("result").and_then(Json::as_str), Some("failed"));
        assert_eq!(
            target.get("error").and_then(Json::as_str),
            Some("the run was interrupted")
        );
    }
    assert!(sent.lock().unwrap().is_empty());
}

#[test]
fn a_rule_file_keeps_its_byte_order_mark_when_expired_entries_are_removed() {
    let ws = workspace();
    let path = ws.path().join("objects/rules/one.yaml");
    let before = std::fs::read_to_string(&path).unwrap();
    std::fs::write(&path, format!("\u{feff}{before}")).unwrap();
    let args = Args {
        remove_expired: true,
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        format!(
            "\u{feff}{}",
            before.replace(&entry("old", "net", "2026-12-01"), "")
        )
    );
    assert!(report.warnings.is_empty(), "{:?}", report.warnings);
}

#[test]
fn a_file_whose_expired_entries_cannot_be_cut_out_is_left_and_named() {
    let ws = workspace();
    let path = ws.path().join("objects/rules/one.yaml");
    let before = std::fs::read_to_string(&path).unwrap();
    let (head, _) = before.split_once("    exclusions:\n").unwrap();
    let flow = format!(
        "{head}    exclusions: [{{name: old, reason: r, owner: net, expires: 2026-12-01, \
         match: [{{field: Computer, is: a}}]}}]\n"
    );
    std::fs::write(&path, &flow).unwrap();
    let args = Args {
        remove_expired: true,
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    assert_eq!(std::fs::read_to_string(&path).unwrap(), flow);
    assert_eq!(data(&report, "removed"), &Json::Array(Vec::new()));
    assert_eq!(report.warnings.len(), 1, "{:?}", report.warnings);
    assert!(
        report.warnings[0]
            .starts_with("objects/rules/one.yaml: its expired exclusions were not removed: "),
        "{:?}",
        report.warnings
    );
}

#[test]
fn format_json_prints_the_report_alone_with_its_status() {
    let ws = workspace();
    let args = Args {
        format: Some("json".into()),
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    let text = report.whole_stdout.clone().unwrap();
    assert!(text.ends_with("}\n"), "{text}");
    let document: serde_json::Value = serde_json::from_str(&text).unwrap();
    let mut keys: Vec<&String> = document.as_object().unwrap().keys().collect();
    keys.sort();
    assert_eq!(
        keys,
        [
            "expired",
            "expiring",
            "open_issue",
            "over_lifetime",
            "rearm",
            "status",
            "targets"
        ]
    );
    assert_eq!(document["status"], "stale");
    assert_eq!(document["targets"][0]["rule"], "One");
}

#[test]
fn an_output_that_cannot_be_written_is_a_usage_error() {
    let ws = workspace();
    std::fs::create_dir(ws.path().join("report.md")).unwrap();
    let args = Args {
        format: Some("markdown".into()),
        output: Some("report.md".into()),
        ..Args::default()
    };
    let report = hygiene(ws.path(), &args, scripted().0);
    assert_eq!(outcome(&report), status("error", ExitCode::Usage));
    let (code, message) = failure(&report);
    assert_eq!(code, "output_not_written");
    assert!(
        message.starts_with("report.md could not be written: "),
        "{message}"
    );
}

/// With nothing written there is nothing to measure: no backtest runs.
#[test]
fn unused_of_a_workspace_without_exclusions_finds_none_and_measures_nothing() {
    let ws = workspace();
    for (stem, uuid) in [("one", ONE), ("two", TWO)] {
        write_rule(ws.path(), stem, &rule(uuid, stem, "PRODUCTION", ""));
    }
    let args = Args {
        unused: Some("30d".into()),
        ..Args::default()
    };
    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &args, platform);
    assert_eq!(outcome(&report), status("passed", ExitCode::Success));
    assert!(report.warnings.is_empty(), "{:?}", report.warnings);
    assert_eq!(
        data(&report, "unused").to_compact(),
        r#"{"window":"30d","owners":[],"not_judged":0}"#
    );
    assert!(sent.lock().unwrap().is_empty());
}

/// A rule with a block of `platform` and nothing in it but `lines`.
fn bare_rule(uuid: &str, name: &str, platform: &str, lines: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A rule.\n\
         configurations:\n  {platform}:\n{lines}"
    )
}

/// A re-arm reads and sends the stale targets' platform, under `RELEASE`, and
/// nothing else: a rule that only another platform or a `PREVIEW` run would
/// plan, and that the plan refuses, does not stop it.
#[test]
fn a_rearm_plans_the_stale_platforms_release_run_alone() {
    let ws = workspace();
    // Splunk is enabled and has no tenant; its rule does not compile.
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/splunk.toml"),
        "[platform]\nenabled = true\nname = \"Splunk\"\n",
    )
    .unwrap();
    let splunk = bare_rule(
        "00000000-0000-4000-8047-0000000000a3",
        "Three",
        "splunk",
        "    status: PRODUCTION\n",
    );
    write_rule(ws.path(), "three", &splunk);
    // A `PREVIEW` run's rule, which still carries a vendor id.
    let staging = bare_rule(
        "00000000-0000-4000-8047-0000000000a4",
        "Four",
        "sentinel",
        "    status: STAGING\n    rule_id: abc\n",
    );
    write_rule(ws.path(), "four", &staging);

    let (platform, sent) = scripted();
    let report = hygiene(ws.path(), &rearm(), platform);

    assert_eq!(outcome(&report), status("passed", ExitCode::Success));
    assert_eq!(
        targets(&report),
        vec![
            row("One", "rearmed", &["scanner added"]),
            row("Two", "rearmed", &["backup added"]),
        ]
    );
    assert_eq!(sent.lock().unwrap().len(), 2);
}

/// A stale rule that also stands on a platform whose tenant has the same name
/// is sent to the stale platform only.
#[test]
fn a_rearm_sends_a_rule_to_its_stale_platform_alone() {
    let ws = workspace();
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../tests/golden/fixtures/deploy-tenants/.opentide/configurations/platforms/splunk.toml",
    );
    std::fs::copy(
        from,
        ws.path()
            .join(".opentide/configurations/platforms/splunk.toml"),
    )
    .unwrap();
    let path = ws.path().join("objects/rules/one.yaml");
    let mut text = std::fs::read_to_string(&path).unwrap();
    text.push_str(
        "  splunk:\n    status: PRODUCTION\n    query: index=a\n    scheduling:\n      \
         cron: '*/5 * * * *'\n",
    );
    std::fs::write(&path, text).unwrap();

    let (sentinel, sent) = scripted();
    let (mut splunk, splunk_sent) = scripted();
    splunk.id = "splunk";
    let mut registry = Registry::new();
    registry.register(Box::new(sentinel)).unwrap();
    registry.register(Box::new(splunk)).unwrap();
    let report = hygiene_over(ws.path(), &rearm(), &registry, &|| false);

    assert_eq!(outcome(&report), status("passed", ExitCode::Success));
    assert_eq!(sent.lock().unwrap().len(), 2);
    assert_eq!(*splunk_sent.lock().unwrap(), []);
}
