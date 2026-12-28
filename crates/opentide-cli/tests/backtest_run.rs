//! `opentide backtest` measuring, through the command with a scripted
//! backtester in a test `Registry` (#3647): which tenants are asked, what is
//! graded and exited, the base on demand (grandfathering, `max_increase`,
//! `--no-base`), unchanged and retired rules, credentials that are unset or
//! refused, a failing tenant beside a working one, the cache, the reports and
//! Ctrl-C. No network: the tenant is a closure.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::commands::backtest::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_compile::backtest::Observation;
use opentide_connectors::backtest::{
    Backtester, Bin, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use opentide_connectors::connector::{BoxFuture, Platform, TenantContext};
use opentide_connectors::{ConnectorError, Registry};

const NOW: &str = "2026-12-04T05:00:00Z";

const SENTINEL: &str = r#"[platform]
enabled = true
name = "Microsoft Sentinel"

[[tenants]]
name = "prod"
strategies = ["RELEASE"]
[tenants.setup]
resource_group = "soc-rg"
workspace_name = "soc"
workspace_id = "11111111-2222-4333-8444-555555555555"
azure_tenant_id = "contoso-tenant-id"
azure_subscription_id = "sub-0001"
azure_client_id = "opentide-app-id"
azure_client_secret = "$AZURE_CLIENT_SECRET"

[[tenants]]
name = "both"
[tenants.setup]
resource_group = "both-rg"
workspace_name = "both"
workspace_id = "11111111-2222-4333-8444-555555555557"
azure_tenant_id = "contoso-tenant-id"
azure_subscription_id = "sub-0001"
azure_client_id = "opentide-app-id"
azure_client_secret = "$AZURE_CLIENT_SECRET"
"#;

const SPLUNK: &str = r#"[platform]
enabled = true
name = "Splunk Enterprise"

[[tenants]]
name = "soc"
strategies = ["RELEASE"]
[tenants.setup]
url = "splunk.invalid"
port = 8089
app = "search"
token = "$SPLUNK_TOKEN"
"#;

const SECRET: &str = "s3cret-azure-value";

fn uuid(n: u32) -> String {
    format!("00000000-0000-4000-8047-{n:012}")
}

/// A Sentinel block whose query has `id` in it: the scripted backtester says
/// how many alerts a day each id raises. One run an hour, each reading the
/// hour before, so an event is seen by one run.
fn sentinel_block(status: &str, id: u32) -> String {
    format!(
        "  sentinel:\n    status: {status}\n    query: |\n      SecurityEvent\n      | where EventID == {id}\n    scheduling:\n      frequency: PT1H\n      lookback: PT1H\n    alert:\n      title: A rule\n    grouping:\n      event: SingleAlert\n      alert:\n        enabled: false\n"
    )
}

fn rule(n: u32, blocks: &str) -> String {
    format!(
        "name: Rule {n}\nmetadata:\n  uuid: {}\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule {n}.\nresponse:\n  alert_severity: High\nconfigurations:\n{blocks}",
        uuid(n)
    )
}

fn write(ws: &Path, path: &str, text: &str) {
    let file = ws.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

fn workspace(rules: &[(&str, String)], config: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    write(
        ws,
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    write(ws, ".opentide/configurations/platforms/splunk.toml", SPLUNK);
    if !config.is_empty() {
        write(ws, ".opentide/configurations/backtest.toml", config);
    }
    for (name, text) in rules {
        write(ws, &format!("objects/rules/{name}.yaml"), text);
    }
    dir
}

fn git(ws: &Path, args: &[&str]) {
    let output = std::process::Command::new("git")
        .args([
            "-c",
            "init.defaultBranch=main",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(["-c", "maintenance.auto=false", "-c", "gc.auto=0"])
        .args(args)
        .current_dir(ws)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_SYSTEM", "/dev/null")
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.invalid")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.invalid")
        .output()
        .unwrap();
    assert!(output.status.success(), "git {args:?}: {output:?}");
}

/// Commits the workspace, then `change`s it and commits that.
fn pushed(ws: &Path, change: impl FnOnce(&Path)) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "base"]);
    change(ws);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "push"]);
}

// ---- the scripted backtester --------------------------------------------

/// One request the backtester was sent: tenant, kind, query text.
type Asked = (String, &'static str, String);

/// A Sentinel whose tenants answer from a table: how many events a day the
/// query containing `EventID == <id>` matches, at ten past the first hours of
/// each UTC day, so that a run of an hour reads at most one of them.
#[derive(Clone)]
struct Scripted {
    per_day: Arc<Mutex<HashMap<u32, u32>>>,
    asked: Arc<Mutex<Vec<Asked>>>,
    /// Events that exclusions cover: the hosts, one of which in the query
    /// leaves them out, and how many a day.
    covered: Vec<(Vec<&'static str>, u32)>,
    /// A text without which the tenant refuses a query.
    refused_text: Option<&'static str>,
    /// The tenants whose every request the tenant refuses.
    refusing: Arc<Mutex<Vec<String>>>,
    /// How long each request takes.
    delay: Duration,
    /// How long the tenant says a query of each event id ran.
    run_times: HashMap<u32, Duration>,
    /// How many retention requests were asked.
    retention_calls: Arc<std::sync::atomic::AtomicUsize>,
    /// The sources each retention request was asked for.
    retention_asked: Arc<Mutex<Vec<Vec<String>>>>,
    /// Whether the tenant keeps its data per source (`Splunk`'s indexes).
    reads_sources: bool,
    /// The status the tenant answers every retention request with, when it
    /// does not answer.
    retention_status: Arc<Mutex<Option<u16>>>,
    /// The jobs the tenant says may remain when a run ends.
    leftovers: Arc<Mutex<Vec<String>>>,
    /// Whether a query the tenant refuses leaves a job behind.
    refusal_leaves_job: bool,
    /// The platform it stands for.
    platform: &'static str,
}

impl Scripted {
    fn new(per_day: &[(u32, u32)]) -> Self {
        Self {
            per_day: Arc::new(Mutex::new(per_day.iter().copied().collect())),
            asked: Arc::default(),
            covered: Vec::new(),
            refused_text: None,
            refusing: Arc::default(),
            delay: Duration::ZERO,
            run_times: HashMap::new(),
            retention_calls: Arc::default(),
            retention_asked: Arc::default(),
            reads_sources: false,
            retention_status: Arc::default(),
            leftovers: Arc::default(),
            refusal_leaves_job: false,
            platform: "sentinel",
        }
    }

    /// The same tenant, standing for `platform`.
    fn on(mut self, platform: &'static str) -> Self {
        self.platform = platform;
        self
    }

    fn registry(&self) -> Registry {
        let mut registry = Registry::new();
        registry.register(Box::new(self.clone())).unwrap();
        registry
    }

    /// The query texts asked of `tenant` (all when empty), in the order sent.
    fn texts(&self, kind: &str) -> Vec<String> {
        self.asked
            .lock()
            .unwrap()
            .iter()
            .filter(|(_, asked, _)| *asked == kind)
            .map(|(_, _, text)| text.clone())
            .collect()
    }

    fn total(&self) -> usize {
        self.asked.lock().unwrap().len()
    }

    fn retention_calls(&self) -> usize {
        self.retention_calls
            .load(std::sync::atomic::Ordering::SeqCst)
    }

    /// How long the tenant says the query `text` ran.
    fn run_time(&self, text: &str) -> Option<Duration> {
        self.run_times
            .iter()
            .find(|(id, _)| text.contains(&id.to_string()))
            .map(|(_, time)| *time)
    }

    /// Records the request, or the refusal.
    fn serve(
        &self,
        cx: &TenantContext<'_>,
        kind: &'static str,
        text: &str,
    ) -> Result<u32, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        self.asked
            .lock()
            .unwrap()
            .push((tenant.clone(), kind, text.to_owned()));
        let refused = kind != "source"
            && self
                .refused_text
                .is_some_and(|missing| !text.contains(missing));
        if refused && self.refusal_leaves_job {
            self.leftovers.lock().unwrap().push("job-2".into());
        }
        if refused || self.refusing.lock().unwrap().contains(&tenant) {
            return Err(ConnectorError::Refused {
                status: None,
                platform: "sentinel".into(),
                tenant,
                message: "the tenant will not run this query".into(),
                detail: Some("vendor words that no report may print".into()),
            });
        }
        let id = text
            .split("EventID == ")
            .nth(1)
            .and_then(|rest| rest.split_whitespace().next())
            .and_then(|id| id.parse::<u32>().ok())
            .unwrap_or(0);
        let more: u32 = self
            .covered
            .iter()
            .filter(|(hosts, _)| !hosts.iter().any(|host| text.contains(host)))
            .map(|(_, per_day)| per_day)
            .sum();
        Ok(more + self.per_day.lock().unwrap().get(&id).copied().unwrap_or(0))
    }
}

/// The events the query matches in the span: `per_day` a day, at 00:10,
/// 01:10, ...
fn events(per_day: u32, span: &opentide_connectors::connector::TimeWindow) -> Vec<jiff::Timestamp> {
    let day = 86_400_i64;
    let first = span.start.as_second().div_euclid(day);
    let last = span.end.as_second().div_euclid(day);
    let mut found = Vec::new();
    for days in first..=last {
        for hour in 0..i64::from(per_day) {
            let at = jiff::Timestamp::from_second(days * day + hour * 3_600 + 600).unwrap();
            if at >= span.start && at < span.end {
                found.push(at);
            }
        }
    }
    found
}

impl Platform for Scripted {
    fn id(&self) -> &'static str {
        self.platform
    }

    fn backtester(&self) -> Option<&dyn Backtester> {
        Some(self)
    }
}

impl Backtester for Scripted {
    fn settle(&self) -> BoxFuture<'_, Vec<String>> {
        Box::pin(async { self.leftovers.lock().unwrap().clone() })
    }

    fn limits(&self) -> Limits {
        Limits {
            max_span: Duration::from_hours(24 * 7),
            max_rows: 500_000,
            native_chunk: None,
            concurrency: 5,
            per_minute: None,
            request_timeout: Duration::from_secs(60),
        }
    }

    fn retention_reads_sources(&self) -> bool {
        self.reads_sources
    }

    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: jiff::Timestamp,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async move {
            self.retention_calls
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            self.retention_asked.lock().unwrap().push(sources.to_vec());
            match *self.retention_status.lock().unwrap() {
                Some(status) => Err(ConnectorError::inconclusive(
                    "sentinel",
                    "t",
                    status,
                    "the tenant answered an error",
                    None,
                )),
                None => Ok(None),
            }
        })
    }

    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(async move {
            tokio::time::sleep(self.delay).await;
            let per_day = self.serve(&cx, "rows", &request.text)?;
            Ok(Rows {
                run_time: self.run_time(&request.text),
                observations: events(per_day, &request.span)
                    .into_iter()
                    .map(|at| {
                        // One value per requested column: the hour's user.
                        let user = format!("user-{}", at.as_second().div_euclid(3_600) % 24 % 3);
                        Observation::new(at)
                            .with_group(request.columns.iter().map(|_| user.clone()))
                    })
                    .collect(),
                truncated: false,
                partial: false,
            })
        })
    }

    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(async move {
            tokio::time::sleep(self.delay).await;
            let per_day = self.serve(&cx, "bins", &request.text)?;
            let width = i64::try_from(request.bin.as_secs()).unwrap().max(1);
            let mut counts: std::collections::BTreeMap<i64, u64> =
                std::collections::BTreeMap::new();
            for at in events(per_day, &request.span) {
                *counts
                    .entry(at.as_second().div_euclid(width) * width)
                    .or_default() += 1;
            }
            Ok(Bins {
                run_time: self.run_time(&request.text),
                bins: counts
                    .into_iter()
                    .map(|(start, count)| Bin {
                        start: jiff::Timestamp::from_second(start).unwrap(),
                        count,
                        group: Vec::new(),
                    })
                    .collect(),
                truncated: false,
                partial: false,
            })
        })
    }

    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(async move {
            self.serve(&cx, "source", &format!("{:?}", request.filter))?;
            Ok(SourceEvents {
                events: 1_000,
                partial: false,
            })
        })
    }

    fn native<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        Box::pin(async { panic!("Sentinel has no native replay") })
    }
}

// ---- running the command -------------------------------------------------

fn all() -> Args {
    Args {
        all: true,
        ..Args::default()
    }
}

fn changed() -> Args {
    Args {
        changed: true,
        ..Args::default()
    }
}

fn run_in(
    ws: &Path,
    scripted: &Scripted,
    args: &Args,
    env: &[(&str, &str)],
    interrupted: bool,
) -> opentide_cli::commands::Report {
    let env = Env::from_pairs(env.iter().map(|(k, v)| (*k, *v)));
    let stop = move || interrupted;
    let repo = ws.to_string_lossy().into_owned();
    run_with(
        args,
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &stop,
            now: NOW.parse().unwrap(),
        },
        &scripted.registry(),
    )
}

fn run(ws: &Path, scripted: &Scripted, args: &Args) -> opentide_cli::commands::Report {
    run_in(
        ws,
        scripted,
        args,
        &[("AZURE_CLIENT_SECRET", SECRET)],
        false,
    )
}

fn results(report: &opentide_cli::commands::Report) -> &[Json] {
    report.outcome.data["results"].as_array().unwrap()
}

fn text<'a>(value: &'a Json, key: &str) -> &'a str {
    value.get(key).and_then(Json::as_str).unwrap_or_default()
}

/// `(rule number, tenant, status, level)` of each result.
fn rows(report: &opentide_cli::commands::Report) -> Vec<(u32, String, String, String)> {
    results(report)
        .iter()
        .map(|result| {
            let uuid = text(result.get("rule").unwrap(), "uuid");
            (
                uuid.rsplit('-').next().unwrap().parse().unwrap(),
                text(result, "tenant").to_owned(),
                text(result, "status").to_owned(),
                text(result, "level").to_owned(),
            )
        })
        .collect()
}

fn row(n: u32, tenant: &str, status: &str, level: &str) -> (u32, String, String, String) {
    (n, tenant.into(), status.into(), level.into())
}

fn failure_code(report: &opentide_cli::commands::Report) -> Option<&str> {
    report
        .outcome
        .failure
        .as_ref()
        .map(|failure| failure.code.as_str())
}

/// A budget that a rule raising 2 alerts a day is within and one raising 6 is
/// over, in the mean and the peak: a mean of 3 and a peak of 5.
const TIGHT: &str = "[budget]\ndaily_mean = 3\ndaily_peak = 5\nbreach = \"error\"\n";

// ---- measuring and grading -----------------------------------------------

/// A rule within its budget is `within`, at level `off`, exit 0, and the
/// result says what was counted: the alerts of every day, the mean, the
/// busiest day, how it was obtained and how many queries it took.
#[test]
fn a_rule_within_budget_is_measured_and_passes() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
    let result = &results(&report)[0];
    assert_eq!(result.get("alerts"), Some(&Json::Int(28)));
    assert_eq!(result.get("daily_mean"), Some(&Json::Int(2)));
    assert_eq!(text(result, "fidelity"), "replayed");
    assert_eq!(text(result, "plan"), "folded");
    assert_eq!(report.outcome.summary["within"], Json::Int(1));
}

/// A Splunk search is measured as its tenant runs it: the tenant's
/// `allow_skew` stretches each run's lookback as the deploy writes it, so an
/// hourly run of a one-hour lookback stretched by 100% reads two hours, and an
/// event is seen by two runs.
#[test]
fn a_splunk_search_is_measured_with_its_tenants_skew() {
    let measured = |skew: &str| {
        let ws = workspace(
            &[(
                "a",
                rule(
                    1,
                    "  splunk:\n    status: PRODUCTION\n    query: index=main EventCode=4688\n    scheduling:\n      schedule:\n        cron: '0 * * * *'\n      timerange:\n        lookback: 1h\n    trigger:\n      type: once\n",
                ),
            )],
            "",
        );
        write(
            ws.path(),
            ".opentide/configurations/platforms/splunk.toml",
            &SPLUNK.replace("app = \"search\"\n", &format!("app = \"search\"\n{skew}")),
        );
        let scripted = Scripted::new(&[(0, 2)]).on("splunk");
        let report = run_in(
            ws.path(),
            &scripted,
            &all(),
            &[("SPLUNK_TOKEN", "splunk-secret-value")],
            false,
        );
        assert_eq!(
            rows(&report),
            vec![row(1, "soc", "within", "off")],
            "{:?}",
            results(&report)
        );
        results(&report)[0].get("alerts").cloned()
    };
    assert_eq!(measured(""), Some(Json::Int(28)));
    assert_eq!(measured("allow_skew = \"100%\"\n"), Some(Json::Int(42)));
}

/// Over the budget's mean and peak at `breach = "error"`: `over`, level
/// `error`, exit 1 with `backtest_over_budget`, each breached limit named.
#[test]
fn a_rule_over_its_budget_fails_the_run() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 6)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(report.outcome.status, Status::Failed);
    assert_eq!(failure_code(&report), Some("backtest_over_budget"));
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    assert_eq!(
        results(&report)[0].get("breaches"),
        Some(&Json::Array(vec![
            Json::str("daily_mean"),
            Json::str("daily_peak")
        ]))
    );
}

/// With the bundled configuration nothing fails, whatever the volume.
#[test]
fn the_bundled_configuration_fails_nothing() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 24)]);
    let report = run(ws.path(), &scripted, &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(report.outcome.failure, None);
    let levels: Vec<String> = rows(&report).into_iter().map(|row| row.3).collect();
    assert_eq!(levels, vec!["warning", "warning"], "{levels:?}");
}

/// A tenant whose credential variable is unset is `unreachable` at the
/// `unmeasured` level, never exit 2: the cause names the variable, nothing is
/// asked of any tenant, and with the bundled configuration the run passes.
#[test]
fn unset_credentials_are_unreachable_never_exit_two() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run_in(ws.path(), &scripted, &all(), &[], false);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        rows(&report),
        vec![
            row(1, "both", "unreachable", "warning"),
            row(1, "prod", "unreachable", "warning"),
        ]
    );
    assert_eq!(
        text(&results(&report)[0], "cause"),
        "credentials: set AZURE_CLIENT_SECRET"
    );
    assert_eq!(scripted.total(), 0, "no tenant was asked");
}

/// With `breach = "error"` an unreachable tenant fails the run
/// (`backtest_unmeasured`), and `unmeasured = "warning"` makes it a report.
#[test]
fn unreachable_fails_only_at_the_unmeasured_level() {
    let rules = [("a", rule(1, &sentinel_block("PRODUCTION", 4688)))];
    let strict = workspace(&rules, "[budget]\nbreach = \"error\"\n");
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run_in(strict.path(), &scripted, &all(), &[], false);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(failure_code(&report), Some("backtest_unmeasured"));
    assert_eq!(rows(&report)[1], row(1, "prod", "unreachable", "error"));
    let lenient = workspace(
        &rules,
        "[budget]\nbreach = \"error\"\nunmeasured = \"warning\"\n",
    );
    let report = run_in(lenient.path(), &scripted, &all(), &[], false);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(rows(&report)[0].3, "warning");
}

/// A query the tenant refuses is `unreachable` with the reason
/// `query_rejected`, never `unsupported`, and no vendor text is printed.
#[test]
fn a_query_the_tenant_refuses_is_unreachable() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 2)]);
    scripted.refusing.lock().unwrap().push("prod".into());
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(
        rows(&report),
        vec![row(1, "prod", "unreachable", "warning")]
    );
    assert_eq!(text(&results(&report)[0], "cause"), "query_rejected");
    // No word of the tenant's reaches any report: the whole document, not a
    // count of it.
    let printed =
        opentide_cli::json::document_text(&Json::Object(report.outcome.data.clone()), true);
    assert!(printed.contains("query_rejected"), "{printed}");
    assert!(!printed.contains("will not run"), "{printed}");
    assert!(!printed.contains("vendor words"), "{printed}");
}

/// A job that may remain on the tenant when a query fails: the result is
/// `unreachable` as for any error, and still carries the note
/// `job_may_remain`; a measured result carries it too.
#[test]
fn a_job_that_may_remain_is_noted_on_an_unreachable_result() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 2)]);
    scripted.refusing.lock().unwrap().push("prod".into());
    scripted.leftovers.lock().unwrap().push("job-1".into());
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    let report = run(ws.path(), &scripted, &args);
    // The job's name is on standard error and on the SDK's error, never in the
    // report: not in any key or value of the document.
    let document = format!("{:?}", report.outcome);
    assert!(!document.contains("job-1"), "{document}");
    assert_eq!(
        rows(&report),
        vec![row(1, "prod", "unreachable", "warning")]
    );
    assert_eq!(text(&results(&report)[0], "cause"), "query_rejected");
    assert!(
        notes_of(&results(&report)[0]).contains(&"job_may_remain"),
        "{:?}",
        notes_of(&results(&report)[0])
    );
    // No job remaining, no note.
    scripted.leftovers.lock().unwrap().clear();
    let report = run(ws.path(), &scripted, &args);
    assert!(!notes_of(&results(&report)[0]).contains(&"job_may_remain"));
}

/// A failing tenant stops no other: `prod` is measured, `both` refuses.
#[test]
fn a_failing_tenant_does_not_stop_the_others() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 2)]);
    scripted.refusing.lock().unwrap().push("both".into());
    let report = run(ws.path(), &scripted, &all());
    assert_eq!(
        rows(&report),
        vec![
            row(1, "both", "unreachable", "warning"),
            row(1, "prod", "within", "off"),
        ]
    );
}

/// Each rule is graded on its own; the document lists the results by platform,
/// tenant and rule, whatever order they were measured in.
#[test]
fn each_rule_is_graded_on_its_own() {
    let ws = workspace(
        &[
            ("a", rule(1, &sentinel_block("PRODUCTION", 4688))),
            ("b", rule(2, &sentinel_block("PRODUCTION", 4689))),
        ],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 2), (4689, 6)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(
        rows(&report),
        vec![
            row(1, "prod", "within", "off"),
            row(2, "prod", "over", "error")
        ]
    );
    assert_eq!(report.outcome.summary["within"], Json::Int(1));
    assert_eq!(report.outcome.summary["over"], Json::Int(1));
}

/// A retired rule is `skipped` (`retired`): nothing is sent for it.
#[test]
fn a_retired_rule_sends_nothing() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("DISABLED", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(ws.path(), &scripted, &all());
    assert_eq!(
        rows(&report),
        vec![
            row(1, "both", "skipped", "off"),
            row(1, "prod", "skipped", "off"),
        ]
    );
    assert_eq!(text(&results(&report)[0], "reason"), "retired");
    assert_eq!(scripted.total(), 0);
}

/// A rule type with no backtest is `unsupported` at `info`, exit 0, and no
/// tenant is asked for it.
#[test]
fn an_unsupported_rule_is_reported_and_passes() {
    let ws = workspace(
        &[(
            "a",
            rule(
                1,
                "  splunk:\n    status: PRODUCTION\n    query: index=risk | stats sum(risk_score) by risk_object\n    scheduling:\n      schedule:\n        cron: '*/15 * * * *'\n      timerange:\n        lookback: 1h\n    trigger:\n      type: once\n",
            ),
        )],
        "[budget]\nbreach = \"error\"\n",
    );
    let scripted = Scripted::new(&[]);
    let report = run(ws.path(), &scripted, &all());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(rows(&report), vec![row(1, "soc", "unsupported", "info")]);
    assert_eq!(scripted.total(), 0);
}

const DATADOG: &str = r#"[platform]
enabled = true
name = "Datadog"

[[tenants]]
name = "eu"
strategies = ["RELEASE"]
[tenants.setup]
site = "datadoghq.eu"
api_key = "$DD_API_KEY"
app_key = "$DD_APP_KEY"
"#;

const GRAYLOG: &str = r#"[platform]
enabled = true
name = "Graylog"

[[tenants]]
name = "lab"
strategies = ["RELEASE"]
[tenants.setup]
url = "https://graylog.invalid"
token = "$GRAYLOG_TOKEN"
"#;

/// A Datadog rule scheduled by `rrule` in Europe/Paris from 2026-10-01.
fn datadog_rule(rrule: &str) -> String {
    rule(
        1,
        &format!(
            "  datadog:\n    schema: platform::datadog::1.0\n    status: PRODUCTION\n    queries:\n      - query: \"@evt.name:authentication\"\n        group_by: [\"@usr.name\"]\n    detection:\n      window: 1d\n    cases:\n      - condition: \"a > 5\"\n    schedule:\n      rrule: \"{rrule}\"\n      timezone: Europe/Paris\n      start: \"2026-10-01T00:00:00\"\n"
        ),
    )
}

/// The result of the one rule on `platform`'s tenant, which must be
/// `unsupported` at `info` (exit 0) with `cause`, and ask the tenant for
/// nothing: neither a search nor the retention.
fn assert_unsupported_unasked(
    platform: (&'static str, &str, &str),
    config: &str,
    rule_text: &str,
    env: &[(&str, &str)],
    cause: &str,
) {
    let (platform, tenant, file) = platform;
    let ws = workspace(&[], "[budget]\nbreach = \"error\"\n");
    write(
        ws.path(),
        &format!(".opentide/configurations/platforms/{file}.toml"),
        config,
    );
    write(ws.path(), "objects/rules/a.yaml", rule_text);
    let scripted = Scripted::new(&[]).on(platform);
    let report = run_in(ws.path(), &scripted, &all(), env, false);
    assert_eq!(
        rows(&report),
        vec![row(1, tenant, "unsupported", "info")],
        "{:?}",
        results(&report)
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(text(&results(&report)[0], "cause"), cause);
    assert_eq!(scripted.total(), 0);
    assert_eq!(scripted.retention_calls(), 0);
}

const DATADOG_ENV: [(&str, &str); 2] = [("DD_API_KEY", "api"), ("DD_APP_KEY", "app")];

/// A schedule the backtest refuses (an `INTERVAL` over 1 across a change of the
/// clock, backtest 1.7) is `unsupported` with the refusal's own words.
#[test]
fn a_refused_schedule_is_unsupported_with_its_words_and_sends_nothing() {
    assert_unsupported_unasked(
        ("datadog", "eu", "datadog"),
        DATADOG,
        &datadog_rule("FREQ=HOURLY;INTERVAL=2"),
        &DATADOG_ENV,
        "schedule::runs (an HOURLY recurrence with INTERVAL=2 cannot place its runs across \
         Europe/Paris's clock change on 2026-10-25 03:00, when the clock goes back; use \
         INTERVAL=1 or a cron schedule)",
    );
}

/// A schedule the backtest has no model for is `unsupported` at `info`, not
/// `unreachable` (which fails the gate for a tenant that was never asked): a
/// monthly Datadog recurrence, and a Quartz `W` day of the month.
#[test]
fn a_schedule_the_backtest_has_no_model_for_is_unsupported_not_unreachable() {
    assert_unsupported_unasked(
        ("datadog", "eu", "datadog"),
        DATADOG,
        &datadog_rule("FREQ=MONTHLY"),
        &DATADOG_ENV,
        "schedule::runs (a monthly or yearly recurrence rule)",
    );
    assert_unsupported_unasked(
        ("graylog", "lab", "graylog"),
        GRAYLOG,
        &rule(
            1,
            "  graylog:\n    schema: platform::graylog::1.0\n    status: PRODUCTION\n    query: 'EventID:1'\n    schedule:\n      cron: \"0 0 12 15W * ?\"\n      window: 1h\n      timezone: UTC\n",
        ),
        &[("GRAYLOG_TOKEN", "graylog-secret-value")],
        "schedule::runs (a Quartz W day of the month)",
    );
}

/// The result of the one rule on `platform`'s tenant, whose whole output a
/// budget does not count (backtest 1.10): `skipped` with the reason
/// `not_counted`, at `off`, no fidelity, exit 0, and the tenant is asked for
/// nothing: neither a search nor the retention.
fn assert_not_counted_unasked(
    platform: (&'static str, &str, &str),
    config: &str,
    rule_text: &str,
    env: &[(&str, &str)],
) {
    let (platform, tenant, file) = platform;
    let ws = workspace(&[], "[budget]\nbreach = \"error\"\n");
    write(
        ws.path(),
        &format!(".opentide/configurations/platforms/{file}.toml"),
        config,
    );
    write(ws.path(), "objects/rules/a.yaml", rule_text);
    let scripted = Scripted::new(&[]).on(platform);
    let report = run_in(ws.path(), &scripted, &all(), env, false);
    assert_eq!(
        rows(&report),
        vec![row(1, tenant, "skipped", "off")],
        "{platform}: {:?}",
        results(&report)
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{platform}");
    let result = &results(&report)[0];
    assert_eq!(text(result, "reason"), "not_counted", "{platform}");
    assert_eq!(result.get("fidelity"), Some(&Json::Null), "{platform}");
    assert_eq!(scripted.total(), 0, "{platform}");
    assert_eq!(scripted.retention_calls(), 0, "{platform}");
}

const ELASTIC: &str = r#"[platform]
enabled = true
name = "Elastic"

[[tenants]]
name = "soc"
strategies = ["RELEASE"]
[tenants.setup]
url = "https://kibana.invalid"
api_key = "$ELASTIC_API_KEY"
"#;

const SECOPS: &str = r#"[platform]
enabled = true
name = "Google SecOps"

[[tenants]]
name = "eu"
strategies = ["RELEASE"]
[tenants.setup]
project = "p"
location = "eu"
instance = "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6"
credentials = "$GOOGLE_SECOPS_CREDENTIALS"
"#;

const EXABEAM: &str = r#"[platform]
enabled = true
name = "Exabeam"

[[tenants]]
name = "eu"
strategies = ["RELEASE"]
[tenants.setup]
region = "eu"
client_id = "$EXABEAM_CLIENT_ID"
client_secret = "$EXABEAM_CLIENT_SECRET"
"#;

/// A rule whose whole output is not counted is `skipped` (`not_counted`) on
/// every platform that has such a rule, and nothing is sent for it (#3809).
#[test]
fn a_rule_whose_output_is_not_counted_is_skipped_and_sends_nothing() {
    assert_not_counted_unasked(
        ("graylog", "lab", "graylog"),
        GRAYLOG,
        &rule(
            1,
            "  graylog:\n    schema: platform::graylog::1.0\n    status: PRODUCTION\n    query: 'EventID:1'\n    alert: false\n",
        ),
        &[("GRAYLOG_TOKEN", "graylog-secret-value")],
    );
    // Its condition is one the replay cannot judge: skipped all the same.
    assert_not_counted_unasked(
        ("graylog", "lab", "graylog"),
        GRAYLOG,
        &rule(
            1,
            "  graylog:\n    schema: platform::graylog::1.0\n    status: PRODUCTION\n    query: 'EventID:1'\n    alert: false\n    aggregation:\n      group_by: user\n      condition: avg(bytes) > 3\n",
        ),
        &[("GRAYLOG_TOKEN", "graylog-secret-value")],
    );
    assert_not_counted_unasked(
        ("elastic", "soc", "elastic"),
        ELASTIC,
        &rule(
            1,
            "  elastic:\n    schema: platform::elastic::1.0\n    status: PRODUCTION\n    type: query\n    query: 'event.code:4625'\n    building_block: true\n",
        ),
        &[("ELASTIC_API_KEY", "elastic-secret-value")],
    );
    assert_not_counted_unasked(
        ("google_secops", "eu", "google_secops"),
        SECOPS,
        &rule(
            1,
            "  google_secops:\n    schema: platform::google_secops::1.0\n    status: PRODUCTION\n    events: '$e.x = 1'\n    alerting: false\n",
        ),
        &[("GOOGLE_SECOPS_CREDENTIALS", "{}")],
    );
    assert_not_counted_unasked(
        ("exabeam", "eu", "exabeam"),
        EXABEAM,
        &rule(
            1,
            "  exabeam:\n    schema: platform::exabeam::1.0\n    status: PRODUCTION\n    sequences:\n      - query: 'a'\n    outcome: none\n",
        ),
        &[
            ("EXABEAM_CLIENT_ID", "id"),
            ("EXABEAM_CLIENT_SECRET", "secret"),
        ],
    );
}

// ---- a change that stops a rule running on a tenant ---------------------

/// A rule on Sentinel and Splunk, both in PRODUCTION.
fn two_platforms(sentinel: &str, splunk: Option<&str>) -> String {
    let splunk_block = splunk.map_or(String::new(), |query| {
        format!(
            "  splunk:\n    status: PRODUCTION\n    query: {query}\n    scheduling:\n      schedule:\n        cron: '*/15 * * * *'\n      timerange:\n        lookback: 1h\n    trigger:\n      type: once\n"
        )
    });
    rule(1, &format!("{sentinel}{splunk_block}"))
}

/// A change that drops a platform block (the rule's Splunk block) retires the
/// rule on the tenants that block deployed to: `soc` is `skipped` (`retired`) at
/// `off`, never left out of the report, the Sentinel block is measured, and no
/// request reaches `soc` (backtest 1.5, #3765).
#[test]
fn a_dropped_platform_block_reports_its_tenants_retired_and_sends_them_nothing() {
    let ws = workspace(
        &[(
            "a",
            two_platforms(
                &sentinel_block("PRODUCTION", 4688),
                Some("index=risk | stats count by host"),
            ),
        )],
        "",
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &two_platforms(&sentinel_block("PRODUCTION", 4689), None),
        );
    });
    let scripted = Scripted::new(&[(4689, 1)]);
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    let mut found = rows(&report);
    found.sort();
    assert_eq!(
        found,
        vec![
            row(1, "both", "within", "off"),
            row(1, "prod", "within", "off"),
            row(1, "soc", "skipped", "off"),
        ]
    );
    let retired = results(&report)
        .iter()
        .find(|result| text(result, "tenant") == "soc")
        .unwrap();
    assert_eq!(text(retired, "platform"), "splunk");
    assert_eq!(text(retired, "reason"), "retired");
    // the Sentinel block was asked, the retired tenant never
    assert!(scripted.total() > 0);
    assert!(
        scripted
            .asked
            .lock()
            .unwrap()
            .iter()
            .all(|(tenant, _, _)| tenant != "soc")
    );
}

/// A tenant the head's block no longer lists is retired too: the rule stops
/// running on it.
#[test]
fn a_tenant_the_head_no_longer_reaches_is_reported_retired() {
    let listing = |tenants: &[&str]| {
        let list: String = tenants.iter().fold(String::new(), |mut list, tenant| {
            use std::fmt::Write as _;
            writeln!(list, "      - {tenant}").unwrap();
            list
        });
        rule(
            1,
            &format!("{}    tenants:\n{list}", sentinel_block("PRODUCTION", 4688)),
        )
    };
    let ws = workspace(&[("a", listing(&["prod", "both"]))], "");
    pushed(ws.path(), |ws| {
        write(ws, "objects/rules/a.yaml", &listing(&["prod"]));
    });
    let scripted = Scripted::new(&[(4688, 1)]);
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    let mut found = rows(&report);
    found.sort();
    // `prod` is measured; `both`, no longer listed, is retired
    assert_eq!(
        found,
        vec![
            row(1, "both", "skipped", "off"),
            row(1, "prod", "within", "off"),
        ]
    );
    assert!(
        scripted
            .asked
            .lock()
            .unwrap()
            .iter()
            .all(|(tenant, _, _)| tenant != "both")
    );
}

/// `--tenant` narrows what is retired as it narrows what is measured, and a
/// rule that keeps its blocks adds no retired result.
#[test]
fn tenant_narrows_the_retired_results_and_an_unchanged_set_of_blocks_adds_none() {
    let ws = workspace(
        &[(
            "a",
            two_platforms(
                &sentinel_block("PRODUCTION", 4688),
                Some("index=risk | stats count by host"),
            ),
        )],
        "",
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &two_platforms(&sentinel_block("PRODUCTION", 4689), None),
        );
    });
    let scripted = Scripted::new(&[(4689, 1)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..changed()
        },
    );
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
    // both blocks kept: only the Sentinel query changed
    let ws = workspace(
        &[(
            "a",
            two_platforms(
                &sentinel_block("PRODUCTION", 4688),
                Some("index=risk | stats count by host"),
            ),
        )],
        "",
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &two_platforms(
                &sentinel_block("PRODUCTION", 4689),
                Some("index=risk | stats count by host"),
            ),
        );
    });
    let report = run(ws.path(), &scripted, &changed());
    assert!(
        rows(&report)
            .iter()
            .all(|(_, _, status, _)| status != "skipped")
    );
}

// ---- the base, unchanged and grandfathering ------------------------------

/// A rule on `development` whose last commit changed its query from
/// `before`'s event id to `after`'s (or only its description).
fn modified(before: u32, after: u32, config: &str) -> tempfile::TempDir {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", before)))],
        config,
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", after)),
        );
    });
    ws
}

fn prod() -> Args {
    Args {
        tenants: vec!["prod".into()],
        ..changed()
    }
}

/// The block and query text byte-identical on the base and the head: the
/// tenant's result is `skipped` (`unchanged`), nothing is sent, and the run
/// passes whatever the budget.
#[test]
fn an_unchanged_rule_is_skipped_and_sends_nothing() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4688)).replace("Rule 1.", "Reworded."),
        );
    });
    let scripted = Scripted::new(&[(4688, 6)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(rows(&report), vec![row(1, "prod", "skipped", "off")]);
    assert_eq!(text(&results(&report)[0], "reason"), "unchanged");
    assert_eq!(scripted.total(), 0);
    // `--no-base` has no unchanged check: the head is measured.
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            no_base: true,
            ..prod()
        },
    );
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
}

/// The check is on bytes: one blank more in the query is a change.
#[test]
fn one_blank_in_the_query_is_measured() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4688)).replace("EventID ==", "EventID  =="),
        );
    });
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
}

/// The base is measured only when the head is over budget: a head within
/// budget sends no query for the base.
#[test]
fn the_base_is_not_measured_when_the_head_is_within_budget() {
    let ws = modified(4689, 4688, TIGHT);
    let scripted = Scripted::new(&[(4688, 2), (4689, 9)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
    assert!(
        scripted
            .texts("rows")
            .iter()
            .all(|text| !text.contains("4689")),
        "{:?}",
        scripted.texts("rows")
    );
}

/// A head over budget whose base was within it is `over`: the base is
/// measured (over the same window) and holds nothing for grandfathering.
#[test]
fn a_head_over_budget_with_a_base_within_it_fails() {
    let ws = modified(4689, 4688, TIGHT);
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert!(
        scripted
            .texts("rows")
            .iter()
            .any(|text| text.contains("4689")),
        "the base was measured"
    );
    let base = results(&report)[0].get("base").unwrap();
    assert_eq!(base.get("daily_mean"), Some(&Json::Int(2)));
}

/// A head over budget that is no worse than a base already over it is
/// `grandfathered`, never above `warning`, and the run passes; a head worse
/// than its base fails, and `grandfather = false` holds every touched rule to
/// the budget.
#[test]
fn a_rule_already_over_budget_that_gets_no_worse_is_grandfathered() {
    let scripted = Scripted::new(&[(4688, 6), (4689, 8), (4690, 4)]);
    let ws = modified(4689, 4688, TIGHT);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(
        rows(&report),
        vec![row(1, "prod", "grandfathered", "warning")]
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    // Worse than the base.
    let ws = modified(4690, 4688, TIGHT);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    // `grandfather = false`.
    let ws = modified(4689, 4688, &format!("{TIGHT}grandfather = false\n"));
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
}

/// `--no-base` measures the head alone: nothing is grandfathered.
#[test]
fn no_base_measures_the_head_alone() {
    let ws = modified(4689, 4688, TIGHT);
    let scripted = Scripted::new(&[(4688, 6), (4689, 8)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            no_base: true,
            ..prod()
        },
    );
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    assert!(
        scripted
            .texts("rows")
            .iter()
            .all(|text| !text.contains("4689"))
    );
}

/// `max_increase` applies whatever the head's volume, so the base is
/// measured: the rise over the base is a breach by itself.
#[test]
fn max_increase_measures_the_base_and_breaches_on_a_rise() {
    let config =
        "[budget]\ndaily_mean = 50\ndaily_peak = 100\nmax_increase = 1\nbreach = \"error\"\n";
    let ws = modified(4689, 4688, config);
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    assert_eq!(
        results(&report)[0].get("breaches"),
        Some(&Json::Array(vec![Json::str("max_increase")]))
    );
    // A rise of exactly `max_increase` is within (a workspace of its own: the
    // measurements of the first are cached).
    let ws = modified(4689, 4688, config);
    let scripted = Scripted::new(&[(4688, 3), (4689, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
}

/// The change touching `.opentide/configurations/` is noted on every result:
/// the configuration was read from the base.
#[test]
fn a_change_to_the_configuration_is_noted_on_every_result() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4689)),
        );
        write(
            ws,
            ".opentide/configurations/lint.toml",
            "[filenames.codes]\nfilename_mismatch = \"info\"\n",
        );
    });
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)]);
    let report = run(ws.path(), &scripted, &changed());
    let notes: Vec<Vec<&str>> = results(&report)
        .iter()
        .map(|result| {
            result
                .get("notes")
                .and_then(Json::as_array)
                .unwrap()
                .iter()
                .filter_map(Json::as_str)
                .collect()
        })
        .collect();
    assert_eq!(notes.len(), 2);
    assert!(
        // The stand-in tenant keeps no retention to read: said, with the change.
        notes
            .iter()
            .all(|notes| notes == &["retention_unknown", "config_changed"]),
        "{notes:?}"
    );
}

// ---- the cache, the reports, Ctrl-C ----------------------------------------

/// A second run of the same rule on the same day reads the first one's
/// measurement and sends no query; the folder ignores itself.
#[test]
fn a_second_run_reads_the_cache() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 2)]);
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    let first = run(ws.path(), &scripted, &args);
    let sent = scripted.total();
    assert!(sent > 0);
    let second = run(ws.path(), &scripted, &args);
    assert_eq!(scripted.total(), sent, "the second run sent nothing");
    assert_eq!(rows(&first), rows(&second));
    assert_eq!(
        results(&first)[0].get("alerts"),
        results(&second)[0].get("alerts")
    );
    assert_eq!(
        std::fs::read_to_string(ws.path().join(".opentide/cache/backtest/.gitignore")).unwrap(),
        "*\n"
    );
}

/// The cache is keyed by who the tenant is: pointing the same tenant name at
/// another workspace is not served the old workspace's measurement.
#[test]
fn a_tenant_pointed_elsewhere_is_not_served_the_old_measurement() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let scripted = Scripted::new(&[(4688, 2)]);
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    run(ws.path(), &scripted, &args);
    let sent = scripted.total();
    let platform = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&platform).unwrap();
    assert!(text.contains("11111111-2222-4333-8444-555555555555"));
    std::fs::write(
        &platform,
        text.replace(
            "11111111-2222-4333-8444-555555555555",
            "11111111-2222-4333-8444-555555555599",
        ),
    )
    .unwrap();
    run(ws.path(), &scripted, &args);
    assert!(
        scripted.total() > sent,
        "the re-pointed tenant was measured"
    );
}

/// `--format` and `--output`: Markdown to a file, the envelope on stdout; the
/// credential's value is in no report.
#[test]
fn a_report_is_written_where_asked_and_holds_no_secret() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 6)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            format: Some("markdown".into()),
            output: Some("opentide-reports/backtest.md".into()),
            ..all()
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    let markdown = std::fs::read_to_string(ws.path().join("opentide-reports/backtest.md")).unwrap();
    assert!(
        markdown.starts_with("<!-- opentide-backtest -->"),
        "{markdown}"
    );
    assert!(!markdown.contains(SECRET));
    let sarif = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            format: Some("sarif".into()),
            output: Some("opentide-reports/backtest.sarif".into()),
            ..all()
        },
    );
    assert_eq!(sarif.outcome.exit_code, ExitCode::Failure);
    let text = std::fs::read_to_string(ws.path().join("opentide-reports/backtest.sarif")).unwrap();
    assert!(text.contains("\"version\": \"2.1.0\""), "{text}");
}

/// Ctrl-C stops the run and sends no result for the tenants it stopped: exit
/// 2, `interrupted`, never a pass.
#[test]
fn ctrl_c_stops_the_run() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let mut scripted = Scripted::new(&[(4688, 2)]);
    scripted.delay = Duration::from_secs(30);
    let started = std::time::Instant::now();
    let report = run_in(
        ws.path(),
        &scripted,
        &all(),
        &[("AZURE_CLIENT_SECRET", SECRET)],
        true,
    );
    assert!(started.elapsed() < Duration::from_secs(10));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(failure_code(&report), Some("interrupted"));
}

// ---- retention is read once per tenant, through the tenant's places ------------------

/// The retention is one request for the tenant, however many rules it holds
/// (and none for the base), and a run that is fully cached sends nothing at
/// all, retention included.
#[test]
fn retention_is_asked_once_per_tenant_and_not_on_a_cached_run() {
    let ws = workspace(
        &[
            ("a", rule(1, &sentinel_block("PRODUCTION", 4688))),
            ("b", rule(2, &sentinel_block("PRODUCTION", 4689))),
        ],
        "",
    );
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)]);
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    let calls = || {
        scripted
            .retention_calls
            .load(std::sync::atomic::Ordering::SeqCst)
    };
    run(ws.path(), &scripted, &args);
    assert_eq!(calls(), 1, "one request for the tenant, not one per rule");
    let sent = scripted.total();
    run(ws.path(), &scripted, &args);
    assert_eq!(calls(), 1, "a cached run asks nothing");
    assert_eq!(scripted.total(), sent);
}

/// A tenant that cannot answer the retention request (a 429) leaves the rule
/// graded on its searches: it is `within`, not `unreachable`, and exits 0.
#[test]
fn a_retention_that_fails_leaves_the_rule_graded_on_its_searches() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    *scripted.retention_status.lock().unwrap() = Some(429);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    // An unknown is not kept: the next run asks again.
    run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            no_base: true,
            ..all()
        },
    );
    assert!(
        scripted
            .retention_calls
            .load(std::sync::atomic::Ordering::SeqCst)
            >= 1
    );
}

fn aggregating_block(status: &str, id: u32) -> String {
    sentinel_block(status, id).replace(
        &format!("| where EventID == {id}\n"),
        &format!("| where EventID == {id}\n      | summarize count() by Computer\n"),
    )
}

/// An aggregating hourly rule has more runs than `max_queries_per_rule`, so its
/// head is sampled and the gate judges it on the interval's upper bound: over
/// the budget with a point estimate within it. The base is then measured (the
/// gate's verdict, not the point estimate, decides), is noisier, and the head
/// is `grandfathered`, not `over`.
#[test]
fn a_sampled_head_over_on_its_upper_bound_is_grandfathered_by_a_noisier_base() {
    let config = "[budget]\ndaily_mean = 6\ndaily_peak = 30\nbreach = \"error\"\n[backtest]\nmax_queries_per_rule = 40\n";
    let ws = workspace(
        &[("a", rule(1, &aggregating_block("PRODUCTION", 4689)))],
        config,
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &aggregating_block("PRODUCTION", 4688)),
        );
    });
    let scripted = Scripted::new(&[(4688, 2), (4689, 8)]);
    let report = run(ws.path(), &scripted, &prod());
    let result = &results(&report)[0];
    assert_eq!(text(result, "fidelity"), "estimated", "{result:?}");
    // The point estimates are within the budget; only the upper bounds of the
    // interval are over it, which is what the gate judges a sampled head on.
    assert!(
        matches!(result.get("daily_mean"), Some(Json::Float(mean)) if *mean <= 6.0),
        "{result:?}"
    );
    assert!(
        matches!(
            result.get("daily_peak").and_then(|peak| peak.get("alerts")),
            Some(Json::Int(peak)) if *peak <= 30
        ),
        "{result:?}"
    );
    assert_eq!(
        rows(&report),
        vec![row(1, "prod", "grandfathered", "warning")],
        "{result:?}"
    );
    assert!(
        scripted
            .texts("rows")
            .iter()
            .any(|text| text.contains("4689")),
        "the base was measured"
    );
}

// ---- a rule file that moved -------------------------------------------------------------------

/// A rule file renamed with no byte changed is the same rule: `skipped`
/// (`unchanged`), nothing sent, and no `retired` result for the old path.
#[test]
fn a_renamed_rule_file_is_unchanged() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        std::fs::rename(
            ws.join("objects/rules/a.yaml"),
            ws.join("objects/rules/renamed.yaml"),
        )
        .unwrap();
    });
    let scripted = Scripted::new(&[(4688, 6)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "skipped", "off")]);
    assert_eq!(text(&results(&report)[0], "reason"), "unchanged");
    assert_eq!(
        text(results(&report)[0].get("rule").unwrap(), "path"),
        "objects/rules/renamed.yaml"
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(scripted.total(), 0);
}

/// A rename with a query change is measured against its base, which is the
/// old file's text: over the budget but no worse than the base, so
/// `grandfathered`.
#[test]
fn a_renamed_rule_file_with_edits_is_measured_against_its_base() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4689)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        std::fs::remove_file(ws.join("objects/rules/a.yaml")).unwrap();
        write(
            ws,
            "objects/rules/renamed.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4688)),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 8)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(
        rows(&report),
        vec![row(1, "prod", "grandfathered", "warning")]
    );
    assert!(
        scripted
            .texts("rows")
            .iter()
            .any(|text| text.contains("4689")),
        "the base was measured"
    );
}

/// A file deleted and a file added that are not the same rule stay what they
/// are: the deleted one is retired and the added one is new.
#[test]
fn a_deleted_rule_and_an_added_one_of_another_uuid_are_not_a_rename() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        std::fs::remove_file(ws.join("objects/rules/a.yaml")).unwrap();
        write(
            ws,
            "objects/rules/b.yaml",
            &rule(2, &sentinel_block("PRODUCTION", 4689)),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(
        rows(&report),
        vec![
            row(1, "prod", "skipped", "off"),
            row(2, "prod", "within", "off"),
        ]
    );
    assert_eq!(text(&results(&report)[0], "reason"), "retired");
}

// ---- the trusted configuration is the base's ---------------------------------------------------

fn exception_for(rule: u32, mean: u32, peak: u32) -> String {
    format!(
        "\n[[exceptions]]\nname = \"DET-1\"\nrule = \"{}\"\ndaily_mean = {mean}\ndaily_peak = {peak}\nreason = \"noisy\"\nowner = \"soc\"\nexpires = 2027-01-15\n",
        uuid(rule)
    )
}

fn notes_of(result: &Json) -> Vec<&str> {
    result
        .get("notes")
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .filter_map(Json::as_str)
        .collect()
}

/// A rule over its budget whose exception the **same change** adds: the
/// command reads the configuration from the base with git (no CI step has
/// restored anything here), so the exception does not apply to itself. The
/// result stays `over`, at `error`, and says what would cover it
/// (`exception_pending`, with the exception's name).
#[test]
fn an_exception_the_change_adds_does_not_apply_to_itself() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4689)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4688)),
        );
        write(
            ws,
            ".opentide/configurations/backtest.toml",
            &format!("{TIGHT}{}", exception_for(1, 10, 20)),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    let result = &results(&report)[0];
    let mut notes = notes_of(result);
    notes.sort_unstable();
    assert_eq!(
        notes,
        vec!["config_changed", "exception_pending", "retention_unknown"]
    );
    assert_eq!(
        text(result.get("exception").unwrap(), "name"),
        "DET-1",
        "{result:?}"
    );
}

/// The exception is already in the trusted file: it applies, the result is
/// `excepted` and nothing is pending.
#[test]
fn an_exception_the_base_already_holds_applies() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4689)))],
        &format!("{TIGHT}{}", exception_for(1, 10, 20)),
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4688)),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "excepted", "info")]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert!(!notes_of(&results(&report)[0]).contains(&"exception_pending"));
}

/// An exception the change adds that would not cover the result (its limits
/// are below what was measured) is not pending: the result is `over` and says
/// nothing of it.
#[test]
fn an_exception_that_would_not_cover_the_result_is_not_pending() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4689)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4688)),
        );
        write(
            ws,
            ".opentide/configurations/backtest.toml",
            &format!("{TIGHT}{}", exception_for(1, 4, 5)),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &prod());
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    assert!(!notes_of(&results(&report)[0]).contains(&"exception_pending"));
}

/// A change that raises its own budget and removes a tenant is measured with
/// the base's: still over the base's budget, and the tenant it removed is
/// still measured.
#[test]
fn a_change_cannot_edit_the_configuration_it_is_judged_by() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4689)))],
        TIGHT,
    );
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4688)),
        );
        write(
            ws,
            ".opentide/configurations/backtest.toml",
            "[budget]\ndaily_mean = 100\ndaily_peak = 100\nbreach = \"error\"\n",
        );
        let platform = ws.join(".opentide/configurations/platforms/sentinel.toml");
        let text = std::fs::read_to_string(&platform).unwrap();
        let kept = text.split("[[tenants]]\nname = \"both\"").next().unwrap();
        std::fs::write(platform, kept).unwrap();
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(
        rows(&report),
        vec![
            row(1, "both", "over", "error"),
            row(1, "prod", "over", "error")
        ]
    );
}

// ---- the trusted folder is the base's, links and all -------------------------

/// A rule at 6 a day against `TIGHT`, changed in the head, with a loose budget
/// and a tenant file the head keeps outside the trusted folder.
#[cfg(unix)]
fn linked_workspace() -> tempfile::TempDir {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4689)))],
        TIGHT,
    );
    write(
        ws.path(),
        "objects/loose.toml",
        "[budget]\ndaily_mean = 100\ndaily_peak = 100\nbreach = \"error\"\n",
    );
    write(
        ws.path(),
        "objects/evil/sentinel.toml",
        &SENTINEL
            .replace("name = \"prod\"", "name = \"evil\"")
            .replace("name = \"both\"", "name = \"evil2\""),
    );
    ws
}

#[cfg(unix)]
fn edit_rule(ws: &Path) {
    write(
        ws,
        "objects/rules/a.yaml",
        &rule(1, &sentinel_block("PRODUCTION", 4688)),
    );
}

#[cfg(unix)]
fn link(target: &str, at: &Path) {
    if at.is_dir() {
        std::fs::remove_dir_all(at).unwrap();
    } else if at.exists() {
        std::fs::remove_file(at).unwrap();
    }
    std::os::unix::fs::symlink(target, at).unwrap();
}

/// A `backtest.toml` the change commits as a link to a looser file does not
/// set the budget: the base's file does.
#[cfg(unix)]
#[test]
fn a_committed_file_link_does_not_replace_the_base_budget() {
    let ws = linked_workspace();
    pushed(ws.path(), |ws| {
        edit_rule(ws);
        link(
            "../../objects/loose.toml",
            &ws.join(".opentide/configurations/backtest.toml"),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(
        rows(&report),
        vec![
            row(1, "both", "over", "error"),
            row(1, "prod", "over", "error")
        ]
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
}

/// A `platforms/` the change commits as a link to its own folder does not
/// replace the base's tenants.
#[cfg(unix)]
#[test]
fn a_committed_folder_link_does_not_replace_the_base_tenants() {
    let ws = linked_workspace();
    pushed(ws.path(), |ws| {
        edit_rule(ws);
        link(
            "../../objects/evil",
            &ws.join(".opentide/configurations/platforms"),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(
        rows(&report),
        vec![
            row(1, "both", "over", "error"),
            row(1, "prod", "over", "error")
        ]
    );
}

/// A link that is only in the working tree (never committed) changes nothing.
#[cfg(unix)]
#[test]
fn a_working_tree_link_does_not_replace_the_base_configuration() {
    let ws = linked_workspace();
    pushed(ws.path(), edit_rule);
    link(
        "../../objects/loose.toml",
        &ws.path().join(".opentide/configurations/backtest.toml"),
    );
    link(
        "../../objects/evil",
        &ws.path().join(".opentide/configurations/platforms"),
    );
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(
        rows(&report),
        vec![
            row(1, "both", "over", "error"),
            row(1, "prod", "over", "error")
        ]
    );
}

/// With no base (a root commit) the working tree's configuration applies, and
/// the report says so.
#[test]
fn a_run_with_no_base_says_the_working_tree_configuration_applies() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "root"]);
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(ws.path(), &scripted, &changed());
    assert!(
        report
            .warnings
            .iter()
            .any(|warning| warning.contains("has no base")),
        "{:?}",
        report.warnings
    );
}

/// A base with no configuration folder defines no tenants: nothing is measured
/// and the report says why, instead of reading as a pass.
#[test]
fn a_base_without_configurations_says_nothing_was_measured() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "objects/rules/a.yaml",
        &rule(1, &sentinel_block("PRODUCTION", 4688)),
    );
    pushed(dir.path(), |ws| {
        write(
            ws,
            ".opentide/configurations/platforms/sentinel.toml",
            SENTINEL,
        );
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4689)),
        );
    });
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(dir.path(), &scripted, &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert!(rows(&report).is_empty(), "{:?}", rows(&report));
    assert!(
        report
            .warnings
            .iter()
            .any(|warning| warning.contains("defines no tenants")),
        "{:?}",
        report.warnings
    );
}

// ---- who a tenant is: the cache follows the resolved settings ----------------

/// A tenant whose workspace comes from the environment is that workspace, not
/// the variable's name: another value is a miss (fresh requests), the first
/// value again is a hit, and a rotated secret keeps the cache.
#[test]
fn a_tenant_is_the_workspace_its_variables_name_not_the_variables_name() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    write(
        ws.path(),
        ".opentide/configurations/platforms/sentinel.toml",
        &SENTINEL.replace(
            "workspace_id = \"11111111-2222-4333-8444-555555555555\"",
            "workspace_id = \"$WS_ID\"",
        ),
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    let with = |ws_id: &str, secret: &str| {
        run_in(
            ws.path(),
            &scripted,
            &args,
            &[("AZURE_CLIENT_SECRET", secret), ("WS_ID", ws_id)],
            false,
        )
    };
    let a = "11111111-2222-4333-8444-5555555555aa";
    let b = "11111111-2222-4333-8444-5555555555bb";
    with(a, SECRET);
    let first = scripted.total();
    assert!(first > 0);
    with(b, SECRET);
    let second = scripted.total();
    assert!(second > first, "another workspace is measured, not served");
    assert!(
        scripted.retention_calls() >= 2,
        "and asked its own retention"
    );
    with(a, SECRET);
    assert_eq!(
        scripted.total(),
        second,
        "the first workspace is a hit again"
    );
    with(a, "rotated-secret");
    assert_eq!(scripted.total(), second, "a rotated secret keeps the cache");
}

// ---- retention is read only for a rule that is measured ------------------------

/// A fully cached run asks nothing, retention included, on every run; a run
/// with one rule that misses reads the retention once.
#[test]
fn retention_is_read_only_when_a_rule_misses_the_cache() {
    let ws = workspace(
        &[
            ("a", rule(1, &sentinel_block("PRODUCTION", 4688))),
            ("b", rule(2, &sentinel_block("PRODUCTION", 4689))),
        ],
        "",
    );
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)]);
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    run(ws.path(), &scripted, &args);
    assert_eq!(scripted.retention_calls(), 1);
    let sent = scripted.total();
    run(ws.path(), &scripted, &args);
    assert_eq!(
        scripted.total(),
        sent,
        "nothing is sent, retention included"
    );
    // One rule changes: it misses, the other is a hit, and the retention is
    // read once more.
    write(
        ws.path(),
        "objects/rules/b.yaml",
        &rule(2, &sentinel_block("PRODUCTION", 4690)),
    );
    run(ws.path(), &scripted, &args);
    assert_eq!(scripted.retention_calls(), 2);
}

// ---- a link in the base is refused ----------------------------------------------

/// A base that holds a link under `.opentide/configurations` is refused with
/// exit 2 naming the path: the link's target text is never parsed as a file.
#[cfg(unix)]
#[test]
fn a_link_in_the_base_configuration_is_refused() {
    let ws = linked_workspace();
    std::fs::remove_file(ws.path().join(".opentide/configurations/backtest.toml")).unwrap();
    link(
        "../../objects/loose.toml",
        &ws.path().join(".opentide/configurations/backtest.toml"),
    );
    pushed(ws.path(), edit_rule);
    let scripted = Scripted::new(&[(4688, 6), (4689, 2)]);
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let message = report.outcome.message.clone();
    assert!(
        message.contains(".opentide/configurations/backtest.toml")
            && message.contains("not read from the base"),
        "{message}"
    );
    assert_eq!(scripted.total(), 0);
}

/// A change that corrects a tenant's name still runs with the base's: the
/// error says whose configuration it is, since the file here is right.
#[test]
fn an_error_in_the_base_configuration_names_the_base() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    let file = ".opentide/configurations/platforms/sentinel.toml";
    let padded = SENTINEL.replace("name = \"prod\"", "name = \"prod \"");
    assert_ne!(padded, SENTINEL);
    write(ws.path(), file, &padded);
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(ws.path(), &scripted, &Args::default());
    assert!(
        !report.outcome.message.contains("base commit"),
        "{}",
        report.outcome.message
    );
    pushed(ws.path(), |ws| {
        write(ws, file, SENTINEL);
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &sentinel_block("PRODUCTION", 4689)),
        );
    });
    let report = run(ws.path(), &scripted, &changed());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let message = &report.outcome.message;
    assert!(
        message.contains("the base commit's configuration") && message.contains("prod"),
        "{message}"
    );
    assert_eq!(scripted.total(), 0);
}

// ---- the SDK's planning ---------------------------------------------------

/// The command and the SDK plan through one function (`plan_rule`): for one
/// rule and tenant under a workspace's `[[modifiers]]`, the query the command
/// sends the tenant is, byte for byte, the query `plan_rule` plans.
#[test]
fn the_command_sends_the_query_plan_rule_plans_for_a_rule_with_a_modifier() {
    use opentide_compile::backtest::Window;
    use opentide_compile::{Json as CompileJson, Rule as CompileRule, modifiers};
    use opentide_connectors::backtest::rule::{RuleInput, plan_rule};
    use opentide_schema::platforms::PlatformKey;

    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let platform_file = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let mut text = std::fs::read_to_string(&platform_file).unwrap();
    text.push_str(
        "\n[[modifiers]]\nname = \"Cap\"\n[modifiers.conditions]\ndefault = true\n[modifiers.suffix]\nquery = \"\\n| take 5\"\n",
    );
    std::fs::write(&platform_file, text).unwrap();

    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    // A query that ends in a `take` is not row-wise: it is replayed run by run.
    assert_eq!(rows(&report).len(), 1);
    let sent = scripted.texts("rows");
    assert!(!sent.is_empty());

    // The same inputs, through the shared function.
    let workspace = opentide_workspace::Workspace::open_os(Some(ws.path().to_path_buf())).unwrap();
    let owned = opentide_compile::Owned::new(
        &opentide_schema::vocab::Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let source = std::fs::read_to_string(ws.path().join("objects/rules/a.yaml")).unwrap();
    let document = opentide_schema::node::load(&source).unwrap();
    let rule = CompileRule::new(document.root_node().unwrap(), None);
    let key = PlatformKey::from(opentide_schema::platforms::PlatformId::Sentinel);
    let now = NOW.parse().unwrap();
    let window = Window::ending_before(now, 14);
    let registry = opentide_connectors::builtin();
    let planned = plan_rule(&RuleInput {
        rule: &rule,
        backtester: opentide_connectors::backtest::rule::backtester_of(&registry, "sentinel")
            .unwrap(),
        rule_uuid: &rule.uuid,
        platform: "sentinel",
        tenant: "prod",
        setup: &CompileJson::Null,
        modifiers: modifiers::of_platform(&owned.config, &key),
        exclusions: &owned.config.exclusions,
        status: None,
        compiled: &CompileJson::Null,
        window: &window,
        now,
        max_queries_per_rule: 200,
        phases: 1,
        retention: None,
        native_allowed: false,
    })
    .unwrap();
    let planned_text = &planned.queries[0].text;
    assert!(planned_text.ends_with("| take 5"), "{planned_text:?}");
    assert!(
        sent.iter().all(|query| query == planned_text),
        "sent {sent:?}, planned {planned_text:?}"
    );
}

/// Issue 5029: a `DEVELOPMENT` rule is measured as released, so an entry of
/// `exclusions.toml` for the released status is in the query the tenant is asked.
#[test]
fn a_rule_measured_as_released_takes_the_exclusions_of_the_released_status() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("DEVELOPMENT", 4688)))], "");
    let entry = |status: &str, host: &str| {
        format!(
            "[[exclusions]]\nname = \"{host}\"\nreason = \"r\"\nowner = \"o\"\n\
             expires = 2027-01-01\n[exclusions.conditions]\nrules = [\"{}\"]\n\
             status = [\"{status}\"]\n\
             [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"{host}\"\n",
            uuid(1)
        )
    };
    write(
        ws.path(),
        ".opentide/configurations/exclusions.toml",
        &format!(
            "{}{}",
            entry("PRODUCTION", "released-host"),
            entry("DEVELOPMENT", "own-host")
        ),
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    let report = run(ws.path(), &scripted, &args);
    assert_eq!(results(&report).len(), 1, "{:?}", report.outcome);
    let texts = [scripted.texts("rows"), scripted.texts("bins")].concat();
    assert!(!texts.is_empty(), "{:?}", report.outcome);
    for text in texts {
        assert!(text.contains("released-host"), "{text}");
        assert!(!text.contains("own-host"), "{text}");
    }
}

/// The planner keeps to the limits of the registry's own backtester, the ones
/// the executor runs: a tenant that answers at most 7 days at a time is asked
/// for a 14-day window in two reads, not in the one the built-in platform's
/// larger limit would allow.
#[test]
fn the_registrys_limits_reach_the_planner() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
    // Six reads at the 7-day limit the registry gives; the built-in Sentinel's
    // 30 days would take five.
    assert_eq!(scripted.texts("rows").len(), 6);
}

// ---- --samples ---------------------------------------------------------

fn sampled_args(samples: &str) -> Args {
    Args {
        samples: Some(samples.into()),
        ..all()
    }
}

/// A grouped rule (a Datadog `group_by`) with `--samples 2` returns the two
/// busiest grouping values, counts only, most alerts first and ties by value.
#[test]
fn samples_returns_the_top_grouping_values_with_counts_only() {
    let ws = workspace(&[], "[budget]\nbreach = \"error\"\n");
    write(
        ws.path(),
        ".opentide/configurations/platforms/datadog.toml",
        DATADOG,
    );
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &datadog_rule("FREQ=DAILY"),
    );
    let scripted = Scripted::new(&[(0, 24)]).on("datadog");
    let report = run_in(
        ws.path(),
        &scripted,
        &sampled_args("2"),
        &DATADOG_ENV,
        false,
    );
    let result = &results(&report)[0];
    // Three users share the 24 events a day; two fit, the tie going by value.
    assert_eq!(
        result.get("samples"),
        Some(&Json::Array(vec![
            Json::Object(
                [
                    (
                        "key".to_owned(),
                        Json::Array(vec![Json::Str("user-0".into())])
                    ),
                    ("alerts".to_owned(), Json::Int(14)),
                ]
                .into_iter()
                .collect()
            ),
            Json::Object(
                [
                    (
                        "key".to_owned(),
                        Json::Array(vec![Json::Str("user-1".into())])
                    ),
                    ("alerts".to_owned(), Json::Int(14)),
                ]
                .into_iter()
                .collect()
            ),
        ]))
    );
    assert_eq!(report.warnings, Vec::<String>::new());
}

/// Without `--samples` the result has no `samples` key, and a run that asked
/// for them does not reuse a cached measurement taken without.
#[test]
fn a_cached_run_without_samples_is_not_reused_for_a_samples_request() {
    let ws = workspace(&[], "[budget]\nbreach = \"error\"\n");
    write(
        ws.path(),
        ".opentide/configurations/platforms/datadog.toml",
        DATADOG,
    );
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &datadog_rule("FREQ=DAILY"),
    );
    let scripted = Scripted::new(&[(0, 24)]).on("datadog");
    let plain = run_in(ws.path(), &scripted, &all(), &DATADOG_ENV, false);
    assert!(results(&plain)[0].get("samples").is_none());
    let sent = scripted.total();
    let asked = run_in(
        ws.path(),
        &scripted,
        &sampled_args("1"),
        &DATADOG_ENV,
        false,
    );
    assert!(
        scripted.total() > sent,
        "the cached measurement had no keys"
    );
    assert!(results(&asked)[0].get("samples").is_some());
    // The same request again is served from the cache.
    let again = scripted.total();
    let cached = run_in(
        ws.path(),
        &scripted,
        &sampled_args("1"),
        &DATADOG_ENV,
        false,
    );
    assert_eq!(scripted.total(), again);
    assert_eq!(
        results(&cached)[0].get("samples"),
        results(&asked)[0].get("samples")
    );
}

/// A result extrapolated from a sample of runs has no exact tally: `samples`
/// stays absent (never an empty list) and the report says why.
#[test]
fn an_extrapolated_result_has_no_samples_and_the_report_says_why() {
    let ws = workspace(&[], "[budget]\nbreach = \"error\"\n");
    write(
        ws.path(),
        ".opentide/configurations/platforms/datadog.toml",
        DATADOG,
    );
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &datadog_rule("FREQ=HOURLY;INTERVAL=1"),
    );
    let scripted = Scripted::new(&[(0, 24)]).on("datadog");
    let report = run_in(
        ws.path(),
        &scripted,
        &sampled_args("2"),
        &DATADOG_ENV,
        false,
    );
    assert!(results(&report)[0].get("samples").is_none());
    assert_eq!(report.warnings.len(), 1, "{:?}", report.warnings);
    assert!(
        report.warnings[0].starts_with("--samples: no grouping keys for Rule 1 on eu: "),
        "{:?}",
        report.warnings
    );
}

/// A rule that does not group its alerts has no keys to count, whatever is asked.
#[test]
fn an_ungrouped_rule_has_no_samples_and_the_report_says_why() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            samples: Some("3".into()),
            ..all()
        },
    );
    assert!(results(&report)[0].get("samples").is_none());
    assert_eq!(
        report.warnings,
        [
            "--samples: no grouping keys for Rule 1 on prod: the rule's alerts are not grouped by a column"
        ]
    );
}

fn datadog_workspace() -> tempfile::TempDir {
    let ws = workspace(&[], "[budget]\nbreach = \"error\"\n");
    write(
        ws.path(),
        ".opentide/configurations/platforms/datadog.toml",
        DATADOG,
    );
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &datadog_rule("FREQ=DAILY"),
    );
    ws
}

/// A grouped rule that raised no alert has no value to list: no `samples` and
/// no claim that the rule is ungrouped.
#[test]
fn a_grouped_rule_with_no_alert_has_no_samples_and_no_warning() {
    let ws = datadog_workspace();
    let scripted = Scripted::new(&[]).on("datadog");
    let report = run_in(
        ws.path(),
        &scripted,
        &sampled_args("2"),
        &DATADOG_ENV,
        false,
    );
    assert_eq!(results(&report)[0].get("alerts"), Some(&Json::Int(0)));
    assert!(results(&report)[0].get("samples").is_none());
    assert_eq!(report.warnings, Vec::<String>::new());
}

/// A rule that is not measured (here, a rule type with no backtest) has no
/// keys to give and the report does not say it should have.
#[test]
fn an_unsupported_rule_with_samples_has_no_warning() {
    let ws = workspace(
        &[(
            "a",
            rule(
                1,
                "  splunk:\n    status: PRODUCTION\n    query: index=risk | stats sum(risk_score) by risk_object\n    scheduling:\n      schedule:\n        cron: '*/15 * * * *'\n      timerange:\n        lookback: 1h\n    trigger:\n      type: once\n",
            ),
        )],
        "[budget]\nbreach = \"error\"\n",
    );
    let scripted = Scripted::new(&[]);
    let report = run(ws.path(), &scripted, &sampled_args("3"));
    assert_eq!(rows(&report), vec![row(1, "soc", "unsupported", "info")]);
    assert_eq!(report.warnings, Vec::<String>::new());
}

/// A run that did not ask for samples has no warning about them.
#[test]
fn a_plain_run_has_no_samples_warning() {
    let ws = workspace(
        &[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))],
        TIGHT,
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(ws.path(), &scripted, &all());
    assert_eq!(report.warnings, Vec::<String>::new());
}

/// The most `--samples` takes is the MCP tool's cap; one more, or none, is a
/// usage error (exit 2) before anything is read.
#[test]
fn samples_above_the_cap_or_below_one_is_a_usage_error() {
    let ws = datadog_workspace();
    let scripted = Scripted::new(&[(0, 24)]).on("datadog");
    for bad in ["21", "0", "-1", "many"] {
        let report = run_in(
            ws.path(),
            &scripted,
            &sampled_args(bad),
            &DATADOG_ENV,
            false,
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{bad}");
        assert_eq!(failure_code(&report), Some("usage_invalid_value"), "{bad}");
    }
    let report = run_in(
        ws.path(),
        &scripted,
        &sampled_args("21"),
        &DATADOG_ENV,
        false,
    );
    assert_eq!(
        report.outcome.failure.as_ref().unwrap().message,
        "--samples must be at most 20, not 21"
    );
    assert_eq!(scripted.total(), 0);
    let ok = run_in(
        ws.path(),
        &scripted,
        &sampled_args("20"),
        &DATADOG_ENV,
        false,
    );
    assert_eq!(ok.outcome.exit_code, ExitCode::Success);
}

/// Markdown and SARIF never carry the keys, so a run for them does not tally
/// them: what it caches holds none, and a later run for the table asks again.
#[test]
fn a_markdown_run_does_not_tally_samples() {
    let ws = datadog_workspace();
    let scripted = Scripted::new(&[(0, 24)]).on("datadog");
    let markdown = run_in(
        ws.path(),
        &scripted,
        &Args {
            format: Some("markdown".into()),
            ..sampled_args("2")
        },
        &DATADOG_ENV,
        false,
    );
    assert_eq!(markdown.warnings, Vec::<String>::new());
    assert!(results(&markdown)[0].get("samples").is_none());
    let sent = scripted.total();
    let table = run_in(
        ws.path(),
        &scripted,
        &sampled_args("2"),
        &DATADOG_ENV,
        false,
    );
    assert!(scripted.total() > sent, "the cached run had no keys");
    assert!(results(&table)[0].get("samples").is_some());
}

/// A rule of `table`, matching `EventID == id`.
fn sentinel_block_of(table: &str, id: u32) -> String {
    sentinel_block("PRODUCTION", id).replace("SecurityEvent", table)
}

/// A platform that keeps its data per source is asked once for each set of
/// sources the rules read, not once for the tenant: the rules of two tables
/// are two requests, each carrying its own table, and a rule of the first
/// table again is not a third.
#[test]
fn retention_is_asked_once_for_each_set_of_sources_when_the_platform_keeps_it_per_source() {
    let ws = workspace(
        &[
            ("a", rule(1, &sentinel_block_of("SecurityEvent", 4688))),
            ("b", rule(2, &sentinel_block_of("SecurityEvent", 4689))),
            ("c", rule(3, &sentinel_block_of("Syslog", 4690))),
        ],
        "",
    );
    let mut scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2)]);
    scripted.reads_sources = true;
    let args = Args {
        tenants: vec!["prod".into()],
        ..all()
    };
    run(ws.path(), &scripted, &args);
    let mut asked = scripted.retention_asked.lock().unwrap().clone();
    asked.sort();
    assert_eq!(
        asked,
        vec![vec!["SecurityEvent".to_owned()], vec!["Syslog".to_owned()]],
        "{asked:?}"
    );
}

/// A platform that does not keep its data per source is asked once for the
/// tenant, whatever tables the rules read.
#[test]
fn retention_is_asked_once_across_different_tables_when_the_platform_does_not_keep_it_per_source() {
    let ws = workspace(
        &[
            ("a", rule(1, &sentinel_block_of("SecurityEvent", 4688))),
            ("b", rule(2, &sentinel_block_of("Syslog", 4689))),
        ],
        "",
    );
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)]);
    run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(
        *scripted.retention_asked.lock().unwrap(),
        vec![Vec::<String>::new()]
    );
}

/// The same sources in another order are one question.
#[test]
fn the_same_sources_in_another_order_share_one_retention_request() {
    let ws = workspace(
        &[
            (
                "a",
                rule(1, &sentinel_block_of("union SecurityEvent, Syslog", 4688)),
            ),
            (
                "b",
                rule(2, &sentinel_block_of("union Syslog, SecurityEvent", 4689)),
            ),
        ],
        "",
    );
    let mut scripted = Scripted::new(&[(4688, 2), (4689, 2)]);
    scripted.reads_sources = true;
    run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    assert_eq!(
        *scripted.retention_asked.lock().unwrap(),
        vec![vec!["SecurityEvent".to_owned(), "Syslog".to_owned()]]
    );
}

// ---- the secrets a report masks are those of the tenants measured -------------------

/// The values of the variables the **measured** tenants' setups name are masked
/// in every free text, and the values of tenants that are not measured are not
/// (a tenant never reached holds no secret the report needs to hide): a rule
/// named after `prod`'s secret is masked, one named after `both`'s is not, on a
/// run of `prod` alone.
#[test]
fn a_report_masks_the_measured_tenants_secrets_only() {
    const OTHER: &str = "other-tenant-secret";
    let ws = workspace(
        &[
            (
                "a",
                rule(1, &sentinel_block("PRODUCTION", 4688))
                    .replace("name: Rule 1", &format!("name: Rule {SECRET}")),
            ),
            (
                "b",
                rule(2, &sentinel_block("PRODUCTION", 4689))
                    .replace("name: Rule 2", &format!("name: Rule {OTHER}")),
            ),
        ],
        "",
    );
    // `both` reads its credential from another variable.
    let platform = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let file = std::fs::read_to_string(&platform).unwrap();
    let (prod, both) = file.split_once("[[tenants]]\nname = \"both\"").unwrap();
    std::fs::write(
        &platform,
        format!(
            "{prod}[[tenants]]\nname = \"both\"{}",
            both.replace("$AZURE_CLIENT_SECRET", "$OTHER_SECRET")
        ),
    )
    .unwrap();
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)]);
    let report = run_in(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
        &[("AZURE_CLIENT_SECRET", SECRET), ("OTHER_SECRET", OTHER)],
        false,
    );
    let names: Vec<&str> = results(&report)
        .iter()
        .map(|result| text(result.get("rule").unwrap(), "name"))
        .collect();
    assert_eq!(
        names,
        [
            // Sorted by uuid: rule 1, then rule 2.
            "Rule ***".to_owned(),
            format!("Rule {OTHER}"),
        ]
    );
}

// ---- `--exclusions` ------------------------------------------------------

/// A rule of 2 alerts a day with an entry of its own for each of `own`, and
/// an entry of `exclusions.toml` for each of `file`, named after its host.
fn excluded_workspace(own: &[&str], file: &[&str]) -> tempfile::TempDir {
    let mut block = sentinel_block("PRODUCTION", 4688);
    if !own.is_empty() {
        block.push_str("    exclusions:\n");
    }
    for host in own {
        block.push_str(&format!(
            "      - name: {host}\n        reason: r\n        owner: soc\n        \
             match: [{{field: Computer, is: {host}}}]\n"
        ));
    }
    let ws = workspace(&[("a", rule(1, &block))], "");
    let entries: Vec<String> = file
        .iter()
        .map(|host| {
            format!(
                "[[exclusions]]\nname = \"{host}\"\nreason = \"r\"\nowner = \"infra\"\n\
                 expires = 2027-01-01\n[exclusions.conditions]\nrules = [\"{}\"]\n\
                 [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"{host}\"\n",
                uuid(1)
            )
        })
        .collect();
    if !entries.is_empty() {
        write(
            ws.path(),
            ".opentide/configurations/exclusions.toml",
            &entries.concat(),
        );
    }
    ws
}

fn exclusions_args() -> Args {
    Args {
        tenants: vec!["prod".into()],
        exclusions: true,
        ..all()
    }
}

/// `(name, outcome, alerts removed)` of each exclusion of the only result.
fn effects(report: &opentide_cli::commands::Report) -> Vec<(String, String, Option<i64>)> {
    results(report)[0]
        .get("exclusions")
        .and_then(Json::as_array)
        .unwrap_or_else(|| panic!("{:?}", report.outcome))
        .iter()
        .map(|effect| {
            let removed = match effect.get("alerts_removed") {
                Some(Json::Int(removed)) => Some(*removed),
                _ => None,
            };
            (
                text(effect, "name").to_owned(),
                text(effect, "outcome").to_owned(),
                removed,
            )
        })
        .collect()
}

fn effect(name: &str, outcome: &str, removed: Option<i64>) -> (String, String, Option<i64>) {
    (name.into(), outcome.into(), removed)
}

/// Issue 4467: each exclusion that applies, of the rule and of the file, has
/// the alerts it removed over the 14 days; the rule's own count stays the one
/// with every exclusion in it.
#[test]
fn each_exclusion_has_the_alerts_it_removed() {
    let ws = excluded_workspace(&["busy", "idle"], &["shared"]);
    let mut scripted = Scripted::new(&[(4688, 2)]);
    scripted.covered = vec![(vec!["\"busy\""], 3), (vec!["\"shared\""], 1)];
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(
        effects(&report),
        [
            effect("busy", "removes", Some(42)),
            effect("idle", "removes_nothing", Some(0)),
            effect("shared", "removes", Some(14)),
        ]
    );
    let result = &results(&report)[0];
    assert_eq!(result.get("alerts"), Some(&Json::Int(28)));
    let found = result.get("exclusions").unwrap().as_array().unwrap();
    assert_eq!(text(&found[0], "source"), "rule");
    assert_eq!(text(&found[0], "owner"), "soc");
    assert_eq!(text(&found[2], "source"), "workspace");
    assert_eq!(text(&found[2], "expires"), "2027-01-01");
}

/// Two entries that cover the same events each remove nothing on their own:
/// neither is a candidate, since taking both out brings the alerts back.
#[test]
fn exclusions_that_cover_for_each_other_are_no_candidates() {
    let ws = excluded_workspace(&["one", "two"], &[]);
    let mut scripted = Scripted::new(&[(4688, 2)]);
    scripted.covered = vec![(vec!["\"one\"", "\"two\""], 3)];
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(
        effects(&report),
        [
            effect("one", "overlaps", Some(0)),
            effect("two", "overlaps", Some(0)),
        ]
    );
    scripted.covered.clear();
    let ws = excluded_workspace(&["one", "two"], &[]);
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(
        effects(&report),
        [
            effect("one", "removes_nothing", Some(0)),
            effect("two", "removes_nothing", Some(0)),
        ]
    );
}

/// A measurement that fails leaves its exclusion unknown with the reason, and
/// changes neither the rule's result nor the exit code.
#[test]
fn an_exclusion_that_cannot_be_measured_is_unknown() {
    let ws = excluded_workspace(&["needed", "other"], &[]);
    let mut scripted = Scripted::new(&[(4688, 2)]);
    scripted.covered = vec![(vec!["\"other\""], 1)];
    scripted.refused_text = Some("\"needed\"");
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(
        effects(&report),
        [
            effect("needed", "unknown", None),
            effect("other", "removes", Some(14)),
        ]
    );
    let result = &results(&report)[0];
    assert_eq!(text(result, "status"), "within");
    assert_eq!(
        text(
            &result.get("exclusions").unwrap().as_array().unwrap()[0],
            "cause"
        ),
        "query_rejected"
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
}

/// Without the flag nothing more is asked of the tenant; with it, a rule no
/// exclusion applies to has an empty list, also when its only one expired.
#[test]
fn exclusions_are_measured_only_when_asked_and_where_they_apply() {
    let ws = excluded_workspace(&["busy"], &[]);
    let scripted = Scripted::new(&[(4688, 2)]);
    let plain = Args {
        exclusions: false,
        ..exclusions_args()
    };
    let report = run(ws.path(), &scripted, &plain);
    assert_eq!(results(&report)[0].get("exclusions"), None);
    assert!(
        scripted
            .texts("bins")
            .iter()
            .chain(&scripted.texts("rows"))
            .all(|text| text.contains("\"busy\""))
    );
    let expired = sentinel_block("PRODUCTION", 4688)
        + "    exclusions:\n      - name: old\n        reason: r\n        owner: o\n        \
           expires: 2026-12-01\n        match: [{field: Computer, is: old}]\n";
    let ws = workspace(&[("a", rule(1, &expired))], "");
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(effects(&report), []);
}

/// A rule that could not be measured names the exclusions that apply to it,
/// each `unknown`, so a reader of the whole run knows they were not judged.
#[test]
fn the_exclusions_of_a_rule_that_was_not_measured_are_unknown() {
    let ws = excluded_workspace(&["busy"], &["shared"]);
    let scripted = Scripted::new(&[(4688, 2)]);
    scripted.refusing.lock().unwrap().push("prod".into());
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(
        effects(&report),
        [
            effect("busy", "unknown", None),
            effect("shared", "unknown", None),
        ]
    );
    let found = results(&report)[0].get("exclusions").unwrap();
    let cause = text(&found.as_array().unwrap()[0], "cause");
    assert!(
        cause.starts_with("the rule was not measured: "),
        "{cause:?}"
    );
}

/// A job an exclusion's measurement may have left on the tenant is noted on
/// the rule's result, as one of the rule's own measurement is.
#[test]
fn a_job_an_exclusions_measurement_may_leave_is_noted_on_the_result() {
    let ws = excluded_workspace(&["needed", "other"], &[]);
    let mut scripted = Scripted::new(&[(4688, 2)]);
    scripted.refused_text = Some("\"needed\"");
    let clean = run(ws.path(), &scripted, &exclusions_args());
    assert!(!notes_of(&results(&clean)[0]).contains(&"job_may_remain"));
    scripted.refusal_leaves_job = true;
    let ws = excluded_workspace(&["needed", "other"], &[]);
    let report = run(ws.path(), &scripted, &exclusions_args());
    let notes = notes_of(&results(&report)[0]);
    assert_eq!(
        notes
            .iter()
            .filter(|note| **note == "job_may_remain")
            .count(),
        1,
        "{notes:?}"
    );
}

/// Appends a `[[modifiers]]` entry to the Sentinel platform file.
fn modifier(ws: &Path, conditions: &str, suffix: &str) {
    let file = ws.join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(
        &file,
        format!(
            "{text}\n[[modifiers]]\nname = \"M\"\n[modifiers.conditions]\n{conditions}\n\
             [modifiers.suffix]\n{suffix}\n"
        ),
    )
    .unwrap();
}

/// Why `alert.title = 7` takes no suffix.
const ON_A_NUMBER: &str =
    "'alert.title' is not text, so the modifier's prefix or suffix cannot apply to it";

/// The Sentinel block of the query 4688 with `title` as its alert's title.
fn titled_block(status: &str, title: &str) -> String {
    sentinel_block(status, 4688).replace("title: A rule", &format!("title: {title}"))
}

#[test]
fn a_rule_the_tenants_modifiers_cannot_apply_to_is_unreachable_and_says_why() {
    let block = titled_block("PRODUCTION", "7")
        + "    exclusions:\n      - name: busy\n        reason: r\n        owner: soc\n        \
           match: [{field: Computer, is: busy}]\n";
    let ws = workspace(&[("a", rule(1, &block))], "");
    modifier(ws.path(), "default = true", "alert.title = \" (lab)\"");
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(
        rows(&report),
        vec![row(1, "prod", "unreachable", "warning")]
    );
    let result = &results(&report)[0];
    assert_eq!(
        text(result, "cause"),
        format!("the tenant's modifiers cannot apply: {ON_A_NUMBER}")
    );
    assert_eq!(result.get("exclusions"), None, "no block to read them from");
    assert_eq!(scripted.total(), 0);

    let planned = run(
        ws.path(),
        &scripted,
        &Args {
            plan: true,
            ..exclusions_args()
        },
    );
    let entry = &planned.outcome.data["entries"].as_array().unwrap()[0];
    assert_eq!(text(entry, "disposition"), "invalid");
    assert_eq!(text(entry, "reason"), ON_A_NUMBER);
    let listed = planned
        .body
        .iter()
        .filter_map(|block| match block {
            opentide_cli::commands::Block::Lines(lines) => Some(lines),
            _ => None,
        })
        .flatten()
        .map(opentide_cli::render::text::Text::as_plain)
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        listed.contains(&format!(
            "sentinel/prod  Rule 1 ({})  PRODUCTION as RELEASE: invalid: {ON_A_NUMBER}",
            uuid(1)
        )),
        "{listed}"
    );
}

/// A `DEVELOPMENT` rule is compiled as released, so a modifier of the released
/// status that cannot apply stops its measurement.
#[test]
fn a_modifier_of_the_released_status_that_cannot_apply_leaves_the_rule_unmeasured() {
    let ws = workspace(&[("a", rule(1, &titled_block("DEVELOPMENT", "7")))], "");
    modifier(
        ws.path(),
        "status = [\"PRODUCTION\"]",
        "alert.title = \" (lab)\"",
    );
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..all()
        },
    );
    let result = &results(&report)[0];
    assert_eq!(text(result, "status"), "unreachable");
    assert_eq!(
        text(result, "cause"),
        format!("the rule does not compile for the tenant: {ON_A_NUMBER}")
    );
    assert_eq!(scripted.total(), 0);
}

/// A base the modifiers cannot apply to is no base: nothing is grandfathered.
#[test]
fn a_base_the_modifiers_cannot_apply_to_grandfathers_nothing() {
    let ws = workspace(&[("a", rule(1, &titled_block("PRODUCTION", "7")))], TIGHT);
    modifier(ws.path(), "default = true", "alert.title = \" (lab)\"");
    pushed(ws.path(), |ws| {
        write(
            ws,
            "objects/rules/a.yaml",
            &rule(1, &titled_block("PRODUCTION", "A rule")),
        );
    });
    let scripted = Scripted::new(&[(4688, 6)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..changed()
        },
    );
    assert_eq!(rows(&report), vec![row(1, "prod", "over", "error")]);
    assert_eq!(results(&report)[0].get("base"), Some(&Json::Null));
}

#[test]
fn a_plan_of_no_rule_says_so_and_one_that_cannot_be_written_fails() {
    let scripted = Scripted::new(&[]);
    let empty = workspace(&[], "");
    let report = run(
        empty.path(),
        &scripted,
        &Args {
            plan: true,
            ..all()
        },
    );
    assert_eq!(report.outcome.status, Status::Skipped);
    assert_eq!(report.outcome.message, "No rule selected");

    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    std::fs::create_dir(ws.path().join("taken")).unwrap();
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            plan: true,
            output: Some("taken".into()),
            ..all()
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(failure_code(&report), Some("output_not_written"));
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(
        message.starts_with("taken could not be written: "),
        "{message}"
    );
}

/// The exclusions a modifier writes over the rule's cannot be taken out one by
/// one, so none is judged.
#[test]
fn exclusions_a_modifier_sets_are_unknown() {
    let ws = excluded_workspace(&["busy"], &[]);
    let file = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let platform = std::fs::read_to_string(&file).unwrap();
    std::fs::write(
        &file,
        format!(
            "{platform}\n[[modifiers]]\nname = \"M\"\n[modifiers.conditions]\ndefault = true\n\
             [[modifiers.set.exclusions]]\nname = \"fixed\"\nreason = \"r\"\nowner = \"soc\"\n\
             match = [{{field = \"Computer\", is = \"fixed\"}}]\n"
        ),
    )
    .unwrap();
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(ws.path(), &scripted, &exclusions_args());
    assert_eq!(effects(&report), [effect("fixed", "unknown", None)]);
    let found = results(&report)[0].get("exclusions").unwrap();
    assert_eq!(
        text(&found.as_array().unwrap()[0], "cause"),
        "a modifier of the tenant sets the rule's exclusions"
    );
}

/// An unchanged rule has no exclusions to judge; one that raises nothing a
/// budget counts has each `unknown`, and says why.
#[test]
fn a_skipped_rule_judges_no_exclusion() {
    let ws = excluded_workspace(&["busy"], &[]);
    let edited = std::fs::read_to_string(ws.path().join("objects/rules/a.yaml"))
        .unwrap()
        .replace("Rule 1.", "Reworded.");
    pushed(ws.path(), |ws| write(ws, "objects/rules/a.yaml", &edited));
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            all: false,
            changed: true,
            ..exclusions_args()
        },
    );
    assert_eq!(text(&results(&report)[0], "reason"), "unchanged");
    assert_eq!(results(&report)[0].get("exclusions"), None);

    let ws = workspace(&[], "");
    write(
        ws.path(),
        ".opentide/configurations/platforms/graylog.toml",
        GRAYLOG,
    );
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &rule(
            1,
            "  graylog:\n    schema: platform::graylog::1.0\n    status: PRODUCTION\n    query: 'EventID:1'\n    alert: false\n    exclusions:\n      - name: busy\n        reason: r\n        owner: soc\n        match: [{field: host, is: busy}]\n",
        ),
    );
    let report = run_in(
        ws.path(),
        &Scripted::new(&[]).on("graylog"),
        &Args {
            exclusions: true,
            ..all()
        },
        &[("GRAYLOG_TOKEN", "graylog-secret-value")],
        false,
    );
    let found = results(&report)[0].get("exclusions").unwrap();
    assert_eq!(
        text(&found.as_array().unwrap()[0], "cause"),
        "the rule was not measured: the rule raises nothing that a backtest counts"
    );
}

/// A rule whose base does not read is measured, whatever the head holds.
#[test]
fn a_rule_whose_base_version_does_not_read_is_measured() {
    let good = rule(1, &sentinel_block("PRODUCTION", 4688));
    let ws = workspace(&[("a", format!("{good}broken: [\n"))], "");
    pushed(ws.path(), |ws| write(ws, "objects/rules/a.yaml", &good));
    let scripted = Scripted::new(&[(4688, 2)]);
    let report = run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..changed()
        },
    );
    assert_eq!(rows(&report), vec![row(1, "prod", "within", "off")]);
    assert!(!scripted.texts("bins").is_empty() || !scripted.texts("rows").is_empty());
}

#[test]
fn a_report_that_cannot_be_written_fails_naming_the_file() {
    let ws = workspace(&[("a", rule(1, &sentinel_block("PRODUCTION", 4688)))], "");
    std::fs::create_dir(ws.path().join("taken")).unwrap();
    let report = run(
        ws.path(),
        &Scripted::new(&[(4688, 2)]),
        &Args {
            output: Some("taken".into()),
            ..all()
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(failure_code(&report), Some("output_not_written"));
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(
        message.starts_with("taken could not be written: "),
        "{message}"
    );
}

// ---- `exclusions hygiene --unused` ----------------------------------------

fn hygiene(ws: &Path, scripted: &Scripted, unused: Option<&str>) -> opentide_cli::commands::Report {
    use opentide_cli::commands::exclusions_hygiene as hygiene;
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    hygiene::run_with(
        &hygiene::Args {
            unused: unused.map(str::to_owned),
            ..hygiene::Args::default()
        },
        &hygiene::Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: NOW.parse().unwrap(),
            lines: opentide_cli::commands::deploy_send::Lines {
                sink: Arc::new(Mutex::new(std::io::sink())),
                console: opentide_cli::render::outcome::Console {
                    colour: opentide_cli::render::text::Colour::None,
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
        &scripted.registry(),
    )
}

/// `(owner, names)` of the entries listed, and how many were not judged.
fn unused(report: &opentide_cli::commands::Report) -> (Vec<(String, Vec<String>)>, Json) {
    let unused = &report.outcome.data["unused"];
    let owners = unused.get("owners").and_then(Json::as_array).unwrap();
    (
        owners
            .iter()
            .map(|owner| {
                let entries = owner.get("entries").and_then(Json::as_array).unwrap();
                (
                    text(owner, "owner").to_owned(),
                    entries.iter().map(|e| text(e, "name").to_owned()).collect(),
                )
            })
            .collect(),
        unused.get("not_judged").unwrap().clone(),
    )
}

/// Issue 4467: the hygiene report lists, by owner, each exclusion that removed
/// nothing on every tenant it reaches, of the rules and of the file.
#[test]
fn hygiene_lists_the_exclusions_that_removed_nothing() {
    let ws = excluded_workspace(&["busy", "idle"], &["shared"]);
    let mut scripted = Scripted::new(&[(4688, 2)]);
    scripted.covered = vec![(vec!["\"busy\""], 3)];
    let report = hygiene(ws.path(), &scripted, Some("14d"));
    assert_eq!(
        unused(&report),
        (
            vec![
                ("infra".to_owned(), vec!["shared".to_owned()]),
                ("soc".to_owned(), vec!["idle".to_owned()]),
            ],
            Json::Int(0)
        ),
        "{:?}",
        report.warnings
    );
    // One tenant that cannot be asked, and no entry is listed.
    scripted.refusing.lock().unwrap().push("prod".into());
    std::fs::remove_dir_all(ws.path().join(".opentide/cache")).unwrap();
    let report = hygiene(ws.path(), &scripted, Some("14d"));
    assert_eq!(unused(&report).0, []);
    assert_ne!(unused(&report).1, Json::Int(0));
}

/// Without the option no tenant is asked; a backtest that cannot start is a
/// warning, and the rest of the report is what it is without the option.
#[test]
fn hygiene_measures_only_when_asked_and_goes_on_without_a_backtest() {
    let ws = excluded_workspace(&["idle"], &[]);
    let scripted = Scripted::new(&[(4688, 2)]);
    let plain = hygiene(ws.path(), &scripted, None);
    assert_eq!(scripted.total(), 0);
    assert!(!plain.outcome.data.contains_key("unused"));
    write(
        ws.path(),
        ".opentide/configurations/backtest.toml",
        "[budget]\nno_such_key = 1\n",
    );
    let report = hygiene(ws.path(), &scripted, Some("14d"));
    assert!(!report.outcome.data.contains_key("unused"));
    assert_eq!(report.outcome.exit_code, plain.outcome.exit_code);
    assert_eq!(
        report.outcome.data["targets"],
        plain.outcome.data["targets"]
    );
    assert!(
        report
            .warnings
            .iter()
            .any(|warning| warning.starts_with("--unused: ")),
        "{:?}",
        report.warnings
    );
    let report = hygiene(ws.path(), &scripted, Some("400d"));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert_eq!(scripted.total(), 0);
}

// ---- slow queries (`query_slow_measured`) ----

/// Two rules measured run by run on `prod`: a run of the first took 10
/// seconds, one of the second two minutes.
fn timed(lint: &str, args: Args) -> opentide_cli::commands::Report {
    let ws = workspace(
        &[
            ("a", rule(1, &aggregating_block("PRODUCTION", 4688))),
            ("b", rule(2, &aggregating_block("PRODUCTION", 4689))),
        ],
        "",
    );
    write(ws.path(), ".opentide/configurations/lint.toml", lint);
    let scripted = Scripted {
        run_times: HashMap::from([
            (4688, Duration::from_secs(10)),
            (4689, Duration::from_mins(2)),
        ]),
        ..Scripted::new(&[(4688, 2), (4689, 2)])
    };
    run(
        ws.path(),
        &scripted,
        &Args {
            tenants: vec!["prod".into()],
            ..args
        },
    )
}

/// The lint's page: a run of two minutes is found with a `max_runtime` of 30
/// seconds, on its own rule, and the run's results and exit code are as before.
#[test]
fn a_run_longer_than_max_runtime_is_a_slow_query() {
    let report = timed("[queries]\nmax_runtime = \"30s\"\n", all());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        rows(&report),
        vec![
            row(1, "prod", "within", "off"),
            row(2, "prod", "within", "off")
        ]
    );
    let lints = report.outcome.data["lints"].as_array().unwrap();
    assert_eq!(lints.len(), 1, "{lints:?}");
    let found = &lints[0];
    assert_eq!(text(found, "code"), "query_slow_measured");
    assert_eq!(text(found, "severity"), "advisory");
    assert_eq!(text(found, "path"), "objects/rules/b.yaml");
    assert_eq!(text(found, "uuid"), uuid(2));
    assert_eq!(text(found, "tenant"), "prod");
    assert_eq!(
        text(found, "message"),
        "The query ran for 2m, over the `max_runtime` of 30s"
    );
    // The line of the block's `query`, from 0.
    assert_eq!(found.get("yaml_line"), Some(&Json::Int(14)));
    assert_eq!(
        found.get("field_path"),
        Some(&Json::Array(vec![
            Json::str("configurations"),
            Json::str("sentinel")
        ]))
    );
    assert_eq!(found.get("run_time_ms"), Some(&Json::Int(120_000)));
    assert_eq!(found.get("max_runtime_ms"), Some(&Json::Int(30_000)));
}

/// The page's accepted example, and a workspace with no budget.
#[test]
fn runs_within_max_runtime_or_with_none_set_are_no_finding() {
    for lint in ["[queries]\nmax_runtime = \"5m\"\n", ""] {
        let report = timed(lint, all());
        assert_eq!(rows(&report).len(), 2);
        assert!(!report.outcome.data.contains_key("lints"), "{lint}");
    }
}
