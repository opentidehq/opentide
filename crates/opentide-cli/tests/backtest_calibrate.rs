//! `opentide backtest --calibrate` (#3661), through the command with a
//! scripted backtester and a fake alert store in a test `Registry`, on
//! repositories whose commits carry chosen dates: which rules were deployed
//! unchanged and enabled throughout the window, the numbers of the report,
//! what a platform with no store or an unreachable one says, a shallow clone,
//! exit codes (never 1), and the cache a gate run leaves. No network.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
use isolate::git_dated as git;

use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::backtest::{Args, Context, run_with};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_compile::backtest::Observation;
use opentide_connectors::backtest::{
    AlertStore, Backtester, Bins, BinsRequest, Closures, Limits, NativeAlerts, NativeRequest, Rows,
    RowsRequest, SourceEvents, SourceRequest,
};
use opentide_connectors::connector::{BoxFuture, Platform, TenantContext, TimeWindow};
use opentide_connectors::{ConnectorError, Registry};

/// The window of a run at this instant: 14 whole days, 2026-11-20 to 2026-12-04.
const NOW: &str = "2026-12-04T05:00:00Z";
const FROM: &str = "2026-11-20T00:00:00Z";
const TO: &str = "2026-12-04T00:00:00Z";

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

const SECRET: &str = "s3cret-azure-value";

fn uuid(n: u32) -> String {
    format!("00000000-0000-4000-8047-{n:012}")
}

/// A Sentinel block whose query has `id` in it (the backtester says how many
/// alerts a day each id raises): one run an hour, each reading the hour before.
fn block(status: &str, id: u32) -> String {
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

/// Commits everything as of `date` (RFC 3339).
fn commit(ws: &Path, date: &str) {
    git(ws, &["add", "-A"], None);
    git(ws, &["commit", "-q", "-m", date], Some(date));
}

/// A workspace whose files exist at `2026-11-01`, in a repository.
fn repo(rules: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    write(
        ws,
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    for (name, text) in rules {
        write(ws, &format!("objects/rules/{name}.yaml"), text);
    }
    git(ws, &["init", "-q"], None);
    commit(ws, "2026-11-01T00:00:00Z");
    dir
}

// ---- the scripted platform --------------------------------------------------

/// The query texts and window each request asked of the store.
type StoreAsked = (String, TimeWindow);

/// How a scripted store fails.
type Failure = fn() -> ConnectorError;

/// A Sentinel whose tenants answer from a table and whose alert store answers
/// from another.
#[derive(Clone)]
struct Scripted {
    /// Alerts a day, by the event id the query holds.
    per_day: Arc<Mutex<HashMap<u32, u32>>>,
    /// How many backtest queries were asked.
    searches: Arc<std::sync::atomic::AtomicUsize>,
    /// The store's answer by rule id; a rule not listed raises 0.
    real: Arc<Mutex<HashMap<String, Result<u64, ()>>>>,
    /// The store's typed failure by rule id, which wins over `real`.
    failures: Arc<Mutex<HashMap<String, Failure>>>,
    /// What the store shows of how a rule's alerts were closed, by rule id; a
    /// rule not listed is one the store cannot show (`None`).
    closed: Arc<Mutex<HashMap<String, Result<Closures, Failure>>>>,
    /// What the store was asked.
    asked: Arc<Mutex<Vec<StoreAsked>>>,
    /// The event ids whose searches answer a truncated result.
    truncated: Arc<Mutex<Vec<u32>>>,
    /// The event ids whose searches the tenant refuses.
    refused: Arc<Mutex<Vec<u32>>>,
    /// Whether the rules' sources hold no event at all.
    silent: bool,
    /// Whether the platform has an alert store.
    has_store: bool,
    /// The platform's id (`sentinel`, or a platform that keeps deployment state).
    platform: &'static str,
}

impl Scripted {
    fn new(per_day: &[(u32, u32)], has_store: bool) -> Self {
        Self {
            per_day: Arc::new(Mutex::new(per_day.iter().copied().collect())),
            searches: Arc::default(),
            real: Arc::default(),
            failures: Arc::default(),
            closed: Arc::default(),
            asked: Arc::default(),
            truncated: Arc::default(),
            refused: Arc::default(),
            silent: false,
            has_store,
            platform: "sentinel",
        }
    }

    /// The same, standing in for CrowdStrike, which keeps vendor ids in
    /// deployment state.
    fn crowdstrike(per_day: &[(u32, u32)]) -> Self {
        Self {
            platform: "crowdstrike",
            ..Self::new(per_day, true)
        }
    }

    /// The store's answer for the vendor id `id`.
    fn real_id(&self, id: &str, count: u64) {
        self.real.lock().unwrap().insert(id.to_owned(), Ok(count));
    }

    /// The rule ids the store was asked for, in order.
    fn asked_ids(&self) -> Vec<String> {
        self.asked
            .lock()
            .unwrap()
            .iter()
            .map(|(id, _)| id.clone())
            .collect()
    }

    /// The store fails for rule `n` with the error `make` builds.
    fn real_fails(&self, n: u32, make: Failure) {
        self.failures.lock().unwrap().insert(uuid(n), make);
    }

    /// The store shows that `peak` of rule `n`'s `alerts` were closed together.
    fn closed(&self, n: u32, alerts: u64, peak: u64) {
        self.closed
            .lock()
            .unwrap()
            .insert(uuid(n), Ok(Closures { alerts, peak }));
    }

    /// The store's read of how rule `n`'s alerts were closed fails.
    fn closed_fails(&self, n: u32, make: Failure) {
        self.closed.lock().unwrap().insert(uuid(n), Err(make));
    }

    fn real(&self, n: u32, count: Result<u64, ()>) {
        self.real.lock().unwrap().insert(uuid(n), count);
    }

    /// The sources of the rules hold no event.
    fn silent(self) -> Self {
        Self {
            silent: true,
            ..self
        }
    }

    /// The searches for the event id `id` answer a truncated result: a lower
    /// bound, so the rule is `incomplete`.
    fn truncates(&self, id: u32) {
        self.truncated.lock().unwrap().push(id);
    }

    /// The tenant refuses the searches for the event id `id`.
    fn refuses(&self, id: u32) {
        self.refused.lock().unwrap().push(id);
    }

    fn names(list: &Mutex<Vec<u32>>, text: &str) -> bool {
        list.lock()
            .unwrap()
            .iter()
            .any(|id| text.contains(&id.to_string()))
    }

    fn refusal(&self, text: &str) -> Result<(), ConnectorError> {
        if Self::names(&self.refused, text) {
            return Err(ConnectorError::Refused {
                platform: "sentinel".into(),
                tenant: "prod".into(),
                status: None,
                message: "vendor words that no report may print".into(),
                detail: None,
            });
        }
        Ok(())
    }

    fn searches(&self) -> usize {
        self.searches.load(std::sync::atomic::Ordering::SeqCst)
    }

    fn registry(&self) -> Registry {
        let mut registry = Registry::new();
        registry.register(Box::new(self.clone())).unwrap();
        registry
    }

    fn serve(&self, text: &str) -> u32 {
        self.searches
            .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        // The scripted event id the query names, in whatever syntax.
        let table = self.per_day.lock().unwrap();
        table
            .iter()
            .find(|(id, _)| text.contains(&id.to_string()))
            .map_or(0, |(_, per_day)| *per_day)
    }
}

fn events(per_day: u32, span: &TimeWindow) -> Vec<jiff::Timestamp> {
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

    fn alert_store(&self) -> Option<&dyn AlertStore> {
        self.has_store.then_some(self as &dyn AlertStore)
    }
}

impl AlertStore for Scripted {
    fn count<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        rule_id: &'a str,
        window: &'a TimeWindow,
    ) -> BoxFuture<'a, Result<u64, ConnectorError>> {
        Box::pin(async move {
            self.asked
                .lock()
                .unwrap()
                .push((rule_id.to_owned(), *window));
            if let Some(make) = self.failures.lock().unwrap().get(rule_id) {
                return Err(make());
            }
            match self.real.lock().unwrap().get(rule_id) {
                Some(Ok(count)) => Ok(*count),
                Some(Err(())) => Err(ConnectorError::Refused {
                    platform: "sentinel".into(),
                    tenant: "prod".into(),
                    status: None,
                    message: "vendor words that no report may print".into(),
                    detail: None,
                }),
                None => Ok(0),
            }
        })
    }

    fn closures<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        rule_id: &'a str,
        _window: &'a TimeWindow,
    ) -> BoxFuture<'a, Result<Option<Closures>, ConnectorError>> {
        Box::pin(async move {
            match self.closed.lock().unwrap().get(rule_id) {
                Some(Ok(closures)) => Ok(Some(*closures)),
                Some(Err(make)) => Err(make()),
                None => Ok(None),
            }
        })
    }
}

impl Backtester for Scripted {
    fn limits(&self) -> Limits {
        Limits {
            max_span: std::time::Duration::from_hours(24 * 7),
            max_rows: 500_000,
            native_chunk: None,
            concurrency: 5,
            per_minute: None,
            request_timeout: std::time::Duration::from_secs(60),
        }
    }

    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: jiff::Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<std::time::Duration>, ConnectorError>> {
        Box::pin(async { Ok(None) })
    }

    fn rows<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(async move {
            let per_day = self.serve(&request.text);
            self.refusal(&request.text)?;
            Ok(Rows {
                run_time: None,
                observations: events(per_day, &request.span)
                    .into_iter()
                    .map(Observation::new)
                    .collect(),
                truncated: Self::names(&self.truncated, &request.text),
                partial: false,
            })
        })
    }

    fn bins<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(async move {
            let per_day = self.serve(&request.text);
            self.refusal(&request.text)?;
            let width = i64::try_from(request.bin.as_secs()).unwrap().max(1);
            let mut counts: std::collections::BTreeMap<i64, u64> =
                std::collections::BTreeMap::new();
            for at in events(per_day, &request.span) {
                *counts
                    .entry(at.as_second().div_euclid(width) * width)
                    .or_default() += 1;
            }
            Ok(Bins {
                run_time: None,
                bins: counts
                    .into_iter()
                    .map(|(start, count)| opentide_connectors::backtest::Bin {
                        start: jiff::Timestamp::from_second(start).unwrap(),
                        count,
                        group: Vec::new(),
                    })
                    .collect(),
                truncated: Self::names(&self.truncated, &request.text),
                partial: false,
            })
        })
    }

    fn source_events<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(async {
            Ok(SourceEvents {
                events: if self.silent { 0 } else { 1_000 },
                partial: false,
            })
        })
    }

    fn native<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        Box::pin(async { Err(ConnectorError::Cancelled) })
    }
}

// ---- running the command ----------------------------------------------------

fn run_in(ws: &Path, scripted: &Scripted, args: &Args) -> opentide_cli::commands::Report {
    run_env(ws, scripted, args, &[("AZURE_CLIENT_SECRET", SECRET)])
}

fn run_env(
    ws: &Path,
    scripted: &Scripted,
    args: &Args,
    pairs: &[(&str, &str)],
) -> opentide_cli::commands::Report {
    let env = Env::from_pairs(pairs.iter().map(|(k, v)| (*k, *v)));
    let stop = || false;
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

/// `--calibrate` on the tenant `prod`.
fn calibrate() -> Args {
    Args {
        calibrate: true,
        tenants: vec!["prod".into()],
        ..Args::default()
    }
}

fn list<'a>(report: &'a opentide_cli::commands::Report, key: &str) -> &'a [Json] {
    report.outcome.data[key].as_array().unwrap()
}

fn text<'a>(value: &'a Json, key: &str) -> &'a str {
    value.get(key).and_then(Json::as_str).unwrap_or_default()
}

fn number(value: &Json, key: &str) -> f64 {
    match value.get(key).unwrap() {
        Json::Float(found) => *found,
        Json::Int(found) => f64::from(i32::try_from(*found).unwrap()),
        other => panic!("{key} is {other:?}"),
    }
}

/// `(rule number, tenant, status)` of each measured rule.
fn statuses(report: &opentide_cli::commands::Report) -> Vec<(u32, String, String)> {
    list(report, "rules")
        .iter()
        .map(|row| {
            let uuid = text(row.get("rule").unwrap(), "uuid");
            (
                uuid.rsplit('-').next().unwrap().parse().unwrap(),
                text(row, "tenant").to_owned(),
                text(row, "status").to_owned(),
            )
        })
        .collect()
}

/// `(rule number, reason)` of each rule left out.
fn left_out(report: &opentide_cli::commands::Report) -> Vec<(u32, String)> {
    list(report, "excluded")
        .iter()
        .map(|row| {
            let uuid = text(row.get("rule").unwrap(), "uuid");
            (
                uuid.rsplit('-').next().unwrap().parse().unwrap(),
                text(row, "reason").to_owned(),
            )
        })
        .collect()
}

fn close(a: f64, b: f64) -> bool {
    (a - b).abs() < 1e-9
}

fn row(n: u32, tenant: &str, status: &str) -> (u32, String, String) {
    (n, tenant.into(), status.into())
}

// ---- the numbers ---------------------------------------------------------------

/// One rule deployed before the window: the backtest counts 2 a day for 14
/// days, the store 28, so the error is 0, the ratio 1 and exit 0; the store was
/// asked for the rule's UUID over the backtest's window.
#[test]
fn a_rule_deployed_unchanged_is_compared_with_the_store() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    scripted.real(1, Ok(28));
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(statuses(&report), vec![row(1, "prod", "calibrated")]);
    let group = &list(&report, "calibration")[0];
    assert_eq!(text(group, "platform"), "sentinel");
    assert_eq!(text(group, "fidelity"), "replayed");
    assert_eq!(group.get("rules").unwrap(), &Json::Int(1));
    assert!(close(number(group, "ratio"), 1.0));
    assert!(close(number(group, "median_abs_error"), 0.0));
    assert!(close(number(group, "p90_abs_error"), 0.0));
    assert_eq!(group.get("indicative").unwrap(), &Json::Bool(true));
    let asked = scripted.asked.lock().unwrap().clone();
    assert_eq!(asked.len(), 1);
    assert_eq!(asked[0].0, uuid(1));
    assert_eq!(asked[0].1.start, FROM.parse().unwrap());
    assert_eq!(asked[0].1.end, TO.parse().unwrap());
    assert_eq!(
        list(&report, "rules")[0].get("backtest").unwrap(),
        &Json::Int(28)
    );
    assert_eq!(
        list(&report, "rules")[0].get("real").unwrap(),
        &Json::Int(28)
    );
}

/// Rule 1 reaches both tenants of the platform and rule 2 names one: each rule
/// is counted once on each tenant it reaches, and none on a tenant it does not.
#[test]
fn two_tenants_of_one_platform_count_each_rule_once() {
    let on_both = block("PRODUCTION", 4625).replace(
        "status: PRODUCTION\n",
        "status: PRODUCTION\n    tenants: [both]\n",
    );
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &on_both)),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4625, 2)], true);
    scripted.real(1, Ok(28));
    scripted.real(2, Ok(28));
    let both = Args {
        tenants: Vec::new(),
        ..calibrate()
    };
    let report = run_in(ws.path(), &scripted, &both);
    let mut rows = statuses(&report);
    rows.sort();
    assert_eq!(
        rows,
        vec![
            row(1, "both", "calibrated"),
            row(1, "prod", "calibrated"),
            row(2, "both", "calibrated")
        ]
    );
    let asked = scripted.asked.lock().unwrap().clone();
    assert_eq!(asked.len(), 3, "{asked:?}");
}

/// Three rules, the backtest 28 each, the store 28, 14 and 56: the errors are
/// 0, 1 and 0.5, so the median is 0.5 and the p90 0.9 (rank 1.8 between 0.5
/// and 1), and the ratio is 84 over 98. The furthest is the rule that is 100%
/// off. Exit 0 however poor.
#[test]
fn the_report_has_the_ratio_the_median_the_p90_and_the_furthest() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
        ("c", rule(3, &block("PRODUCTION", 4690))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2)], true);
    scripted.real(1, Ok(28));
    scripted.real(2, Ok(14));
    scripted.real(3, Ok(56));
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    let group = &list(&report, "calibration")[0];
    assert_eq!(group.get("rules").unwrap(), &Json::Int(3));
    // Rounded to four decimals: 84 / 98 = 0.8571.
    assert_eq!(number(group, "ratio"), 0.8571);
    assert!(close(number(group, "median_abs_error"), 0.5));
    assert!(close(number(group, "p90_abs_error"), 0.9));
    let furthest = group.get("furthest").unwrap().as_array().unwrap();
    let order: Vec<&str> = furthest
        .iter()
        .map(|rule| text(rule, "rule").rsplit('-').next().unwrap())
        .collect();
    assert_eq!(
        order,
        ["000000000002", "000000000003", "000000000001"],
        "the largest error first"
    );
    assert!(close(number(&furthest[0], "error"), 1.0));
}

/// A store that returns 0: the rule is compared (the denominator is 1), the
/// ratio is absent and the group counts it as a rule with no real alert.
#[test]
fn a_store_returning_zero_is_compared_and_counted_apart() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    let group = &list(&report, "calibration")[0];
    assert_eq!(group.get("ratio").unwrap(), &Json::Null);
    assert_eq!(group.get("real_zero_rules").unwrap(), &Json::Int(1));
    // |28 - 0| / max(0, 1).
    assert!(close(number(group, "median_abs_error"), 28.0));
    // The rule is listed apart, with the backtest's count.
    let zero = group.get("real_zero").unwrap().as_array().unwrap();
    assert_eq!(zero.len(), 1);
    assert_eq!(text(&zero[0], "rule"), uuid(1));
    assert_eq!(text(&zero[0], "tenant"), "prod");
    assert_eq!(zero[0].get("backtest").unwrap(), &Json::Int(28));
}

// ---- which rules were deployed unchanged ------------------------------------------

/// A rule edited at `date` and committed then, beside one never edited.
fn edited_at(date: &str) -> opentide_cli::commands::Report {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
    ]);
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &rule(1, &block("PRODUCTION", 4690)),
    );
    commit(ws.path(), date);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2)], true);
    scripted.real(1, Ok(28));
    scripted.real(2, Ok(28));
    run_in(ws.path(), &scripted, &calibrate())
}

/// A change the day before the window starts, at its start instant and after
/// the window's end leaves the rule unchanged in the window: it is compared.
#[test]
fn a_change_outside_the_window_leaves_the_rule_compared() {
    for date in [
        "2026-11-19T00:00:00Z",
        "2026-11-19T23:59:59Z",
        "2026-11-20T00:00:00Z",
        "2026-12-04T00:00:00Z",
        "2026-12-04T04:00:00Z",
    ] {
        let report = edited_at(date);
        assert_eq!(
            statuses(&report),
            vec![row(1, "prod", "calibrated"), row(2, "prod", "calibrated")],
            "{date}"
        );
        assert_eq!(left_out(&report), vec![], "{date}");
    }
}

/// A change one second into the window, in the middle and one second before
/// its end changed the deployed version during it: left out, `changed`.
#[test]
fn a_change_inside_the_window_leaves_the_rule_out() {
    for date in [
        "2026-11-20T00:00:01Z",
        "2026-11-27T12:00:00Z",
        "2026-12-03T23:59:59Z",
    ] {
        let report = edited_at(date);
        assert_eq!(
            statuses(&report),
            vec![row(2, "prod", "calibrated")],
            "{date}"
        );
        assert_eq!(left_out(&report), vec![(1, "changed".into())], "{date}");
    }
}

/// A rule added after the window started was not deployed throughout.
#[test]
fn a_rule_added_during_the_window_is_not_deployed() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    write(
        ws.path(),
        "objects/rules/b.yaml",
        &rule(2, &block("PRODUCTION", 4689)),
    );
    commit(ws.path(), "2026-11-25T00:00:00Z");
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)], true);
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(statuses(&report), vec![row(1, "prod", "calibrated")]);
    // It appeared during the window: a change.
    assert_eq!(left_out(&report), vec![(2, "changed".into())]);
    // Added after the window: not deployed at its start.
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    write(
        ws.path(),
        "objects/rules/b.yaml",
        &rule(2, &block("PRODUCTION", 4689)),
    );
    commit(ws.path(), "2026-12-04T03:00:00Z");
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(left_out(&report), vec![(2, "not_deployed".into())]);
}

/// A rule that is not enabled (its status deploys only from a pull request)
/// is left out as `not_enabled`, never compared.
#[test]
fn a_rule_that_is_not_enabled_is_left_out() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("DEVELOPMENT", 4689))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)], true);
    let args = Args {
        tenants: Vec::new(),
        ..calibrate()
    };
    let report = run_in(ws.path(), &scripted, &args);
    assert!(
        left_out(&report).contains(&(2, "not_enabled".into())),
        "{:?}",
        left_out(&report)
    );
    assert!(
        statuses(&report)
            .iter()
            .all(|(rule, _, status)| *rule == 1 && status == "calibrated"),
        "{:?}",
        statuses(&report)
    );
}

/// A shallow clone whose oldest commit is after the window starts cannot say
/// whether the rule changed: `history_unavailable` per rule, exit 0, nothing
/// sent. One whose oldest commit is at or before the start holds what was in
/// force, and the rules are compared.
#[test]
fn a_shallow_clone_is_history_unavailable_only_when_it_ends_too_late() {
    let shallow = |committed: &str| {
        let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
        write(
            ws.path(),
            "objects/rules/b.yaml",
            &rule(2, &block("PRODUCTION", 4689)),
        );
        commit(ws.path(), committed);
        let clone_dir = tempfile::tempdir().unwrap();
        let clone = clone_dir.path().join("c");
        git(
            clone_dir.path(),
            &[
                "clone",
                "-q",
                "--depth",
                "1",
                &format!("file://{}", ws.path().display()),
                clone.to_str().unwrap(),
            ],
            None,
        );
        let scripted = Scripted::new(&[(4688, 2), (4689, 2)], true);
        scripted.real(1, Ok(28));
        scripted.real(2, Ok(28));
        let report = run_in(&clone, &scripted, &calibrate());
        (report, scripted, clone_dir)
    };
    let (late, scripted, _keep) = shallow("2026-11-25T00:00:00Z");
    assert_eq!(late.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        left_out(&late),
        vec![
            (1, "history_unavailable".into()),
            (2, "history_unavailable".into())
        ]
    );
    assert!(statuses(&late).is_empty());
    assert_eq!(scripted.searches(), 0);
    let (early, _, _keep) = shallow("2026-11-10T00:00:00Z");
    assert_eq!(
        statuses(&early),
        vec![row(1, "prod", "calibrated"), row(2, "prod", "calibrated")]
    );
    assert_eq!(left_out(&early), vec![]);
}

// ---- the platform and its store ----------------------------------------------------

/// A platform with no alert store is `unsupported`, never a pass; the report
/// is still produced (exit 0).
#[test]
fn a_platform_with_no_alert_store_is_unsupported() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], false);
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(statuses(&report), vec![row(1, "prod", "unsupported")]);
    assert_eq!(text(&list(&report, "rules")[0], "cause"), "no_alert_store");
    assert!(list(&report, "calibration").is_empty());
    // Nothing to compare with, so nothing was sent: the tenant's query
    // capacity is not spent on a rule that cannot be calibrated.
    assert_eq!(scripted.searches(), 0);
}

/// A credential that may not read the store (`403`), or a tenant with no store
/// (no alerts index), is `unsupported` with the cause `no_alert_store`; a
/// credential the tenant does not accept (`401`) is `unreachable`. None prints
/// the vendor's words, and the other rules are still compared.
#[test]
fn a_store_the_credential_may_not_read_is_no_alert_store_and_a_refused_key_is_unreachable() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
        ("c", rule(3, &block("PRODUCTION", 4690))),
        ("d", rule(4, &block("PRODUCTION", 4691))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2), (4691, 2)], true);
    scripted.real_fails(1, || {
        ConnectorError::forbidden("sentinel", "prod", "vendor words that no report may print")
    });
    scripted.real_fails(2, || {
        ConnectorError::unsupported("sentinel", "prod", "vendor words that no report may print")
    });
    scripted.real_fails(3, || {
        ConnectorError::authentication(
            "sentinel",
            "prod",
            None,
            "vendor words that no report may print",
        )
    });
    scripted.real(4, Ok(28));
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        statuses(&report),
        vec![
            row(1, "prod", "unsupported"),
            row(2, "prod", "unsupported"),
            row(3, "prod", "unreachable"),
            row(4, "prod", "calibrated"),
        ]
    );
    let rules = list(&report, "rules");
    assert_eq!(text(&rules[0], "cause"), "no_alert_store");
    assert_eq!(text(&rules[1], "cause"), "no_alert_store");
    assert_eq!(text(&rules[2], "cause"), "alert_store_unreachable");
    let printed =
        opentide_cli::json::document_text(&Json::Object(report.outcome.data.clone()), true);
    assert!(!printed.contains("vendor words"), "{printed}");
}

/// A store that cannot be read is `unreachable` with a fixed cause and none of
/// the vendor's words; the other rules are still compared.
#[test]
fn an_unreachable_store_is_unreachable_and_says_no_vendor_words() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)], true);
    scripted.real(1, Err(()));
    scripted.real(2, Ok(28));
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        statuses(&report),
        vec![row(1, "prod", "unreachable"), row(2, "prod", "calibrated")]
    );
    assert_eq!(
        text(&list(&report, "rules")[0], "cause"),
        "alert_store_unreachable"
    );
    let printed =
        opentide_cli::json::document_text(&Json::Object(report.outcome.data.clone()), true);
    assert!(!printed.contains("vendor words"), "{printed}");
}

/// A rule whose backtest could not be measured is not compared with the store,
/// whatever the store holds for it: one the tenant refuses is `unreachable`
/// with the backtest's own cause, one whose count is only a lower bound is
/// `incomplete` with none, and the store is asked for neither.
#[test]
fn a_rule_that_was_not_measured_in_full_is_never_compared() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
        ("c", rule(3, &block("PRODUCTION", 4690))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2)], true);
    scripted.refuses(4689);
    scripted.truncates(4690);
    for n in 1..=3 {
        scripted.real(n, Ok(28));
    }
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        statuses(&report),
        vec![
            row(1, "prod", "calibrated"),
            row(2, "prod", "unreachable"),
            row(3, "prod", "incomplete"),
        ]
    );
    let rules = list(&report, "rules");
    assert_eq!(text(&rules[1], "cause"), "query_rejected");
    assert_eq!(text(&rules[2], "cause"), "");
    assert_eq!(scripted.asked_ids(), vec![uuid(1)]);
    let printed =
        opentide_cli::json::document_text(&Json::Object(report.outcome.data.clone()), true);
    assert!(!printed.contains("vendor words"), "{printed}");
}

/// A rule the backtest cannot replay (`unsupported`, with its reason) and one
/// whose source held no event (`no_data`) are not compared with the store
/// either, whatever the store holds for them.
#[test]
fn a_rule_that_cannot_be_replayed_or_has_no_data_is_never_compared() {
    let odd = rule(1, &block("PRODUCTION", 4688)).replace("SingleAlert", "Odd");
    let ws = repo(&[("a", odd), ("b", rule(2, &block("PRODUCTION", 4689)))]);
    let scripted = Scripted::new(&[(4688, 2)], true).silent();
    scripted.real(1, Ok(28));
    scripted.real(2, Ok(28));
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        statuses(&report),
        vec![row(1, "prod", "unsupported"), row(2, "prod", "no_data")]
    );
    let rules = list(&report, "rules");
    assert_eq!(
        text(&rules[0], "cause"),
        "grouping.event \"Odd\" is neither SingleAlert nor AlertPerResult"
    );
    assert_eq!(text(&rules[1], "cause"), "");
    assert!(scripted.asked_ids().is_empty());
}

/// A rule whose alerts the store shows were closed in bulk (10 or more together,
/// and more than half of its alerts) is left out as `closed_in_bulk`, with its
/// platform and tenant, and is in no statistic: its real count says how many
/// alerts were closed, not how many the engine raised. The rules whose alerts
/// were not (9 together; exactly half; a store that cannot show it) are compared.
#[test]
fn a_rule_whose_alerts_were_closed_in_bulk_is_excluded_and_the_others_are_compared() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
        ("c", rule(3, &block("PRODUCTION", 4690))),
        ("d", rule(4, &block("PRODUCTION", 4691))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2), (4691, 2)], true);
    for n in 1..=4 {
        scripted.real(n, Ok(28));
    }
    // Rule 1: 20 of 28 closed together. Rule 2: 9 together (below the floor).
    // Rule 3: 14 of 28 together, exactly half. Rule 4: nothing scripted, so the
    // store cannot show how its alerts were closed.
    scripted.closed(1, 28, 20);
    scripted.closed(2, 28, 9);
    scripted.closed(3, 28, 14);
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(left_out(&report), vec![(1, "closed_in_bulk".to_owned())]);
    let left = &list(&report, "excluded")[0];
    assert_eq!(text(left, "platform"), "sentinel");
    assert_eq!(text(left, "tenant"), "prod");
    assert_eq!(
        statuses(&report),
        vec![
            row(2, "prod", "calibrated"),
            row(3, "prod", "calibrated"),
            row(4, "prod", "calibrated"),
        ]
    );
    let group = &list(&report, "calibration")[0];
    assert_eq!(group.get("rules").unwrap(), &Json::Int(3));
    let summary = report.outcome.data["summary"].as_object().unwrap();
    assert_eq!(summary["calibrated"], Json::Int(3));
    assert_eq!(summary["excluded"], Json::Int(1));
}

/// The exclusion is per rule on a tenant that was measured: a rule closed in
/// bulk does not move the statistics of a platform whose only compared rule is
/// the one that was not.
#[test]
fn the_statistics_leave_out_a_rule_closed_in_bulk() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)], true);
    // Rule 1 would be far off (1 against 28) were it counted.
    scripted.real(1, Ok(1));
    scripted.real(2, Ok(28));
    scripted.closed(1, 1, 1);
    scripted.closed(2, 28, 0);
    let report = run_in(ws.path(), &scripted, &calibrate());
    // One alert closed alone is not a bulk close: both are compared.
    assert_eq!(left_out(&report), vec![]);
    assert_eq!(
        list(&report, "calibration")[0].get("rules").unwrap(),
        &Json::Int(2)
    );
    scripted.closed(1, 12, 12);
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(left_out(&report), vec![(1, "closed_in_bulk".to_owned())]);
    let group = &list(&report, "calibration")[0];
    assert_eq!(group.get("rules").unwrap(), &Json::Int(1));
    assert!(close(number(group, "ratio"), 1.0));
    assert!(close(number(group, "median_abs_error"), 0.0));
}

/// A store that fails to say how the alerts were closed is the store's failure,
/// classed as a failed count is, with none of the vendor's words: never a rule
/// compared as though it were not closed in bulk.
#[test]
fn a_failing_closing_read_is_the_stores_failure_and_never_a_comparison() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
        ("c", rule(3, &block("PRODUCTION", 4690))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2)], true);
    for n in 1..=3 {
        scripted.real(n, Ok(28));
    }
    scripted.closed_fails(1, || {
        ConnectorError::forbidden("sentinel", "prod", "vendor words that no report may print")
    });
    scripted.closed_fails(2, || {
        ConnectorError::inconclusive(
            "sentinel",
            "prod",
            503,
            "vendor words that no report may print".to_owned(),
            None,
        )
    });
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        statuses(&report),
        vec![
            row(1, "prod", "unsupported"),
            row(2, "prod", "unreachable"),
            row(3, "prod", "calibrated"),
        ]
    );
    let rules = list(&report, "rules");
    assert_eq!(text(&rules[0], "cause"), "no_alert_store");
    assert_eq!(text(&rules[1], "cause"), "alert_store_unreachable");
    assert_eq!(rules[0].get("real").unwrap(), &Json::Null);
    let printed =
        opentide_cli::json::document_text(&Json::Object(report.outcome.data.clone()), true);
    assert!(!printed.contains("vendor words"), "{printed}");
}

/// A calibration is a report: a terrible one is still exit 0, and the
/// outcome carries no failure.
#[test]
fn a_poor_calibration_is_never_exit_one() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    scripted.real(1, Ok(1));
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert!(report.outcome.failure.is_none());
    assert!(number(&list(&report, "calibration")[0], "median_abs_error") > 20.0);
}

/// A calibration reuses a gate run's measurements: after `--all` the same
/// rule is measured again without a single backtest query.
#[test]
fn a_calibration_reuses_a_gate_runs_measurements() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    scripted.real(1, Ok(28));
    let gate = Args {
        all: true,
        tenants: vec!["prod".into()],
        ..Args::default()
    };
    run_in(ws.path(), &scripted, &gate);
    let sent = scripted.searches();
    assert!(sent > 0);
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(scripted.searches(), sent, "no new backtest query");
    assert_eq!(statuses(&report), vec![row(1, "prod", "calibrated")]);
    assert_eq!(
        scripted.asked.lock().unwrap().len(),
        1,
        "the store was asked"
    );
}

// ---- what history and the run leave out ------------------------------------------------

#[test]
fn a_checkout_with_no_commit_is_history_unavailable() {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    write(
        ws,
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    write(
        ws,
        "objects/rules/a.yaml",
        &rule(1, &block("PRODUCTION", 4688)),
    );
    git(ws, &["init", "-q"], None);
    let scripted = Scripted::new(&[(4688, 2)], true);
    let report = run_in(ws, &scripted, &calibrate());
    assert_eq!(left_out(&report), vec![(1, "history_unavailable".into())]);
    assert_eq!(scripted.searches(), 0);
}

/// The version in force at the start of the window is the one compared: one
/// that does not read is left out, whatever the file holds now.
#[test]
fn a_version_in_force_that_does_not_read_is_left_out() {
    let good = rule(1, &block("PRODUCTION", 4688));
    let ws = repo(&[("a", format!("{good}broken: [\n"))]);
    write(ws.path(), "objects/rules/a.yaml", &good);
    let scripted = Scripted::new(&[(4688, 2)], true);
    let report = run_in(ws.path(), &scripted, &calibrate());
    assert_eq!(left_out(&report), vec![(1, "version_unreadable".into())]);
    assert_eq!(scripted.searches(), 0);
}

#[test]
fn ctrl_c_once_the_store_is_asked_ends_the_calibration() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    scripted.real(1, Ok(28));
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let asked = Arc::clone(&scripted.asked);
    let stop = move || !asked.lock().unwrap().is_empty();
    let repo = ws.path().to_string_lossy().into_owned();
    let report = run_with(
        &calibrate(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &stop,
            now: NOW.parse().unwrap(),
        },
        &scripted.registry(),
    );
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.code, "interrupted");
    assert!(!report.outcome.data.contains_key("rules"), "no report");
}

#[test]
fn the_calibration_is_printed_as_json_and_markdown_names_what_it_left_out() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("DEVELOPMENT", 4689))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)], true);
    scripted.real(1, Ok(28));
    let as_format = |format: &str| Args {
        format: Some(format.into()),
        tenants: Vec::new(),
        ..calibrate()
    };
    let report = run_in(ws.path(), &scripted, &as_format("json"));
    let printed = report.whole_stdout.clone().unwrap();
    assert_eq!(
        Json::parse(&printed).unwrap(),
        Json::Object(report.outcome.data.clone())
    );
    let report = run_in(ws.path(), &scripted, &as_format("markdown"));
    let printed = report.whole_stdout.clone().unwrap();
    assert!(
        printed.ends_with("\nLeft out: not_enabled 1.\n"),
        "{printed}"
    );
}

#[test]
fn a_calibration_that_cannot_be_written_fails_naming_the_file() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    std::fs::create_dir(ws.path().join("taken")).unwrap();
    let scripted = Scripted::new(&[(4688, 2)], true);
    let report = run_in(
        ws.path(),
        &scripted,
        &Args {
            output: Some("taken".into()),
            ..calibrate()
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.code, "output_not_written");
    assert!(
        failure.message.starts_with("taken could not be written: "),
        "{}",
        failure.message
    );
}

// ---- the arguments ------------------------------------------------------------------

/// `--calibrate` with `--changed`, `--plan`, `--no-base` or `--samples`, or a
/// SARIF format, is a usage error (exit 2).
#[test]
fn calibrate_refuses_what_it_does_not_mean() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    let refused = |args: Args| {
        let report = run_in(ws.path(), &scripted, &args);
        assert_eq!(
            report.outcome.exit_code,
            ExitCode::Usage,
            "{:?}",
            report.outcome.message
        );
        assert_eq!(scripted.searches(), 0);
    };
    refused(Args {
        changed: true,
        ..calibrate()
    });
    refused(Args {
        plan: true,
        ..calibrate()
    });
    refused(Args {
        no_base: true,
        ..calibrate()
    });
    refused(Args {
        samples: Some("5".into()),
        ..calibrate()
    });
    refused(Args {
        phases: Some("2".into()),
        ..calibrate()
    });
    refused(Args {
        format: Some("sarif".into()),
        ..calibrate()
    });
    let report = run_in(
        ws.path(),
        &scripted,
        &Args {
            exclusions: true,
            ..calibrate()
        },
    );
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.argument.as_deref(), Some("--calibrate"));
    assert_eq!(
        failure.message,
        "--calibrate cannot be combined with --exclusions: a calibration compares the rule \
         as deployed"
    );
}

/// Counts only: the report holds the rule's name and counts, no query text.
#[test]
fn the_report_holds_counts_only() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    scripted.real(1, Ok(28));
    let report = run_in(ws.path(), &scripted, &calibrate());
    let printed =
        opentide_cli::json::document_text(&Json::Object(report.outcome.data.clone()), true);
    assert!(!printed.contains("SecurityEvent"), "{printed}");
    assert!(!printed.contains(SECRET), "{printed}");
}

/// With no git checkout there is no history to read: a usage error (exit 2)
/// that names `--calibrate`, never an empty report.
#[test]
fn no_checkout_is_a_usage_error_naming_calibrate() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        ".opentide/configurations/platforms/sentinel.toml",
        SENTINEL,
    );
    write(
        dir.path(),
        "objects/rules/a.yaml",
        &rule(1, &block("PRODUCTION", 4688)),
    );
    let scripted = Scripted::new(&[(4688, 2)], true);
    let report = run_in(dir.path(), &scripted, &calibrate());
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.argument.as_deref(), Some("--calibrate"));
    assert!(
        failure
            .message
            .starts_with("--calibrate needs a git checkout")
    );
    assert_eq!(scripted.searches(), 0);
}

/// `--uuid` calibrates the rules named and no other.
#[test]
fn a_named_rule_is_the_only_one_calibrated() {
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
    ]);
    let scripted = Scripted::new(&[(4688, 2), (4689, 2)], true);
    scripted.real(2, Ok(28));
    let args = Args {
        uuids: vec![uuid(2)],
        ..calibrate()
    };
    let report = run_in(ws.path(), &scripted, &args);
    assert_eq!(statuses(&report), vec![row(2, "prod", "calibrated")]);
}

/// Twenty rules at the bar: with real counts 10% off, the median is 10% and the
/// report no longer says "indicative only"; with nineteen it still does.
#[test]
fn twenty_rules_conclude_and_nineteen_are_indicative() {
    for (count, indicative) in [(20_u32, false), (19, true)] {
        let rules: Vec<(String, String)> = (0..count)
            .map(|n| (format!("r{n}"), rule(n + 1, &block("PRODUCTION", 5000 + n))))
            .collect();
        let refs: Vec<(&str, String)> = rules
            .iter()
            .map(|(name, text)| (name.as_str(), text.clone()))
            .collect();
        let ws = repo(&refs);
        let ids: Vec<(u32, u32)> = (0..count).map(|n| (5000 + n, 2)).collect();
        let scripted = Scripted::new(&ids, true);
        for n in 0..count {
            // The backtest counts 28; the store 31 (about 10% off: 3 / 31).
            scripted.real(n + 1, Ok(31));
        }
        let report = run_in(ws.path(), &scripted, &calibrate());
        let group = &list(&report, "calibration")[0];
        assert_eq!(group.get("rules").unwrap(), &Json::Int(i64::from(count)));
        assert_eq!(
            group.get("indicative").unwrap(),
            &Json::Bool(indicative),
            "{count}"
        );
        assert_eq!(number(group, "median_abs_error"), 0.0968);
    }
}

/// `--format markdown` prints the Markdown report whole, and `--output`
/// writes it.
#[test]
fn the_markdown_report_is_printed_or_written() {
    let ws = repo(&[("a", rule(1, &block("PRODUCTION", 4688)))]);
    let scripted = Scripted::new(&[(4688, 2)], true);
    scripted.real(1, Ok(28));
    let args = Args {
        format: Some("markdown".into()),
        ..calibrate()
    };
    let report = run_in(ws.path(), &scripted, &args);
    let printed = report.whole_stdout.clone().unwrap();
    assert!(
        printed.starts_with("<!-- opentide-backtest-calibration -->\n## Backtest calibration"),
        "{printed}"
    );
    assert!(
        printed.contains("| sentinel | replayed | 1 | 1.00 | 0.0% | 0.0% |"),
        "{printed}"
    );
    let written = Args {
        format: Some("markdown".into()),
        output: Some("out/calibration.md".into()),
        ..calibrate()
    };
    run_in(ws.path(), &scripted, &written);
    assert_eq!(
        std::fs::read_to_string(ws.path().join("out/calibration.md")).unwrap(),
        printed
    );
}

/// A calibrated report, an unsupported one and an empty one validate against
/// the published output schema; a document with the wrong shape does not.
#[test]
fn the_report_validates_against_the_published_output_schema() {
    let schemas = opentide_cli::schemas::Schemas::load();
    let mut schema: serde_json::Value =
        serde_json::from_str(&schemas.output_schema("backtest").to_pretty(2)).unwrap();
    schema["$defs"] = serde_json::from_str(&schemas.defs().to_pretty(2)).unwrap();
    let validator = jsonschema::validator_for(&schema).expect("a valid schema");
    let document = |report: &opentide_cli::commands::Report| -> serde_json::Value {
        serde_json::from_str(&opentide_cli::json::document_text(
            &Json::Object(report.outcome.data.clone()),
            false,
        ))
        .unwrap()
    };
    let ws = repo(&[
        ("a", rule(1, &block("PRODUCTION", 4688))),
        ("b", rule(2, &block("PRODUCTION", 4689))),
    ]);
    write(
        ws.path(),
        "objects/rules/a.yaml",
        &rule(1, &block("PRODUCTION", 4690)),
    );
    commit(ws.path(), "2026-11-25T00:00:00Z");
    let scripted = Scripted::new(&[(4688, 2), (4689, 2), (4690, 2)], true);
    scripted.real(2, Ok(0));
    let calibrated = run_in(ws.path(), &scripted, &calibrate());
    let nothing = run_in(ws.path(), &Scripted::new(&[], false), &calibrate());
    for report in [&calibrated, &nothing] {
        let found = document(report);
        let errors: Vec<String> = validator
            .iter_errors(&found)
            .map(|error| format!("{error} at {}", error.instance_path()))
            .collect();
        assert!(errors.is_empty(), "{errors:?}\n{found}");
    }
    // The calibrated one has a group and a rule left out, so the branches
    // that matter were exercised.
    assert_eq!(list(&calibrated, "calibration").len(), 1);
    assert_eq!(list(&calibrated, "excluded").len(), 1);
    // A calibration document that lacks its groups is not valid.
    let mut broken = document(&calibrated);
    broken.as_object_mut().unwrap().remove("calibration");
    assert!(!validator.is_valid(&broken));
}

// ---- a platform that keeps deployment state ----------------------------------------

const CROWDSTRIKE: &str = r#"[platform]
enabled = true
name = "Crowdstrike Falcon Correlation Rules"

[[tenants]]
name = "prod"
strategies = ["RELEASE"]
[tenants.setup]
ssl = true
api = "EU-1"
customer_id = "00000000000000000000000000000c1d"
client_id = "golden-client-id"
client_secret = "$CROWDSTRIKE_CLIENT_SECRET"
"#;

/// A rule whose `metadata.uuid` has upper-case hex letters, as a person may
/// write it; deploy names its shard by the lower-case spelling.
const UPPER: &str = "0000000A-BCDE-4F00-8047-00000000ABCD";

fn crowdstrike_rule(uuid: &str, id: u32) -> String {
    format!(
        "name: CrowdStrike rule\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A rule.\nresponse:\n  alert_severity: High\nconfigurations:\n  crowdstrike:\n    status: PRODUCTION\n    query: \"#event_simpleName=ProcessRollup2 | event_id={id}\"\n    details:\n      trigger: verbose\n      outcome: detection\n    schedule:\n      frequency: 1h\n      lookback: 1h\n"
    )
}

/// The shard deployment state keeps for the rule: the tenant's vendor id.
fn shard(uuid: &str, id: &str) -> String {
    format!(
        "{{\n  \"object_uuid\": \"{}\",\n  \"platforms\": {{\n    \"crowdstrike\": {{\n      \"prod\": \"{id}\"\n    }}\n  }},\n  \"schema\": \"deployment.state::1.0\"\n}}\n",
        uuid.to_lowercase()
    )
}

fn shard_path(uuid: &str) -> String {
    format!(".opentide/states/deployment/{}.json", uuid.to_lowercase())
}

/// A CrowdStrike workspace with the rule and, when given, its shard, as of
/// 2026-11-01.
fn state_repo(uuid: &str, first_shard: Option<&str>) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    write(
        ws,
        ".opentide/configurations/platforms/crowdstrike.toml",
        CROWDSTRIKE,
    );
    write(ws, "objects/rules/a.yaml", &crowdstrike_rule(uuid, 4688));
    if let Some(id) = first_shard {
        write(ws, &shard_path(uuid), &shard(uuid, id));
    }
    git(ws, &["init", "-q"], None);
    commit(ws, "2026-11-01T00:00:00Z");
    dir
}

fn run_state(ws: &Path, scripted: &Scripted) -> opentide_cli::commands::Report {
    run_env(
        ws,
        scripted,
        &calibrate(),
        &[("CROWDSTRIKE_CLIENT_SECRET", SECRET)],
    )
}

/// A rule with an upper-case hex UUID, whose committed shard maps the tenant
/// to a vendor id: the store is asked for that id (never the UUID), in either
/// spelling of the UUID, and the rule is compared.
#[test]
fn a_state_backed_rule_is_asked_for_its_vendor_id() {
    for spelled in [UPPER.to_owned(), UPPER.to_lowercase()] {
        let ws = state_repo(&spelled, Some("cs-rule-7"));
        let scripted = Scripted::crowdstrike(&[(4688, 2)]);
        scripted.real_id("cs-rule-7", 28);
        let report = run_state(ws.path(), &scripted);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{spelled}");
        assert_eq!(left_out(&report), vec![], "{spelled}");
        let rows = list(&report, "rules");
        assert_eq!(rows.len(), 1, "{spelled}");
        assert_eq!(text(&rows[0], "status"), "calibrated", "{spelled}");
        assert_eq!(rows[0].get("backtest").unwrap(), &Json::Int(28));
        assert_eq!(rows[0].get("real").unwrap(), &Json::Int(28));
        assert_eq!(scripted.asked_ids(), ["cs-rule-7"], "{spelled}");
    }
}

/// The id is the one the shard held when the window started: a binding that
/// was re-created after the window (a new vendor id) is read under the old one.
#[test]
fn a_binding_recreated_after_the_window_is_read_under_the_old_id() {
    let ws = state_repo(UPPER, Some("cs-rule-7"));
    write(ws.path(), &shard_path(UPPER), &shard(UPPER, "cs-rule-9"));
    commit(ws.path(), "2026-12-04T03:00:00Z");
    let scripted = Scripted::crowdstrike(&[(4688, 2)]);
    scripted.real_id("cs-rule-7", 28);
    scripted.real_id("cs-rule-9", 0);
    let report = run_state(ws.path(), &scripted);
    assert_eq!(scripted.asked_ids(), ["cs-rule-7"]);
    let rows = list(&report, "rules");
    assert_eq!(text(&rows[0], "status"), "calibrated");
    assert_eq!(rows[0].get("real").unwrap(), &Json::Int(28));
}

/// A shard created after the window ends, one changed inside it, and none at
/// all: the rule is left out (`not_deployed`, `changed`, `not_deployed`) and
/// nothing is sent for it.
#[test]
fn a_rule_whose_state_does_not_cover_the_window_is_left_out() {
    // Created after the window.
    let ws = state_repo(UPPER, None);
    write(ws.path(), &shard_path(UPPER), &shard(UPPER, "cs-rule-7"));
    commit(ws.path(), "2026-12-04T03:00:00Z");
    let scripted = Scripted::crowdstrike(&[(4688, 2)]);
    let report = run_state(ws.path(), &scripted);
    assert_eq!(left_out_by(&report), vec!["not_deployed".to_owned()]);
    assert_eq!(scripted.searches(), 0);
    assert!(scripted.asked_ids().is_empty());
    // Changed during the window.
    let ws = state_repo(UPPER, Some("cs-rule-7"));
    write(ws.path(), &shard_path(UPPER), &shard(UPPER, "cs-rule-9"));
    commit(ws.path(), "2026-11-25T00:00:00Z");
    let report = run_state(ws.path(), &scripted);
    assert_eq!(left_out_by(&report), vec!["changed".to_owned()]);
    // No shard at all.
    let ws = state_repo(UPPER, None);
    let report = run_state(ws.path(), &scripted);
    assert_eq!(left_out_by(&report), vec!["not_deployed".to_owned()]);
    assert_eq!(scripted.searches(), 0);
}

/// The reasons the rules were left out, in order.
fn left_out_by(report: &opentide_cli::commands::Report) -> Vec<String> {
    list(report, "excluded")
        .iter()
        .map(|row| text(row, "reason").to_owned())
        .collect()
}
