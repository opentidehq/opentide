//! `validate query --live`'s flow on the platforms whose checks search the
//! last minute (UC-4.6, #979): Microsoft Defender, SentinelOne and
//! Sentinel. A golden case cannot replay them (a run's window ends now), so
//! each runs here with the time fixed, against its connector's cassette
//! recorded from the Python client (`tests/cassettes/<platform>/validate.json`):
//! the rules of a workspace, through the deploy plan, the tenant's batch and
//! the connector, send exactly the requests opentide 0.23.0 sent, and the result
//! reads as opentide 0.23.0's.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
use isolate::git;

use std::io::Write as _;
use std::path::Path;

use opentide_cassette::{Cassette, Mode, Proxy, Redaction};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::commands::validate_live::{Context, Live, run};
use opentide_cli::commands::validate_query::Args;
use opentide_cli::env::Env;
use opentide_cli::json::{Json, Object};
use opentide_connectors::connector::{
    BoxFuture, LiveCheck, LiveValidator, Platform, QueryRequest, TenantContext,
};
use opentide_connectors::{ConnectorError, Registry};

/// The credential the replayed tenant gets; redacted, as the recording's was.
const SECRET: &str = "replayed-credential-value";

/// The end of the connectors' recorded check windows.
fn now() -> jiff::Timestamp {
    "2026-10-27T08:00:00Z".parse().unwrap()
}

fn repo() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A rule file of one platform block.
fn rule(name: &str, uuid: &str, block: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  created: \
         2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: {name}.\nresponse:\n  \
         alert_severity: High\nconfigurations:\n{block}"
    )
}

/// A workspace whose `platform` has one tenant, `lab`, of `setup`, and the
/// rules `rules` (file name, text), checked in file order.
fn workspace(platform: &str, setup: &str, rules: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join(format!("{platform}.toml")),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \
             \"lab\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n{setup}"
        ),
    )
    .unwrap();
    let rules_dir = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules_dir).unwrap();
    for (file, text) in rules {
        std::fs::write(rules_dir.join(file), text).unwrap();
    }
    dir
}

/// Runs `validate query --live --platform platform` in `ws`, the network
/// the proxy replaying `scenario`, `variable` set to [`SECRET`].
fn live(
    ws: &Path,
    platform: &str,
    scenario: &str,
    variable: &str,
    registry: &Registry,
) -> (Live, Vec<opentide_cassette::Mismatch>) {
    live_with(ws, platform, cassette(scenario), variable, registry)
}

/// The cassette `scenario` (`sentinel/validate`).
fn cassette(scenario: &str) -> Cassette {
    let text =
        std::fs::read_to_string(repo().join(format!("tests/cassettes/{scenario}.json"))).unwrap();
    Cassette::parse(&text).unwrap()
}

/// [`live`], the network the proxy replaying `cassette`.
fn live_with(
    ws: &Path,
    platform: &str,
    cassette: Cassette,
    variable: &str,
    registry: &Registry,
) -> (Live, Vec<opentide_cassette::Mismatch>) {
    let proxy = Proxy::start(
        Mode::Replay { cassette },
        Redaction::new([SECRET.to_owned()]),
    )
    .unwrap();
    let mut ca = tempfile::NamedTempFile::new().unwrap();
    ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
    let env = Env::from_pairs(
        proxy
            .client_env(ca.path().to_str().unwrap())
            .into_iter()
            .chain([(variable.to_owned(), SECRET.to_owned())]),
    );
    let args = Args {
        platform: Some(platform.to_owned()),
        live: true,
        ..Args::default()
    };
    let never = || false;
    let result = run(
        &args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted: &never,
            now: now(),
            registry,
            debug: false,
        },
    );
    (result, proxy.verify())
}

/// The result's value at `key`: one of its own keys, `status`, `message`
/// or `warnings`.
fn value(live: &Live, key: &str) -> Json {
    live.result_json()
        .get(key)
        .cloned()
        .unwrap_or_else(|| panic!("no {key} in {:?}", live.result))
}

/// Whether the result has its own key `key`.
fn has(live: &Live, key: &str) -> bool {
    live.result.data.iter().any(|(name, _)| name == key)
}

/// The result's `failure.code`.
fn failure_code(live: &Live) -> Option<&str> {
    live.result.failure.code.as_deref()
}

/// Microsoft Defender whose check counts its data's retention from the
/// recording's time, not today's.
struct DefenderAt(opentide_connectors::microsoft_defender::MicrosoftDefender);

impl LiveValidator for DefenderAt {
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(self.0.check(cx, request, now()))
    }
}

impl Platform for DefenderAt {
    fn id(&self) -> &'static str {
        "microsoft_defender"
    }

    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self)
    }
}

#[test]
fn defender_rules_are_checked_with_their_custom_detection_columns() {
    let ws = workspace(
        "microsoft_defender",
        "tenant_id = \"contoso-tenant-id\"\nclient_id = \"opentide-app-id\"\nclient_secret = \
         \"$DEFENDER_CLIENT_SECRET\"\n",
        &[
            (
                "a-columns.yaml",
                rule(
                    "Defender columns rule",
                    "00000000-0000-4000-8046-000000000101",
                    "  microsoft_defender:\n    status: STAGING\n    query: |\n      \
                     DeviceProcessEvents\n      | project Timestamp, DeviceId, ReportId\n",
                ),
            ),
            (
                "b-no-columns.yaml",
                rule(
                    "Defender rule without columns",
                    "00000000-0000-4000-8046-000000000102",
                    "  microsoft_defender:\n    status: STAGING\n    query: |\n      \
                     DeviceProcessEvents\n      | project Timestamp, DeviceName\n",
                ),
            ),
        ],
    );
    let mut registry = Registry::new();
    registry
        .register(Box::new(DefenderAt(
            opentide_connectors::microsoft_defender::MicrosoftDefender::new(),
        )))
        .unwrap();
    let (live, mismatches) = live(
        ws.path(),
        "microsoft_defender",
        "defender/validate",
        "DEFENDER_CLIENT_SECRET",
        &registry,
    );
    assert_eq!(mismatches, Vec::new());
    assert_eq!(&value(&live, "status"), &Json::str("failed"));
    assert_eq!(
        &value(&live, "message"),
        &Json::str("Queries rejected on microsoft_defender · 2 checked on 1 tenant")
    );
    assert_eq!(live.result.exit, ExitCode::Failure);
    let report = live.report(&Env::from_pairs::<&str, &str>([]));
    assert_eq!(report.steps[0].name, "Stand-in queries");
    assert_eq!(report.steps[0].count, Some(2));
}

#[test]
fn sentinel_one_checks_each_correlation_sub_query() {
    let ws = workspace(
        "sentinel_one",
        "url = \"https://s1.invalid\"\napi_token = \"$S1_API_TOKEN\"\naccount_id = 4242\nsite_id \
         = 77\n",
        &[(
            "a-process.yaml",
            rule(
                "SentinelOne process rule",
                "00000000-0000-4000-8046-000000000103",
                "  sentinel_one:\n    status: STAGING\n    condition:\n      type: Correlation\n      \
                 correlation:\n        entity: host\n        match_in_order: true\n        \
                 time_window: 1h\n        sub_queries:\n          - query: EventType = \"Process \
                 Create\"\n            matches_required: 1\n          - query: src.process.name \
                 = 'cmd.exe'\n            matches_required: 1\n",
            ),
        )],
    );
    let (live, mismatches) = live(
        ws.path(),
        "sentinel_one",
        "sentinel_one/validate",
        "S1_API_TOKEN",
        &opentide_connectors::builtin(),
    );
    assert_eq!(mismatches, Vec::new());
    assert_eq!(&value(&live, "status"), &Json::str("passed"));
    // The rule counts once, its two sub-queries checked one by one.
    assert_eq!(
        &value(&live, "message"),
        &Json::str("1 query valid on 1 tenant")
    );
    assert_eq!(
        &value(&live, "queries_per_tenant"),
        &Json::object([("lab", Json::Int(1))])
    );
}

/// A token whose role may not run PowerQueries is the tenant's refusal, not
/// the query's (#4777): `authentication_failed`, and no query rejected.
#[test]
fn a_tenant_answering_403_to_the_check_is_authentication_failed() {
    let ws = workspace(
        "sentinel_one",
        "url = \"https://s1.invalid\"\napi_token = \"$S1_API_TOKEN\"\naccount_id = 4242\nsite_id \
         = 77\n",
        &[(
            "a-process.yaml",
            rule(
                "SentinelOne process rule",
                "00000000-0000-4000-8046-000000000103",
                "  sentinel_one:\n    status: STAGING\n    condition:\n      type: Correlation\n      \
                 correlation:\n        entity: host\n        match_in_order: true\n        \
                 time_window: 1h\n        sub_queries:\n          - query: EventType = \"Process \
                 Create\"\n            matches_required: 1\n",
            ),
        )],
    );
    let mut refused = cassette("sentinel_one/validate");
    refused.interactions[0].response.status = 403;
    let (live, _) = live_with(
        ws.path(),
        "sentinel_one",
        refused,
        "S1_API_TOKEN",
        &opentide_connectors::builtin(),
    );
    assert_eq!(live.result.exit, ExitCode::Failure);
    assert_eq!(failure_code(&live), Some("authentication_failed"));
    assert_eq!(&value(&live, "tenant"), &Json::str("lab"));
    assert!(!has(&live, "rejected"));
}

#[test]
fn sentinel_signs_in_once_and_searches_each_rule() {
    let ws = workspace(
        "sentinel",
        "ssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \"soc workspace\"\nworkspace_id \
         = \"11111111-2222-4333-8444-555555555555\"\nazure_tenant_id = \
         \"contoso-tenant-id\"\nazure_subscription_id = \"sub-0001\"\nazure_client_id = \
         \"opentide-app-id\"\nazure_client_secret = \"$AZURE_CLIENT_SECRET\"\n",
        &[
            (
                "a-process.yaml",
                rule(
                    "Sentinel process rule",
                    "00000000-0000-4000-8046-000000000104",
                    "  sentinel:\n    status: STAGING\n    query: |\n      SecurityEvent\n      | \
                     where EventID == 4688\n",
                ),
            ),
            (
                "b-signins.yaml",
                rule(
                    "Sentinel sign-in rule",
                    "00000000-0000-4000-8046-000000000105",
                    "  sentinel:\n    status: STAGING\n    query: |\n      SigninLogs\n      | \
                     project TimeGenerated, Computer\n",
                ),
            ),
        ],
    );
    let sentinel = opentide_connectors::sentinel::Sentinel::new();
    let mut registry = Registry::new();
    registry.register(Box::new(sentinel)).unwrap();
    let (live, mismatches) = live(
        ws.path(),
        "sentinel",
        "sentinel/validate",
        "AZURE_CLIENT_SECRET",
        &registry,
    );
    assert_eq!(mismatches, Vec::new());
    assert_eq!(&value(&live, "status"), &Json::str("passed"));
    assert_eq!(
        &value(&live, "message"),
        &Json::str("2 queries valid on 1 tenant")
    );
    assert_eq!(
        live.result.summary,
        Object::from([
            ("queries".to_owned(), Json::Int(2)),
            ("tenants".to_owned(), Json::Int(1))
        ])
    );
}

/// The workspace of `sentinel/validate`: two Sentinel rules, one tenant.
fn sentinel_rules() -> tempfile::TempDir {
    workspace(
        "sentinel",
        "ssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \"soc workspace\"\nworkspace_id \
         = \"11111111-2222-4333-8444-555555555555\"\nazure_tenant_id = \
         \"contoso-tenant-id\"\nazure_subscription_id = \"sub-0001\"\nazure_client_id = \
         \"opentide-app-id\"\nazure_client_secret = \"$AZURE_CLIENT_SECRET\"\n",
        &[
            (
                "a-process.yaml",
                rule(
                    "Sentinel process rule",
                    "00000000-0000-4000-8046-000000000104",
                    "  sentinel:\n    status: STAGING\n    query: |\n      SecurityEvent\n      | \
                     where EventID == 4688\n",
                ),
            ),
            (
                "b-signins.yaml",
                rule(
                    "Sentinel sign-in rule",
                    "00000000-0000-4000-8046-000000000105",
                    "  sentinel:\n    status: STAGING\n    query: |\n      SigninLogs\n      | \
                     project TimeGenerated, Computer\n",
                ),
            ),
        ],
    )
}

/// Log Analytics' answer when it is down for a moment.
const UNAVAILABLE: &str = r#"{"error":{"code":"ServiceUnavailable","message":"Unexpected Error"}}"#;
/// Log Analytics' answer to a server error.
const INTERNAL: &str = r#"{"error":{"code":"InternalServerError","message":"Unexpected Error"}}"#;
/// Log Analytics' answer to a query that names no table or column it has.
const SEMANTIC: &str = r#"{"error":{"code":"BadArgumentError","message":"The request had some invalid properties","innererror":{"code":"SemanticError","message":"A semantic error occurred.","innererror":{"code":"SEM0100","message":"'whre' operator: Failed to resolve table or column expression named 'whre'"}}}}"#;

/// `validate query --live` on [`sentinel_rules`], Log Analytics answering
/// each send of a query as `sends` says, in order: the rule (0 or 1), and
/// the status and body of its answer (the recorded rows for a 200). Every
/// request sent is the cassette's.
fn sentinel_answering(sends: &[(usize, u16, &str)]) -> Live {
    let full = cassette("sentinel/validate");
    let mut interactions = full.interactions[..1].to_vec();
    for &(rule, status, body) in sends {
        let mut send = full.interactions[1 + rule].clone();
        if status != 200 {
            send.response.status = status;
            send.response.body = opentide_cassette::cassette::Body::Text(body.to_owned());
        }
        interactions.push(send);
    }
    let answering = Cassette::new(&full.scenario, full.recorded_from, interactions);
    let mut registry = Registry::new();
    registry
        .register(Box::new(opentide_connectors::sentinel::Sentinel::new()))
        .unwrap();
    let ws = sentinel_rules();
    let (live, mismatches) = live_with(
        ws.path(),
        "sentinel",
        answering,
        "AZURE_CLIENT_SECRET",
        &registry,
    );
    assert_eq!(mismatches, Vec::new());
    live
}

/// The list at `key`.
fn list(live: &Live, key: &str) -> Vec<Json> {
    match value(live, key) {
        Json::Array(items) => items,
        other => panic!("{key} is not a list: {other:?}"),
    }
}

/// A query Log Analytics answers with a 503 and then a 200 is sent again
/// once, and passes (#3425).
#[test]
fn a_query_answered_503_then_200_passes_after_one_retry() {
    let live = sentinel_answering(&[(0, 503, UNAVAILABLE), (0, 200, ""), (1, 200, "")]);
    assert_eq!(&value(&live, "status"), &Json::str("passed"));
    assert_eq!(
        &value(&live, "message"),
        &Json::str("2 queries valid on 1 tenant")
    );
    assert_eq!(live.result.exit, ExitCode::Success);
    assert!(!has(&live, "unverified"));
    assert!(!has(&live, "error"));
}

/// A server error says nothing about the query: the check is unverified,
/// not rejected, and a run with no other failure exits 2 (#3425).
#[test]
fn a_server_error_on_every_send_leaves_the_queries_unverified() {
    let live = sentinel_answering(&[(0, 500, INTERNAL), (1, 500, INTERNAL)]);
    assert_eq!(&value(&live, "status"), &Json::str("failed"));
    assert_eq!(
        &value(&live, "message"),
        &Json::str("Queries unverified on sentinel · 2 checked on 1 tenant · 2 unverified")
    );
    assert_eq!(live.result.exit, ExitCode::Usage);
    assert_eq!(failure_code(&live), Some("query_unverified"));
    assert_eq!(
        &value(&live, "error"),
        &Json::str("Queries unverified on sentinel · 2 checked on 1 tenant · 2 unverified")
    );
    let unverified = list(&live, "unverified");
    assert_eq!(unverified.len(), 2);
    assert_eq!(
        unverified[0].get("code"),
        Some(&Json::str("query_unverified"))
    );
    assert_eq!(unverified[0].get("status"), Some(&Json::str("unverified")));
    assert_eq!(
        unverified[0].get("errors"),
        Some(&Json::Array(vec![Json::str(
            "Log Analytics answered HTTP 500 (InternalServerError) on lab: Unexpected Error"
        )]))
    );
    assert!(!has(&live, "rejected"));
    assert!(live.findings.is_empty());
    let Json::Str(advice) = value(&live, "advice") else {
        panic!("advice")
    };
    assert!(advice.contains("run the check again"), "{advice}");
    assert_eq!(
        live.step.as_ref().unwrap().status,
        opentide_cli::render::progress::StepStatus::Failed
    );
    let report = live.report(&Env::from_pairs(Vec::<(String, String)>::new()));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
}

/// A 400 about the query is still a rejection, exit 1.
#[test]
fn a_semantic_error_is_still_a_rejection() {
    let live = sentinel_answering(&[(0, 400, SEMANTIC), (1, 200, "")]);
    assert_eq!(live.result.exit, ExitCode::Failure);
    assert_eq!(failure_code(&live), Some("query_rejected"));
    let rejected = list(&live, "rejected");
    assert_eq!(rejected.len(), 1);
    assert_eq!(
        rejected[0].get("message"),
        Some(&Json::str(
            "Log Analytics refused the query with HTTP 400 (BadArgumentError) on lab: 'whre' \
             operator: Failed to resolve table or column expression named 'whre'"
        ))
    );
    assert!(!has(&live, "unverified"));
}

/// A run with a rejected query and an unverified one fails on the rejection:
/// exit 1, `query_rejected`, and the unverified check still listed.
#[test]
fn a_rejection_wins_over_an_unverified_query() {
    let live = sentinel_answering(&[(0, 400, SEMANTIC), (1, 500, INTERNAL)]);
    assert_eq!(live.result.exit, ExitCode::Failure);
    assert_eq!(failure_code(&live), Some("query_rejected"));
    assert_eq!(
        &value(&live, "message"),
        &Json::str("Queries rejected on sentinel · 2 checked on 1 tenant · 1 unverified")
    );
    assert_eq!(list(&live, "rejected").len(), 1);
    assert_eq!(list(&live, "unverified").len(), 1);
    assert_eq!(live.findings.len(), 1);
}

/// A platform whose checks answer in turn what the test scripted, without
/// a network: each outcome `validate query --live` handles.
struct Scripted {
    id: &'static str,
    outcomes: std::sync::Mutex<std::collections::VecDeque<Result<LiveCheck, ConnectorError>>>,
}

impl Scripted {
    fn registry(id: &'static str, outcomes: Vec<Result<LiveCheck, ConnectorError>>) -> Registry {
        let mut registry = Registry::new();
        registry
            .register(Box::new(Self {
                id,
                outcomes: std::sync::Mutex::new(outcomes.into()),
            }))
            .unwrap();
        registry
    }
}

impl LiveValidator for Scripted {
    fn validate<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        let next = self.outcomes.lock().unwrap().pop_front().unwrap();
        Box::pin(async move { next })
    }
}

impl Platform for Scripted {
    fn id(&self) -> &'static str {
        self.id
    }

    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self)
    }
}

/// A Splunk workspace of `count` rules, checked in turn.
fn splunk_rules(count: usize) -> tempfile::TempDir {
    let rules: Vec<(String, String)> = (1..=count)
        .map(|n| {
            (
                format!("rule-{n}.yaml"),
                rule(
                    &format!("Splunk rule {n}"),
                    &format!("00000000-0000-4000-8046-0000000002{n:02}"),
                    &format!("  splunk:\n    status: STAGING\n    query: index=main n={n}\n"),
                ),
            )
        })
        .collect();
    let named: Vec<(&str, String)> = rules
        .iter()
        .map(|(file, text)| (file.as_str(), text.clone()))
        .collect();
    workspace(
        "splunk",
        "url = \"splunk.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n",
        &named,
    )
}

/// Installs, once per process, a global subscriber that records nothing.
///
/// `tracing` caches in each callsite whether any subscriber wants it, and
/// every test of this file runs in one process. Without a subscriber a
/// callsite hit first by a test that logs to none (or racing the scoped
/// subscriber of the test that captures its events) can cache "never", and
/// the capturing test then misses that event. With a global subscriber that
/// is interested in everything (it only discards), no callsite is ever
/// cached as "never", so each test's scoped subscriber sees its own events
/// whatever the other threads do.
fn keep_callsites_enabled() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let sink: Sink = std::sync::Arc::new(std::sync::Mutex::new(std::io::sink()));
        let layer = LogLayer::new(
            Config {
                debug: false,
                quiet: true,
                json_lines: true,
                colour: opentide_cli::render::text::Colour::None,
            },
            sink,
            Redactor::new(Vec::new(), Vec::new()),
            String::new,
        );
        // An `Err` means another global subscriber is already installed,
        // which keeps the callsites enabled just the same.
        tracing::subscriber::set_global_default(subscriber(layer)).ok();
    });
}

/// Runs the scripted checks on `ws`'s Splunk rules.
fn scripted(ws: &Path, outcomes: Vec<Result<LiveCheck, ConnectorError>>) -> Live {
    keep_callsites_enabled();
    let registry = Scripted::registry("splunk", outcomes);
    let env = Env::from_pairs([("SPLUNK_TOKEN", SECRET)]);
    let args = Args {
        platform: Some("splunk".to_owned()),
        live: true,
        check_timeout: Some("5".to_owned()),
        ..Args::default()
    };
    let never = || false;
    run(
        &args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &registry,
            debug: false,
        },
    )
}

fn refused(message: &str, detail: Option<&str>) -> ConnectorError {
    ConnectorError::refused("splunk", "lab", None, message, detail.map(str::to_owned))
}

fn read_timeout() -> ConnectorError {
    ConnectorError::Timeout {
        platform: "splunk".into(),
        tenant: "lab".into(),
        address: "https://splunk.invalid:8089".into(),
        seconds: 5,
    }
}

#[test]
fn each_outcome_of_a_check_is_the_recorded_one() {
    let ws = splunk_rules(5);
    let accepted = LiveCheck {
        warnings: vec!["the parser timed out".into()],
        ..LiveCheck::default()
    };
    let live = scripted(
        ws.path(),
        vec![
            Err(read_timeout()),
            Err(ConnectorError::Gateway {
                platform: "splunk".into(),
                tenant: "lab".into(),
                message: "the gateway answered 504".into(),
                status: 504,
            }),
            Err(ConnectorError::QueryTimedOut {
                platform: "splunk".into(),
                tenant: "lab".into(),
                message: "the search outlived 5s".into(),
                detail: Some("raise --timeout".into()),
                timeout: std::time::Duration::from_secs(5),
            }),
            Err(refused("Splunk refused the query on lab", Some("bad"))),
            Ok(accepted),
        ],
    );
    assert_eq!(&value(&live, "status"), &Json::str("failed"));
    assert_eq!(
        &value(&live, "message"),
        &Json::str(
            "Queries rejected on splunk · 5 checked on 1 tenant · 3 with no answer within 5s"
        )
    );
    assert_eq!(&value(&live, "check_timeout"), &Json::Float(5.0));
    let Json::Array(timed_out) = &value(&live, "timed_out") else {
        panic!("timed_out is a list")
    };
    assert_eq!(timed_out.len(), 3);
    let first = &timed_out[0];
    assert_eq!(first.get("code"), Some(&Json::str("query_check_timeout")));
    assert_eq!(
        first.get("errors"),
        Some(&Json::Array(vec![Json::str(
            "no answer within the 5s check timeout (no complete answer from \
             https://splunk.invalid:8089 within 5s). Raise it with --check-timeout or \
             OPENTIDE_QUERY_CHECK_TIMEOUT, or make the query cheaper"
        )]))
    );
    assert_eq!(
        &value(&live, "warnings"),
        &Json::Array(vec![Json::str(
            "Query validation reported warnings for splunk"
        )])
    );
    // A refusal fails the run too, so the timeouts are not its only failures:
    // `query_check_timeout` does not name it. It was `command_failed`; the run
    // now says a tenant rejected a query (a departure from opentide 0.23.0).
    assert_eq!(failure_code(&live), Some("query_rejected"));
    // A run that rejected a query has no tick (#1658, E8).
    assert_eq!(
        live.step.as_ref().unwrap().status,
        opentide_cli::render::progress::StepStatus::Failed
    );
    let report = live.report(&Env::from_pairs([("OPENTIDE_PROGRESS", "json")]));
    assert_eq!(
        report.stderr_first,
        "{\"event\":\"progress\",\"step\":\"Stand-in queries\",\"done\":1,\"total\":1}\n"
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
}

/// A buffer the test's log layer writes to.
#[derive(Clone, Default)]
struct Captured(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);

impl std::io::Write for Captured {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Each check's log events name the rule with `rule_name` (it was
/// `mdr_name`, a name from the product opentide grew out of).
#[test]
fn the_check_events_name_the_rule_with_rule_name() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;

    keep_callsites_enabled();
    let ws = splunk_rules(1);
    let buffer = Captured::default();
    let sink: Sink = std::sync::Arc::new(std::sync::Mutex::new(buffer.clone()));
    let layer = LogLayer::new(
        Config {
            debug: true,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    tracing::subscriber::with_default(subscriber(layer), || {
        scripted(ws.path(), vec![Ok(LiveCheck::default())]);
    });
    let text = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
    let events: Vec<serde_json::Value> = text
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    for event in ["validating_query", "valid_query"] {
        let line = events
            .iter()
            .find(|line| line["event"] == event)
            .unwrap_or_else(|| panic!("no {event} in {text}"));
        assert_eq!(line["rule_name"], "Splunk rule 1", "{line}");
    }
    assert!(!text.contains("mdr_name"), "{text}");
}

#[test]
fn checks_that_only_timed_out_name_their_code() {
    let ws = splunk_rules(2);
    let live = scripted(
        ws.path(),
        vec![Err(read_timeout()), Ok(LiveCheck::default())],
    );
    assert_eq!(failure_code(&live), Some("query_check_timeout"));
}

fn inconclusive(status: u16) -> ConnectorError {
    ConnectorError::inconclusive(
        "splunk",
        "lab",
        status,
        format!("Splunk's parser answered HTTP {status} on lab"),
        None,
    )
}

/// A run whose failures are timeouts and unverified checks fails on the
/// timeouts (exit 1, `query_check_timeout`); an inconclusive answer is an
/// answer, so it ends a streak of timeouts (#3425).
#[test]
fn timeouts_and_unverified_checks_fail_on_the_timeouts() {
    let ws = splunk_rules(4);
    let live = scripted(
        ws.path(),
        vec![
            Err(read_timeout()),
            Err(read_timeout()),
            Err(inconclusive(429)),
            Err(read_timeout()),
        ],
    );
    assert_eq!(failure_code(&live), Some("query_check_timeout"));
    assert_eq!(live.result.exit, ExitCode::Failure);
    assert_eq!(
        &value(&live, "message"),
        &Json::str(
            "Queries rejected on splunk · 4 checked on 1 tenant · 3 with no answer within 5s · 1 \
             unverified"
        )
    );
    let Json::Array(timed_out) = &value(&live, "timed_out") else {
        panic!("timed_out is a list")
    };
    assert_eq!(timed_out.len(), 3);
    let Json::Array(unverified) = &value(&live, "unverified") else {
        panic!("unverified is a list")
    };
    assert_eq!(
        unverified[0].get("errors"),
        Some(&Json::Array(vec![Json::str(
            "Splunk's parser answered HTTP 429 on lab"
        )]))
    );
    // The timeouts' advice, not the unverified checks'.
    let Json::Str(advice) = value(&live, "advice") else {
        panic!("advice")
    };
    assert!(advice.starts_with("raise the check timeout"), "{advice}");
}

/// A tenant that refuses the check after an unverified query keeps it
/// listed, and the queries it rejected count only the rejections.
#[test]
fn a_refused_tenant_keeps_the_unverified_checks_before_it() {
    let ws = splunk_rules(3);
    let live = scripted(
        ws.path(),
        vec![
            Err(inconclusive(503)),
            Err(refused("Unknown search command 'bad'.", None)),
            Err(ConnectorError::authentication(
                "splunk",
                "lab",
                None,
                "Cannot authenticate with the tenant configuration",
            )),
        ],
    );
    assert_eq!(failure_code(&live), Some("authentication_failed"));
    assert_eq!(&value(&live, "queries_validated"), &Json::Int(2));
    assert_eq!(&value(&live, "queries_rejected"), &Json::Int(1));
    let Json::Array(unverified) = &value(&live, "unverified") else {
        panic!("unverified is a list")
    };
    assert_eq!(unverified.len(), 1);
    assert!(!has(&live, "timed_out"));
}

#[test]
fn three_timeouts_in_a_row_report_the_tenant_unreachable() {
    let ws = splunk_rules(4);
    let live = scripted(
        ws.path(),
        vec![
            Err(read_timeout()),
            Err(read_timeout()),
            Err(read_timeout()),
        ],
    );
    assert_eq!(&value(&live, "host"), &Json::str("splunk.invalid:8089"));
    let Json::Str(message) = &value(&live, "message") else {
        panic!("a message")
    };
    assert!(
        message.starts_with(
            "Cannot reach splunk tenant 'lab' at splunk.invalid:8089: 3 queries in a row got no \
             answer within the 5s check timeout"
        ),
        "{message}"
    );
    let Json::Str(advice) = &value(&live, "advice") else {
        panic!("advice")
    };
    assert!(
        advice.starts_with("if the tenant is up and only slow"),
        "{advice}"
    );
    assert_eq!(
        live.step.unwrap().status,
        opentide_cli::render::progress::StepStatus::Failed
    );
}

#[test]
fn a_tenant_that_only_timed_out_never_answered() {
    let ws = splunk_rules(1);
    let live = scripted(ws.path(), vec![Err(read_timeout())]);
    let Json::Str(message) = &value(&live, "message") else {
        panic!("a message")
    };
    assert!(
        message.contains("it answered no request: 1 timed out after 5s"),
        "{message}"
    );
}

#[test]
fn a_refused_credential_or_an_unreachable_tenant_stops_the_check() {
    let ws = splunk_rules(2);
    let live = scripted(
        ws.path(),
        vec![Err(ConnectorError::authentication(
            "splunk",
            "lab",
            None,
            "Cannot authenticate with the tenant configuration",
        ))],
    );
    // The tenant refused the credential: a tenant's failure, with its host
    // and what to check, and no query counted as checked (#1658, E8).
    assert_eq!(
        &value(&live, "message"),
        &Json::str(
            "splunk tenant 'lab' refused the check: Cannot authenticate with the tenant \
             configuration"
        )
    );
    assert_eq!(&value(&live, "tenant"), &Json::str("lab"));
    assert_eq!(&value(&live, "host"), &Json::str("splunk.invalid:8089"));
    let Json::Str(advice) = &value(&live, "advice") else {
        panic!("advice")
    };
    assert!(
        advice.starts_with(
            "check the credentials of the 'lab' tenant in \
             .opentide/configurations/platforms/splunk.toml"
        ),
        "{advice}"
    );
    assert!(!has(&live, "queries_validated"));
    assert_eq!(live.result.exit, ExitCode::Failure);
    assert_eq!(
        live.step.as_ref().unwrap().status,
        opentide_cli::render::progress::StepStatus::Failed
    );
    let live = scripted(
        ws.path(),
        vec![Err(ConnectorError::Unreachable {
            platform: "splunk".into(),
            tenant: "lab".into(),
            address: "https://splunk.invalid:8089".into(),
            reason: "connection refused".into(),
        })],
    );
    assert_eq!(
        &value(&live, "message"),
        &Json::str(
            "Cannot reach splunk tenant 'lab' at https://splunk.invalid:8089: connection refused"
        )
    );
    assert_eq!(
        &value(&live, "host"),
        &Json::str("https://splunk.invalid:8089")
    );
    assert_eq!(&value(&live, "tenant"), &Json::str("lab"));
}

/// A tenant that stops the check after a query it refused as invalid does
/// not hide that query: it is in `rejected`, with its rule's file and line,
/// and a finding for the CI annotations.
#[test]
fn a_tenant_that_stops_the_check_keeps_the_query_it_rejected() {
    let ws = splunk_rules(2);
    let live = scripted(
        ws.path(),
        vec![
            Err(refused("Unknown search command 'bad'.", None)),
            Err(ConnectorError::Unreachable {
                platform: "splunk".into(),
                tenant: "lab".into(),
                address: "https://splunk.invalid:8089".into(),
                reason: "connection refused".into(),
            }),
        ],
    );
    assert_eq!(failure_code(&live), Some("tenant_unreachable"));
    let Json::Array(rejected) = &value(&live, "rejected") else {
        panic!("rejected is a list")
    };
    assert_eq!(rejected.len(), 1);
    assert!(rejected[0].get("file").and_then(Json::as_str).is_some());
    assert!(rejected[0].get("line").and_then(Json::as_u64).is_some());
    assert_eq!(live.findings.len(), 1);
    assert_eq!(live.findings[0].code, "query_rejected");
}

#[test]
fn usage_errors_and_skips_answer_before_any_check() {
    let ws = splunk_rules(1);
    let never = || false;
    let registry = Registry::new();
    let env = Env::from_pairs([("DEPLOYMENT_PLAN", "STAGING")]);
    let cx = |env: &'static Env| Context {
        repo: Some(ws.path().to_str().unwrap()),
        env,
        cwd: ws.path(),
        proxy: None,
        interrupted: &never,
        now: now(),
        registry: &registry,
        debug: false,
    };
    let env: &'static Env = Box::leak(Box::new(env));
    let plain: &'static Env = Box::leak(Box::new(Env::from_pairs::<&str, &str>([])));
    let args = |platform: Option<&str>, strategies: &[&str]| Args {
        platform: platform.map(str::to_owned),
        live: true,
        strategies: strategies.iter().map(|s| (*s).to_owned()).collect(),
        ..Args::default()
    };
    let removed = run(&args(Some("splunk"), &[]), &cx(env));
    assert_eq!(removed.result.exit, ExitCode::Usage);
    let missing = run(&args(None, &[]), &cx(plain));
    assert_eq!(
        missing.result.failure.argument.as_deref(),
        Some("--platform")
    );
    let typo = run(&args(Some("splunk"), &["STAGING"]), &cx(plain));
    assert_eq!(failure_code(&typo), Some("usage_invalid_choice"));
    let disabled = run(&args(Some("elastic"), &[]), &cx(plain));
    assert_eq!(&value(&disabled, "platform_enabled"), &Json::Bool(false));
    let none = run(&args(Some("splunk"), &["RELEASE"]), &cx(plain));
    assert_eq!(&value(&none, "status"), &Json::str("skipped"));
    assert_eq!(
        &value(&none, "message"),
        &Json::str("No rule for this platform has a status that maps to the run's strategies")
    );
    // A RELEASE rule reaches no tenant: the lab tenant takes PREVIEW only.
    std::fs::write(
        ws.path().join("objects/rules/rule-1.yaml"),
        rule(
            "Splunk production rule",
            "00000000-0000-4000-8046-000000000201",
            "  splunk:\n    status: PRODUCTION\n    query: index=main\n",
        ),
    )
    .unwrap();
    let unreached = run(&args(Some("splunk"), &["RELEASE"]), &cx(plain));
    assert_eq!(unreached.result.exit, ExitCode::Usage);
    assert_eq!(failure_code(&unreached), Some("no_tenant_reached"));
    // With --wide the rule goes to the lab tenant under PREVIEW, a strategy
    // the run left out: a skip, not a failure.
    let elsewhere = run(
        &Args {
            wide: true,
            ..args(Some("splunk"), &["RELEASE"])
        },
        &cx(plain),
    );
    assert_eq!(&value(&elsewhere, "status"), &Json::str("skipped"));
    assert_eq!(
        &value(&elsewhere, "message"),
        &Json::str(
            "None of the 1 splunk rule(s) goes to a tenant accepting RELEASE; they are checked \
             by a run with the strategy that deploys them, or without --strategy"
        )
    );
    assert_eq!(
        elsewhere.result.exit,
        ExitCode::Success,
        "{:?}",
        elsewhere.result
    );
    assert_eq!(failure_code(&elsewhere), None);
}

/// A tenant that refuses the credential stops only its own rules: the next
/// tenant is checked, its results kept and counted (#1658, E8).
#[test]
fn a_refused_tenant_does_not_drop_the_next_tenants_checks() {
    let ws = splunk_rules(2);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        format!(
            "{text}\n[[tenants]]\nname = \"lab2\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nurl = \
             \"splunk2.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n"
        ),
    )
    .unwrap();
    let rejection = LiveCheck {
        errors: vec!["Unknown search command 'stat'".into()],
        ..LiveCheck::default()
    };
    let live = scripted(
        ws.path(),
        vec![
            Err(ConnectorError::authentication(
                "splunk",
                "lab",
                None,
                "Splunk refused the credential (HTTP 401)",
            )),
            Ok(rejection),
            Ok(LiveCheck::default()),
        ],
    );
    assert_eq!(&value(&live, "tenant"), &Json::str("lab"));
    assert_eq!(
        &value(&live, "message"),
        &Json::str(
            "splunk tenant 'lab' refused the check: Splunk refused the credential (HTTP 401)"
        )
    );
    // lab2's two queries were checked, one rejected.
    assert_eq!(&value(&live, "queries_validated"), &Json::Int(2));
    assert_eq!(&value(&live, "queries_rejected"), &Json::Int(1));
    assert_eq!(live.result.exit, ExitCode::Failure);
}

/// An Elastic tenant that refuses the API key fails the tenant: no query
/// counts as rejected, and the result names the tenant, its host and what to
/// check (#1658, E8).
#[test]
fn an_elastic_tenant_that_refuses_the_key_fails_the_tenant() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string(
                r#"{"error":{"type":"security_exception","reason":"unable to authenticate"}}"#,
            ))
            .mount(&server),
    );
    let uri = server.uri();
    let rules: Vec<(&str, String)> = (1..=2)
        .map(|n| {
            (
                if n == 1 { "rule-1.yaml" } else { "rule-2.yaml" },
                rule(
                    &format!("Elastic rule {n}"),
                    &format!("00000000-0000-4000-8046-0000000003{n:02}"),
                    "  elastic:\n    status: STAGING\n    type: query\n    language: kuery\n    \
                     query: 'process.name: cmd.exe'\n    index: [logs-*]\n",
                ),
            )
        })
        .collect();
    let ws = workspace(
        "elastic",
        &format!(
            "url = \"{uri}\"\nelasticsearch_url = \"{uri}\"\napi_key = \"$ELASTIC_API_KEY\"\n\
             ssl = false\n"
        ),
        &rules,
    );
    let env = Env::from_pairs([("ELASTIC_API_KEY", SECRET), ("NO_PROXY", "*")]);
    let args = Args {
        platform: Some("elastic".to_owned()),
        live: true,
        ..Args::default()
    };
    let never = || false;
    let live = run(
        &args,
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &opentide_connectors::builtin(),
            debug: false,
        },
    );
    assert_eq!(
        &value(&live, "status"),
        &Json::str("failed"),
        "{:?}",
        live.result
    );
    assert_eq!(&value(&live, "tenant"), &Json::str("lab"));
    assert_eq!(&value(&live, "host"), &Json::str(uri.as_str()));
    let Json::Str(message) = &value(&live, "message") else {
        panic!("a message")
    };
    assert!(
        message.starts_with("elastic tenant 'lab' refused the check: "),
        "{message}"
    );
    assert!(!message.contains("Queries rejected"), "{message}");
    assert!(!has(&live, "queries_validated"));
    assert_eq!(
        live.step.as_ref().unwrap().status,
        opentide_cli::render::progress::StepStatus::Failed
    );
}

/// Graylog's stream aliases reach the check (smoke E3/D3, #1654): the
/// tenant's `streams` and a rule's own `streams` are resolved through the
/// tenant's `[tenants.setup.stream_ids]` table, as deploy resolves them,
/// rather than refused as `graylog_alias_unknown`.
#[test]
fn graylog_checks_resolve_stream_aliases_through_the_tenants_table() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/search/validate"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"status": "OK"})),
            )
            .mount(&server),
    );
    let block = |streams: &str| {
        format!(
            "  graylog:\n    schema: platform::graylog::1.0\n    status: STAGING\n    query: \
             'EventID:1'\n{streams}"
        )
    };
    let ws = workspace(
        "graylog",
        &format!(
            "url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = [\"endpoint\"]\n\
             [tenants.setup.stream_ids]\nendpoint = \"65f0c0ffee0123456789abcd\"\nsysmon = \
             \"65f0c0ffee0123456789abce\"\n",
            server.uri()
        ),
        &[
            (
                "a-tenant-streams.yaml",
                rule(
                    "Tenant streams",
                    "00000000-0000-4000-8046-000000000301",
                    &block(""),
                ),
            ),
            (
                "b-own-streams.yaml",
                rule(
                    "Own streams",
                    "00000000-0000-4000-8046-000000000302",
                    &block("    streams: sysmon\n"),
                ),
            ),
        ],
    );
    let env = Env::from_pairs([("GRAYLOG_TOKEN".to_owned(), "token".to_owned())]);
    let args = Args {
        platform: Some("graylog".to_owned()),
        live: true,
        ..Args::default()
    };
    let never = || false;
    let mut registry = Registry::new();
    registry
        .register(Box::new(opentide_connectors::graylog::Graylog::new()))
        .unwrap();
    let live = run(
        &args,
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &registry,
            debug: false,
        },
    );
    assert_eq!(
        &value(&live, "status"),
        &Json::str("passed"),
        "{:?}",
        live.result
    );
    let streams: Vec<serde_json::Value> = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| {
            serde_json::from_slice::<serde_json::Value>(&request.body).unwrap()["streams"].clone()
        })
        .collect();
    assert_eq!(
        streams,
        [
            serde_json::json!(["65f0c0ffee0123456789abcd"]),
            serde_json::json!(["65f0c0ffee0123456789abce"]),
        ]
    );
}

/// A tenant refused before another one stops the check is never hidden by
/// that later failure: the result names it beside the unreachable tenant
/// (#1658, E8).
#[test]
fn a_refused_tenant_is_named_when_the_next_one_is_unreachable() {
    let ws = splunk_rules(1);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        format!(
            "{text}\n[[tenants]]\nname = \"lab2\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nurl = \
             \"splunk2.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n"
        ),
    )
    .unwrap();
    let live = scripted(
        ws.path(),
        vec![
            Err(ConnectorError::authentication(
                "splunk",
                "lab",
                None,
                "Splunk refused the credential (HTTP 401)",
            )),
            Err(ConnectorError::Unreachable {
                platform: "splunk".into(),
                tenant: "lab2".into(),
                address: "https://splunk2.invalid:8089".into(),
                reason: "connection refused".into(),
            }),
        ],
    );
    assert_eq!(&value(&live, "tenant"), &Json::str("lab2"));
    assert_eq!(
        &value(&live, "refused_tenants"),
        &Json::Array(vec![Json::str("lab")])
    );
    assert_eq!(live.result.exit, ExitCode::Failure);
}

/// An Elastic tenant whose first rule timed out and whose second the key
/// is refused on: an answer came, so the tenant refused the check; it is
/// not reported unreachable (#1658, E8).
#[test]
fn an_elastic_refusal_after_a_timeout_is_a_refusal() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(async {
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_delay(std::time::Duration::from_secs(4)),
            )
            .up_to_n_times(1)
            .with_priority(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string(
                r#"{"error":{"type":"security_exception","reason":"unable to authenticate"}}"#,
            ))
            .with_priority(2)
            .mount(&server)
            .await;
    });
    let uri = server.uri();
    let rules: Vec<(&str, String)> = (1..=2)
        .map(|n| {
            (
                if n == 1 { "rule-1.yaml" } else { "rule-2.yaml" },
                rule(
                    &format!("Elastic rule {n}"),
                    &format!("00000000-0000-4000-8046-0000000005{n:02}"),
                    "  elastic:\n    status: STAGING\n    type: query\n    language: kuery\n    \
                     query: 'process.name: cmd.exe'\n    index: [logs-*]\n",
                ),
            )
        })
        .collect();
    let ws = workspace(
        "elastic",
        &format!(
            "url = \"{uri}\"\nelasticsearch_url = \"{uri}\"\napi_key = \"$ELASTIC_API_KEY\"\n\
             ssl = false\n"
        ),
        &rules,
    );
    let env = Env::from_pairs([("ELASTIC_API_KEY", SECRET), ("NO_PROXY", "*")]);
    let args = Args {
        platform: Some("elastic".to_owned()),
        live: true,
        check_timeout: Some("1".to_owned()),
        ..Args::default()
    };
    let never = || false;
    let live = run(
        &args,
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &opentide_connectors::builtin(),
            debug: false,
        },
    );
    let Json::Str(message) = &value(&live, "message") else {
        panic!("a message: {:?}", live.result)
    };
    assert!(
        message.starts_with("elastic tenant 'lab' refused the check: "),
        "{message}"
    );
    // The timed-out check is kept beside the refusal.
    let Json::Array(timed_out) = &value(&live, "timed_out") else {
        panic!("timed_out")
    };
    assert_eq!(timed_out.len(), 1);
}

/// `validate query --live --platform splunk --json` on the golden
/// `live-tenants` workspace, the recorded Splunk tenant answering its first
/// parser check 401: the tenant's failure, end to end through the recorded
/// requests (#1658, E8).
#[test]
fn a_splunk_tenant_refusing_the_token_is_the_tenants_failure_end_to_end() {
    use opentide_cassette::cassette::Body;
    let text =
        std::fs::read_to_string(repo().join("tests/cassettes/golden/validate-live-splunk.json"))
            .unwrap();
    let recorded = Cassette::parse(&text).unwrap();
    let mut interactions = recorded.interactions[..=2].to_vec();
    let answer = &mut interactions[2].response;
    answer.status = 401;
    answer.headers = vec![("content-type".into(), "application/json".into())];
    answer.body = Body::Text(
        r#"{"messages":[{"type":"WARN","text":"call not properly authenticated"}]}"#.into(),
    );
    let cassette = Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    );
    let proxy = Proxy::start(
        Mode::Replay { cassette },
        Redaction::new([SECRET.to_owned()]),
    )
    .unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let ws = scratch.path().join("ws");
    copy_tree(&repo().join("tests/golden/fixtures/live-tenants"), &ws);
    let mut ca = tempfile::NamedTempFile::new().unwrap();
    ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
    let env = Env::from_pairs(
        proxy
            .client_env(ca.path().to_str().unwrap())
            .into_iter()
            .chain([("SPLUNK_TOKEN".to_owned(), SECRET.to_owned())]),
    );
    let args = Args {
        platform: Some("splunk".to_owned()),
        live: true,
        ..Args::default()
    };
    let never = || false;
    let live = run(
        &args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: &ws,
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &opentide_connectors::builtin(),
            debug: false,
        },
    );
    assert_eq!(proxy.verify(), Vec::new());
    let report = live.result.clone().report("validate query");
    let failure = report.outcome.failure.as_ref().unwrap();
    assert_eq!(failure.code, "authentication_failed");
    let Json::Object(document) = report.outcome.document(0) else {
        panic!("the document is an object")
    };
    let keys: Vec<&str> = document.keys().map(String::as_str).collect();
    assert_eq!(
        keys,
        [
            "platform",
            "mode",
            "supported",
            "tenant",
            "host",
            "advice",
            "ok",
            "status",
            "message",
            "error",
            "schema_version",
            "command",
            "duration_ms",
            "exit_code",
            "summary",
            "next_actions",
            "failure"
        ]
    );
    assert_eq!(
        &value(&live, "message"),
        &Json::str(
            "splunk tenant 'lab' refused the check: Splunk refused the credential (HTTP \
             401): call not properly authenticated"
        )
    );
}

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// On a push the production deploy will promote, `--changed` checks the
/// changed STAGING rule as the deploy sends it: promoted, on the tenant that
/// takes RELEASE (#1653, smoke E15). It used to check it on PREVIEW tenants
/// only, and with only a RELEASE tenant it reached none (exit 2).
#[test]
fn a_push_checks_the_rules_it_will_promote_on_their_release_tenants() {
    let ws = splunk_rules(1);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        text.replace("strategies = [\"PREVIEW\"]", "strategies = [\"RELEASE\"]"),
    )
    .unwrap();
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "base"]);
    let path = ws.path().join("objects/rules/rule-1.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::write(&path, text.replace("n=1", "n=2")).unwrap();
    git(ws.path(), &["commit", "-q", "-a", "-m", "push"]);
    let before = std::fs::read(&path).unwrap();
    let registry = Scripted::registry(
        "splunk",
        vec![Ok(LiveCheck {
            result: None,
            errors: Vec::new(),
            warnings: Vec::new(),
        })],
    );
    let workspace = ws.path().display().to_string();
    let env = Env::from_pairs([
        ("SPLUNK_TOKEN", SECRET),
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "push"),
        ("GITHUB_REF", "refs/heads/main"),
        ("OPENTIDE_DEFAULT_BRANCH", "main"),
        ("GITHUB_SHA", "HEAD"),
        ("GITHUB_WORKSPACE", workspace.as_str()),
    ]);
    let args = Args {
        platform: Some("splunk".to_owned()),
        live: true,
        changed: true,
        check_timeout: Some("5".to_owned()),
        ..Args::default()
    };
    let never = || false;
    let live = run(
        &args,
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &registry,
            debug: false,
        },
    );
    assert_eq!(
        &value(&live, "status"),
        &Json::str("passed"),
        "{:?}",
        live.result
    );
    assert_eq!(
        &value(&live, "queries_per_tenant"),
        &Json::object([("lab", Json::Int(1))])
    );
    assert_eq!(
        std::fs::read(&path).unwrap(),
        before,
        "a check writes nothing"
    );
}

/// A Splunk live validator that keeps the search of each check it gets.
struct Searches(std::sync::Mutex<Vec<String>>);

impl LiveValidator for Searches {
    fn validate<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        self.0.lock().unwrap().push(request.text.clone());
        Box::pin(async {
            Ok(LiveCheck {
                result: None,
                errors: Vec::new(),
                warnings: Vec::new(),
            })
        })
    }
}

/// Registers a [`Searches`] as `splunk`.
struct SearchesPlatform(&'static Searches);

impl Platform for SearchesPlatform {
    fn id(&self) -> &'static str {
        "splunk"
    }

    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self.0)
    }
}

/// `validate query --live` checks the Splunk search as deploy writes it:
/// the block's `query`, trimmed, with nothing appended (#1657).
#[test]
fn a_splunk_check_sends_the_query_as_written() {
    let ws = splunk_rules(1);
    let searches: &'static Searches =
        Box::leak(Box::new(Searches(std::sync::Mutex::new(Vec::new()))));
    let mut registry = Registry::new();
    registry
        .register(Box::new(SearchesPlatform(searches)))
        .unwrap();
    let env = Env::from_pairs([("SPLUNK_TOKEN", SECRET)]);
    let args = Args {
        platform: Some("splunk".to_owned()),
        live: true,
        check_timeout: Some("5".to_owned()),
        ..Args::default()
    };
    let never = || false;
    let live = run(
        &args,
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &registry,
            debug: false,
        },
    );
    assert_eq!(&value(&live, "status"), &Json::str("passed"));
    let searches = searches.0.lock().unwrap();
    assert_eq!(searches[..], ["index=main n=1"], "{searches:?}");
}

/// A Splunk stand-in whose tenants answer after a delay of their own
/// (`lab` the slowest), counting the searches in flight: in all, and on
/// each tenant. `lab2` rejects its first rule's query; `unreachable` names
/// a tenant whose searches cannot connect; `stalled` one whose searches
/// all time out at once, as a TLS handshake that never completes.
struct Paced {
    delayed: bool,
    unreachable: Option<&'static str>,
    stalled: Option<&'static str>,
    flight: std::sync::Mutex<Flight>,
}

/// The searches in flight, now and at most: in all, and by tenant.
#[derive(Default)]
struct Flight {
    now: usize,
    most: usize,
    tenants: std::collections::HashMap<String, (usize, usize)>,
    /// The searches each tenant was asked, by tenant.
    asked: std::collections::HashMap<String, usize>,
}

impl Paced {
    fn leaked(delayed: bool, unreachable: Option<&'static str>) -> &'static Paced {
        Box::leak(Box::new(Paced {
            delayed,
            unreachable,
            stalled: None,
            flight: std::sync::Mutex::new(Flight::default()),
        }))
    }

    /// A [`Paced`], delayed, whose tenant `tenant` stalls.
    fn stalling(tenant: &'static str) -> &'static Paced {
        Box::leak(Box::new(Paced {
            delayed: true,
            unreachable: None,
            stalled: Some(tenant),
            flight: std::sync::Mutex::new(Flight::default()),
        }))
    }

    /// The searches *tenant* was asked.
    fn asked(&self, tenant: &str) -> usize {
        let flight = self.flight.lock().unwrap();
        flight.asked.get(tenant).copied().unwrap_or(0)
    }

    /// The most searches in flight at once: in all, and on one tenant.
    fn most(&self) -> (usize, usize) {
        let flight = self.flight.lock().unwrap();
        let per_tenant = flight.tenants.values().map(|(_, most)| *most).max();
        (flight.most, per_tenant.unwrap_or(0))
    }
}

impl LiveValidator for Paced {
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        let tenant = cx.tenant.label.tenant.clone();
        Box::pin(async move {
            {
                let mut flight = self.flight.lock().unwrap();
                flight.now += 1;
                flight.most = flight.most.max(flight.now);
                let mine = flight.tenants.entry(tenant.clone()).or_default();
                mine.0 += 1;
                mine.1 = mine.1.max(mine.0);
                *flight.asked.entry(tenant.clone()).or_default() += 1;
            }
            if self.stalled == Some(tenant.as_str()) {
                let mut flight = self.flight.lock().unwrap();
                flight.now -= 1;
                if let Some(mine) = flight.tenants.get_mut(&tenant) {
                    mine.0 -= 1;
                }
                return Err(ConnectorError::Timeout {
                    platform: "splunk".into(),
                    tenant: tenant.clone(),
                    address: format!("https://{tenant}.invalid:8089"),
                    seconds: 5,
                });
            }
            if self.delayed {
                let millis = if tenant == "lab" { 150 } else { 40 };
                tokio::time::sleep(std::time::Duration::from_millis(millis)).await;
            }
            {
                let mut flight = self.flight.lock().unwrap();
                flight.now -= 1;
                if let Some(mine) = flight.tenants.get_mut(&tenant) {
                    mine.0 -= 1;
                }
            }
            if self.unreachable == Some(tenant.as_str()) {
                return Err(ConnectorError::Unreachable {
                    platform: "splunk".into(),
                    tenant: tenant.clone(),
                    address: format!("https://{tenant}.invalid:8089"),
                    reason: "connection refused".into(),
                });
            }
            let errors = if tenant == "lab2" && request.text.ends_with("n=1") {
                vec!["Unknown search command 'stat' 😀".to_owned()]
            } else {
                Vec::new()
            };
            Ok(LiveCheck {
                errors,
                ..LiveCheck::default()
            })
        })
    }
}

/// Registers a [`Paced`] as `splunk`.
struct PacedPlatform(&'static Paced);

impl Platform for PacedPlatform {
    fn id(&self) -> &'static str {
        "splunk"
    }

    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self.0)
    }
}

/// `validate query --live` of `rules` Splunk rules on the tenants `lab`,
/// `lab2` and `lab3`, checked by `validator`; the result, and the time the
/// run took.
fn paced(rules: usize, validator: &'static Paced) -> (Live, std::time::Duration) {
    paced_on(rules, &["lab2", "lab3"], validator)
}

/// [`paced`] on `lab` and the tenants `more`, in that order.
fn paced_on(rules: usize, more: &[&str], validator: &'static Paced) -> (Live, std::time::Duration) {
    keep_callsites_enabled();
    let ws = splunk_rules(rules);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    for tenant in more {
        text.push_str(&format!(
            "\n[[tenants]]\nname = \"{tenant}\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nurl \
             = \"{tenant}.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n"
        ));
    }
    std::fs::write(&config, text).unwrap();
    let mut registry = Registry::new();
    registry
        .register(Box::new(PacedPlatform(validator)))
        .unwrap();
    let env = Env::from_pairs([("SPLUNK_TOKEN", SECRET)]);
    let args = Args {
        platform: Some("splunk".to_owned()),
        live: true,
        check_timeout: Some("5".to_owned()),
        ..Args::default()
    };
    let never = || false;
    let started = std::time::Instant::now();
    let live = run(
        &args,
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &registry,
            debug: false,
        },
    );
    (live, started.elapsed())
}

/// The tenants of a platform are checked at once, each tenant's queries
/// one after another (its streak of timeouts counts them in order), and the
/// result is the one a serial run gives, whichever tenant answers first
/// (#1941).
#[test]
fn tenants_are_checked_at_once_and_reported_in_order() {
    let instant = Paced::leaked(false, None);
    let (serial, _) = paced(3, instant);
    assert_eq!(
        instant.most(),
        (1, 1),
        "answers that never wait come one by one"
    );
    let delayed = Paced::leaked(true, None);
    let (concurrent, took) = paced(3, delayed);
    // The wall time, which a serial run spends on every query in turn.
    eprintln!("3 tenants x 3 queries, lab 150 ms a query, the others 40 ms: {took:?}");
    let (most, per_tenant) = delayed.most();
    assert!(most >= 2, "the tenants were checked one after another");
    assert_eq!(per_tenant, 1, "a tenant's queries overlapped");
    assert_eq!(concurrent.result, serial.result);
    assert_eq!(&value(&concurrent, "queries_validated"), &Json::Int(9));
    let Json::Array(rejected) = &value(&concurrent, "rejected") else {
        panic!("rejected is a list")
    };
    assert_eq!(rejected.len(), 1);
    assert_eq!(rejected[0].get("tenant"), Some(&Json::str("lab2")));
}

/// A tenant that stops the check stops it there, as in a serial run: the
/// tenants after it, checked meanwhile, are not reported (#1941).
#[test]
fn a_tenant_that_stops_the_check_hides_the_tenants_after_it() {
    let instant = Paced::leaked(false, Some("lab"));
    let (serial, _) = paced(2, instant);
    let delayed = Paced::leaked(true, Some("lab"));
    let (concurrent, _) = paced(2, delayed);
    assert_eq!(&value(&serial, "tenant"), &Json::str("lab"));
    assert_eq!(concurrent.result, serial.result);
}

/// A tenant whose every query times out, on fewer queries than the streak
/// of three needs, is unreachable once its batch ends, and stops the check
/// there: the tenants after it that had not started are never asked, as in
/// a serial run (#1941).
#[test]
fn a_stalled_tenant_stops_the_tenants_not_yet_started() {
    let stalled = Paced::stalling("lab");
    let (live, _) = paced_on(2, &["lab2", "lab3", "lab4", "lab5", "lab6"], stalled);
    assert_eq!(&value(&live, "tenant"), &Json::str("lab"));
    assert_eq!(stalled.asked("lab"), 2);
    for later in ["lab5", "lab6"] {
        assert_eq!(
            stalled.asked(later),
            0,
            "{later} was asked after lab stopped the check"
        );
    }
}

/// Runs `validate query --platform datadog --live --file …` in `ws` with the
/// Datadog keys set.
fn datadog_files(ws: &Path, files: &[&str]) -> Live {
    let env = Env::from_pairs([
        ("DD_API_KEY", "api"),
        ("DD_APP_KEY", "app"),
        ("OTHER_TOKEN", SECRET),
    ]);
    let never = || false;
    run(
        &Args {
            platform: Some("datadog".to_owned()),
            live: true,
            files: files.iter().map(|file| (*file).to_owned()).collect(),
            ..Args::default()
        },
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &opentide_connectors::builtin(),
            debug: false,
        },
    )
}

/// A workspace whose Datadog tenant `lab` is `server`.
fn datadog_workspace(server: &wiremock::MockServer) -> tempfile::TempDir {
    workspace(
        "datadog",
        &format!(
            "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n\
             api_url = \"{}/\"\n",
            server.uri()
        ),
        &[],
    )
}

/// A Datadog rule whose `from: signals` query names another rule is checked
/// with the id deployment state records for it on the tenant (datadog-1.2);
/// with none recorded, the rule fails with `datadog_rule_reference` and
/// nothing is sent for it.
#[test]
fn a_datadog_rule_naming_another_is_checked_with_its_recorded_id() {
    use wiremock::matchers::{body_partial_json, method, path};
    const NAMED: &str = "00000000-0000-4000-8099-0000000000f1";
    const NAMING: &str = "00000000-0000-4000-8099-0000000000f2";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let ws = workspace(
        "datadog",
        &format!(
            "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n\
             api_url = \"{}/\"\n",
            server.uri()
        ),
        &[
            (
                "a.yaml",
                rule(
                    "Correlated",
                    NAMING,
                    &format!(
                        "  datadog:\n    status: STAGING\n    queries:\n      - name: seen\n        \
                         from: signals\n        rules: [{NAMED}]\n        query: \"*\"\n    \
                         cases:\n      - condition: seen > 0\n"
                    ),
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Failed logins",
                    NAMED,
                    "  datadog:\n    status: STAGING\n    queries:\n      - query: source:okta\n    \
                     cases:\n      - condition: a > 5\n",
                ),
            ),
        ],
    );
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{NAMED}.json")),
        serde_json::json!({
            "schema": "deployment.state::1.0",
            "object_uuid": NAMED,
            "platforms": {"datadog": {"lab": "id-named"}},
        })
        .to_string(),
    )
    .unwrap();
    // No file: every rule of the workspace is checked.
    let check = || datadog_files(ws.path(), &[]);
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .and(body_partial_json(serde_json::json!({
                "name": "Correlated",
                "queries": [{"query": "@workflow.rule.id:(id-named)"}],
            })))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .and(body_partial_json(
                serde_json::json!({"name": "Failed logins"}),
            ))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(2)
            .mount(&server)
            .await;
    });
    let passed = check();
    assert_eq!(passed.result.exit, ExitCode::Success, "{:?}", passed.result);
    // Nothing recorded: the naming rule fails, and only the other is sent.
    std::fs::remove_file(states.join(format!("{NAMED}.json"))).unwrap();
    let failed = check();
    rt.block_on(server.verify());
    assert_eq!(failed.result.exit, ExitCode::Failure);
    let rejected = value(&failed, "rejected").to_text();
    assert!(rejected.contains(NAMING), "{rejected}");
    assert!(
        rejected.contains("no Datadog id on tenant lab"),
        "{rejected}"
    );
    assert!(rejected.contains("datadog_rule_reference"), "{rejected}");
}

/// A `.datadog` file is checked as a search on the tenant's Logs Search
/// (#3416, RFC rfc-datadog-cloud-siem §8.2): one event over the minute
/// before now; a search Datadog answers with a 400 is rejected with
/// Datadog's reason, on the file at line 1, and one it runs passes.
#[test]
fn datadog_query_files_are_checked_as_searches_on_logs_search() {
    use wiremock::matchers::{body_partial_json, header, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let ws = datadog_workspace(&server);
    std::fs::write(ws.path().join("good.datadog"), "\nsource:nginx\n").unwrap();
    std::fs::write(ws.path().join("bad.datadog"), "@port:[443 TO *]\n").unwrap();
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/logs/events/search"))
            .and(header("DD-API-KEY", "api"))
            .and(body_partial_json(serde_json::json!({
                "filter": {
                    "query": "source:nginx",
                    "from": "2026-10-27T07:59:00Z",
                    "to": "2026-10-27T08:00:00Z",
                },
                "page": {"limit": 1},
            })))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"data": [], "meta": {}})),
            )
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/logs/events/search"))
            .and(body_partial_json(serde_json::json!({
                "filter": {"query": "@port:[443 TO *]"},
            })))
            .respond_with(wiremock::ResponseTemplate::new(400).set_body_json(
                serde_json::json!({"errors": ["Invalid query: wildcard in a range"]}),
            ))
            .expect(1)
            .mount(&server)
            .await;
    });
    let live = datadog_files(ws.path(), &["good.datadog", "bad.datadog"]);
    rt.block_on(server.verify());
    assert_eq!(live.result.exit, ExitCode::Failure, "{:?}", live.result);
    assert_eq!(failure_code(&live), Some("query_rejected"));
    assert_eq!(&value(&live, "queries_validated"), &Json::from(2_usize));
    let Json::Array(rejected) = value(&live, "rejected") else {
        panic!("{:?}", live.result)
    };
    assert_eq!(rejected.len(), 1);
    let entry = &rejected[0];
    assert_eq!(entry.get("file"), Some(&Json::str("bad.datadog")));
    assert_eq!(entry.get("line"), Some(&Json::from(1_usize)));
    assert_eq!(entry.get("tenant"), Some(&Json::str("lab")));
    let message = entry.get("message").unwrap().to_text();
    assert!(
        message.contains("Datadog refused the query on lab")
            && message.contains("Invalid query: wildcard in a range"),
        "{message}"
    );
    assert_eq!(live.findings.len(), 1);
    assert_eq!(live.findings[0].line, Some(1));
    assert_eq!(live.findings[0].path.as_deref(), Some("bad.datadog"));
    // A rejected search fails the step, though no tenant refused the check.
    assert_eq!(
        live.step.as_ref().unwrap().status,
        opentide_cli::render::progress::StepStatus::Failed
    );
    // The good one alone passes.
    rt.block_on(server.reset());
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/logs/events/search"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"data": [], "meta": {}})),
            )
            .mount(&server),
    );
    let good = datadog_files(ws.path(), &["good.datadog"]);
    assert_eq!(good.result.exit, ExitCode::Success, "{:?}", good.result);
    assert_eq!(
        good.step.as_ref().unwrap().status,
        opentide_cli::render::progress::StepStatus::Ok
    );
    assert_eq!(
        &value(&good, "message"),
        &Json::str("1 query valid on 1 tenant")
    );
}

/// A Datadog rule's `system: datadog` hunts are checked on Logs Search after
/// the rule, on the tenant the rule reaches (#3416): each is one of the
/// rule's checks, labelled by its place in `searches`, rejected at its
/// `query` line with Datadog's reason; another system's hunt is not sent.
#[test]
fn a_datadog_rules_hunts_are_checked_on_logs_search_after_the_rule() {
    use wiremock::matchers::{body_partial_json, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uuid = "00000000-0000-4000-8099-0000000000d7";
    let text = format!(
        "name: Failed logins\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d.\n\
         response:\n  alert_severity: High\n  procedure:\n    searches:\n      - purpose: \
         p\n        system: splunk\n        query: index=main\n      - purpose: p\n        \
         system: datadog\n        query: source:okta\n      - purpose: p\n        system: \
         datadog\n        query: '@port:[443 TO *]'\nconfigurations:\n  datadog:\n    \
         schema: platform::datadog::1.0\n    status: STAGING\n    queries:\n      - query: \
         source:okta @evt.outcome:FAILURE\n    cases:\n      - condition: a > 5\n"
    );
    let ws = workspace(
        "datadog",
        &format!(
            "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n\
             api_url = \"{}/\"\n",
            server.uri()
        ),
        &[("a.yaml", text)],
    );
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/logs/events/search"))
            .and(body_partial_json(serde_json::json!({
                "filter": {"query": "source:okta"},
                "page": {"limit": 1},
            })))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"data": [], "meta": {}})),
            )
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/logs/events/search"))
            .and(body_partial_json(serde_json::json!({
                "filter": {"query": "@port:[443 TO *]"},
            })))
            .respond_with(wiremock::ResponseTemplate::new(400).set_body_json(
                serde_json::json!({"errors": ["Invalid query: wildcard in a range"]}),
            ))
            .expect(1)
            .mount(&server)
            .await;
    });
    let env = Env::from_pairs([("DD_API_KEY", "api"), ("DD_APP_KEY", "app")]);
    let never = || false;
    let live = run(
        &Args {
            platform: Some("datadog".to_owned()),
            live: true,
            ..Args::default()
        },
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &opentide_connectors::builtin(),
            debug: false,
        },
    );
    rt.block_on(server.verify());
    assert_eq!(live.result.exit, ExitCode::Failure, "{:?}", live.result);
    assert_eq!(failure_code(&live), Some("query_rejected"));
    // The rule and its two Datadog hunts.
    assert_eq!(&value(&live, "queries_validated"), &Json::from(3_usize));
    let Json::Array(rejected) = value(&live, "rejected") else {
        panic!("{:?}", live.result)
    };
    assert_eq!(rejected.len(), 1);
    let entry = &rejected[0];
    assert_eq!(entry.get("rule"), Some(&Json::str(uuid)));
    assert_eq!(entry.get("name"), Some(&Json::str("Failed logins")));
    assert_eq!(entry.get("label"), Some(&Json::str("hunt 3")));
    assert_eq!(entry.get("file"), Some(&Json::str("objects/rules/a.yaml")));
    assert_eq!(entry.get("line"), Some(&Json::from(22_usize)));
    let message = entry.get("message").unwrap().to_text();
    assert!(
        message.contains("Invalid query: wildcard in a range"),
        "{message}"
    );
    assert_eq!(live.findings.len(), 1);
    assert_eq!(live.findings[0].line, Some(22));
    assert_eq!(live.findings[0].label.as_deref(), Some("hunt 3"));
}

/// A key Datadog refuses on the search fails the tenant, not the file, with
/// what a 403 means on Datadog (#3415); a file that is not there is a usage
/// error before any request.
#[test]
fn a_datadog_tenant_refusing_the_search_fails_the_tenant() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let ws = datadog_workspace(&server);
    std::fs::write(ws.path().join("a.datadog"), "source:nginx").unwrap();
    std::fs::write(ws.path().join("b.datadog"), "source:okta").unwrap();
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/logs/events/search"))
            .respond_with(
                wiremock::ResponseTemplate::new(403)
                    .set_body_json(serde_json::json!({"errors": ["Forbidden"]})),
            )
            .expect(1)
            .mount(&server),
    );
    let live = datadog_files(ws.path(), &["a.datadog", "b.datadog"]);
    rt.block_on(server.verify());
    assert_eq!(live.result.exit, ExitCode::Failure);
    assert_eq!(failure_code(&live), Some("authentication_failed"));
    assert_eq!(&value(&live, "tenant"), &Json::str("lab"));
    let message = value(&live, "message").to_text();
    assert!(
        message.contains(opentide_connectors::datadog::FORBIDDEN_HINT),
        "{message}"
    );
    assert!(
        value(&live, "advice").to_text().contains("logs_read_data"),
        "{:?}",
        live.result
    );
    assert!(!has(&live, "rejected"));
    let missing = datadog_files(ws.path(), &["gone.datadog"]);
    assert_eq!(missing.result.exit, ExitCode::Usage);
    assert_eq!(
        &value(&missing, "message"),
        &Json::str("No such query file: gone.datadog")
    );
}

// ---- slow queries (`query_slow_measured`) ----

/// Writes the workspace's `lint.toml`.
fn lint_toml(ws: &Path, text: &str) {
    std::fs::write(ws.join(".opentide/configurations/lint.toml"), text).unwrap();
}

/// The recorded check of two Sentinel rules, whose first ran for two minutes
/// and its second for a quarter of a second, with `lint` as the `lint.toml`.
fn sentinel_timed(lint: Option<&str>) -> Live {
    keep_callsites_enabled();
    let ws = sentinel_rules();
    if let Some(lint) = lint {
        lint_toml(ws.path(), lint);
    }
    let mut registry = Registry::new();
    registry
        .register(Box::new(opentide_connectors::sentinel::Sentinel::new()))
        .unwrap();
    let (live, mismatches) = live(
        ws.path(),
        "sentinel",
        "sentinel/validate",
        "AZURE_CLIENT_SECRET",
        &registry,
    );
    assert_eq!(mismatches, Vec::new());
    live
}

/// The lint's page: a run of two minutes is found with a `max_runtime` of 30
/// seconds. The finding changes neither the status nor the exit code.
#[test]
fn a_query_that_ran_longer_than_max_runtime_is_a_slow_query() {
    let live = sentinel_timed(Some("[queries]\nmax_runtime = \"30s\"\n"));
    assert_eq!(&value(&live, "status"), &Json::str("passed"));
    assert_eq!(live.result.exit, ExitCode::Success);
    assert_eq!(live.result.warnings.len(), 0);
    let lints = list(&live, "lints");
    assert_eq!(lints.len(), 1, "{lints:?}");
    let found = &lints[0];
    let message = "The query ran for 2m 0.5s, over the `max_runtime` of 30s";
    for (key, expected) in [
        ("code", Json::str("query_slow_measured")),
        (
            "field_path",
            Json::Array(vec![Json::str("configurations"), Json::str("sentinel")]),
        ),
        ("severity", Json::str("advisory")),
        ("path", Json::str("objects/rules/a-process.yaml")),
        ("yaml_line", Json::from(14_usize)),
        ("uuid", Json::str("00000000-0000-4000-8046-000000000104")),
        ("message", Json::str(message)),
        ("tenant", Json::str("lab")),
        ("run_time_ms", Json::from(120_500_usize)),
        ("max_runtime_ms", Json::from(30_000_usize)),
    ] {
        assert_eq!(found.get(key), Some(&expected), "{key} of {found:?}");
    }
    // The annotation names the rule, never the tenant: a pull request shows it.
    assert_eq!(live.findings.len(), 1);
    let annotation = &live.findings[0];
    assert_eq!(annotation.code, "query_slow_measured");
    assert_eq!(
        annotation.message,
        format!("Sentinel process rule: {message}")
    );
    assert_eq!(annotation.line, Some(15));
    assert_eq!(
        annotation.path.as_deref(),
        Some("objects/rules/a-process.yaml")
    );
    assert!(
        annotation
            .file_path
            .as_ref()
            .unwrap()
            .ends_with("objects/rules/a-process.yaml")
    );
}

/// The page's accepted example, the lint off, and no budget at all.
#[test]
fn a_query_within_max_runtime_or_with_none_set_is_no_finding() {
    for lint in [
        Some("[queries]\nmax_runtime = \"5m\"\n"),
        Some("[queries]\nmax_runtime = \"30s\"\n\n[codes]\nquery_slow_measured = \"off\"\n"),
        Some("[queries]\nenabled = false\nmax_runtime = \"30s\"\n"),
        None,
    ] {
        let live = sentinel_timed(lint);
        assert_eq!(live.result.exit, ExitCode::Success);
        assert!(!has(&live, "lints"), "{lint:?}: {:?}", live.result);
        assert!(live.findings.is_empty(), "{lint:?}");
    }
}

/// A `warning` for the rule's folder, and what is said while it runs.
#[test]
fn a_slow_query_takes_its_level_from_lint_toml_and_is_logged() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    keep_callsites_enabled();
    let captured = Captured::default();
    let sink: Sink = std::sync::Arc::new(std::sync::Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        opentide_cli::redact::Redactor::new(Vec::new(), Vec::new()),
        String::new,
    );
    let live = tracing::subscriber::with_default(subscriber(layer), || {
        sentinel_timed(Some(
            "[queries]\nmax_runtime = \"30s\"\n\n[codes]\nquery_slow_measured = \"error\"\n",
        ))
    });
    assert_eq!(live.result.exit, ExitCode::Success);
    assert_eq!(
        list(&live, "lints")[0].get("severity"),
        Some(&Json::str("error"))
    );
    let logged = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    let event = logged
        .lines()
        .find(|line| line.contains("query_slow_measured"))
        .unwrap_or_else(|| panic!("{logged}"));
    assert!(event.contains("Sentinel process rule on lab"), "{event}");
    assert!(event.contains("ran for 2m 0.5s"), "{event}");
}

/// Datadog says how long a search ran, so a query file and a rule's hunt are
/// timed; the hunt is the rule's, and neither is its block's query.
#[test]
fn a_slow_datadog_query_file_and_hunt_are_found() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uuid = "00000000-0000-4000-8099-0000000000d8";
    let ws = datadog_workspace(&server);
    std::fs::write(ws.path().join("slow.datadog"), "source:nginx\n").unwrap();
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        format!(
            "name: Failed logins {SECRET}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d.\n\
             response:\n  alert_severity: High\n  procedure:\n    searches:\n      - purpose: \
             p\n        system: datadog\n        query: source:okta\nconfigurations:\n  datadog:\n    \
             schema: platform::datadog::1.0\n    status: STAGING\n    queries:\n      - query: \
             source:okta @evt.outcome:FAILURE\n    cases:\n      - condition: a > 5\n"
        ),
    )
    .unwrap();
    lint_toml(ws.path(), "[queries]\nmax_runtime = \"1s\"\n");
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/logs/events/search"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"data": [], "meta": {"elapsed": 1500}})),
            )
            .mount(&server)
            .await;
    });
    for (files, file, line, rule, name) in [
        (
            &["slow.datadog"][..],
            "slow.datadog",
            0_usize,
            Json::Null,
            "slow.datadog",
        ),
        (
            &[],
            "objects/rules/a.yaml",
            15,
            Json::str(uuid),
            // A secret in the rule's name never reaches the annotation.
            "Failed logins ***: The query ran for 1.5s",
        ),
    ] {
        let live = datadog_files(ws.path(), files);
        assert_eq!(live.result.exit, ExitCode::Success, "{:?}", live.result);
        let lints = list(&live, "lints");
        assert_eq!(lints.len(), 1, "{lints:?}");
        assert_eq!(lints[0].get("path"), Some(&Json::str(file)));
        assert_eq!(lints[0].get("yaml_line"), Some(&Json::from(line)));
        assert_eq!(lints[0].get("uuid"), Some(&rule));
        // Neither is the query of a rule's block.
        assert_eq!(
            lints[0].get("field_path"),
            Some(&Json::Array(Vec::new())),
            "{file}"
        );
        assert_eq!(lints[0].get("run_time_ms"), Some(&Json::from(1500_usize)));
        assert_eq!(live.findings.len(), 1);
        assert!(live.findings[0].message.starts_with(name));
        assert!(live.findings[0].file_path.as_ref().unwrap().is_file());
    }
}

/// Elastic previews the rule: the longest run in the preview's logs counts.
#[test]
fn a_slow_run_of_an_elastic_preview_is_found() {
    use wiremock::matchers::{method, path_regex};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uri = server.uri();
    let ws = workspace(
        "elastic",
        &format!(
            "url = \"{uri}\"\nelasticsearch_url = \"{uri}\"\napi_key = \"$ELASTIC_API_KEY\"\n\
             ssl = false\n"
        ),
        &[(
            "a.yaml",
            rule(
                "Elastic rule",
                "00000000-0000-4000-8046-000000000401",
                "  elastic:\n    status: STAGING\n    type: query\n    language: kuery\n    \
                 query: 'process.name: cmd.exe'\n    index: [logs-*]\n",
            ),
        )],
    );
    lint_toml(ws.path(), "[queries]\nmax_runtime = \"30s\"\n");
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path_regex("rules/preview$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
                    "previewId": "p", "isAborted": false, "logs": [
                        {"errors": [], "warnings": [], "duration": 40},
                        {"errors": [], "warnings": [], "duration": 45_000},
                        {"errors": [], "warnings": []},
                    ],
                })),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(&server)
            .await;
    });
    let env = Env::from_pairs([("ELASTIC_API_KEY", SECRET), ("NO_PROXY", "*")]);
    let never = || false;
    let live = run(
        &Args {
            platform: Some("elastic".to_owned()),
            live: true,
            ..Args::default()
        },
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: now(),
            registry: &opentide_connectors::builtin(),
            debug: false,
        },
    );
    assert_eq!(live.result.exit, ExitCode::Success, "{:?}", live.result);
    let lints = list(&live, "lints");
    assert_eq!(lints.len(), 1);
    assert_eq!(lints[0].get("run_time_ms"), Some(&Json::from(45_000_usize)));
}
