//! `opentide drift` of a Carbon Black Cloud rule through the CLI flow, over a
//! stand-in tenant (wiremock): the workspace's rule is planned by the dry run,
//! compiled for its tenant (the deploy body the dry run's writes do not show),
//! and read back by the real auditor. The stand-in is synthetic, not a
//! recorded tenant.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

const UUID: &str = "00000000-0000-4000-8000-0000000000c1";
const BASE: &str = "/threathunter/watchlistmgr/v3/orgs/ORGKEY01";

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap()
}

/// A workspace with one Carbon Black Cloud tenant at `url` and one rule.
fn workspace(url: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("carbon_black_cloud.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"soc\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nssl = true\n\
             url = \"{url}\"\norg_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\nwatchlist = \"opentide\"\n"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join("powershell.yaml"),
        format!(
            "name: Suspicious PowerShell\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  \
             version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
             description: cmd.exe starting powershell.exe.\nresponse:\n  alert_severity: High\n\
             configurations:\n  carbon_black_cloud:\n    status: STAGING\n    \
             query: process_name:powershell.exe\n"
        ),
    )
    .unwrap();
    dir
}

/// The report a deploy of the rule leaves, with `description` as the tenant
/// holds it.
fn report(description: &str) -> serde_json::Value {
    serde_json::json!({
        "id": "report-1", "timestamp": 1_790_000_000, "title": "Suspicious PowerShell",
        "description": description, "severity": 8, "link": null, "tags": ["STAGING"],
        "iocs_v2": [{"id": UUID, "match_type": "query",
                     "values": ["process_name:powershell.exe"], "field": null, "link": null}],
        "visibility": null,
    })
}

/// A tenant whose watchlist `opentide` holds `report-1` as `held`.
fn tenant(runtime: &tokio::runtime::Runtime, held: Option<serde_json::Value>) -> MockServer {
    runtime.block_on(async {
        let server = MockServer::start().await;
        let ids: Vec<&str> = if held.is_some() {
            vec!["report-1"]
        } else {
            vec![]
        };
        Mock::given(method("GET"))
            .and(path(format!("{BASE}/watchlists")))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!(
                {"results": [{"id": "wl-1", "name": "opentide", "report_ids": ids}]}
            )))
            .mount(&server)
            .await;
        if let Some(held) = held {
            Mock::given(method("GET"))
                .and(path(format!("{BASE}/reports/report-1")))
                .respond_with(ResponseTemplate::new(200).set_body_json(held))
                .mount(&server)
                .await;
        }
        server
    })
}

fn drift(ws: &Path) -> opentide_cli::commands::Report {
    let env = Env::from_pairs([("CBC_TOKEN", "cbc-secret-token")]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    run_with(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &opentide_connectors::builtin(),
    )
}

fn state(report: &opentide_cli::commands::Report) -> (String, String) {
    let summary = &report.outcome.data["summary"];
    let findings = report.outcome.data["findings"].as_array().unwrap();
    let state = findings
        .first()
        .and_then(|row| row.get("state"))
        .and_then(|state| state.as_str())
        .unwrap_or("in_sync")
        .to_owned();
    (state, summary.get("objects").unwrap().to_compact())
}

#[test]
fn a_rule_the_tenant_holds_as_a_deploy_leaves_it_is_in_sync() {
    let runtime = runtime();
    let server = tenant(&runtime, Some(report("cmd.exe starting powershell.exe.")));
    let ws = workspace(&server.uri());
    let report = drift(ws.path());
    assert_eq!(state(&report), ("in_sync".to_owned(), "1".to_owned()));
    assert_eq!(report.outcome.status, Status::Passed);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
}

#[test]
fn a_report_edited_by_hand_is_drifted_and_the_deploy_body_is_never_printed() {
    let runtime = runtime();
    let server = tenant(&runtime, Some(report("Edited in the console.")));
    let ws = workspace(&server.uri());
    let report = drift(ws.path());
    assert_eq!(state(&report).0, "drifted");
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    let findings = &report.outcome.data["findings"];
    let first = findings.as_array().unwrap().first().unwrap();
    let difference = first
        .get("differences")
        .unwrap()
        .as_array()
        .unwrap()
        .first()
        .unwrap();
    assert_eq!(
        difference.get("path").unwrap().as_str(),
        Some("description")
    );
    // The report shows differences only: not the deploy body's members.
    let printed = findings.to_compact();
    assert!(!printed.contains("\"compiled\""), "{printed}");
    assert!(
        !printed.contains("process_name:powershell.exe"),
        "{printed}"
    );
}

#[test]
fn a_rule_the_watchlist_does_not_hold_is_missing() {
    let runtime = runtime();
    let server = tenant(&runtime, None);
    let ws = workspace(&server.uri());
    assert_eq!(state(&drift(ws.path())).0, "missing");
}

/// A rule the compile gives no deploy body (no query) is `unreadable`, never
/// `in_sync`, and the tenant is not asked.
/// #4653: a report of the rule's title without its IOC is a person's: the
/// rule is missing, never drifted against it.
#[test]
fn a_persons_report_of_the_rules_title_is_not_the_rule() {
    let runtime = runtime();
    let mut theirs = report("Encoded PowerShell command lines.");
    theirs["iocs_v2"][0]["id"] = serde_json::json!("ioc-person");
    let server = tenant(&runtime, Some(theirs));
    let ws = workspace(&server.uri());
    assert_eq!(state(&drift(ws.path())).0, "missing");
}

/// #4653: a report of the title whose IOCs do not read could be the rule's:
/// unreadable, never missing.
#[test]
fn a_report_of_the_rules_title_whose_iocs_do_not_read_is_unreadable() {
    let runtime = runtime();
    let mut held = report("cmd.exe starting powershell.exe.");
    held["iocs_v2"] = serde_json::json!("none");
    let server = tenant(&runtime, Some(held));
    let ws = workspace(&server.uri());
    assert_eq!(state(&drift(ws.path())).0, "unreadable");
}

#[test]
fn a_rule_with_no_deploy_body_is_unreadable_and_asks_nothing() {
    let runtime = runtime();
    let server = tenant(&runtime, Some(report("cmd.exe starting powershell.exe.")));
    let ws = workspace(&server.uri());
    let file = ws.path().join("objects/rules/powershell.yaml");
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(
        &file,
        text.replace(
            "    query: process_name:powershell.exe\n",
            "    query: \"\"\n",
        ),
    )
    .unwrap();
    let report = drift(ws.path());
    assert_eq!(state(&report), ("unreadable".to_owned(), "1".to_owned()));
    assert!(
        runtime
            .block_on(server.received_requests())
            .unwrap()
            .is_empty()
    );
}
