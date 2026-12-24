//! A Carbon Black Cloud pull request never deletes production's report, by
//! a rename or by a disabled status (deployment 1.20, "In a run that cannot
//! persist state"): `opentide deploy` through the command line against a
//! stand-in organization installed as the run's transport. Carbon Black
//! Cloud finds a rule's report by its title and has no disabled state, so
//! both once sent a `DELETE` of the report production runs. A test binary of
//! its own: the transport is the process's while installed.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::connector::BoxFuture;
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, StatusCode, Transport, TransportFactory, TransportFailure,
    TransportSpec,
};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

const UUID: &str = "00000000-0000-4000-8099-000000004597";
/// The rule's name in the change, and the name production deployed.
const NEW: &str = "Renamed rule";
const OLD: &str = "Original rule";
const ORG: &str = "/threathunter/watchlistmgr/v3/orgs/ORGKEY01";
const RELEASE: &str = "[\"PREVIEW\", \"RELEASE\"]";

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The stand-in organization: its reports by id, all listed by the one
/// watchlist `opentide`, and the writes it saw.
#[derive(Clone, Debug, Default)]
struct Stand(Arc<Mutex<Held>>);

#[derive(Debug, Default)]
struct Held {
    reports: BTreeMap<String, Value>,
    listed: Vec<String>,
    writes: Vec<String>,
    made: usize,
}

impl Stand {
    /// An organization holding one report per (title, IOC ids).
    fn holding(reports: &[(&str, &[&str])]) -> Self {
        let stand = Self::default();
        {
            let mut held = stand.0.lock().unwrap();
            for (position, (title, iocs)) in reports.iter().enumerate() {
                let id = format!("held-{position}");
                let iocs: Vec<Value> = iocs
                    .iter()
                    .map(|ioc| json!({"id": ioc, "match_type": "query", "values": ["process_name:old.exe"]}))
                    .collect();
                held.reports.insert(
                    id.clone(),
                    json!({"id": id, "title": title, "iocs_v2": iocs}),
                );
                held.listed.push(id);
            }
        }
        stand
    }

    /// The titles of the reports the organization holds, sorted.
    fn titles(&self) -> Vec<String> {
        let held = self.0.lock().unwrap();
        let mut titles: Vec<String> = held
            .reports
            .values()
            .map(|report| report["title"].as_str().unwrap().to_owned())
            .collect();
        titles.sort();
        titles
    }

    fn writes(&self) -> Vec<String> {
        self.0.lock().unwrap().writes.clone()
    }

    fn answer(&self, request: &Request) -> (u16, Value) {
        let mut held = self.0.lock().unwrap();
        let path = request.url().path().to_owned();
        let method = request.method().as_str().to_owned();
        let body: Value = request
            .body()
            .and_then(|body| serde_json::from_slice(body).ok())
            .unwrap_or_default();
        let Some(rest) = path.strip_prefix(ORG) else {
            return (404, json!({}));
        };
        if method != "GET" {
            held.writes.push(format!("{method} {rest}"));
        }
        match (method.as_str(), rest) {
            ("GET", "/watchlists") => (
                200,
                json!({"results": [{"id": "wl-1", "name": "opentide", "report_ids": held.listed}]}),
            ),
            ("PUT", "/watchlists/wl-1") => {
                held.listed = serde_json::from_value(body["report_ids"].clone()).unwrap();
                (200, body)
            }
            ("POST", "/reports") => {
                held.made += 1;
                let id = format!("made-{}", held.made);
                let mut report = body;
                report["id"] = json!(id);
                held.reports.insert(id, report.clone());
                (200, report)
            }
            (method, rest) => {
                let id = rest.trim_start_matches("/reports/").to_owned();
                if !held.reports.contains_key(&id) {
                    return (404, json!({"message": format!("Report {id} not found")}));
                }
                match method {
                    "GET" => (200, held.reports[&id].clone()),
                    "PUT" => {
                        held.reports.insert(id, body.clone());
                        (200, body)
                    }
                    "DELETE" => {
                        held.reports.remove(&id);
                        held.listed.retain(|listed| *listed != id);
                        (204, Value::Null)
                    }
                    _ => (405, json!({})),
                }
            }
        }
    }
}

impl Transport for Stand {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let (status, body) = self.answer(&request);
        let body = if status == 204 {
            Vec::new()
        } else {
            body.to_string().into_bytes()
        };
        let url = request.url().clone();
        Box::pin(async move {
            let mut headers = HeaderMap::new();
            headers.insert("retry-after", "0".parse().unwrap());
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                headers,
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body),
            ))
        })
    }
}

impl TransportFactory for Stand {
    fn make(&self, _spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, transport::SetupError> {
        Ok(Arc::new(self.clone()))
    }
}

/// One installed stand-in at a time: the transport is the process's.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

/// Pull request 41's CI, on the target branch `main`.
const PR_41: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "pull_request"),
    ("GITHUB_BASE_REF", "main"),
    (
        "INFLIGHT_CHANGE_JSON",
        r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#,
    ),
];

/// A push's CI, on the default branch.
const PUSH: &[(&str, &str)] = &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")];

/// A push's CI, on another branch than the default one.
const PUSH_TOPIC: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "push"),
    ("GITHUB_REF", "refs/heads/topic"),
];

/// A workspace whose tenant `lab` has *strategies* (TOML), holding the rule
/// named *name* in *status*.
fn workspace(strategies: &str, name: &str, status: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("carbon_black_cloud.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Carbon Black\"\n\n[[tenants]]\nname = \"lab\"\n\
             strategies = {strategies}\n[tenants.setup]\nssl = true\nurl = \"https://cbc.invalid\"\n\
             org_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\nwatchlist = \"opentide\"\n"
        ),
    )
    .unwrap();
    rule(dir.path(), name, status);
    dir
}

/// Writes the rule, named *name* in *status*.
fn rule(ws: &Path, name: &str, status: &str) {
    let rules = ws.join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join("rule.yaml"),
        format!(
            "name: {name}\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 2\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
             description: A rule.\nresponse:\n  alert_severity: High\n\
             configurations:\n  carbon_black_cloud:\n    status: {status}\n    \
             query: process_name:cmd.exe\n"
        ),
    )
    .unwrap();
}

/// A workspace whose target branch holds the rule as `OLD` in `PRODUCTION`,
/// with the change's rule written over it.
fn changed(strategies: &str, name: &str, status: &str) -> tempfile::TempDir {
    let ws = workspace(strategies, OLD, "PRODUCTION");
    tip(ws.path());
    rule(ws.path(), name, status);
    ws
}

/// The rule's inflight id record, as text (empty when there is none).
fn record(ws: &Path) -> String {
    std::fs::read_to_string(ws.join(format!(".opentide/inflight/deployment/{UUID}.json")))
        .unwrap_or_default()
}

/// `opentide --json` with *args* in *ws* against *stand*, in the CI *place*:
/// the exit code, the document and stderr.
fn cli(stand: &Stand, ws: &Path, args: &[&str], place: &[(&str, &str)]) -> (i32, Json, String) {
    use opentide_cli::logging::Sink;
    use opentide_cli::{Host, run as run_cli};
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let _installed = transport::install(Arc::new(stand.clone()));
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let command: Vec<String> = std::iter::once("--json")
        .chain(args.iter().copied())
        .map(str::to_owned)
        .collect();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([
                ("CBC_TOKEN".to_owned(), "token".to_owned()),
                ("OPENTIDE_DEFAULT_BRANCH".to_owned(), "main".to_owned()),
            ])
            .chain(
                place
                    .iter()
                    .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
            ),
    );
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let code = run_cli(&command, &env, &host, &mut out, &mut err);
    let out = output_schema::checked_stdout(String::from_utf8(out).unwrap());
    let text = String::from_utf8(stderr.0.lock().unwrap().clone()).unwrap();
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{text}"));
    (code, document, text)
}

/// `deploy --all` with the run *strategy*: its row's status, the document
/// and stderr.
fn deploy(
    stand: &Stand,
    ws: &Path,
    strategy: &str,
    place: &[(&str, &str)],
) -> (String, Json, String) {
    let args = [
        "deploy",
        "--platform",
        "carbon_black_cloud",
        "--strategy",
        strategy,
        "--all",
        "--keep-deprecated",
    ];
    let (code, document, err) = cli(stand, ws, &args, place);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let Some(Json::Array(rows)) = document.get("results") else {
        panic!("no results: {}", document.to_compact())
    };
    let status = rows
        .iter()
        .find(|row| row.get("id").and_then(Json::as_str) == Some(UUID))
        .and_then(|row| row.get("status"))
        .and_then(Json::as_str)
        .unwrap_or_else(|| panic!("no row: {}", document.to_compact()))
        .to_owned();
    (status, document, err)
}

/// Closes pull request 41 unmerged.
fn close(stand: &Stand, ws: &Path) {
    let args = [
        "deploy",
        "retire-staging",
        "--forge",
        "github",
        "--closed-unmerged",
        "41",
    ];
    let (code, document, err) = cli(stand, ws, &args, PUSH);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
}

/// A pull request renames a rule production deployed. Its run cannot tell
/// production's report from a copy of its own, and a report under the new
/// name could not be told from production's when the pull request closes (the
/// record holds the IOC id alone), so it sends nothing. Closing it leaves the
/// organization as production had it.
#[test]
fn a_pull_request_rename_leaves_productions_report() {
    let ws = changed(RELEASE, NEW, "STAGING");
    let stand = Stand::holding(&[(OLD, &[UUID])]);
    // Twice: the first run must leave nothing that lets the second delete.
    for _ in 0..2 {
        let (status, _, err) = deploy(&stand, ws.path(), "PREVIEW", PR_41);
        assert_eq!(status, "skipped", "{err}");
        assert_eq!(stand.writes(), Vec::<String>::new(), "{err}");
        assert!(err.contains("deployment_state_shard_kept"), "{err}");
    }
    // The cleanup runs on the default branch, which never had the rename.
    git(ws.path(), &["checkout", "-q", "--", "."]);
    close(&stand, ws.path());
    assert_eq!(stand.writes(), Vec::<String>::new());
    assert_eq!(stand.titles(), [OLD]);
}

/// A push run without `RELEASE` cannot persist state either, and names no
/// target branch: the pushed commit says whether production deploys the rule
/// there. Where it does, under its status or the promoted one, the report is
/// left to the `RELEASE` run; where it does not, the rename goes through. On
/// another branch, the default branch says.
#[test]
fn a_push_without_release_renames_a_report_production_does_not_deploy() {
    for (status, promotion, place, main, renamed) in [
        ("STAGING", false, PUSH, "STAGING", true),
        ("STAGING", true, PUSH, "STAGING", false),
        ("STAGING", false, PUSH_TOPIC, "STAGING", true),
        ("STAGING", false, PUSH_TOPIC, "PRODUCTION", false),
    ] {
        let case = format!("{status} {promotion} {main} {place:?}");
        let ws = workspace(RELEASE, OLD, main);
        if !promotion {
            std::fs::write(
                ws.path().join(".opentide/configurations/deployment.toml"),
                "[promotion]\nenabled = false\n",
            )
            .unwrap();
        }
        tip(ws.path());
        rule(ws.path(), NEW, status);
        git(ws.path(), &["commit", "-q", "-am", "pushed"]);
        let stand = Stand::holding(&[(OLD, &[UUID])]);
        let (row, _, err) = deploy(&stand, ws.path(), "PREVIEW", place);
        let (wanted, title) = if renamed {
            ("deployed", NEW)
        } else {
            ("skipped", OLD)
        };
        assert_eq!(row, wanted, "{case}: {err}");
        assert_eq!(stand.titles(), [title], "{case}: {err}");
        assert_eq!(
            err.contains("deployment_state_shard_kept"),
            !renamed,
            "{case}: {err}"
        );
    }
}

/// The production run after the merge writes the new name and removes the old
/// report.
#[test]
fn a_push_of_the_merged_rename_removes_the_old_report() {
    let ws = changed(RELEASE, NEW, "PRODUCTION");
    let stand = Stand::holding(&[(OLD, &[UUID])]);
    let (status, _, err) = deploy(&stand, ws.path(), "RELEASE", PUSH);
    assert_eq!(status, "deployed", "{err}");
    assert_eq!(stand.titles(), [NEW], "{err}");
}

/// A report under the rule's name is updated in place on a tenant production
/// uses; another report that holds its IOC is neither deleted nor edited.
#[test]
fn a_pull_request_updates_in_place_and_leaves_other_reports() {
    let ws = changed(RELEASE, OLD, "STAGING");
    let stand = Stand::holding(&[(OLD, &[UUID]), ("shared", &[UUID, "other"])]);
    let (status, _, err) = deploy(&stand, ws.path(), "PREVIEW", PR_41);
    assert_eq!(status, "deployed", "{err}");
    assert_eq!(stand.writes(), ["PUT /reports/held-0"], "{err}");
    assert!(err.contains("deployment_state_shard_kept"), "{err}");
}

/// On a tenant production does not use the rename deletes the old report, so
/// that no copy is left behind.
#[test]
fn a_pull_request_rename_on_a_preview_tenant_removes_the_old_report() {
    let ws = changed("[\"PREVIEW\"]", NEW, "STAGING");
    let stand = Stand::holding(&[(OLD, &[UUID])]);
    let (status, _, err) = deploy(&stand, ws.path(), "PREVIEW", PR_41);
    assert_eq!(status, "deployed", "{err}");
    assert_eq!(stand.titles(), [NEW], "{err}");
}

/// A rule production does not deploy, staged by this pull request alone, is
/// renamed with its copy on a tenant production uses too: the copy is the
/// change's own. Closing the pull request removes it.
#[test]
fn a_pull_request_renames_its_own_new_rule_on_a_release_tenant() {
    let ws = workspace(RELEASE, OLD, "PRODUCTION");
    std::fs::remove_file(ws.path().join("objects/rules/rule.yaml")).unwrap();
    std::fs::write(
        ws.path().join("objects/rules/other.yaml"),
        "name: Other\nmetadata:\n  uuid: 00000000-0000-4000-8099-000000004598\n",
    )
    .unwrap();
    tip(ws.path());
    let stand = Stand::default();
    rule(ws.path(), OLD, "STAGING");
    deploy(&stand, ws.path(), "PREVIEW", PR_41);
    assert!(record(ws.path()).contains(UUID));
    rule(ws.path(), NEW, "STAGING");
    let (status, _, err) = deploy(&stand, ws.path(), "PREVIEW", PR_41);
    assert_eq!(status, "deployed", "{err}");
    assert_eq!(stand.titles(), [NEW], "{err}");
    // The cleanup runs on the default branch, which never held the rule.
    std::fs::remove_file(ws.path().join("objects/rules/rule.yaml")).unwrap();
    close(&stand, ws.path());
    assert_eq!(stand.titles(), Vec::<String>::new());
}

/// Carbon Black has no disabled state, so a `DISABLED` rule is a delete: a
/// pull request's run does not send it to a tenant production uses, and the
/// dry run plans it kept. The production run sends it.
#[test]
fn a_pull_request_disable_keeps_productions_report() {
    let ws = changed(RELEASE, OLD, "DISABLED");
    let stand = Stand::holding(&[(OLD, &[UUID])]);
    let args = [
        "deploy",
        "--platform",
        "carbon_black_cloud",
        "--strategy",
        "RELEASE",
        "--all",
        "--keep-deprecated",
        "--dry-run",
    ];
    let (_, document, _) = cli(&stand, ws.path(), &args, PR_41);
    assert!(
        document.to_compact().contains("\"kept\":true"),
        "{}",
        document.to_compact()
    );
    let (status, _, err) = deploy(&stand, ws.path(), "RELEASE", PR_41);
    assert_eq!(status, "skipped", "{err}");
    assert_eq!(stand.writes(), Vec::<String>::new(), "{err}");
    assert!(err.contains("deployment_state_shard_kept"), "{err}");

    let (_, _, err) = deploy(&stand, ws.path(), "RELEASE", PUSH);
    assert_eq!(stand.titles(), Vec::<String>::new(), "{err}");
}

/// A file at the tip that names the rule and does not load says nothing of
/// what production deploys: its report may still be there from before the file
/// broke, so a rename leaves it (#4842).
#[test]
fn a_pull_request_rename_keeps_a_report_the_tip_cannot_tell_from_productions() {
    let ws = workspace(RELEASE, OLD, "PRODUCTION");
    let file = ws.path().join("objects/rules/rule.yaml");
    std::fs::write(&file, format!("name: [\n# {UUID}\n")).unwrap();
    tip(ws.path());
    let stand = Stand::holding(&[]);
    rule(ws.path(), OLD, "STAGING");
    let (status, _, err) = deploy(&stand, ws.path(), "PREVIEW", PR_41);
    assert_eq!(status, "deployed", "{err}");
    assert!(err.contains("rule.yaml does not load"), "{err}");
    rule(ws.path(), NEW, "STAGING");
    let before = stand.writes();
    let (status, _, err) = deploy(&stand, ws.path(), "PREVIEW", PR_41);
    assert_eq!(status, "skipped", "{err}");
    assert_eq!(stand.writes(), before, "{err}");
    assert_eq!(stand.titles(), [OLD], "{err}");
    assert!(err.contains("deployment_state_shard_kept"), "{err}");
}

/// Runs git with *args* in *dir*, kept below the scratch folders.
fn git(dir: &Path, args: &[&str]) {
    let status = isolate::command(&mut std::process::Command::new("git"))
        .current_dir(dir)
        .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
        .args([
            "-c",
            "commit.gpgsign=false",
            "-c",
            "init.defaultBranch=main",
        ])
        .args(args)
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?}");
}

/// Commits *ws* as the target branch's tip, `main`, as the pull request's CI
/// fetched it.
fn tip(ws: &Path) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "tip"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
}
