//! `opentide deploy retire-staging` end to end on SentinelOne, CrowdStrike,
//! Google SecOps, Graylog, Datadog, Exabeam, Sysdig, HarfangLab, Elastic, Splunk,
//! Microsoft Sentinel, Microsoft Defender and Carbon Black Cloud (#4228, #4232,
//! #4233, #4423, #4434):
//! a git workspace at its default-branch tip, an inflight id record, and a
//! stand-in tenant of the platform that makes the ownership check.
//! SentinelOne, Google SecOps, Graylog, Datadog, Exabeam, Sysdig, HarfangLab,
//! Elastic and Carbon Black Cloud are wiremock servers;
//! CrowdStrike talks only to its region's URL, Splunk only over HTTPS,
//! Microsoft Sentinel only to ARM, and Microsoft Defender only to Entra ID and
//! Graph, so they are replayed through the cassette proxy. Every answer is
//! synthetic.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/output_schema.rs"]
mod output_schema;

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use opentide_cassette::cassette::Body;
use opentide_cassette::{Cassette, Mode, Proxy, Redaction};
use opentide_cli::commands::Report;
use opentide_cli::commands::deploy_retire_staging::{Args, Context, report};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use serde_json::{Value, json};
use wiremock::matchers::any;
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const UUID: &str = "00000000-0000-4000-8099-000000000201";
const OTHER: &str = "00000000-0000-4000-8099-000000000202";
/// The SentinelOne staging copy.
const S1_COPY: &str = "1900000000000000101";
/// The Google SecOps staging copy.
const SECOPS_COPY: &str = "ru_00000000-0000-4000-8000-0000000000b1";
/// The CrowdStrike staging copy.
const CS_COPY: &str = "cs-staged-0001";

const S1_RULES: &str = "/web/api/v2.1/cloud-detection/rules";
const SECOPS_RULES: &str = "/v1/projects/acme/locations/eu/instances/i-1/rules";
const CS_RULES: &str = "https://api.eu-1.crowdstrike.com/correlation-rules/entities/rules/v1";
/// The CrowdStrike client secret of the replay, redacted in its requests.
const CS_SECRET: &str = "replayed-credential-value";

fn git(dir: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?}");
}

/// A workspace whose `platform` tenant `lab`, of `setup`, takes PREVIEW runs,
/// committed, its `origin/main` at `HEAD`.
fn workspace(platform: &str, setup: &str) -> tempfile::TempDir {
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
    git(dir.path(), &["init", "-q", "-b", "main"]);
    git(dir.path(), &["add", "-A"]);
    git(dir.path(), &["commit", "-q", "-m", "tip"]);
    git(
        dir.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    dir
}

/// The record of [`UUID`]: its `platform` binding on `lab`, *id*, held by
/// change 41.
fn write_record(ws: &Path, platform: &str, id: &str) -> PathBuf {
    write_binding(ws, platform, &Value::from(id))
}

/// [`write_record`], the binding *binding* as the record holds it.
fn write_binding(ws: &Path, platform: &str, binding: &Value) -> PathBuf {
    let dir = ws.join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{UUID}.json"));
    std::fs::write(
        &path,
        format!(
            "{{\"changes\": {{\"{platform}\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{UUID}\", \"platforms\": {{\"{platform}\": {{\"lab\": {binding}}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    path
}

/// Runs `retire-staging --forge github --closed-unmerged 41` in *ws* with
/// *env*.
fn retire(ws: &Path, env: &[(String, String)]) -> Report {
    let mut pairs = vec![("OPENTIDE_DEFAULT_BRANCH".to_owned(), "main".to_owned())];
    pairs.extend_from_slice(env);
    let env = Env::from_pairs(pairs);
    let registry = opentide_connectors::builtin_with(
        &opentide_connectors::Environment::from_pairs(env.iter()),
    );
    output_schema::checked(report(
        &Args {
            closed_unmerged: vec![41],
            forge: Some("github".to_owned()),
            change_states: None,
        },
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted: &|| false,
            registry: &registry,
            now: "2026-12-22T12:00:00Z".parse().unwrap(),
        },
    ))
}

fn entries<'r>(report: &'r Report, key: &str) -> &'r [Json] {
    match report.outcome.data.get(key) {
        Some(Json::Array(entries)) => entries,
        other => panic!("{key}: {other:?}"),
    }
}

fn field<'j>(entry: &'j Json, key: &str) -> &'j str {
    match entry {
        Json::Object(members) => match members.get(key) {
            Some(Json::Str(text)) => text,
            other => panic!("{key}: {other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

/// The run succeeded, reports `id` deleted and removed the record.
fn assert_deleted(report: &Report, id: &str, record: &Path) {
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    let retired = entries(report, "staging_retired");
    assert_eq!(retired.len(), 1, "{report:?}");
    assert_eq!(field(&retired[0], "outcome"), "deleted");
    assert_eq!(field(&retired[0], "id"), id);
    assert_eq!(field(&retired[0], "held"), "binding");
    assert!(!record.exists());
    assert_eq!(
        entries(report, "removed"),
        [Json::str(format!(
            ".opentide/inflight/deployment/{UUID}.json"
        ))]
    );
}

/// The run succeeded, reports `id` left for its marker and removed the record.
fn assert_left(report: &Report, id: &str, record: &Path) {
    assert_left_because(report, id, record, "marker");
}

/// The run succeeded, reports `id` left with a reason that says *why*, and
/// removed the record.
fn assert_left_because(report: &Report, id: &str, record: &Path, why: &str) {
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    let retired = entries(report, "staging_retired");
    assert_eq!(retired.len(), 1, "{report:?}");
    assert_eq!(field(&retired[0], "outcome"), "left");
    assert_eq!(field(&retired[0], "id"), id);
    let reason = field(&retired[0], "reason");
    assert!(reason.contains(why), "{reason}");
    assert!(!record.exists());
}

/// The run failed, kept the record, and its one failed entry's message
/// says *why*.
fn assert_kept(report: &Report, record: &Path, why: &str) {
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(record.exists());
    let failed = entries(report, "staging_retire_failed");
    assert_eq!(failed.len(), 1, "{report:?}");
    let message = field(&failed[0], "message");
    assert!(message.contains(why), "{message}");
}

/// A wiremock tenant and every request it saw.
struct Tenant {
    rt: tokio::runtime::Runtime,
    server: MockServer,
}

impl Tenant {
    fn new(respond: impl Fn(&Request) -> ResponseTemplate + Send + Sync + 'static) -> Self {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(MockServer::start());
        rt.block_on(Mock::given(any()).respond_with(respond).mount(&server));
        Self { rt, server }
    }

    /// The requests received, as `METHOD path[?query]`.
    fn calls(&self) -> Vec<String> {
        self.rt
            .block_on(self.server.received_requests())
            .unwrap()
            .iter()
            .map(|request| {
                let query = request
                    .url
                    .query()
                    .map_or_else(String::new, |query| format!("?{query}"));
                format!("{} {}{query}", request.method, request.url.path())
            })
            .collect()
    }
}

fn ok(body: &Value) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(body)
}

/// A SentinelOne console holding [`S1_COPY`], its marker *marker*, until it
/// is deleted.
fn sentinel_one(marker: &str) -> Tenant {
    let rule = json!({"id": S1_COPY, "siteId": "77", "accountId": "4242",
        "description": format!("Finds X.\nopentide: {marker}\n")});
    let deleted = std::sync::atomic::AtomicBool::new(false);
    Tenant::new(move |request| {
        use std::sync::atomic::Ordering::SeqCst;
        match request.method.as_str() {
            "GET" => {
                let held: Vec<&Value> = (!deleted.load(SeqCst))
                    .then_some(&rule)
                    .into_iter()
                    .collect();
                ok(&json!({"data": held, "pagination": {"nextCursor": null}}))
            }
            "DELETE" => {
                deleted.store(true, SeqCst);
                ok(&json!({"data": {"affected": 1}}))
            }
            _ => ResponseTemplate::new(599),
        }
    })
}

/// Runs the command on a SentinelOne record against *console*.
fn retire_sentinel_one(console: &Tenant) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "sentinel_one",
        &format!(
            "ssl = false\nurl = \"{}\"\naccount_id = 4242\nsite_id = 77\napi_token = \
             \"$S1_API_TOKEN\"\n",
            console.server.uri()
        ),
    );
    let record = write_record(ws.path(), "sentinel_one", S1_COPY);
    let report = retire(
        ws.path(),
        &[("S1_API_TOKEN".to_owned(), "token".to_owned())],
    );
    (report, record, ws)
}

/// A SentinelOne copy that carries the rule's marker is read, deleted and
/// read back, and its record removed.
#[test]
fn sentinel_one_deletes_a_closed_changes_marked_copy() {
    let console = sentinel_one(UUID);
    let (report, record, _ws) = retire_sentinel_one(&console);
    assert_deleted(&report, S1_COPY, &record);
    let read = format!("GET {S1_RULES}?ids={S1_COPY}");
    assert_eq!(
        console.calls(),
        [read.clone(), format!("DELETE {S1_RULES}"), read]
    );
    let requests = console
        .rt
        .block_on(console.server.received_requests())
        .unwrap();
    let body: Value = serde_json::from_slice(&requests[1].body).unwrap();
    assert_eq!(
        body["filter"]["ids"],
        json!([S1_COPY.parse::<i64>().unwrap()])
    );
}

/// A SentinelOne copy with another rule's marker is only read: left, and the
/// record forgets it.
#[test]
fn sentinel_one_leaves_a_copy_with_another_rules_marker() {
    let console = sentinel_one(OTHER);
    let (report, record, _ws) = retire_sentinel_one(&console);
    assert_left(&report, S1_COPY, &record);
    assert_eq!(console.calls(), [format!("GET {S1_RULES}?ids={S1_COPY}")]);
}

/// A Google SecOps instance holding [`SECOPS_COPY`], its `opentide_uuid`
/// *marker*, with the token endpoint of its credentials.
fn google_secops(marker: &str) -> Tenant {
    let text = format!(
        "rule r {{\n  meta:\n    opentide_uuid = \"{marker}\"\n  events:\n    \
         $e.metadata.event_type = \"X\"\n  condition:\n    $e\n}}\n"
    );
    Tenant::new(move |request| {
        let rule = format!("{SECOPS_RULES}/{SECOPS_COPY}");
        match (request.method.as_str(), request.url.path()) {
            ("POST", "/token") => ok(&json!({"access_token": "ya29.test", "expires_in": 3600})),
            ("GET", path) if path == rule => {
                ok(&json!({"name": rule.trim_start_matches("/v1/"), "text": text}))
            }
            ("DELETE", path) if path == rule => ok(&json!({})),
            _ => ResponseTemplate::new(599),
        }
    })
}

/// Runs the command on a Google SecOps record against *instance*.
fn retire_google_secops(instance: &Tenant) -> (Report, PathBuf, tempfile::TempDir) {
    let uri = instance.server.uri();
    let ws = workspace(
        "google_secops",
        &format!(
            "ssl = false\nproject = \"acme\"\nlocation = \"eu\"\ninstance = \
             \"i-1\"\nendpoint = \"{uri}\"\n"
        ),
    );
    let record = write_record(ws.path(), "google_secops", SECOPS_COPY);
    // Outside the workspace, which holds only what is committed.
    let credentials = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(
        credentials.path(),
        json!({"type": "authorized_user", "client_id": "c", "client_secret": "s",
            "refresh_token": "r", "token_uri": format!("{uri}/token")})
        .to_string(),
    )
    .unwrap();
    let report = retire(
        ws.path(),
        &[(
            "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
            credentials.path().to_str().unwrap().to_owned(),
        )],
    );
    (report, record, ws)
}

/// A Google SecOps copy whose `meta:` carries the rule's `opentide_uuid` is
/// read and deleted, without `force`, and its record removed.
#[test]
fn google_secops_deletes_a_closed_changes_marked_copy() {
    let instance = google_secops(UUID);
    let (report, record, _ws) = retire_google_secops(&instance);
    assert_deleted(&report, SECOPS_COPY, &record);
    assert_eq!(
        instance.calls(),
        [
            "POST /token".to_owned(),
            format!("GET {SECOPS_RULES}/{SECOPS_COPY}?view=FULL"),
            format!("DELETE {SECOPS_RULES}/{SECOPS_COPY}"),
        ]
    );
}

/// A Google SecOps copy with another rule's `opentide_uuid` is only read:
/// left, and the record forgets it.
#[test]
fn google_secops_leaves_a_copy_with_another_rules_marker() {
    let instance = google_secops(OTHER);
    let (report, record, _ws) = retire_google_secops(&instance);
    assert_left(&report, SECOPS_COPY, &record);
    assert_eq!(
        instance.calls(),
        [
            "POST /token".to_owned(),
            format!("GET {SECOPS_RULES}/{SECOPS_COPY}?view=FULL"),
        ]
    );
}

/// What a CrowdStrike replay came to.
struct Replayed {
    report: Report,
    record: PathBuf,
    /// The requests the proxy received, as `METHOD url`.
    calls: Vec<String>,
    mismatches: usize,
    _ws: tempfile::TempDir,
}

/// Runs the command on a CrowdStrike record against a replay of the sign-in
/// of `crowdstrike/deploy`, the read of [`CS_COPY`], its marker *marker*,
/// and, when `delete`, its `DELETE` answered `200`.
fn retire_crowdstrike(marker: &str, delete: bool) -> Replayed {
    let cassette =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/cassettes/crowdstrike/deploy.json");
    let mut cassette = Cassette::parse(&std::fs::read_to_string(cassette).unwrap()).unwrap();
    let token = cassette.interactions[0].clone();
    let mut read = cassette.interactions[7].clone();
    read.request.method = "GET".into();
    read.request.url = format!("{CS_RULES}?ids={CS_COPY}");
    read.response.status = 200;
    read.response.body = Body::Text(
        json!({"meta": {}, "errors": [], "resources": [{"id": CS_COPY, "rule_id": CS_COPY,
            "description": format!("Finds X.\nopentide: {marker}")}]})
        .to_string(),
    );
    let mut deleted = read.clone();
    deleted.request.method = "DELETE".into();
    deleted.response.body = Body::Text(r#"{"meta":{},"resources":[],"errors":[]}"#.to_owned());
    cassette.interactions = vec![token, read];
    if delete {
        cassette.interactions.push(deleted);
    }
    let proxy = Proxy::start(
        Mode::Replay { cassette },
        Redaction::new([CS_SECRET.to_owned()]),
    )
    .unwrap();
    let mut ca = tempfile::NamedTempFile::new().unwrap();
    ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
    let mut env = proxy.client_env(ca.path().to_str().unwrap());
    env.push(("CROWDSTRIKE_CLIENT_SECRET".to_owned(), CS_SECRET.to_owned()));
    let ws = workspace(
        "crowdstrike",
        "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\nclient_secret = \
         \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
    );
    let record = write_record(ws.path(), "crowdstrike", CS_COPY);
    let report = retire(ws.path(), &env);
    Replayed {
        report,
        record,
        calls: proxy
            .requests()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url))
            .collect(),
        mismatches: proxy.verify().len(),
        _ws: ws,
    }
}

/// A CrowdStrike copy that carries the rule's marker is read and deleted (a
/// `200` is not read back), and its record removed.
#[test]
fn crowdstrike_deletes_a_closed_changes_marked_copy() {
    let run = retire_crowdstrike(UUID, true);
    assert_deleted(&run.report, CS_COPY, &run.record);
    assert_eq!(
        run.calls,
        [
            "POST https://api.eu-1.crowdstrike.com/oauth2/token".to_owned(),
            format!("GET {CS_RULES}?ids={CS_COPY}"),
            format!("DELETE {CS_RULES}?ids={CS_COPY}"),
        ]
    );
    assert_eq!(run.mismatches, 0);
}

/// A CrowdStrike copy with another rule's marker is only read: left, and the
/// record forgets it.
#[test]
fn crowdstrike_leaves_a_copy_with_another_rules_marker() {
    let run = retire_crowdstrike(OTHER, false);
    assert_left(&run.report, CS_COPY, &run.record);
    assert_eq!(
        run.calls,
        [
            "POST https://api.eu-1.crowdstrike.com/oauth2/token".to_owned(),
            format!("GET {CS_RULES}?ids={CS_COPY}"),
        ]
    );
    assert_eq!(run.mismatches, 0);
}

/// The Graylog staging copy.
const GRAYLOG_COPY: &str = "65f1c0de2a3b4c5d6e7f8091";
const GRAYLOG_DEFINITION: &str = "/api/events/definitions/65f1c0de2a3b4c5d6e7f8091";

/// A Graylog 7.2 server holding [`GRAYLOG_COPY`] in the `DEFAULT` scope, its
/// marker the tag `opentide.<marker>`.
fn graylog(marker: &str) -> Tenant {
    let definition = json!({"id": GRAYLOG_COPY, "title": "Staged rule",
        "description": "Finds X.", "tags": [format!("opentide.{marker}")], "_scope": "DEFAULT"});
    Tenant::new(
        move |request| match (request.method.as_str(), request.url.path()) {
            ("GET", "/api/") => ok(&json!({"version": "7.2.0"})),
            ("GET", GRAYLOG_DEFINITION) => ok(&definition),
            ("DELETE", GRAYLOG_DEFINITION) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        },
    )
}

/// Runs the command on a Graylog record against *server*.
fn retire_graylog(server: &Tenant) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "graylog",
        &format!(
            "url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n",
            server.server.uri()
        ),
    );
    let record = write_record(ws.path(), "graylog", GRAYLOG_COPY);
    let report = retire(
        ws.path(),
        &[("GRAYLOG_TOKEN".to_owned(), "token".to_owned())],
    );
    (report, record, ws)
}

/// A Graylog copy that carries the rule's marker is read by its id, with the
/// version that says where the marker is, then deleted, and its record
/// removed.
#[test]
fn graylog_deletes_a_closed_changes_marked_copy() {
    let server = graylog(UUID);
    let (report, record, _ws) = retire_graylog(&server);
    assert_deleted(&report, GRAYLOG_COPY, &record);
    let calls = server.calls();
    assert_eq!(
        calls
            .iter()
            .filter(|call| *call != "GET /api/")
            .collect::<Vec<_>>(),
        [
            &format!("GET {GRAYLOG_DEFINITION}"),
            &format!("DELETE {GRAYLOG_DEFINITION}"),
        ]
    );
    assert!(calls.contains(&"GET /api/".to_owned()), "{calls:?}");
}

/// A Graylog copy with another rule's marker is only read: left, and the
/// record forgets it.
#[test]
fn graylog_leaves_a_copy_with_another_rules_marker() {
    let server = graylog(OTHER);
    let (report, record, _ws) = retire_graylog(&server);
    assert_left(&report, GRAYLOG_COPY, &record);
    let calls = server.calls();
    assert!(
        !calls.iter().any(|call| call.starts_with("DELETE")),
        "{calls:?}"
    );
    assert!(
        calls.contains(&format!("GET {GRAYLOG_DEFINITION}")),
        "{calls:?}"
    );
}

/// The Datadog staging copy.
const DATADOG_COPY: &str = "q7x-2mf-k9d";
const DATADOG_RULE: &str = "/api/v2/security_monitoring/rules/q7x-2mf-k9d";

/// A Datadog org holding the custom rule [`DATADOG_COPY`], its marker the
/// tag `opentide_uuid:<marker>`.
fn datadog(marker: &str) -> Tenant {
    let rule = json!({"id": DATADOG_COPY, "name": "Staged rule", "isDefault": false,
        "isDeleted": false, "tags": [format!("opentide_uuid:{marker}")]});
    Tenant::new(
        move |request| match (request.method.as_str(), request.url.path()) {
            ("GET", DATADOG_RULE) => ok(&rule),
            ("DELETE", DATADOG_RULE) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        },
    )
}

/// Runs the command on a Datadog record against *org*.
fn retire_datadog(org: &Tenant) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "datadog",
        &format!(
            "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \
             \"$DD_APP_KEY\"\napi_url = \"{}/\"\n",
            org.server.uri()
        ),
    );
    let record = write_record(ws.path(), "datadog", DATADOG_COPY);
    let report = retire(
        ws.path(),
        &[
            ("DD_API_KEY".to_owned(), "api".to_owned()),
            ("DD_APP_KEY".to_owned(), "app".to_owned()),
        ],
    );
    (report, record, ws)
}

/// A Datadog copy whose tags hold the rule's marker is read by its id, then
/// deleted, and its record removed.
#[test]
fn datadog_deletes_a_closed_changes_marked_copy() {
    let org = datadog(UUID);
    let (report, record, _ws) = retire_datadog(&org);
    assert_deleted(&report, DATADOG_COPY, &record);
    assert_eq!(
        org.calls(),
        [
            format!("GET {DATADOG_RULE}"),
            format!("DELETE {DATADOG_RULE}")
        ]
    );
}

/// A Datadog copy with another rule's marker is only read: left, and the
/// record forgets it.
#[test]
fn datadog_leaves_a_copy_with_another_rules_marker() {
    let org = datadog(OTHER);
    let (report, record, _ws) = retire_datadog(&org);
    assert_left(&report, DATADOG_COPY, &record);
    assert_eq!(org.calls(), [format!("GET {DATADOG_RULE}")]);
}

/// The Exabeam staging copy.
const EXABEAM_COPY: &str = "7a1b2c3d-0000-4000-8000-00000000000a";
const EXABEAM_RULE: &str = "/correlation-rules/v2/rules/7a1b2c3d-0000-4000-8000-00000000000a";

/// An Exabeam tenant holding the correlation rule [`EXABEAM_COPY`], whose
/// description ends with the marker of *marker*, with its token endpoint.
fn exabeam(marker: &str) -> Tenant {
    let rule = json!({"id": EXABEAM_COPY, "name": "Staged rule",
        "description": format!("Finds X.\nopentide: {marker}\n")});
    Tenant::new(
        move |request| match (request.method.as_str(), request.url.path()) {
            ("POST", "/auth/v1/token") => ok(&json!({
            "access_token": "t1", "token_type": "Bearer", "expires_in": 14400})),
            ("GET", EXABEAM_RULE) => ok(&rule),
            ("DELETE", EXABEAM_RULE) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        },
    )
}

/// Runs the command on an Exabeam record against *tenant*.
fn retire_exabeam(tenant: &Tenant) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "exabeam",
        &format!(
            "region = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\nclient_secret = \
             \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"{}/\"\n",
            tenant.server.uri()
        ),
    );
    let record = write_record(ws.path(), "exabeam", EXABEAM_COPY);
    let report = retire(
        ws.path(),
        &[
            ("EXABEAM_CLIENT_ID".to_owned(), "id".to_owned()),
            ("EXABEAM_CLIENT_SECRET".to_owned(), "secret".to_owned()),
        ],
    );
    (report, record, ws)
}

/// An Exabeam copy whose description ends with the rule's marker is read by
/// its id, then deleted, and its record removed.
#[test]
fn exabeam_deletes_a_closed_changes_marked_copy() {
    let tenant = exabeam(UUID);
    let (report, record, _ws) = retire_exabeam(&tenant);
    assert_deleted(&report, EXABEAM_COPY, &record);
    assert_eq!(
        tenant.calls(),
        [
            "POST /auth/v1/token".to_owned(),
            format!("GET {EXABEAM_RULE}"),
            format!("DELETE {EXABEAM_RULE}"),
        ]
    );
}

/// An Exabeam copy with another rule's marker is only read: left, and the
/// record forgets it.
#[test]
fn exabeam_leaves_a_copy_with_another_rules_marker() {
    let tenant = exabeam(OTHER);
    let (report, record, _ws) = retire_exabeam(&tenant);
    assert_left(&report, EXABEAM_COPY, &record);
    assert_eq!(
        tenant.calls(),
        [
            "POST /auth/v1/token".to_owned(),
            format!("GET {EXABEAM_RULE}")
        ]
    );
}

/// The Sysdig staging copy.
const SYSDIG_COPY: &str = "4200";
const SYSDIG_RULE: &str = "/api/secure/rules/4200";
const SYSDIG_POLICIES: &str = "/api/v2/policies";
const SYSDIG_POLICY: &str = "/api/v2/policies/7";
const SYSDIG_LOOKUP: &str = "/api/secure/rules/groups";

/// A Sysdig tenant holding the custom rule [`SYSDIG_COPY`], its marker the
/// tag `opentide_uuid:<marker>`, alone of its name, and the policy 7 that
/// names it until the name is taken out.
fn sysdig(marker: &str) -> Tenant {
    let rule = json!({"id": 4200, "name": "Staged rule", "origin": "Secure UI",
        "details": {"append": false}, "tags": [format!("opentide_uuid:{marker}")]});
    let policy = std::sync::Mutex::new(json!({"id": 7, "name": "lab policy", "type": "falco",
        "version": 1, "ruleNames": ["Staged rule"],
        "rules": [{"ruleName": "Staged rule", "enabled": true}]}));
    Tenant::new(move |request| {
        let mut policy = policy.lock().unwrap();
        match (request.method.as_str(), request.url.path()) {
            ("GET", SYSDIG_RULE) => ok(&rule),
            ("GET", SYSDIG_LOOKUP) => ok(&json!([rule])),
            ("GET", SYSDIG_POLICIES) => ok(&json!([*policy])),
            ("GET", SYSDIG_POLICY) => ok(&policy),
            ("PUT", SYSDIG_POLICY) => {
                *policy = request.body_json().unwrap();
                ok(&policy)
            }
            ("DELETE", SYSDIG_RULE) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        }
    })
}

/// Runs the command on a Sysdig record, its binding *binding*, against
/// *tenant*.
fn retire_sysdig(tenant: &Tenant, binding: &Value) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "sysdig",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            tenant.server.uri()
        ),
    );
    let record = write_binding(ws.path(), "sysdig", binding);
    let report = retire(
        ws.path(),
        &[("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())],
    );
    (report, record, ws)
}

/// The binding of a staged Sysdig rule, in policy 7.
fn sysdig_binding() -> Value {
    json!({"id": SYSDIG_COPY, "name": "Staged rule", "policies": [7]})
}

/// A Sysdig copy whose tags hold the rule's marker is read by its id, taken
/// out of the policy that names it, then deleted, and its record removed.
#[test]
fn sysdig_deletes_a_closed_changes_marked_copy() {
    let tenant = sysdig(UUID);
    let (report, record, _ws) = retire_sysdig(&tenant, &sysdig_binding());
    assert_deleted(&report, SYSDIG_COPY, &record);
    assert_eq!(
        tenant.calls(),
        [
            format!("GET {SYSDIG_RULE}"),
            format!("GET {SYSDIG_LOOKUP}?name=Staged+rule"),
            format!("GET {SYSDIG_POLICIES}"),
            format!("GET {SYSDIG_POLICY}"),
            format!("PUT {SYSDIG_POLICY}"),
            format!("GET {SYSDIG_POLICY}"),
            format!("DELETE {SYSDIG_RULE}"),
        ]
    );
}

/// A Sysdig copy with another rule's marker is only read: left, and the
/// record forgets it.
#[test]
fn sysdig_leaves_a_copy_with_another_rules_marker() {
    let tenant = sysdig(OTHER);
    let (report, record, _ws) = retire_sysdig(&tenant, &sysdig_binding());
    assert_left(&report, SYSDIG_COPY, &record);
    assert_eq!(tenant.calls(), [format!("GET {SYSDIG_RULE}")]);
}

/// #4606: while the shard's binding on a `RELEASE` tenant of the same backend
/// still replaces a rule, production has not finished a rename there: a copy
/// a closed change recorded is kept, with nothing sent, until it has.
#[test]
fn sysdig_keeps_a_copy_until_production_finishes_a_rename_on_its_backend() {
    for unfinished in [true, false] {
        let tenant = sysdig(UUID);
        let setup = format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            tenant.server.uri()
        );
        let ws = workspace(
            "sysdig",
            &format!(
                "{setup}\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n\
                 [tenants.setup]\n{setup}"
            ),
        );
        let shards = ws.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&shards).unwrap();
        let mut binding = json!({"id": "4300", "name": "Renamed", "policies": [7]});
        if unfinished {
            binding["replaces"] = json!("4299");
            binding["replaces_name"] = json!("Older");
        }
        let shard = json!({"schema": "deployment.state::1.0", "object_uuid": UUID,
            "platforms": {"sysdig": {"production": binding}}});
        std::fs::write(shards.join(format!("{UUID}.json")), shard.to_string()).unwrap();
        let rules = ws.path().join("objects/rules");
        std::fs::create_dir_all(&rules).unwrap();
        std::fs::write(rules.join(".gitkeep"), "").unwrap();
        git(ws.path(), &["add", "-A"]);
        git(ws.path(), &["commit", "-q", "-m", "shard"]);
        git(
            ws.path(),
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        let record = write_binding(ws.path(), "sysdig", &sysdig_binding());
        let report = retire(
            ws.path(),
            &[("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())],
        );
        if unfinished {
            assert!(record.exists(), "{report:?}");
            assert_eq!(tenant.calls(), Vec::<String>::new());
            assert!(
                format!("{report:?}").contains("production has not finished"),
                "{report:?}"
            );
        } else {
            assert_deleted(&report, SYSDIG_COPY, &record);
        }
    }
}

/// #4534 review: a pull request's rerun can record a binding of the id the
/// shard binds (a take back whose `DELETE` of the change's own rule landed
/// but went unanswered adopts the shard's rule by its marker). When that
/// change closes, the shard's rule is production's: nothing is sent, and the
/// record's binding is forgotten without a delete.
#[test]
fn sysdig_never_deletes_the_rule_the_shard_binds_through_a_record() {
    let tenant = sysdig(UUID);
    let ws = workspace(
        "sysdig",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            tenant.server.uri()
        ),
    );
    let shards = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(
        shards.join(format!("{UUID}.json")),
        format!(
            "{{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"{UUID}\", \
             \"platforms\": {{\"sysdig\": {{\"lab\": {{\"id\": \"{SYSDIG_COPY}\", \
             \"name\": \"Staged rule\", \"policies\": [7]}}}}}}}}\n"
        ),
    )
    .unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "shard"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    let record = write_binding(ws.path(), "sysdig", &sysdig_binding());
    let report = retire(
        ws.path(),
        &[("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())],
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(tenant.calls().is_empty(), "{:?}", tenant.calls());
    assert!(!record.exists());
    for entry in entries(&report, "staging_retired") {
        assert_ne!(field(entry, "outcome"), "deleted", "{report:?}");
    }
}

/// A Sysdig tuning, which carries no marker, is checked by its binding,
/// which says it is one, and only deleted.
#[test]
fn sysdig_deletes_a_closed_changes_tuning() {
    let rule = json!({"id": 4200, "name": "Staged rule", "origin": "Secure UI",
        "details": {"append": true}, "tags": []});
    let tenant = Tenant::new(
        move |request| match (request.method.as_str(), request.url.path()) {
            ("GET", SYSDIG_RULE) => ok(&rule),
            ("DELETE", SYSDIG_RULE) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        },
    );
    let binding = json!({"id": SYSDIG_COPY, "name": "Staged rule", "policies": [],
        "tuning": true});
    let (report, record, _ws) = retire_sysdig(&tenant, &binding);
    assert_deleted(&report, SYSDIG_COPY, &record);
    assert_eq!(
        tenant.calls(),
        [
            format!("GET {SYSDIG_RULE}"),
            format!("DELETE {SYSDIG_RULE}")
        ]
    );
}

/// On a tenant that accepts `RELEASE`, a rule under `duplicates` that the
/// next production run takes back is neither deleted nor forgotten: the tip
/// deploys its name, by the rule's own name or the block's. Under another
/// name, as a tuning, or to delete, the tip does not deploy it, and it is
/// deleted (deployment-state 1.39).
#[test]
fn sysdig_keeps_a_duplicate_production_is_about_to_take_back() {
    for (name, status, block, kept) in [
        ("Staged rule", "PRODUCTION", "", true),
        ("Staged rule", "DISABLED", "", true),
        ("Staged rule", "REMOVED", "", false),
        ("Other rule", "PRODUCTION", "    name: Staged rule\n", true),
        ("Staged rule", "PRODUCTION", "    name: Other rule\n", false),
        (
            "Staged rule",
            "PRODUCTION",
            "    append_to_rule: Staged rule\n",
            false,
        ),
        ("Other rule", "PRODUCTION", "", false),
    ] {
        let tenant = sysdig(UUID);
        let ws = workspace(
            "sysdig",
            &format!(
                "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
                tenant.server.uri()
            ),
        );
        let config = ws
            .path()
            .join(".opentide/configurations/platforms/sysdig.toml");
        let text = std::fs::read_to_string(&config).unwrap();
        std::fs::write(
            &config,
            text.replace("[\"PREVIEW\"]", "[\"PREVIEW\", \"RELEASE\"]"),
        )
        .unwrap();
        let rules = ws.path().join("objects/rules");
        std::fs::create_dir_all(&rules).unwrap();
        std::fs::write(
            rules.join(format!("{UUID}.yaml")),
            format!(
                "name: {name}\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
                 created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A \
                 rule.\nresponse:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    \
                 status: {status}\n    condition: spawned_process\n{block}"
            ),
        )
        .unwrap();
        git(ws.path(), &["add", "-A"]);
        git(ws.path(), &["commit", "-q", "-m", "release"]);
        git(
            ws.path(),
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        let bound = json!({"id": "4300", "name": "Third rule", "policies": []});
        let record = write_binding(ws.path(), "sysdig", &bound);
        let text = std::fs::read_to_string(&record).unwrap();
        let mut value: Value = serde_json::from_str(&text).unwrap();
        value["duplicates"] = json!({"sysdig": {"lab": [sysdig_binding()]}});
        // The binding's change is still open.
        for change in value["changes"]["sysdig"]["lab"].as_array_mut().unwrap() {
            change["number"] = 99.into();
        }
        std::fs::write(&record, value.to_string()).unwrap();
        let report = retire(
            ws.path(),
            &[("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())],
        );
        let retired = entries(&report, "staging_retired");
        assert_eq!(
            retired.len(),
            usize::from(!kept),
            "{name} {status} {block}: {report:?}"
        );
        assert_eq!(
            std::fs::read_to_string(&record)
                .unwrap()
                .contains(SYSDIG_COPY),
            kept,
            "{name} {status} {block}"
        );
        let deleted = tenant.calls().contains(&format!("DELETE {SYSDIG_RULE}"));
        assert_eq!(deleted, !kept, "{name} {status} {block}");
    }
}

const SYSDIG_OLD: &str = "/api/secure/rules/4100";

/// A Sysdig tenant after a rename: the staging copy [`SYSDIG_COPY`] and the
/// rule 4100 it replaces, named `Old rule` and a tuning when *old_tuning*,
/// both marked as [`UUID`]'s, and policy 7 naming both.
fn sysdig_renamed(old_tuning: bool) -> Tenant {
    let marker = vec![format!("opentide_uuid:{UUID}")];
    let new = json!({"id": 4200, "name": "Staged rule", "origin": "Secure UI",
        "details": {"append": false}, "tags": marker});
    let old_tags = if old_tuning { Vec::new() } else { marker };
    let old = json!({"id": 4100, "name": "Old rule", "origin": "Secure UI",
        "details": {"append": old_tuning}, "tags": old_tags});
    let policy = std::sync::Mutex::new(json!({"id": 7, "name": "lab policy", "type": "falco",
        "version": 1, "ruleNames": ["Old rule", "Staged rule"],
        "rules": [{"ruleName": "Old rule", "enabled": true},
            {"ruleName": "Staged rule", "enabled": true}]}));
    Tenant::new(move |request| {
        let mut policy = policy.lock().unwrap();
        let named = request
            .url
            .query_pairs()
            .find(|(key, _)| key == "name")
            .map(|(_, name)| name.into_owned());
        match (request.method.as_str(), request.url.path()) {
            ("GET", SYSDIG_RULE) => ok(&new),
            ("GET", SYSDIG_OLD) => ok(&old),
            ("GET", SYSDIG_LOOKUP) => match named.as_deref() {
                Some("Staged rule") => ok(&json!([new])),
                Some("Old rule") => ok(&json!([old])),
                _ => ResponseTemplate::new(599),
            },
            ("GET", SYSDIG_POLICIES) => ok(&json!([*policy])),
            ("GET", SYSDIG_POLICY) => ok(&policy),
            ("PUT", SYSDIG_POLICY) => {
                *policy = request.body_json().unwrap();
                ok(&policy)
            }
            ("DELETE", SYSDIG_RULE | SYSDIG_OLD) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        }
    })
}

/// A renamed Sysdig copy whose binding `replaces` a rule no shard binds:
/// the replaced rule is retired first under `replaces_name`, as a tuning
/// when `replaces_tuning` says so, then the copy, and the record removed.
#[test]
fn sysdig_retires_the_rule_a_binding_replaces_under_its_own_name_and_kind() {
    for old_tuning in [false, true] {
        let tenant = sysdig_renamed(old_tuning);
        let mut binding = json!({"id": SYSDIG_COPY, "name": "Staged rule", "policies": [7],
            "replaces": "4100", "replaces_name": "Old rule"});
        if old_tuning {
            binding["replaces_tuning"] = json!(true);
        }
        let (report, record, _ws) = retire_sysdig(&tenant, &binding);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        let retired: Vec<(&str, &str, &str)> = entries(&report, "staging_retired")
            .iter()
            .map(|entry| {
                (
                    field(entry, "id"),
                    field(entry, "held"),
                    field(entry, "outcome"),
                )
            })
            .collect();
        assert_eq!(
            retired,
            [
                ("4100", "replaced", "deleted"),
                (SYSDIG_COPY, "binding", "deleted"),
            ],
            "{old_tuning}"
        );
        assert!(!record.exists());
        // The old rule leaves policy 7 under its own name, unless it is a
        // tuning; the policies are listed once for the run.
        let mut old = vec![format!("GET {SYSDIG_OLD}")];
        if !old_tuning {
            old.extend([
                format!("GET {SYSDIG_LOOKUP}?name=Old+rule"),
                format!("GET {SYSDIG_POLICIES}"),
                format!("GET {SYSDIG_POLICY}"),
                format!("PUT {SYSDIG_POLICY}"),
                format!("GET {SYSDIG_POLICY}"),
            ]);
        }
        old.push(format!("DELETE {SYSDIG_OLD}"));
        let mut new = vec![
            format!("GET {SYSDIG_RULE}"),
            format!("GET {SYSDIG_LOOKUP}?name=Staged+rule"),
        ];
        if old_tuning {
            new.push(format!("GET {SYSDIG_POLICIES}"));
        }
        new.extend([
            format!("GET {SYSDIG_POLICY}"),
            format!("PUT {SYSDIG_POLICY}"),
            format!("GET {SYSDIG_POLICY}"),
            format!("DELETE {SYSDIG_RULE}"),
        ]);
        assert_eq!(tenant.calls(), [old, new].concat(), "{old_tuning}");
    }
}

/// The HarfangLab YARA copy: the id the tenant gave it.
const HARFANGLAB_COPY: &str = "17";
const HARFANGLAB_FILE: &str = "/api/data/threat_intelligence/YaraFile/17/";

/// A HarfangLab tenant holding, at `path`, `rule` of its own source of that
/// kind, until it is deleted.
fn harfanglab(path: String, rule: Value) -> Tenant {
    Tenant::new(
        move |request| match (request.method.as_str(), request.url.path() == path) {
            ("GET", true) => ok(&rule),
            ("DELETE", true) => ResponseTemplate::new(204),
            _ => ResponseTemplate::new(599),
        },
    )
}

/// [`HARFANGLAB_COPY`] as the tenant answers it, its marker meta
/// `id = <marker>`.
fn harfanglab_file(marker: &str) -> Value {
    json!({"id": HARFANGLAB_COPY, "source_id": "yara-src",
        "content": format!("rule r {{ meta: id = \"{marker}\" condition: true }}")})
}

/// Runs the command on a HarfangLab record binding *id* against *server*.
fn retire_harfanglab(server: &Tenant, id: &str) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "harfanglab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsigma_source_id = \
             \"sigma-src\"\nyara_source_id = \"yara-src\"\n",
            server.server.uri()
        ),
    );
    let record = write_record(ws.path(), "harfanglab", id);
    let report = retire(
        ws.path(),
        &[
            ("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned()),
            ("NO_PROXY".to_owned(), "*".to_owned()),
        ],
    );
    (report, record, ws)
}

/// A HarfangLab YARA file that carries the rule's marker is read by its id
/// and deleted, and its record removed.
#[test]
fn harfanglab_deletes_a_closed_changes_marked_yara_file() {
    let server = harfanglab(HARFANGLAB_FILE.to_owned(), harfanglab_file(UUID));
    let (report, record, _ws) = retire_harfanglab(&server, HARFANGLAB_COPY);
    assert_deleted(&report, HARFANGLAB_COPY, &record);
    assert_eq!(
        server.calls(),
        [
            format!("GET {HARFANGLAB_FILE}"),
            format!("DELETE {HARFANGLAB_FILE}"),
        ]
    );
}

/// A HarfangLab YARA file with another rule's marker is only read: left, and
/// the record forgets it.
#[test]
fn harfanglab_leaves_a_yara_file_with_another_rules_marker() {
    let server = harfanglab(HARFANGLAB_FILE.to_owned(), harfanglab_file(OTHER));
    let (report, record, _ws) = retire_harfanglab(&server, HARFANGLAB_COPY);
    assert_left(&report, HARFANGLAB_COPY, &record);
    assert_eq!(server.calls(), [format!("GET {HARFANGLAB_FILE}")]);
}

/// A HarfangLab Sigma rule, recorded at its rule's UUID, is read there and
/// deleted, and its record removed.
#[test]
fn harfanglab_deletes_a_closed_changes_sigma_rule() {
    let path = format!("/api/data/threat_intelligence/SigmaRule/{UUID}/");
    let server = harfanglab(path.clone(), json!({"id": UUID, "source_id": "sigma-src"}));
    let (report, record, _ws) = retire_harfanglab(&server, UUID);
    assert_deleted(&report, UUID, &record);
    assert_eq!(
        server.calls(),
        [format!("GET {path}"), format!("DELETE {path}")]
    );
}

/// A HarfangLab `sigma` block's body.
const HARFANGLAB_SIGMA: &str = "    sigma:\n      logsource:\n        category: process_creation\n        \
     product: windows\n      selections:\n        - name: selection\n          field: Image\n          \
     value: cmd.exe\n      condition: selection\n";
/// A HarfangLab `yara` block's body.
const HARFANGLAB_YARA: &str = "    yara:\n      meta:\n        context: [file]\n        os: Windows\n      \
     strings: '$a = \"loader\"'\n      condition: $a\n";

/// Runs the command on a `RELEASE` tenant whose tip deploys the rule with a
/// HarfangLab block of *body*, its record holding *copy* as *held* (`binding`
/// or `duplicates`).
fn retire_harfanglab_release(server: &Tenant, body: &str, held: &str, copy: &str) -> Report {
    let (report, record, _ws) = retire_harfanglab_tip(server, body, held, copy, true);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(!record.exists(), "{report:?}");
    report
}

/// Runs the command with the tip's HarfangLab block of *body*, its record
/// holding *copy* as *held*, on `lab`, which accepts `RELEASE` when *release*.
/// A second tenant, `other`, of another backend, accepts both. The report,
/// the record's path and the workspace.
fn retire_harfanglab_tip(
    server: &Tenant,
    body: &str,
    held: &str,
    copy: &str,
    release: bool,
) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "harfanglab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsigma_source_id = \
             \"sigma-src\"\nyara_source_id = \"yara-src\"\n",
            server.server.uri()
        ),
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/harfanglab.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let text = if release {
        text.replace("[\"PREVIEW\"]", "[\"PREVIEW\", \"RELEASE\"]")
    } else {
        text
    };
    let other = "\n[[tenants]]\nname = \"other\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
         [tenants.setup]\nurl = \"https://other.invalid\"\napi_token = \
         \"$HARFANGLAB_API_TOKEN\"\nsigma_source_id = \"sigma-src\"\nyara_source_id = \
         \"yara-src\"\n";
    std::fs::write(&config, text + other).unwrap();
    let rules = ws.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join(format!("{UUID}.yaml")),
        format!(
            "name: Staged rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A \
             rule.\nresponse:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    \
             status: PRODUCTION\n{body}"
        ),
    )
    .unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "release"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    let record = write_record(ws.path(), "harfanglab", copy);
    if held == "duplicates" {
        let mut value: Value =
            serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
        value["changes"] = json!({});
        value["platforms"] = json!({});
        value["duplicates"] = json!({"harfanglab": {"lab": [copy]}});
        std::fs::write(&record, value.to_string()).unwrap();
    }
    let report = retire(
        ws.path(),
        &[
            ("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned()),
            ("NO_PROXY".to_owned(), "*".to_owned()),
        ],
    );
    (report, record, ws)
}

/// On a `RELEASE` tenant a closed change's YARA file, bound or listed under
/// `duplicates`, is production's while the tip deploys the rule as a YARA
/// file, and not while the tip deploys it as a Sigma rule (harfanglab-1.0
/// 1.25): then it is deleted after the ownership check.
#[test]
fn harfanglab_deletes_a_yara_copy_while_the_tip_deploys_a_sigma_rule() {
    for held in ["binding", "duplicates"] {
        for (body, outcome, calls) in [
            (
                HARFANGLAB_SIGMA,
                "deleted",
                vec![
                    format!("GET {HARFANGLAB_FILE}"),
                    format!("DELETE {HARFANGLAB_FILE}"),
                ],
            ),
            (HARFANGLAB_YARA, "left", Vec::new()),
        ] {
            let server = harfanglab(HARFANGLAB_FILE.to_owned(), harfanglab_file(UUID));
            let report = retire_harfanglab_release(&server, body, held, HARFANGLAB_COPY);
            let retired = entries(&report, "staging_retired");
            assert_eq!(retired.len(), 1, "{held}: {report:?}");
            assert_eq!(field(&retired[0], "outcome"), outcome, "{held}: {report:?}");
            assert_eq!(field(&retired[0], "id"), HARFANGLAB_COPY);
            assert_eq!(server.calls(), calls, "{held} {outcome}");
        }
    }
}

/// A record from before YARA ids were stored holds the rule's UUID. On a
/// `RELEASE` tenant whose tip deploys the rule as a YARA file, both its reads
/// answer not found, and the YARA file the listing finds with the rule's
/// marker is production's: left, and the entry forgotten, nothing deleted
/// (harfanglab-1.0 1.27).
#[test]
fn harfanglab_leaves_productions_marked_file_for_a_uuid_record() {
    let sigma = format!("/api/data/threat_intelligence/SigmaRule/{UUID}/");
    let file = format!("/api/data/threat_intelligence/YaraFile/{UUID}/");
    let listing = "/api/data/threat_intelligence/YaraFile/";
    let not_found = json!({"detail": "Not found."});
    let page = json!({"count": 1, "next": null, "results": [harfanglab_file(UUID)]});
    let server = Tenant::new(
        move |request| match (request.method.as_str(), request.url.path()) {
            ("GET", path) if path == sigma || path == file => {
                ResponseTemplate::new(404).set_body_json(&not_found)
            }
            ("GET", path) if path == listing => ok(&page),
            _ => ResponseTemplate::new(599),
        },
    );
    let report = retire_harfanglab_release(&server, HARFANGLAB_YARA, "binding", UUID);
    let retired = entries(&report, "staging_retired");
    assert_eq!(retired.len(), 1, "{report:?}");
    assert_eq!(field(&retired[0], "outcome"), "left", "{report:?}");
    assert_eq!(field(&retired[0], "id"), UUID);
    let calls = server.calls();
    assert_eq!(calls.len(), 3, "{calls:?}");
    assert_eq!(
        calls[0],
        format!("GET /api/data/threat_intelligence/SigmaRule/{UUID}/")
    );
    assert_eq!(
        calls[1],
        format!("GET /api/data/threat_intelligence/YaraFile/{UUID}/")
    );
    assert!(
        calls[2].starts_with("GET /api/data/threat_intelligence/YaraFile/"),
        "{calls:?}"
    );
    assert!(
        !calls.iter().any(|call| call.starts_with("DELETE")),
        "{calls:?}"
    );
}

/// A tenant whose Sigma rule at the rule's UUID is not found, whose YARA file
/// there answers *file* (`None`: not found), and whose listing holds
/// *listed*, each with the rule's marker.
fn harfanglab_uuid(file: Option<Value>, listed: &[&str]) -> Tenant {
    let sigma = format!("/api/data/threat_intelligence/SigmaRule/{UUID}/");
    let at = format!("/api/data/threat_intelligence/YaraFile/{UUID}/");
    let listing = "/api/data/threat_intelligence/YaraFile/";
    let not_found = json!({"detail": "Not found."});
    let results: Vec<Value> = listed
        .iter()
        .map(|id| {
            json!({"id": id, "source_id": "yara-src",
                "content": format!("rule r {{ meta: id = \"{UUID}\" condition: true }}")})
        })
        .collect();
    let page = json!({"count": results.len(), "next": null, "results": results});
    Tenant::new(
        move |request| match (request.method.as_str(), request.url.path()) {
            ("GET", path) if path == sigma => ResponseTemplate::new(404).set_body_json(&not_found),
            ("GET", path) if path == at => match &file {
                Some(file) => ok(file),
                None => ResponseTemplate::new(404).set_body_json(&not_found),
            },
            ("GET", path) if path == listing => ok(&page),
            _ => ResponseTemplate::new(599),
        },
    )
}

/// A record holding the rule's UUID, whose YARA file answers at that address
/// with the rule's marker, on a `RELEASE` tenant whose tip deploys the rule
/// there as a YARA file: production's, left and the entry forgotten, nothing
/// deleted (harfanglab-1.0 1.28).
#[test]
fn harfanglab_leaves_productions_yara_file_at_the_uuid_address() {
    let file = json!({"id": UUID, "source_id": "yara-src",
        "content": format!("rule r {{ meta: id = \"{UUID}\" condition: true }}")});
    let server = harfanglab_uuid(Some(file), &[]);
    let report = retire_harfanglab_release(&server, HARFANGLAB_YARA, "binding", UUID);
    let retired = entries(&report, "staging_retired");
    assert_eq!(retired.len(), 1, "{report:?}");
    assert_eq!(field(&retired[0], "outcome"), "left", "{report:?}");
    assert_eq!(
        server.calls(),
        [
            format!("GET /api/data/threat_intelligence/SigmaRule/{UUID}/"),
            format!("GET /api/data/threat_intelligence/YaraFile/{UUID}/"),
        ]
    );
}

/// The Splunk staging copy: the saved search's name.
const SPLUNK_COPY: &str = "Staged rule";
const SPLUNK_SAVED: &str = "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/";
const SPLUNK_SEARCH: &str =
    "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/Staged+rule";
/// The Splunk token of the replay, redacted in its requests.
const SPLUNK_SECRET: &str = "replayed-splunk-token";

/// A Splunk answer: *status*, and *body* as JSON when it is an object, else
/// as text (Splunk's XML).
type SplunkAnswer = (u16, Value);

/// Splunk's JSON answer holding the saved search *name* with *content*.
fn splunk_entry(name: &str, content: &Value) -> SplunkAnswer {
    (200, json!({"entry": [{"name": name, "content": content}]}))
}

/// [`SPLUNK_COPY`] with the description *description*.
fn splunk_described(description: &str) -> SplunkAnswer {
    splunk_entry(
        SPLUNK_COPY,
        &json!({"description": description, "search": "index=x"}),
    )
}

/// Splunk's own not-found, in JSON (the read's `output_mode=json`).
fn splunk_missing_json() -> SplunkAnswer {
    (
        404,
        json!({"messages": [{"type": "ERROR",
        "text": "Could not find object id=Staged rule"}]}),
    )
}

/// Splunk's own not-found, in XML (the `DELETE`'s).
fn splunk_missing_xml() -> SplunkAnswer {
    (
        404,
        Value::from(
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<response>\n  <messages>\n    \
        <msg type=\"ERROR\">Could not find object id=Staged rule</msg>\n  </messages>\n</response>\n",
        ),
    )
}

/// Runs the command on a Splunk record of [`SPLUNK_COPY`] against a replay
/// whose read of it answers *read* and, when *delete* is some, whose
/// `DELETE` answers that.
fn retire_splunk(read: SplunkAnswer, delete: Option<SplunkAnswer>) -> Replayed {
    retire_splunk_named(SPLUNK_COPY, "Staged+rule", read, delete, false)
}

/// [`retire_splunk`] on the saved search *name*, `encoded` in its URL, and,
/// when *second*, a second record ([`OTHER`]'s, binding `Other rule`),
/// whose read the replay does not hold.
fn retire_splunk_named(
    name: &str,
    encoded: &str,
    read: SplunkAnswer,
    delete: Option<SplunkAnswer>,
    second: bool,
) -> Replayed {
    let search = format!("{SPLUNK_SAVED}{encoded}");
    let cassette =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/cassettes/splunk/deploy.json");
    let mut cassette = Cassette::parse(&std::fs::read_to_string(cassette).unwrap()).unwrap();
    let template = cassette.interactions[0].clone();
    let answer = |method: &str, url: String, (status, body): SplunkAnswer| {
        let mut interaction = template.clone();
        interaction.request.method = method.into();
        interaction.request.url = url;
        interaction.response.status = status;
        let (kind, text) = match body {
            Value::String(text) => ("text/xml", text),
            other => ("application/json", other.to_string()),
        };
        interaction.response.headers = vec![("content-type".to_owned(), kind.to_owned())];
        interaction.response.body = Body::Text(text);
        interaction
    };
    let mut interactions = vec![answer("GET", format!("{search}?output_mode=json"), read)];
    if let Some(delete) = delete {
        interactions.push(answer("DELETE", search.clone(), delete));
    }
    cassette.interactions = interactions;
    let proxy = Proxy::start(
        Mode::Replay { cassette },
        Redaction::new([SPLUNK_SECRET.to_owned()]),
    )
    .unwrap();
    let mut ca = tempfile::NamedTempFile::new().unwrap();
    ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
    let mut env = proxy.client_env(ca.path().to_str().unwrap());
    env.push(("SPLUNK_TOKEN".to_owned(), SPLUNK_SECRET.to_owned()));
    let ws = workspace(
        "splunk",
        "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\n",
    );
    let record = write_record(ws.path(), "splunk", name);
    if second {
        let binding = serde_json::to_string(name).unwrap();
        let other = std::fs::read_to_string(&record)
            .unwrap()
            .replace(UUID, OTHER)
            .replace(&format!("\"lab\": {binding}"), "\"lab\": \"Other rule\"");
        assert!(other.contains("Other rule"), "{other}");
        std::fs::write(record.with_file_name(format!("{OTHER}.json")), other).unwrap();
    }
    let report = retire(ws.path(), &env);
    Replayed {
        report,
        record,
        calls: proxy
            .requests()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url))
            .collect(),
        mismatches: proxy.verify().len(),
        _ws: ws,
    }
}

/// A saved search whose description's last non-empty line is the rule's
/// marker is read, then deleted, and its record removed.
#[test]
fn splunk_deletes_a_closed_changes_marked_copy() {
    let marked = format!("Finds X.\n\nopentide rule {UUID}\n\n");
    let run = retire_splunk(splunk_described(&marked), Some((200, json!({}))));
    assert_deleted(&run.report, SPLUNK_COPY, &run.record);
    assert_eq!(
        run.calls,
        [
            format!("GET {SPLUNK_SEARCH}?output_mode=json"),
            format!("DELETE {SPLUNK_SEARCH}"),
        ]
    );
    assert_eq!(run.mismatches, 0);
}

/// A saved search of that name without its rule's marker (another uuid,
/// another last line, the marker in another case, no description) is only
/// read:
/// left, and the record forgets it.
#[test]
fn splunk_leaves_a_copy_without_its_rules_marker() {
    for read in [
        splunk_described(&format!("Finds X.\n\nopentide rule {OTHER}")),
        splunk_described(&format!("opentide rule {UUID}\nWritten by hand.")),
        splunk_described(&format!("OpenTide Rule {UUID}")),
        splunk_entry(SPLUNK_COPY, &json!({"search": "index=x"})),
    ] {
        let run = retire_splunk(read, None);
        assert_left(&run.report, SPLUNK_COPY, &run.record);
        assert_eq!(run.calls, [format!("GET {SPLUNK_SEARCH}?output_mode=json")]);
        assert_eq!(run.mismatches, 0);
    }
}

/// Splunk's own not-found to the read is gone, with no `DELETE`; to the
/// `DELETE`, gone too.
#[test]
fn splunk_counts_its_own_not_found_as_gone() {
    let run = retire_splunk(splunk_missing_json(), None);
    assert_deleted(&run.report, SPLUNK_COPY, &run.record);
    assert_eq!(run.calls.len(), 1, "{:?}", run.calls);
    let marked = format!("opentide rule {UUID}");
    let run = retire_splunk(splunk_described(&marked), Some(splunk_missing_xml()));
    assert_deleted(&run.report, SPLUNK_COPY, &run.record);
    assert_eq!(run.mismatches, 0);
}

/// Any other `404` is the route's (a wrong app), and a refused `DELETE`
/// fails too: the copy is kept for the next run.
#[test]
fn splunk_keeps_a_copy_behind_a_route_404_or_a_refused_delete() {
    let route = (
        404,
        json!({"messages": [{"type": "ERROR", "text": "Action forbidden."}]}),
    );
    let run = retire_splunk(route, None);
    assert_kept(&run.report, &run.record, "404");
    assert_kept(
        &run.report,
        &run.record,
        "\"Staged rule\" in /servicesNS/nobody/search/ of tenant \"lab\"",
    );
    assert_eq!(run.calls.len(), 1, "{:?}", run.calls);
    assert_eq!(run.mismatches, 0);
    let marked = format!("opentide rule {UUID}");
    let run = retire_splunk(splunk_described(&marked), Some((500, json!({}))));
    assert_kept(&run.report, &run.record, "500");
    assert_eq!(run.calls.len(), 2, "{:?}", run.calls);
    assert_eq!(run.mismatches, 0);
    // A `DELETE` answered with another `2xx` than `200` is not deleted.
    let run = retire_splunk(splunk_described(&marked), Some((202, json!({}))));
    assert_kept(&run.report, &run.record, "202");
    assert_eq!(run.mismatches, 0);
}

/// A `200` that is not that saved search (another name, two entries, no
/// `content`, no `entry`) proves nothing: kept, and nothing is deleted.
#[test]
fn splunk_keeps_a_copy_whose_read_is_not_that_saved_search() {
    let marked = json!({"description": format!("opentide rule {UUID}")});
    for read in [
        splunk_entry("Staged rule 2", &marked),
        (
            200,
            json!({"entry": [{"name": SPLUNK_COPY, "content": marked},
            {"name": SPLUNK_COPY, "content": marked}]}),
        ),
        (200, json!({"entry": [{"name": SPLUNK_COPY}]})),
        (200, json!({})),
    ] {
        let run = retire_splunk(read, None);
        assert_kept(&run.report, &run.record, "not that saved search");
        assert_eq!(run.calls.len(), 1, "{:?}", run.calls);
        assert_eq!(run.mismatches, 0);
    }
}

/// A not-found that is not this saved search's (another object named, a
/// message of another type than `ERROR`, the bare words with no id) is the
/// route's: the copy is kept, in JSON and in XML, on the read and on the
/// `DELETE`.
#[test]
fn splunk_keeps_a_copy_behind_a_not_found_naming_another_object() {
    let json_message =
        |kind: &str, text: &str| (404, json!({"messages": [{"type": kind, "text": text}]}));
    let xml_message = |text: &str| {
        (
            404,
            Value::from(format!(
                "<response><messages><msg type=\"ERROR\">{text}</msg></messages></response>"
            )),
        )
    };
    for read in [
        json_message("ERROR", "Could not find object id=Other rule"),
        json_message("ERROR", "Could not find object id=Staged rule 2"),
        json_message("WARN", "Could not find object id=Staged rule"),
        json_message("ERROR", "Could not find object"),
        xml_message("Could not find object id=Other rule"),
    ] {
        let run = retire_splunk(read.clone(), None);
        assert_kept(&run.report, &run.record, "HTTP 404");
        assert_eq!(run.calls.len(), 1, "{read:?}: {:?}", run.calls);
        assert_eq!(run.mismatches, 0);
    }
    // The words with another status than 404 are not the not-found.
    let run = retire_splunk(
        (
            200,
            json!({"messages": [{"type": "ERROR", "text": "Could not find object id=Staged rule"}]}),
        ),
        None,
    );
    assert_kept(&run.report, &run.record, "is not that saved search");
    assert_eq!(run.calls.len(), 1, "{:?}", run.calls);
    let marked = format!("opentide rule {UUID}");
    let run = retire_splunk(
        splunk_described(&marked),
        Some(xml_message("Could not find object id=Other rule")),
    );
    assert_kept(&run.report, &run.record, "HTTP 404");
    assert_eq!(run.calls.len(), 2, "{:?}", run.calls);
    assert_eq!(run.mismatches, 0);
}

/// A refused token fails the tenant: the next record's saved search on it
/// is not asked for.
#[test]
fn splunk_fails_the_tenant_on_a_refused_token() {
    let refused = (
        401,
        json!({"messages": [{"type": "WARN", "text": "call not properly authenticated"}]}),
    );
    let run = retire_splunk_named(SPLUNK_COPY, "Staged+rule", refused, None, true);
    assert_eq!(
        run.report.outcome.exit_code,
        ExitCode::Failure,
        "{:?}",
        run.report
    );
    assert!(run.record.exists());
    assert_eq!(
        entries(&run.report, "staging_retire_failed").len(),
        2,
        "{:?}",
        run.report
    );
    assert_eq!(run.calls, [format!("GET {SPLUNK_SEARCH}?output_mode=json")]);
    assert_eq!(run.mismatches, 0);
}

/// A name with reserved characters is URL-encoded in the path, as deploy
/// encodes it, and compared to the answer's name as recorded.
#[test]
fn splunk_encodes_the_saved_searchs_name() {
    let name = "a/b & c?é";
    let encoded = "a%2Fb+%26+c%3F%C3%A9";
    let read = splunk_entry(
        name,
        &json!({"description": format!("opentide rule {UUID}")}),
    );
    let run = retire_splunk_named(name, encoded, read, Some((200, json!({}))), false);
    assert_deleted(&run.report, name, &run.record);
    assert_eq!(
        run.calls,
        [
            format!("GET {SPLUNK_SAVED}{encoded}?output_mode=json"),
            format!("DELETE {SPLUNK_SAVED}{encoded}"),
        ]
    );
    assert_eq!(run.mismatches, 0);
}

/// The Elastic rules route, and the `rule_id` query of [`UUID`]'s rule.
const ELASTIC_RULES: &str = "/api/detection_engine/rules";
const ELASTIC_QUERY: &str = "rule_id=00000000-0000-4000-8099-000000000201";

/// Kibana's own answer for a rule it does not hold.
fn kibana_not_found() -> ResponseTemplate {
    ResponseTemplate::new(404).set_body_json(json!({"status_code": 404,
        "message": format!("rule_id: \"{UUID}\" not found")}))
}

/// A Kibana whose rule `rule_id=`[`UUID`] reads as *read* (a status and
/// body), and whose `DELETE` of it answers `200`.
fn elastic(read: ResponseTemplate) -> Tenant {
    elastic_at("", read, ok(&json!({"rule_id": UUID})))
}

/// [`elastic`] under the path *prefix* (a space's `/s/<space>`), its
/// `DELETE` answered with *delete*.
fn elastic_at(prefix: &'static str, read: ResponseTemplate, delete: ResponseTemplate) -> Tenant {
    let rules = format!("{prefix}{ELASTIC_RULES}");
    Tenant::new(move |request| {
        if request.url.path() != rules || request.url.query() != Some(ELASTIC_QUERY) {
            return ResponseTemplate::new(599);
        }
        match request.method.as_str() {
            "GET" => read.clone(),
            "DELETE" => delete.clone(),
            _ => ResponseTemplate::new(599),
        }
    })
}

/// [`UUID`]'s rule as Kibana answers it, with *tags* and *extra* members.
fn elastic_rule(tags: &[&str], extra: &Value) -> ResponseTemplate {
    let mut rule = json!({"id": "8a9b0c", "rule_id": UUID, "name": "Staged rule",
        "tags": tags, "immutable": false, "rule_source": {"type": "internal"}});
    if let (Some(rule), Some(extra)) = (rule.as_object_mut(), extra.as_object()) {
        rule.extend(extra.clone());
    }
    ok(&rule)
}

/// Runs the command on an Elastic record of *binding* against *kibana*.
fn retire_elastic(kibana: &Tenant, binding: &str) -> (Report, PathBuf, tempfile::TempDir) {
    retire_elastic_with(kibana, binding, "", false)
}

/// [`retire_elastic`], the tenant's setup with *more*, and, when *second*,
/// a second record: [`OTHER`]'s, binding its own uuid, read after
/// [`UUID`]'s.
fn retire_elastic_with(
    kibana: &Tenant,
    binding: &str,
    more: &str,
    second: bool,
) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace(
        "elastic",
        &format!(
            "url = \"{}\"\napi_key = \"$ELASTIC_KEY\"\n{more}",
            kibana.server.uri()
        ),
    );
    let record = write_record(ws.path(), "elastic", binding);
    if second {
        let other = std::fs::read_to_string(&record)
            .unwrap()
            .replace(UUID, OTHER)
            .replace(
                &format!("\"lab\": \"{binding}\""),
                &format!("\"lab\": \"{OTHER}\""),
            );
        std::fs::write(record.with_file_name(format!("{OTHER}.json")), other).unwrap();
    }
    let report = retire(ws.path(), &[("ELASTIC_KEY".to_owned(), "key".to_owned())]);
    (report, record, ws)
}

/// The requests to the rule, as `METHOD`.
fn elastic_calls(kibana: &Tenant) -> Vec<String> {
    let rule = format!(" {ELASTIC_RULES}?{ELASTIC_QUERY}");
    kibana
        .calls()
        .iter()
        .map(|call| call.replace(&rule, ""))
        .collect()
}

/// A rule of the binding's `rule_id` with the marker tag `opentide` is read,
/// then deleted, and its record removed.
#[test]
fn elastic_deletes_a_closed_changes_marked_copy() {
    let kibana = elastic(elastic_rule(&["opentide", "Windows"], &json!({})));
    let (report, record, _ws) = retire_elastic(&kibana, UUID);
    assert_deleted(&report, UUID, &record);
    assert_eq!(elastic_calls(&kibana), ["GET", "DELETE"]);
}

/// A rule without the whole, lower-case tag `opentide` is only read: left.
#[test]
fn elastic_leaves_a_copy_without_the_marker_tag() {
    for tags in [&["OpenTide"][..], &["opentide-x", "Windows"], &[]] {
        let kibana = elastic(elastic_rule(tags, &json!({})));
        let (report, record, _ws) = retire_elastic(&kibana, UUID);
        assert_left(&report, UUID, &record);
        assert_eq!(elastic_calls(&kibana), ["GET"], "{tags:?}");
    }
}

/// An Elastic prebuilt rule is never deleted, the marker tag or not.
#[test]
fn elastic_leaves_a_prebuilt_rule() {
    for extra in [
        json!({"immutable": true}),
        json!({"rule_source": {"type": "external"}}),
    ] {
        let kibana = elastic(elastic_rule(&["opentide"], &extra));
        let (report, record, _ws) = retire_elastic(&kibana, UUID);
        assert_left_because(&report, UUID, &record, "prebuilt");
        assert_eq!(elastic_calls(&kibana), ["GET"], "{extra}");
    }
}

/// Kibana's own rule-not-found to the read is gone: nothing is deleted.
#[test]
fn elastic_counts_kibanas_rule_not_found_as_gone() {
    let kibana = elastic(kibana_not_found());
    let (report, record, _ws) = retire_elastic(&kibana, UUID);
    assert_deleted(&report, UUID, &record);
    assert_eq!(elastic_calls(&kibana), ["GET"]);
}

/// Any other `404` is the route's (a space that does not exist): the copy
/// fails, and the record keeps it.
#[test]
fn elastic_keeps_a_copy_behind_a_route_404() {
    let route = ResponseTemplate::new(404)
        .set_body_json(json!({"statusCode": 404, "error": "Not Found", "message": "Not Found"}));
    let kibana = elastic(route);
    let (report, record, _ws) = retire_elastic(&kibana, UUID);
    assert_kept(&report, &record, "HTTP 404");
    assert_eq!(elastic_calls(&kibana), ["GET"]);
}

/// A `200` that is not that rule (another `rule_id`, no `tags` array, not
/// an object) proves nothing: the copy fails, kept, and nothing is deleted.
#[test]
fn elastic_keeps_a_copy_whose_read_is_not_that_rule() {
    for read in [
        elastic_rule(&["opentide"], &json!({"rule_id": OTHER})),
        elastic_rule(&["opentide"], &json!({"tags": "opentide"})),
        ok(&json!({})),
        ResponseTemplate::new(200).set_body_string("<html>"),
    ] {
        let kibana = elastic(read);
        let (report, record, _ws) = retire_elastic(&kibana, UUID);
        assert_kept(&report, &record, "not that rule");
        assert_eq!(elastic_calls(&kibana), ["GET"]);
    }
}

/// A binding that is not the rule's own uuid is left with nothing sent.
#[test]
fn elastic_leaves_a_binding_that_is_not_the_rules_uuid() {
    let kibana = elastic(elastic_rule(&["opentide"], &json!({})));
    let (report, record, _ws) = retire_elastic(&kibana, OTHER);
    assert_left_because(&report, OTHER, &record, "not proven opentide's");
    assert!(kibana.calls().is_empty(), "{:?}", kibana.calls());
}

/// The `DELETE` of a checked rule: Kibana's own not-found is gone, any other
/// `404` (the route's) or a `500` fails the copy, which the record keeps.
#[test]
fn elastic_reads_the_answer_to_its_delete() {
    let marked = || elastic_rule(&["opentide"], &json!({}));
    let kibana = elastic_at("", marked(), kibana_not_found());
    let (report, record, _ws) = retire_elastic(&kibana, UUID);
    assert_deleted(&report, UUID, &record);
    assert_eq!(elastic_calls(&kibana), ["GET", "DELETE"]);
    for (status, why) in [(404, "HTTP 404"), (500, "HTTP 500")] {
        let answer = ResponseTemplate::new(status)
            .set_body_json(json!({"statusCode": status, "error": "Not Found"}));
        let kibana = elastic_at("", marked(), answer);
        let (report, record, _ws) = retire_elastic(&kibana, UUID);
        assert_kept(&report, &record, why);
        assert_eq!(elastic_calls(&kibana), ["GET", "DELETE"]);
    }
}

/// A refused key, to the read or to the delete, fails the tenant: the
/// next record's copy on it is not asked for.
#[test]
fn elastic_fails_the_tenant_on_a_refused_key() {
    let marked = || elastic_rule(&["opentide"], &json!({}));
    for (kibana, sent) in [
        (
            elastic_at("", ResponseTemplate::new(401), ResponseTemplate::new(599)),
            vec!["GET"],
        ),
        (
            elastic_at("", marked(), ResponseTemplate::new(403)),
            vec!["GET", "DELETE"],
        ),
    ] {
        let (report, record, _ws) = retire_elastic_with(&kibana, UUID, "", true);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
        assert!(record.exists());
        assert_eq!(
            entries(&report, "staging_retire_failed").len(),
            2,
            "{report:?}"
        );
        // Nothing asked of the second record's copy: its query would be
        // OTHER's, which no call names.
        assert_eq!(elastic_calls(&kibana), sent);
    }
}

/// A tenant of a space reads and deletes under `/s/<space>`.
#[test]
fn elastic_retires_in_the_tenants_space() {
    let kibana = elastic_at(
        "/s/detect-lab",
        elastic_rule(&["opentide"], &json!({})),
        ok(&json!({"rule_id": UUID})),
    );
    let (report, record, _ws) =
        retire_elastic_with(&kibana, UUID, "space = \"detect-lab\"\n", false);
    assert_deleted(&report, UUID, &record);
    let calls = kibana.calls();
    assert_eq!(
        calls,
        [
            format!("GET /s/detect-lab{ELASTIC_RULES}?{ELASTIC_QUERY}"),
            format!("DELETE /s/detect-lab{ELASTIC_RULES}?{ELASTIC_QUERY}"),
        ]
    );
}

/// The marked file a UUID record's listing finds is production's only on a
/// `RELEASE` tenant whose tip deploys the rule there as a YARA file, and only
/// alone (harfanglab-1.0 1.27, 1.28). Otherwise the entry is kept,
/// `staging_retire_failed`, and nothing is deleted: a tenant without
/// `RELEASE`, a tip whose YARA block targets another tenant, two marked files.
#[test]
fn harfanglab_keeps_a_uuid_record_whose_marked_file_is_not_proven_productions() {
    let other = HARFANGLAB_YARA.replacen("    yara:", "    tenants: [other]\n    yara:", 1);
    for (case, body, release, listed) in [
        ("no RELEASE", HARFANGLAB_YARA, false, &["17"][..]),
        ("another tenant", other.as_str(), true, &["17"][..]),
        ("two files", HARFANGLAB_YARA, true, &["17", "19"][..]),
    ] {
        let server = harfanglab_uuid(None, listed);
        let (report, record, _ws) = retire_harfanglab_tip(&server, body, "binding", UUID, release);
        assert_ne!(
            report.outcome.exit_code,
            ExitCode::Success,
            "{case}: {report:?}"
        );
        assert!(record.exists(), "{case}: {report:?}");
        assert!(
            entries(&report, "staging_retired").is_empty(),
            "{case}: {report:?}"
        );
        let failed = entries(&report, "staging_retire_failed");
        assert_eq!(failed.len(), 1, "{case}: {report:?}");
        assert_eq!(field(&failed[0], "outcome"), "failed", "{case}: {report:?}");
        assert_eq!(field(&failed[0], "id"), UUID);
        let calls = server.calls();
        assert!(
            !calls.iter().any(|call| call.starts_with("DELETE")),
            "{case}: {calls:?}"
        );
    }
}

/// A Sysdig copy whose name another rule also holds is read and looked up,
/// and nothing is written (sysdig-1.25, Retire one rule, step 1): the run
/// fails with `staging_retire_failed`, and the record keeps the entry for
/// the next run.
#[test]
fn sysdig_keeps_a_copy_whose_name_another_rule_holds() {
    let rule = json!({"id": 4200, "name": "Staged rule", "origin": "Secure UI",
        "details": {"append": false}, "tags": [format!("opentide_uuid:{UUID}")]});
    let other = json!({"id": 4300, "name": "Staged rule", "origin": "Sysdig",
        "details": {"append": false}, "tags": []});
    let tenant = Tenant::new(
        move |request| match (request.method.as_str(), request.url.path()) {
            ("GET", SYSDIG_RULE) => ok(&rule),
            ("GET", SYSDIG_LOOKUP) => ok(&json!([rule, other])),
            _ => ResponseTemplate::new(599),
        },
    );
    let (report, record, _ws) = retire_sysdig(&tenant, &sysdig_binding());
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    let failed = entries(&report, "staging_retire_failed");
    assert_eq!(failed.len(), 1, "{report:?}");
    assert_eq!(field(&failed[0], "outcome"), "failed");
    assert_eq!(field(&failed[0], "id"), SYSDIG_COPY);
    let message = field(&failed[0], "message");
    assert!(message.contains("with rule(s) 4300"), "{message}");
    let kept = std::fs::read_to_string(&record).unwrap();
    assert!(kept.contains(SYSDIG_COPY), "{kept}");
    assert_eq!(
        tenant.calls(),
        [
            format!("GET {SYSDIG_RULE}"),
            format!("GET {SYSDIG_LOOKUP}?name=Staged+rule"),
        ]
    );
}

/// The Sentinel rule's ARM URL, as the replay matches it.
fn sentinel_rule(id: &str) -> String {
    format!(
        "https://management.azure.com/subscriptions/sub-0001/resourceGroups/soc-rg/providers/\
         Microsoft.OperationalInsights/workspaces/soc%20workspace/providers/\
         Microsoft.SecurityInsights/alertRules/{id}?api-version=2025-10-01-preview"
    )
}

/// The Sentinel client secret of the replay, redacted in its requests.
const SENTINEL_SECRET: &str = "replayed-sentinel-secret";

/// ARM's own not-found for the rule [`UUID`].
fn arm_not_found() -> (u16, Value) {
    (
        404,
        json!({"error": {"code": "NotFound",
            "message": format!("Alert rule with id '{UUID}' was not found.")}}),
    )
}

/// Runs the command on a Sentinel record binding *binding* (and, when
/// *second*, a second record, [`OTHER`]'s, whose read the replay does not
/// hold), against a replay of the sign-in of `sentinel/deploy`, then the
/// read of the rule answered *read* and, when some, its `DELETE` answered
/// *delete*.
fn retire_sentinel(
    binding: &str,
    read: Option<(u16, Value)>,
    delete: Option<(u16, Value)>,
    second: bool,
) -> Replayed {
    let cassette =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/cassettes/sentinel/deploy.json");
    let mut cassette = Cassette::parse(&std::fs::read_to_string(cassette).unwrap()).unwrap();
    let template = cassette.interactions[6].clone();
    let answer = |method: &str, (status, body): (u16, Value)| {
        let mut interaction = template.clone();
        interaction.request.method = method.into();
        interaction.request.url = sentinel_rule(binding);
        interaction.response.status = status;
        interaction.response.headers =
            vec![("content-type".to_owned(), "application/json".to_owned())];
        interaction.response.body = Body::Text(match body {
            Value::String(text) => text,
            other => other.to_string(),
        });
        interaction
    };
    let mut interactions = vec![
        cassette.interactions[0].clone(),
        cassette.interactions[1].clone(),
    ];
    interactions.extend(read.map(|read| answer("GET", read)));
    interactions.extend(delete.map(|delete| answer("DELETE", delete)));
    cassette.interactions = interactions;
    let proxy = Proxy::start(
        Mode::Replay { cassette },
        Redaction::new([SENTINEL_SECRET.to_owned()]),
    )
    .unwrap();
    let mut ca = tempfile::NamedTempFile::new().unwrap();
    ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
    let mut env = proxy.client_env(ca.path().to_str().unwrap());
    env.push(("AZURE_CLIENT_SECRET".to_owned(), SENTINEL_SECRET.to_owned()));
    let ws = workspace(
        "sentinel",
        "resource_group = \"soc-rg\"\nworkspace_name = \"soc workspace\"\nworkspace_id = \
         \"11111111-2222-4333-8444-555555555555\"\nazure_tenant_id = \"contoso-tenant-id\"\n\
         azure_subscription_id = \"sub-0001\"\nazure_client_id = \"opentide-app-id\"\n\
         azure_client_secret = \"$AZURE_CLIENT_SECRET\"\n",
    );
    let record = write_record(ws.path(), "sentinel", binding);
    if second {
        let other = std::fs::read_to_string(&record)
            .unwrap()
            .replace(UUID, OTHER);
        std::fs::write(record.with_file_name(format!("{OTHER}.json")), other).unwrap();
    }
    let report = retire(ws.path(), &env);
    Replayed {
        report,
        record,
        calls: proxy
            .requests()
            .iter()
            .filter(|request| request.url.starts_with("https://management.azure.com/"))
            .map(|request| request.method.clone())
            .collect(),
        mismatches: proxy.verify().len(),
        _ws: ws,
    }
}

/// A rule of a kind deploy writes, read as that rule, is deleted; ARM
/// answers the `DELETE` `200` or `204`, and a read that answers no `name`
/// is that rule too.
#[test]
fn sentinel_deletes_a_closed_changes_copy() {
    for (read, deleted) in [
        (json!({"name": UUID, "kind": "Scheduled"}), 200),
        (json!({"name": UUID, "kind": "NRT", "properties": {}}), 204),
        (json!({"kind": "Scheduled"}), 200),
    ] {
        let run = retire_sentinel(UUID, Some((200, read)), Some((deleted, json!(""))), false);
        assert_deleted(&run.report, UUID, &run.record);
        assert_eq!(run.calls, ["GET", "DELETE"]);
        assert_eq!(run.mismatches, 0);
    }
}

/// A rule of a kind deploy never writes is only read: left, and the record
/// forgets it.
#[test]
fn sentinel_leaves_a_rule_of_another_kind() {
    for kind in [
        "Fusion",
        "MicrosoftSecurityIncidentCreation",
        "scheduled",
        "nrt",
    ] {
        let read = json!({"name": UUID, "kind": kind});
        let run = retire_sentinel(UUID, Some((200, read)), None, false);
        assert_left_because(&run.report, UUID, &run.record, "not proven opentide's");
        assert_eq!(run.calls, ["GET"]);
        assert_eq!(run.mismatches, 0);
    }
}

/// ARM's own not-found to the read is gone, with no `DELETE`; to the
/// `DELETE`, gone too.
#[test]
fn sentinel_counts_arms_not_found_as_gone() {
    let run = retire_sentinel(UUID, Some(arm_not_found()), None, false);
    assert_deleted(&run.report, UUID, &run.record);
    assert_eq!(run.calls, ["GET"]);
    let read = json!({"name": UUID, "kind": "Scheduled"});
    let run = retire_sentinel(UUID, Some((200, read)), Some(arm_not_found()), false);
    assert_deleted(&run.report, UUID, &run.record);
    assert_eq!(run.calls, ["GET", "DELETE"]);
    assert_eq!(run.mismatches, 0);
}

/// Any other `404` is the route's (a workspace that is not there, a
/// `NotFound` that only quotes the request's path), to the read or to the
/// `DELETE`, and a refused `DELETE` fails too: the copy is kept for the
/// next run. (The status is asserted as `HTTP <status>`: the uuid holds
/// `400`.)
#[test]
fn sentinel_keeps_a_copy_behind_a_route_404_or_a_refused_delete() {
    let workspace = json!({"error": {"code": "WorkspaceNotFound",
        "message": "The workspace 'soc workspace' was not found."}});
    let path = json!({"error": {"code": "NotFound",
        "message": "The resource '/subscriptions/sub-0001/resourceGroups/soc-rg' was not found."}});
    for route in [&workspace, &path] {
        let run = retire_sentinel(UUID, Some((404, route.clone())), None, false);
        assert_kept(&run.report, &run.record, "HTTP 404");
        assert_eq!(run.calls, ["GET"]);
        assert_eq!(run.mismatches, 0);
    }
    let read = json!({"name": UUID, "kind": "Scheduled"});
    let run = retire_sentinel(
        UUID,
        Some((200, read.clone())),
        Some((404, workspace)),
        false,
    );
    assert_kept(&run.report, &run.record, "HTTP 404");
    assert_eq!(run.calls, ["GET", "DELETE"]);
    assert_eq!(run.mismatches, 0);
    let refused = json!({"error": {"code": "BadRequest", "message": "Rule is in use."}});
    let run = retire_sentinel(UUID, Some((200, read.clone())), Some((400, refused)), false);
    assert_kept(&run.report, &run.record, "HTTP 400");
    assert_eq!(run.calls, ["GET", "DELETE"]);
    assert_eq!(run.mismatches, 0);
    // A `DELETE` answered with another `2xx` than `200` or `204` is not
    // deleted.
    let run = retire_sentinel(UUID, Some((200, read)), Some((202, json!(""))), false);
    assert_kept(&run.report, &run.record, "HTTP 202, not 200 or 204");
    assert_eq!(run.calls, ["GET", "DELETE"]);
    assert_eq!(run.mismatches, 0);
}

/// A `2xx` that is not that rule (another rule's name, no `kind`, a `kind`
/// that is not a string, not an object, not JSON) proves nothing: kept, and
/// nothing is deleted.
#[test]
fn sentinel_keeps_a_copy_whose_read_is_not_that_rule() {
    for read in [
        json!({"name": OTHER, "kind": "Scheduled"}),
        json!({"name": null, "kind": "Scheduled"}),
        json!({"name": UUID}),
        json!({}),
        json!({"name": UUID, "kind": 3}),
        json!([{"name": UUID, "kind": "Scheduled"}]),
        json!("<html>gateway</html>"),
    ] {
        let run = retire_sentinel(UUID, Some((200, read)), None, false);
        assert_kept(&run.report, &run.record, "analytics rule");
        assert_eq!(run.calls, ["GET"]);
        assert_eq!(run.mismatches, 0);
    }
}

/// A binding that is not the rule's uuid is left with nothing sent.
#[test]
fn sentinel_leaves_another_binding_with_nothing_sent() {
    let run = retire_sentinel("detect-lab-rule", None, None, false);
    assert_left_because(
        &run.report,
        "detect-lab-rule",
        &run.record,
        "not proven opentide's",
    );
    assert!(run.calls.is_empty(), "{:?}", run.calls);
}

/// A refused credential fails the tenant: the next record's rule on it is
/// not asked for.
#[test]
fn sentinel_fails_the_tenant_on_a_refused_credential() {
    let refused = json!({"error": {"code": "AuthorizationFailed",
        "message": "The client does not have authorization to perform action."}});
    let run = retire_sentinel(UUID, Some((403, refused)), None, true);
    assert_eq!(
        run.report.outcome.exit_code,
        ExitCode::Failure,
        "{:?}",
        run.report
    );
    assert!(run.record.exists());
    assert_eq!(
        entries(&run.report, "staging_retire_failed").len(),
        2,
        "{:?}",
        run.report
    );
    assert_eq!(run.calls, ["GET"]);
    assert_eq!(run.mismatches, 0);
}

/// The Defender staging copy: `opentide-` and the rule's uuid.
const DEFENDER_COPY: &str = "opentide-00000000-0000-4000-8099-000000000201";
const DEFENDER_RULES: &str = "https://graph.microsoft.com/beta/security/rules/detectionRules";
/// The Defender client secret of the replay, redacted in its requests.
const DEFENDER_SECRET: &str = "replayed-defender-secret";

/// Graph's not-found answer to the `DELETE` of [`DEFENDER_COPY`].
fn defender_not_found() -> String {
    json!({"error": {"code": "NotFound", "message": format!("Rule {DEFENDER_COPY} was not found")}})
        .to_string()
}

/// Runs the command on a Defender record of *binding* against a replay of
/// the Entra ID sign-in of `defender/query`, then one `DELETE` of
/// [`DEFENDER_COPY`] for each of *answers*, answered with its status and
/// body.
fn retire_defender(binding: &str, answers: &[(u16, String)]) -> Replayed {
    let cassette =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/cassettes/defender/query.json");
    let mut cassette = Cassette::parse(&std::fs::read_to_string(cassette).unwrap()).unwrap();
    let token = cassette.interactions[0].clone();
    let mut interactions = vec![token.clone()];
    for (status, body) in answers {
        let mut deleted = token.clone();
        deleted.request.method = "DELETE".into();
        deleted.request.url = format!("{DEFENDER_RULES}/{DEFENDER_COPY}");
        deleted.request.headers = vec![
            ("authorization".to_owned(), "Bearer REDACTED".to_owned()),
            ("content-type".to_owned(), "application/json".to_owned()),
        ];
        deleted.request.body = Body::Text(String::new());
        deleted.response.status = *status;
        deleted.response.body = Body::Text(body.clone());
        interactions.push(deleted);
    }
    cassette.interactions = interactions;
    let proxy = Proxy::start(
        Mode::Replay { cassette },
        Redaction::new([DEFENDER_SECRET.to_owned()]),
    )
    .unwrap();
    let mut ca = tempfile::NamedTempFile::new().unwrap();
    ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
    let mut env = proxy.client_env(ca.path().to_str().unwrap());
    env.push(("DEFENDER_SECRET".to_owned(), DEFENDER_SECRET.to_owned()));
    let ws = workspace(
        "microsoft_defender",
        "tenant_id = \"contoso-tenant-id\"\nclient_id = \"opentide-app-id\"\nclient_secret = \
         \"$DEFENDER_SECRET\"\n",
    );
    let record = write_record(ws.path(), "microsoft_defender", binding);
    let report = retire(ws.path(), &env);
    Replayed {
        report,
        record,
        calls: proxy
            .requests()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url))
            .collect(),
        mismatches: proxy.verify().len(),
        _ws: ws,
    }
}

/// A Defender copy under the rule's own id is deleted with no read first
/// (`204`), and its record removed.
#[test]
fn microsoft_defender_deletes_a_closed_changes_copy_by_its_own_id() {
    let run = retire_defender(DEFENDER_COPY, &[(204, String::new())]);
    assert_deleted(&run.report, DEFENDER_COPY, &run.record);
    assert_eq!(
        run.calls,
        [
            "POST https://login.microsoftonline.com/contoso-tenant-id/oauth2/v2.0/token".to_owned(),
            format!("DELETE {DEFENDER_RULES}/{DEFENDER_COPY}"),
        ]
    );
    assert_eq!(run.mismatches, 0);
}

/// A `404` to the `DELETE` that names the rule is Graph's own not-found: a
/// copy already gone, counted as deleted (microsoft-defender 1.10).
#[test]
fn microsoft_defender_counts_its_own_not_found_as_gone() {
    let run = retire_defender(DEFENDER_COPY, &[(404, defender_not_found())]);
    assert_deleted(&run.report, DEFENDER_COPY, &run.record);
    assert_eq!(run.mismatches, 0);
}

/// Any other `404` (an empty body, Graph's "Resource not found for the
/// segment" of a route it does not know) is the route's: the copy is kept
/// for the next run, and nothing more is sent (microsoft-defender 1.10,
/// #3849).
#[test]
fn microsoft_defender_keeps_a_copy_behind_a_route_404() {
    let segment = json!({"error": {"code": "BadRequest",
        "message": "Resource not found for the segment 'detectionRules'."}})
    .to_string();
    for body in [String::new(), segment] {
        let run = retire_defender(DEFENDER_COPY, &[(404, body)]);
        assert_kept(&run.report, &run.record, "HTTP 404");
        assert_kept(&run.report, &run.record, "the route's");
        assert_eq!(
            run.calls.last().map(String::as_str),
            Some(&*format!("DELETE {DEFENDER_RULES}/{DEFENDER_COPY}"))
        );
        assert_eq!(run.calls.len(), 2, "{:?}", run.calls);
        assert_eq!(run.mismatches, 0);
    }
}

/// Defender's failure entry, the one the run reports.
fn defender_failure(run: &Replayed) -> String {
    assert_eq!(
        run.report.outcome.exit_code,
        ExitCode::Failure,
        "{:?}",
        run.report
    );
    assert!(run.record.exists());
    let failed = entries(&run.report, "staging_retire_failed");
    assert_eq!(failed.len(), 1, "{:?}", run.report);
    field(&failed[0], "message").to_owned()
}

/// Any other answer fails the copy, and the record keeps it for the next
/// run: the `DELETE` was sent, and Graph's refusal is the reason.
#[test]
fn microsoft_defender_keeps_a_copy_graph_refuses_to_delete() {
    let run = retire_defender(DEFENDER_COPY, &[(403, String::new())]);
    let message = defender_failure(&run);
    assert!(message.contains("HTTP 403"), "{message}");
    assert_eq!(
        run.calls.last(),
        Some(&format!("DELETE {DEFENDER_RULES}/{DEFENDER_COPY}"))
    );
    assert_eq!(run.mismatches, 0);
}

/// A `503` is sent again, three times, as every Graph request is; still
/// refused, the copy is kept.
#[test]
fn microsoft_defender_retries_a_busy_delete_then_keeps_the_copy() {
    let busy = vec![(503, String::new()); 4];
    let run = retire_defender(DEFENDER_COPY, &busy);
    let message = defender_failure(&run);
    assert!(message.contains("503"), "{message}");
    let deletes = run
        .calls
        .iter()
        .filter(|call| call.starts_with("DELETE"))
        .count();
    assert_eq!(deletes, 4, "{:?}", run.calls);
    assert_eq!(run.mismatches, 0);
}

/// A binding that is not the rule's own id is never sent a request: left,
/// and the record forgets it.
#[test]
fn microsoft_defender_leaves_a_binding_that_is_not_the_rules_own_id() {
    let other = "opentide-00000000-0000-4000-8099-000000000202";
    let run = retire_defender(other, &[]);
    assert_left_because(&run.report, other, &run.record, "not proven opentide's");
    assert!(
        !run.calls.iter().any(|call| call.starts_with("DELETE")),
        "{:?}",
        run.calls
    );
}

/// The Carbon Black Cloud watchlist manager's paths of the tenant's org.
const CBC_ORG: &str = "/threathunter/watchlistmgr/v3/orgs/ORGKEY01";
/// The report that holds the rule's IOC, and one that does not.
const CBC_COPY: &str = "report-copy";
const CBC_OTHER_REPORT: &str = "report-other";

/// The Carbon Black Cloud tenant's setup at *url*.
fn cbc_setup(url: &str) -> String {
    format!(
        "ssl = true\nurl = \"{url}\"\norg_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\n\
         watchlist = \"opentide\"\n"
    )
}

/// A watchlist listing: one watchlist without a `classifier` of *reports*.
fn cbc_watchlist(reports: &[&str]) -> ResponseTemplate {
    ok(&json!({"results": [{"id": "wl-1", "name": "opentide", "report_ids": reports}]}))
}

/// The report *id* holding IOCs of the ids *iocs*.
fn cbc_report(id: &str, iocs: &[&str]) -> ResponseTemplate {
    let iocs: Vec<Value> = iocs
        .iter()
        .map(|ioc| json!({"id": ioc, "match_type": "query", "values": ["process_name:cmd.exe"]}))
        .collect();
    ok(&json!({"id": id, "title": "Staged rule", "iocs_v2": iocs}))
}

/// Carbon Black Cloud's own not-found for the report *id*.
fn cbc_not_found(id: &str) -> ResponseTemplate {
    ResponseTemplate::new(404).set_body_json(json!({"message": format!("Report {id} not found")}))
}

/// A Carbon Black Cloud org whose watchlist listing answers *listing*, whose
/// reports read as *reports* (id, answer), and whose `DELETE` of one of them
/// answers *delete*.
fn carbon_black(
    listing: ResponseTemplate,
    reports: Vec<(&'static str, ResponseTemplate)>,
    delete: ResponseTemplate,
) -> Tenant {
    Tenant::new(move |request| {
        let path = request.url.path();
        if request.method.as_str() == "GET" && path == format!("{CBC_ORG}/watchlists") {
            return listing.clone();
        }
        let report = reports
            .iter()
            .find(|(id, _)| path == format!("{CBC_ORG}/reports/{id}"));
        match (request.method.as_str(), report) {
            ("GET", Some((_, read))) => read.clone(),
            ("DELETE", Some(_)) => delete.clone(),
            _ => ResponseTemplate::new(599),
        }
    })
}

/// An org whose watchlist lists [`CBC_OTHER_REPORT`], another rule's, and
/// [`CBC_COPY`], holding the IOCs *held*; its `DELETE` answers *delete*.
fn carbon_black_holding(held: &[&str], delete: ResponseTemplate) -> Tenant {
    carbon_black(
        cbc_watchlist(&[CBC_OTHER_REPORT, CBC_COPY]),
        vec![
            (CBC_OTHER_REPORT, cbc_report(CBC_OTHER_REPORT, &[OTHER])),
            (CBC_COPY, cbc_report(CBC_COPY, held)),
        ],
        delete,
    )
}

/// The call that lists the org's watchlists.
fn cbc_listed() -> String {
    format!("GET {CBC_ORG}/watchlists")
}

/// The call *method* to the report *id*.
fn cbc_call(method: &str, id: &str) -> String {
    format!("{method} {CBC_ORG}/reports/{id}")
}

/// The calls that list, then read both of [`carbon_black_holding`]'s reports.
fn cbc_reads() -> Vec<String> {
    vec![
        cbc_listed(),
        cbc_call("GET", CBC_OTHER_REPORT),
        cbc_call("GET", CBC_COPY),
    ]
}

/// Runs the command on a Carbon Black Cloud record of *binding* against
/// *org*.
fn retire_carbon_black(org: &Tenant, binding: &str) -> (Report, PathBuf, tempfile::TempDir) {
    let ws = workspace("carbon_black_cloud", &cbc_setup(&org.server.uri()));
    let record = write_record(ws.path(), "carbon_black_cloud", binding);
    let report = retire(ws.path(), &[("CBC_TOKEN".to_owned(), "token".to_owned())]);
    (report, record, ws)
}

/// The report that holds the rule's IOC alone is deleted, and the record
/// removed. Each report a watchlist without a `classifier` (absent or
/// `null`) lists is read once, however many list it, and a feed's watchlist
/// is not read.
#[test]
fn carbon_black_deletes_a_closed_changes_copy() {
    let listing = ok(&json!({"results": [
        {"id": "wl-0", "name": "feed", "classifier": {"key": "feed_id", "value": "f"},
         "report_ids": ["report-feed"]},
        {"id": "wl-1", "name": "opentide", "report_ids": [CBC_OTHER_REPORT, CBC_COPY]},
        {"id": "wl-2", "name": "other", "classifier": null, "report_ids": [CBC_COPY]},
    ]}));
    let org = carbon_black(
        listing,
        vec![
            (CBC_OTHER_REPORT, cbc_report(CBC_OTHER_REPORT, &[OTHER])),
            (CBC_COPY, cbc_report(CBC_COPY, &[UUID])),
        ],
        ResponseTemplate::new(204),
    );
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_deleted(&report, UUID, &record);
    let mut calls = cbc_reads();
    calls.push(cbc_call("DELETE", CBC_COPY));
    assert_eq!(org.calls(), calls);
}

/// A report that holds the rule's IOC among others is left, never deleted.
#[test]
fn carbon_black_leaves_a_report_holding_other_iocs() {
    let org = carbon_black_holding(&[UUID, OTHER], ResponseTemplate::new(204));
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_left_because(&report, UUID, &record, "not proven opentide's");
    assert_eq!(org.calls(), cbc_reads());
}

/// No report holding the IOC (every one read, or none listed) is gone:
/// nothing is deleted.
#[test]
fn carbon_black_counts_an_ioc_no_report_holds_as_gone() {
    let org = carbon_black_holding(&[OTHER], ResponseTemplate::new(599));
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_deleted(&report, UUID, &record);
    assert_eq!(org.calls(), cbc_reads());
    let org = carbon_black(cbc_watchlist(&[]), Vec::new(), ResponseTemplate::new(599));
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_deleted(&report, UUID, &record);
    assert_eq!(org.calls(), [cbc_listed()]);
}

/// A listed report that answers CBC's own not-found holds nothing: the
/// report that holds the IOC is still found and deleted.
#[test]
fn carbon_black_reads_past_a_report_that_is_not_found() {
    let org = carbon_black(
        cbc_watchlist(&[CBC_OTHER_REPORT, CBC_COPY]),
        vec![
            (CBC_OTHER_REPORT, cbc_not_found(CBC_OTHER_REPORT)),
            (CBC_COPY, cbc_report(CBC_COPY, &[UUID])),
        ],
        ResponseTemplate::new(204),
    );
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_deleted(&report, UUID, &record);
    let mut calls = cbc_reads();
    calls.push(cbc_call("DELETE", CBC_COPY));
    assert_eq!(org.calls(), calls);
}

/// Two reports holding the IOC fail the copy, naming both: neither is
/// deleted.
#[test]
fn carbon_black_keeps_a_copy_two_reports_hold() {
    let org = carbon_black(
        cbc_watchlist(&[CBC_OTHER_REPORT, CBC_COPY]),
        vec![
            (CBC_OTHER_REPORT, cbc_report(CBC_OTHER_REPORT, &[UUID])),
            (CBC_COPY, cbc_report(CBC_COPY, &[UUID])),
        ],
        ResponseTemplate::new(204),
    );
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_kept(&report, &record, CBC_OTHER_REPORT);
    assert_kept(&report, &record, CBC_COPY);
    assert_eq!(org.calls(), cbc_reads());
}

/// A `404` that is not the report's own not-found (plain text, or JSON that
/// only echoes the request's path) is a failed read, though another report
/// holds the IOC: kept, and nothing is deleted.
#[test]
fn carbon_black_keeps_a_copy_behind_a_route_404() {
    let echo = json!({"message": format!("No route {CBC_ORG}/reports/{CBC_OTHER_REPORT}")});
    for route in [
        ResponseTemplate::new(404).set_body_string("404 page not found"),
        ResponseTemplate::new(404).set_body_json(echo),
    ] {
        let org = carbon_black(
            cbc_watchlist(&[CBC_OTHER_REPORT, CBC_COPY]),
            vec![
                (CBC_OTHER_REPORT, route),
                (CBC_COPY, cbc_report(CBC_COPY, &[UUID])),
            ],
            ResponseTemplate::new(204),
        );
        let (report, record, _ws) = retire_carbon_black(&org, UUID);
        assert_kept(&report, &record, "HTTP 404");
        assert_eq!(
            org.calls(),
            [cbc_listed(), cbc_call("GET", CBC_OTHER_REPORT)]
        );
    }
}

/// Every listed report answering its own not-found is a misrouted base URL,
/// not proof the copy is gone: kept.
#[test]
fn carbon_black_keeps_a_copy_when_every_listed_report_is_not_found() {
    let org = carbon_black(
        cbc_watchlist(&[CBC_OTHER_REPORT, CBC_COPY]),
        vec![
            (CBC_OTHER_REPORT, cbc_not_found(CBC_OTHER_REPORT)),
            (CBC_COPY, cbc_not_found(CBC_COPY)),
        ],
        ResponseTemplate::new(204),
    );
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_kept(&report, &record, "every one of the 2 reports");
    assert_eq!(org.calls(), cbc_reads());
}

/// A listing that is not `{"results": [...]}` of watchlists, or a report
/// read that is not that report, proves nothing: kept, and nothing is
/// deleted.
#[test]
fn carbon_black_keeps_a_copy_behind_an_unreadable_answer() {
    for listing in [
        ok(&json!({})),
        ok(&json!([])),
        ok(&json!({"results": [{"id": "wl-1", "name": "opentide"}]})),
        ResponseTemplate::new(200).set_body_string("<html>"),
    ] {
        let org = carbon_black(listing, Vec::new(), ResponseTemplate::new(599));
        let (report, record, _ws) = retire_carbon_black(&org, UUID);
        assert_kept(&report, &record, "the watchlist listing");
        assert_eq!(org.calls(), [cbc_listed()]);
    }
    for read in [
        cbc_report(CBC_OTHER_REPORT, &[UUID]),
        ok(&json!({"id": CBC_COPY})),
        ok(&json!({"id": CBC_COPY, "iocs_v2": [{}]})),
    ] {
        let org = carbon_black(
            cbc_watchlist(&[CBC_COPY]),
            vec![(CBC_COPY, read)],
            ResponseTemplate::new(204),
        );
        let (report, record, _ws) = retire_carbon_black(&org, UUID);
        assert_kept(&report, &record, "is not a JSON object whose id is");
        assert_eq!(org.calls(), [cbc_listed(), cbc_call("GET", CBC_COPY)]);
    }
}

/// The `DELETE` of the found report: CBC's own not-found for it is gone, a
/// route's `404` or a `500` fails the copy, which the record keeps.
#[test]
fn carbon_black_reads_the_answer_to_its_delete() {
    let org = carbon_black_holding(&[UUID], cbc_not_found(CBC_COPY));
    let (report, record, _ws) = retire_carbon_black(&org, UUID);
    assert_deleted(&report, UUID, &record);
    let mut calls = cbc_reads();
    calls.push(cbc_call("DELETE", CBC_COPY));
    assert_eq!(org.calls(), calls);
    for (status, why) in [(404, "HTTP 404"), (500, "HTTP 500")] {
        let org = carbon_black_holding(&[UUID], ResponseTemplate::new(status));
        let (report, record, _ws) = retire_carbon_black(&org, UUID);
        assert_kept(&report, &record, why);
        assert_eq!(org.calls(), calls);
    }
}

/// A binding that is not the rule's own uuid is left with nothing sent.
#[test]
fn carbon_black_leaves_a_binding_that_is_not_the_rules_uuid() {
    let org = carbon_black_holding(&[OTHER], ResponseTemplate::new(204));
    let (report, record, _ws) = retire_carbon_black(&org, OTHER);
    assert_left_because(&report, OTHER, &record, "not proven opentide's");
    assert!(org.calls().is_empty(), "{:?}", org.calls());
}

/// A refused token fails the tenant: the next record's copy on it is not
/// asked for, and both records are kept.
#[test]
fn carbon_black_fails_the_tenant_on_a_refused_token() {
    let org = carbon_black(
        ResponseTemplate::new(401),
        Vec::new(),
        ResponseTemplate::new(599),
    );
    let ws = workspace("carbon_black_cloud", &cbc_setup(&org.server.uri()));
    let record = write_record(ws.path(), "carbon_black_cloud", UUID);
    // [`OTHER`]'s record, binding its own uuid, read after [`UUID`]'s.
    let second = record.with_file_name(format!("{OTHER}.json"));
    let other = std::fs::read_to_string(&record)
        .unwrap()
        .replace(UUID, OTHER);
    std::fs::write(&second, other).unwrap();
    let report = retire(ws.path(), &[("CBC_TOKEN".to_owned(), "token".to_owned())]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(record.exists());
    assert!(second.exists());
    assert_eq!(
        entries(&report, "staging_retire_failed").len(),
        2,
        "{report:?}"
    );
    assert_eq!(org.calls(), [cbc_listed()]);
}

/// A workspace whose Carbon Black Cloud tenant `lab` at *url* takes PREVIEW
/// and RELEASE runs, and whose tip holds [`UUID`]'s rule at *status*.
fn cbc_release_workspace(url: &str, status: &str) -> tempfile::TempDir {
    let ws = workspace("carbon_black_cloud", &cbc_setup(url));
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/carbon_black_cloud.toml");
    let preview = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        preview.replace("[\"PREVIEW\"]", "[\"PREVIEW\", \"RELEASE\"]"),
    )
    .unwrap();
    let rules = ws.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join("staged.yaml"),
        format!(
            "name: Staged rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A rule.\n\
             response:\n  alert_severity: High\nconfigurations:\n  carbon_black_cloud:\n    \
             status: {status}\n    query: process_name:cmd.exe\n"
        ),
    )
    .unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "rule"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    ws
}

/// On a tenant that accepts RELEASE, a rule the tip deploys there is
/// production's: left, with nothing sent. So is one the
/// tip has still to promote: the push that merged it may have failed (#4643).
/// One the tip retires is the staging copy's: deleted (#4645).
#[test]
fn carbon_black_leaves_a_rule_the_tip_deploys_on_a_release_tenant() {
    let env = [("CBC_TOKEN".to_owned(), "token".to_owned())];
    let org = carbon_black_holding(&[UUID], ResponseTemplate::new(204));
    for status in ["PRODUCTION", "STAGING"] {
        let ws = cbc_release_workspace(&org.server.uri(), status);
        let record = write_record(ws.path(), "carbon_black_cloud", UUID);
        let report = retire(ws.path(), &env);
        assert_left_because(&report, UUID, &record, "deployed by the default branch");
        let retired = entries(&report, "staging_retired");
        assert_eq!(
            field(&retired[0], "reason"),
            "deployed by the default branch"
        );
        assert!(org.calls().is_empty(), "{:?}", org.calls());
    }
    let ws = cbc_release_workspace(&org.server.uri(), "REMOVED");
    let record = write_record(ws.path(), "carbon_black_cloud", UUID);
    let report = retire(ws.path(), &env);
    assert_deleted(&report, UUID, &record);
    let mut calls = cbc_reads();
    calls.push(cbc_call("DELETE", CBC_COPY));
    assert_eq!(org.calls(), calls);
}

/// A workspace whose Carbon Black Cloud tenants are `lab`, PREVIEW only, at
/// *url* with the watchlist `opentide`, and `prod`, RELEASE only, of the
/// setup *prod* (`ssl`, `url`, `org_key` and `token` lines), with the
/// watchlist `opentide-prod`; its tip holds [`UUID`]'s rule at `PRODUCTION`,
/// its block's own lines *block* added.
fn cbc_org_workspace(url: &str, prod: &str, block: &str) -> tempfile::TempDir {
    let ws = workspace("carbon_black_cloud", &cbc_setup(url));
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/carbon_black_cloud.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str(&format!(
        "\n[[tenants]]\nname = \"prod\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\n{prod}\
         watchlist = \"opentide-prod\"\n"
    ));
    std::fs::write(&config, text).unwrap();
    let rules = ws.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join("staged.yaml"),
        format!(
            "name: Staged rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A rule.\n\
             response:\n  alert_severity: High\nconfigurations:\n  carbon_black_cloud:\n    \
             status: PRODUCTION\n    query: process_name:cmd.exe\n{block}"
        ),
    )
    .unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "rule"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    ws
}

/// The `prod` tenant's setup lines at *url*, of the org *org_key*.
fn cbc_prod(url: &str, org_key: &str) -> String {
    format!("ssl = true\nurl = \"{url}\"\norg_key = \"{org_key}\"\ntoken = \"$CBC_TOKEN\"\n")
}

/// Runs the command on `lab`'s record of [`UUID`] in *ws*, with *env* and
/// the token.
fn retire_lab(ws: &Path, env: &[(&str, &str)]) -> (Report, PathBuf) {
    let record = write_record(ws, "carbon_black_cloud", UUID);
    let mut pairs = vec![("CBC_TOKEN".to_owned(), "token".to_owned())];
    pairs.extend(env.iter().map(|(k, v)| ((*k).to_owned(), (*v).to_owned())));
    (retire(ws, &pairs), record)
}

/// Why a copy production deploys on `prod`, of one organization with `lab`,
/// is left: the production tenant named.
const CBC_PRODUCTION_NAMED: &str = "deployed by the default branch on the tenant \"prod\", which reaches the same backend as \
     \"lab\"";

/// Retire searches every watchlist of the org, so a staging tenant of the
/// org a `RELEASE` tenant shares (the same `url`, its trailing `/` aside,
/// and `org_key`) is guarded by what the tip deploys to that tenant too
/// (platform-carbon-black-cloud 1.10): with only production's report on the
/// org (the staging copy deleted by hand, or its write lost), or with both
/// reports, the copy is left, with nothing sent, and the record forgets it.
#[test]
fn carbon_black_leaves_a_copy_on_an_org_the_tip_deploys_to_through_another_tenant() {
    let prod_only = carbon_black(
        cbc_watchlist(&[CBC_COPY]),
        vec![(CBC_COPY, cbc_report(CBC_COPY, &[UUID]))],
        ResponseTemplate::new(204),
    );
    let both = carbon_black_holding(&[UUID], ResponseTemplate::new(204));
    // Production's report, and the staging copy in its own watchlist.
    let both_reports = carbon_black(
        ok(&json!({"results": [
            {"id": "wl-1", "name": "opentide", "report_ids": [CBC_OTHER_REPORT]},
            {"id": "wl-2", "name": "opentide-prod", "report_ids": [CBC_COPY]},
        ]})),
        vec![
            (CBC_OTHER_REPORT, cbc_report(CBC_OTHER_REPORT, &[UUID])),
            (CBC_COPY, cbc_report(CBC_COPY, &[UUID])),
        ],
        ResponseTemplate::new(204),
    );
    for org in [&prod_only, &both, &both_reports] {
        let uri = org.server.uri();
        // The scheme and host are compared case-insensitively, a trailing
        // `/` ignored.
        let shouted = uri.replacen("http://", "HTTP://", 1);
        for prod_url in [uri.clone(), format!("{uri}/"), format!("{shouted}//")] {
            let ws = cbc_org_workspace(&uri, &cbc_prod(&prod_url, "ORGKEY01"), "");
            let (report, record) = retire_lab(ws.path(), &[]);
            assert_left_because(&report, UUID, &record, "deployed by the default branch");
            assert_eq!(
                field(&entries(&report, "staging_retired")[0], "reason"),
                CBC_PRODUCTION_NAMED
            );
            assert!(org.calls().is_empty(), "{:?}", org.calls());
        }
    }
}

/// A block whose own `watchlist:` both tenants of the org share: the staging
/// deploy wrote production's report itself, so the guard leaves it, with
/// nothing sent.
#[test]
fn carbon_black_leaves_a_report_a_block_watchlist_shares_with_production() {
    let org = carbon_black(
        ok(&json!({"results": [{"id": "wl-9", "name": "shared", "report_ids": [CBC_COPY]}]})),
        vec![(CBC_COPY, cbc_report(CBC_COPY, &[UUID]))],
        ResponseTemplate::new(204),
    );
    let uri = org.server.uri();
    let ws = cbc_org_workspace(&uri, &cbc_prod(&uri, "ORGKEY01"), "    watchlist: shared\n");
    let (report, record) = retire_lab(ws.path(), &[]);
    assert_left_because(&report, UUID, &record, "deployed by the default branch");
    assert_eq!(
        field(&entries(&report, "staging_retired")[0], "reason"),
        CBC_PRODUCTION_NAMED
    );
    assert!(org.calls().is_empty(), "{:?}", org.calls());
}

/// A `RELEASE` tenant whose `url` or `org_key` this run cannot resolve (a
/// variable only the production job sets) may be the same org: the copy is
/// left, with nothing sent. Once the variable resolves to another org, the
/// guard does not reach it, and the copy is deleted.
#[test]
fn carbon_black_counts_an_unresolved_release_tenant_as_the_same_org() {
    let org = carbon_black_holding(&[UUID], ResponseTemplate::new(204));
    let uri = org.server.uri();
    for prod in [
        cbc_prod("$CBC_PROD_URL", "ORGKEY01"),
        cbc_prod(&uri, "$CBC_PROD_ORG"),
    ] {
        let ws = cbc_org_workspace(&uri, &prod, "");
        let (report, record) = retire_lab(ws.path(), &[]);
        assert_left_because(&report, UUID, &record, "deployed by the default branch");
        assert_eq!(
            field(&entries(&report, "staging_retired")[0], "reason"),
            "deployed by the default branch on the tenant \"prod\", which may reach the same \
             backend as \"lab\""
        );
        assert!(org.calls().is_empty(), "{:?}", org.calls());
    }
    let ws = cbc_org_workspace(&uri, &cbc_prod(&uri, "$CBC_PROD_ORG"), "");
    let (report, record) = retire_lab(ws.path(), &[("CBC_PROD_ORG", "ORGKEY02")]);
    assert_deleted(&report, UUID, &record);
    let mut calls = cbc_reads();
    calls.push(cbc_call("DELETE", CBC_COPY));
    assert_eq!(org.calls(), calls);
}

/// A `RELEASE` tenant of another org (another `org_key`, or another `url`)
/// (or a console path) is not the staging tenant's: the tip deploying the rule there does not
/// guard the copy, which is deleted.
#[test]
fn carbon_black_deletes_a_copy_whose_org_no_release_tenant_shares() {
    let org = carbon_black_holding(&[UUID], ResponseTemplate::new(204));
    let uri = org.server.uri();
    for prod in [
        cbc_prod(&uri, "ORGKEY02"),
        cbc_prod("https://prod.cbc.invalid", "ORGKEY01"),
        cbc_prod(&format!("{uri}/other"), "ORGKEY01"),
    ] {
        let ws = cbc_org_workspace(&uri, &prod, "");
        let before = org.calls().len();
        let (report, record) = retire_lab(ws.path(), &[]);
        assert_deleted(&report, UUID, &record);
        let mut calls = cbc_reads();
        calls.push(cbc_call("DELETE", CBC_COPY));
        assert_eq!(org.calls()[before..], calls);
    }
}

/// A tip that cannot be read leaves what production deploys in the
/// organization unknown: no IOC id is deleted on its tenants, `lab` only
/// PREVIEW included, and the record is kept (platform-carbon-black-cloud
/// 1.10). With another organization's `RELEASE` tenant, `lab`'s copy does
/// not depend on the tip and is deleted.
#[test]
fn carbon_black_deletes_nothing_in_an_organization_whose_tip_cannot_be_read() {
    let org = carbon_black_holding(&[UUID], ResponseTemplate::new(204));
    let uri = org.server.uri();
    for (org_key, deleted) in [("ORGKEY01", false), ("ORGKEY02", true)] {
        let ws = cbc_org_workspace(&uri, &cbc_prod(&uri, org_key), "");
        std::fs::write(ws.path().join("objects/rules/broken.yaml"), "name: [\n").unwrap();
        git(ws.path(), &["add", "-A"]);
        git(ws.path(), &["commit", "-q", "-m", "broken"]);
        git(
            ws.path(),
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        let before = org.calls().len();
        let (report, record) = retire_lab(ws.path(), &[]);
        if deleted {
            assert_deleted(&report, UUID, &record);
            let mut calls = cbc_reads();
            calls.push(cbc_call("DELETE", CBC_COPY));
            assert_eq!(org.calls()[before..], calls);
        } else {
            assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
            assert!(record.exists());
            assert_eq!(org.calls().len(), before, "{:?}", org.calls());
        }
    }
}

/// `lab`'s record of [`UUID`], its Carbon Black Cloud binding the IOC id
/// held only by the merged change 42.
fn write_merged_record(ws: &Path) -> PathBuf {
    let dir = ws.join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{UUID}.json"));
    std::fs::write(
        &path,
        format!(
            "{{\"changes\": {{\"carbon_black_cloud\": {{\"lab\": [{{\"merged\": true, \"number\": \
             42, \"platform\": \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \
             \"url\": \"https://github.com/o/r/pull/42\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{UUID}\", \"platforms\": {{\"carbon_black_cloud\": {{\"lab\": \"{UUID}\"}}}}, \
             \"schema\": \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    path
}

/// `lab`, `PREVIEW` only, prunes its own binding that only a merged change
/// holds once the tip no longer routes the rule there, even with a `RELEASE`
/// tenant of one organization with it: that tenant makes the guard read the
/// organization, not the fold `lab`'s. Production still deploying the IOC
/// there leaves the copy, with nothing sent, and forgets it; the rule gone
/// from the tip deletes it.
#[test]
fn carbon_black_prunes_a_preview_only_binding_beside_a_release_tenant_of_its_organization() {
    let org = carbon_black_holding(&[UUID], ResponseTemplate::new(204));
    let uri = org.server.uri();
    let ws = cbc_org_workspace(&uri, &cbc_prod(&uri, "ORGKEY01"), "");
    let record = write_merged_record(ws.path());
    let pairs = [("CBC_TOKEN".to_owned(), "token".to_owned())];
    let report = retire(ws.path(), &pairs);
    assert_left_because(&report, UUID, &record, "deployed by the default branch");
    assert_eq!(
        field(&entries(&report, "staging_retired")[0], "reason"),
        CBC_PRODUCTION_NAMED
    );
    assert!(org.calls().is_empty(), "{:?}", org.calls());

    let ws = cbc_org_workspace(&uri, &cbc_prod(&uri, "ORGKEY01"), "");
    std::fs::remove_file(ws.path().join("objects/rules/staged.yaml")).unwrap();
    git(ws.path(), &["commit", "-q", "-am", "rule gone"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    let record = write_merged_record(ws.path());
    let report = retire(ws.path(), &pairs);
    assert_deleted(&report, UUID, &record);
    let mut calls = cbc_reads();
    calls.push(cbc_call("DELETE", CBC_COPY));
    assert_eq!(org.calls(), calls);
}

/// A `RELEASE` tenant whose `url` or `org_key` resolves from a variable that
/// holds a trailing newline or white space (as CI secrets often do) is still
/// of one organization with `lab`: the copy is left, with nothing sent (a
/// default port and a host's trailing dot are `console_key`'s unit cases).
#[test]
fn carbon_black_reads_one_organization_through_a_secrets_white_space() {
    let org = carbon_black_holding(&[UUID], ResponseTemplate::new(204));
    let uri = org.server.uri();
    for (url, org_key) in [
        (format!("{uri}\n"), "ORGKEY01"),
        (format!(" {uri}/ "), "ORGKEY01"),
        (uri.clone(), "ORGKEY01\n"),
        (format!("{uri}\r\n"), " ORGKEY01"),
    ] {
        let ws = cbc_org_workspace(&uri, &cbc_prod("$CBC_PROD_URL", "$CBC_PROD_ORG"), "");
        let (report, record) = retire_lab(
            ws.path(),
            &[("CBC_PROD_URL", url.as_str()), ("CBC_PROD_ORG", org_key)],
        );
        assert_left_because(&report, UUID, &record, "deployed by the default branch");
        assert!(
            org.calls().is_empty(),
            "{url:?} {org_key:?}: {:?}",
            org.calls()
        );
    }
}
