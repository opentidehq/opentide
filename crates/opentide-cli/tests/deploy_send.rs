//! A deploy that sends, on the platforms a golden case cannot replay (UC-4.6,
//! #979): Sentinel (MSAL's and azure-core's random request ids), a Carbon
//! Black Cloud report built or updated (the SDK stamps it with the time) and
//! HarfangLab (opentide 0.23.0's deploy stopped before any request). Each runs here
//! through the CLI flow, the ids and the time fixed, against the requests of
//! its connector's cassette recorded from the Python client
//! (`tests/cassettes/<platform>/deploy.json`): the rules of a workspace,
//! through the deploy plan, the tenant's batch and the connector, send
//! exactly the requests opentide 0.23.0 sent. The flow's own rules (a refused
//! rule fails alone and the run goes on; deployment state written
//! only when the platform accepted the rule) run against a scripted deployer.

#![cfg(unix)]
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;

#[path = "../../testdata/skip.rs"]
mod skip;

use std::io::Write as _;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cassette::{Cassette, Mode, Proxy, Redaction};
use opentide_cli::commands::deploy_send::{Args, Context, Lines, Sent, run};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployOutcome, DeployRequest, Deployer, Operation, Platform,
    TenantContext, TenantState, deploying,
};
use opentide_connectors::{ConnectorError, Registry};

/// The credential the replayed tenant gets; redacted, as the recording's was.
const SECRET: &str = "replayed-credential-value";

fn repo() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A rule file of one platform block.
fn rule(name: &str, uuid: &str, description: &str, block: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  created: \
         2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: {description}\nresponse:\n  \
         alert_severity: High\nconfigurations:\n{block}"
    )
}

/// A workspace whose `platform` has one tenant, `tenant`, of `setup`, that
/// takes PREVIEW and RELEASE runs, and the rules `rules` (file name, text).
fn workspace(
    platform: &str,
    tenant: &str,
    setup: &str,
    rules: &[(&str, String)],
) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join(format!("{platform}.toml")),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \
             \"{tenant}\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n{setup}"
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

/// What the run wrote on stderr.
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

impl Buffer {
    fn text(&self) -> String {
        String::from_utf8(self.0.lock().unwrap().clone()).unwrap()
    }
}

/// Runs `deploy --platform platform --strategy PREVIEW --strategy RELEASE
/// --all --keep-deprecated` in `ws`, with `env`, at `now`.
fn deploy(ws: &Path, platform: &str, env: &Env, registry: &Registry, now: i64) -> (Sent, String) {
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some(platform.to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    deploy_with(ws, &args, env, registry, now)
}

/// Runs `deploy` with `args` in `ws`, with `env`, at `now`.
fn deploy_with(ws: &Path, args: &Args, env: &Env, registry: &Registry, now: i64) -> (Sent, String) {
    deploy_into(ws, args, env, registry, now, &Buffer::default())
}

/// [`deploy_with`], its lines written to `buffer`.
fn deploy_into(
    ws: &Path,
    args: &Args,
    env: &Env,
    registry: &Registry,
    now: i64,
    buffer: &Buffer,
) -> (Sent, String) {
    deploy_watched(ws, args, env, (registry, now), buffer, &|| false)
}

/// [`deploy_into`], Ctrl-C pressed once *interrupted* says so.
fn deploy_watched(
    ws: &Path,
    args: &Args,
    env: &Env,
    (registry, now): (&Registry, i64),
    buffer: &Buffer,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> (Sent, String) {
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
            now: jiff::Timestamp::from_second(now).unwrap(),
            registry,
            lines,
            debug: false,
        },
    );
    (sent, buffer.text())
}

/// A proxy replaying `interactions` of the cassette `scenario`, and the
/// environment that sends the run through it with `variable` set.
fn replay(
    scenario: &str,
    interactions: &[usize],
    variable: &str,
) -> (Proxy, Env, tempfile::NamedTempFile) {
    replay_with(scenario, interactions, &[(variable, SECRET)])
}

/// [`replay`] with every `(name, value)` of `variables` set.
fn replay_with(
    scenario: &str,
    interactions: &[usize],
    variables: &[(&str, &str)],
) -> (Proxy, Env, tempfile::NamedTempFile) {
    let text =
        std::fs::read_to_string(repo().join(format!("tests/cassettes/{scenario}.json"))).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    cassette.interactions = interactions
        .iter()
        .map(|index| cassette.interactions[*index].clone())
        .collect();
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
            .chain(
                variables
                    .iter()
                    .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
            ),
    );
    (proxy, env, ca)
}

/// The value of the result's own key `key`.
fn value<'a>(sent: &'a Sent, key: &str) -> &'a Json {
    sent.result
        .get(key)
        .unwrap_or_else(|| panic!("no {key} in {:?}", sent.result))
}

/// The value of the result's summary at `key`.
fn summary<'a>(sent: &'a Sent, key: &str) -> Option<&'a Json> {
    sent.result.summary.get(key)
}

/// Each result row's `status` and `error`.
fn rows(sent: &Sent) -> Vec<(String, Option<String>)> {
    let Json::Array(results) = value(sent, "results") else {
        panic!("no results")
    };
    results
        .iter()
        .map(|row| {
            (
                row.get("status").and_then(Json::as_str).unwrap().to_owned(),
                row.get("error").and_then(Json::as_str).map(str::to_owned),
            )
        })
        .collect()
}

const SENTINEL_SETUP: &str = "ssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \"soc \
     workspace\"\nworkspace_id = \"11111111-2222-4333-8444-555555555555\"\nazure_tenant_id = \
     \"contoso-tenant-id\"\nazure_subscription_id = \"sub-0001\"\nazure_client_id = \
     \"opentide-app-id\"\nazure_client_secret = \"$AZURE_CLIENT_SECRET\"\n";

const SENTINEL_BLOCK: &str = "  sentinel:\n    status: REMOVED\n    query: SecurityEvent\n    \
     scheduling:\n      frequency: PT1H\n      lookback: PT1H\n    grouping:\n      event: \
     SingleAlert\n      alert:\n        enabled: false\n";

/// The Sentinel connector, registered.
fn sentinel_registry() -> Registry {
    let sentinel = opentide_connectors::sentinel::Sentinel::new();
    let mut registry = Registry::new();
    registry.register(Box::new(sentinel)).unwrap();
    registry
}

/// The Sentinel sign-in of `sentinel/deploy`, the `GET` a delete reads the
/// rule with (answered `status` with `body`), then the recorded `DELETE` of
/// interaction `delete` (6: ARM answered 200; 7: 404), if any.
fn sentinel_delete_replay(
    status: u16,
    body: &str,
    delete: Option<usize>,
) -> (Proxy, Env, tempfile::NamedTempFile) {
    let text =
        std::fs::read_to_string(repo().join("tests/cassettes/sentinel/deploy.json")).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    let mut read = cassette.interactions[6].clone();
    read.request.method = "GET".into();
    read.response.status = status;
    read.response.body = opentide_cassette::cassette::Body::Text(body.to_owned());
    let mut interactions = vec![
        cassette.interactions[0].clone(),
        cassette.interactions[1].clone(),
        read,
    ];
    interactions.extend(delete.map(|index| cassette.interactions[index].clone()));
    cassette.interactions = interactions;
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
            .chain([("AZURE_CLIENT_SECRET".to_owned(), SECRET.to_owned())]),
    );
    (proxy, env, ca)
}

/// The workspace of one retired Sentinel rule.
fn sentinel_retired_workspace() -> tempfile::TempDir {
    workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &[(
            "retired.yaml",
            rule(
                "Encoded PowerShell",
                "00000000-0000-4000-8003-000000000001",
                "Retired.",
                SENTINEL_BLOCK,
            ),
        )],
    )
}

#[test]
fn sentinel_retires_a_rule_with_the_documented_requests() {
    let ws = sentinel_retired_workspace();
    // Sign in (the OpenID configuration, the token), the read of the rule
    // ARM holds, then the DELETE ARM answered 200.
    let (proxy, env, _ca) = sentinel_delete_replay(200, "{}", Some(6));
    let (sent, stderr) = deploy(ws.path(), "sentinel", &env, &sentinel_registry(), 0);
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_eq!(summary(&sent, "delete"), Some(&Json::Int(1)));
    assert_eq!(sent.result.status, Status::Completed);
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert!(
        stderr.contains(
            "Deploying to sentinel / soc · 1 rule\n  [1/1] ✓ deleted   Encoded PowerShell"
        ),
        "{stderr}"
    );
    assert!(
        stderr.contains("✓ sentinel · 1 deployed, 0 failed, 0 not attempted · "),
        "{stderr}"
    );
}

/// A retired rule ARM no longer holds: ARM would answer its `DELETE` with a
/// success, so the read says it is gone, and nothing is sent or counted
/// under `delete` (#3849).
#[test]
fn sentinel_a_retired_rule_the_workspace_no_longer_holds_is_skipped() {
    let ws = sentinel_retired_workspace();
    let gone = r#"{"error": {"code": "NotFound", "message": "Alert rule with id '00000000-0000-4000-8003-000000000001' was not found."}}"#;
    let (proxy, env, _ca) = sentinel_delete_replay(404, gone, None);
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &sentinel_registry(), 0);
    // The read, and no `DELETE`.
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("skipped".to_owned(), None)]);
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[0].get("reason"),
        Some(&Json::str("already gone from the tenant"))
    );
    assert_eq!(summary(&sent, "delete"), Some(&Json::Int(0)));
    assert_eq!(sent.result.exit, ExitCode::Success);
}

#[test]
fn sentinel_stops_the_run_on_a_refusal_with_the_platforms_words() {
    let ws = sentinel_retired_workspace();
    // The rule is read, then the DELETE ARM answered 404: the run stops with
    // ARM's words.
    let (proxy, env, _ca) = sentinel_delete_replay(200, "{}", Some(7));
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &sentinel_registry(), 0);
    assert_eq!(proxy.verify(), Vec::new());
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed");
    let error = rows[0].1.clone().unwrap();
    assert!(
        error.starts_with("DELETE https://management.azure.com/"),
        "{error}"
    );
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(sent.result.failure.code.as_deref(), Some("issues_found"));
    assert_eq!(
        value(&sent, "error"),
        &Json::str(format!(
            "Deployment to sentinel failed on Encoded PowerShell: {error}"
        ))
    );
    let Some(message) = &sent.result.message else {
        panic!("a message")
    };
    assert!(
        message.starts_with("Deployment failed · 1 failed, 0 not attempted · "),
        "{message}"
    );
}

const CBC_SETUP: &str = "ssl = true\nurl = \"https://cbc.invalid\"\norg_key = \"ORGKEY01\"\ntoken \
     = \"$CBC_TOKEN\"\nwatchlist = \"opentide\"\n";

fn cbc_workspace() -> tempfile::TempDir {
    workspace(
        "carbon_black_cloud",
        "lab",
        CBC_SETUP,
        &[(
            "lucene.yaml",
            rule(
                "Carbon Black Lucene Rule",
                "00000000-0000-4000-8003-000000000005",
                "Simulated Carbon Black rule for CLI E2E corpus.",
                "  carbon_black_cloud:\n    status: STAGING\n    query: process_name:cmd.exe\n",
            ),
        )],
    )
}

/// The time `client.py` fixed the SDK's report stamp at.
const CBC_NOW: i64 = 1_793_088_000;

#[test]
fn carbon_black_creates_the_report_with_the_documented_requests() {
    let ws = cbc_workspace();
    // The watchlists read once (#1932), the other rule's report, the new report, the watchlist.
    let (proxy, env, _ca) = replay("carbon_black/deploy", &[0, 1, 2, 3], "CBC_TOKEN");
    let (sent, stderr) = deploy(
        ws.path(),
        "carbon_black_cloud",
        &env,
        &opentide_connectors::builtin(),
        CBC_NOW,
    );
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert!(
        stderr.contains("[1/1] ✓ deployed  Carbon Black Lucene Rule"),
        "{stderr}"
    );
}

#[test]
fn carbon_black_updates_the_report_with_the_documented_requests() {
    let ws = cbc_workspace();
    // The watchlists and both reports: the rule's own is held as sent, so no write.
    let (proxy, env, _ca) = replay("carbon_black/deploy", &[4, 5, 6], "CBC_TOKEN");
    let (sent, _) = deploy(
        ws.path(),
        "carbon_black_cloud",
        &env,
        &opentide_connectors::builtin(),
        CBC_NOW,
    );
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_eq!(sent.result.status, Status::Completed);
}

/// A block with no query compiles to no report, so nothing is sent and its row
/// says so, whether the status deploys or retires it (#5349).
#[test]
fn carbon_black_reports_a_rule_with_no_query_as_skipped() {
    for block in [
        "    status: STAGING\n    tags: [a]\n",
        "    status: STAGING\n    query: \"\"\n",
        "    status: REMOVED\n    tags: [a]\n",
    ] {
        let ws = workspace(
            "carbon_black_cloud",
            "lab",
            CBC_SETUP,
            &[(
                "empty.yaml",
                rule(
                    "Rule with no query",
                    CBC_SHARED_UUID,
                    "A rule.",
                    &format!("  carbon_black_cloud:\n{block}"),
                ),
            )],
        );
        let env = Env::from_pairs([("CBC_TOKEN".to_owned(), "token".to_owned())]);
        let (registry, seen) = scripted("carbon_black_cloud", Vec::new());
        let (sent, stderr) = deploy(ws.path(), "carbon_black_cloud", &env, &registry, CBC_NOW);
        assert!(seen.seen.lock().unwrap().is_empty(), "{block}");
        assert_eq!(
            rows(&sent),
            [("skipped".to_owned(), None)],
            "{block}: {stderr}"
        );
        let Json::Array(results) = value(&sent, "results") else {
            panic!("no results")
        };
        assert_eq!(
            results[0].get("reason"),
            Some(&Json::str("no carbon_black_cloud query")),
            "{block}"
        );
        assert_eq!(sent.result.status, Status::Completed, "{block}: {stderr}");
    }
}

const CBC_SHARED_UUID: &str = "00000000-0000-4000-8003-000000000006";

/// A Carbon Black Cloud workspace of the tenants `lab` ([`CBC_SETUP`]) and
/// `prod` (its setup lines *prod*), and one rule whose block adds *block*.
fn cbc_two_tenants(prod: &str, block: &str) -> tempfile::TempDir {
    let ws = workspace(
        "carbon_black_cloud",
        "lab",
        CBC_SETUP,
        &[(
            "shared.yaml",
            rule(
                "Shared watchlist rule",
                CBC_SHARED_UUID,
                "A rule.",
                &format!(
                    "  carbon_black_cloud:\n    status: STAGING\n    query: process_name:cmd.exe\n{block}"
                ),
            ),
        )],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/carbon_black_cloud.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str(&format!(
        "\n[[tenants]]\nname = \"prod\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
         [tenants.setup]\nssl = true\ntoken = \"$CBC_TOKEN\"\n{prod}"
    ));
    std::fs::write(&config, text).unwrap();
    ws
}

/// A block that resolves to one watchlist on two tenants of one organization
/// (an equal console `url`, scheme and host compared case-insensitively and
/// a trailing `/` ignored, and an equal `org_key`) is refused on both with
/// `carbon_black_tenant_watchlist_shared`, before any write
/// (platform-carbon-black-cloud 1.10): the message names both tenants and
/// the watchlist, and the run fails.
#[test]
fn carbon_black_refuses_a_watchlist_two_tenants_of_one_organization_share() {
    let env = Env::from_pairs([
        ("CBC_TOKEN".to_owned(), "token".to_owned()),
        ("CBC_PROD_URL".to_owned(), "https://cbc.invalid".to_owned()),
    ]);
    for (prod, block, watchlist) in [
        (
            "url = \"https://cbc.invalid\"\norg_key = \"ORGKEY01\"\nwatchlist = \"opentide\"\n",
            "",
            "opentide",
        ),
        (
            "url = \"HTTPS://CBC.Invalid//\"\norg_key = \"ORGKEY01\"\nwatchlist = \"opentide\"\n",
            "",
            "opentide",
        ),
        // Each tenant's own watchlist, but the block's on both.
        (
            "url = \"https://cbc.invalid/\"\norg_key = \"ORGKEY01\"\nwatchlist = \"prod\"\n",
            "    watchlist: shared\n",
            "shared",
        ),
        // A url only this run resolves, to the same console.
        (
            "url = \"$CBC_PROD_URL\"\norg_key = \"ORGKEY01\"\nwatchlist = \"opentide\"\n",
            "",
            "opentide",
        ),
    ] {
        let ws = cbc_two_tenants(prod, block);
        let (registry, seen) = scripted("carbon_black_cloud", Vec::new());
        let (sent, _) = deploy(ws.path(), "carbon_black_cloud", &env, &registry, CBC_NOW);
        assert!(seen.seen.lock().unwrap().is_empty(), "{prod}");
        let rows = rows(&sent);
        assert_eq!(rows.len(), 2, "{rows:?}");
        for (status, error) in &rows {
            assert_eq!(status, "failed");
            let error = error.as_deref().unwrap();
            assert!(
                error.starts_with("carbon_black_tenant_watchlist_shared: "),
                "{error}"
            );
            for part in [
                format!("the watchlist \"{watchlist}\""),
                "the tenants \"lab\" and \"prod\"".to_owned(),
            ] {
                assert!(error.contains(&part), "{part}: {error}");
            }
        }
        assert_eq!(sent.result.status, Status::Failed);
    }
}

/// Two tenants of one organization with their own watchlists, or one
/// watchlist name on two organizations (another `org_key`, another console
/// host or path), deploy the rule on both.
#[test]
fn carbon_black_deploys_a_watchlist_name_no_two_tenants_of_one_organization_share() {
    let env = Env::from_pairs([("CBC_TOKEN".to_owned(), "token".to_owned())]);
    for prod in [
        "url = \"https://cbc.invalid\"\norg_key = \"ORGKEY01\"\nwatchlist = \"prod\"\n",
        "url = \"https://cbc.invalid\"\norg_key = \"ORGKEY02\"\nwatchlist = \"opentide\"\n",
        "url = \"https://prod.cbc.invalid\"\norg_key = \"ORGKEY01\"\nwatchlist = \"opentide\"\n",
        "url = \"https://cbc.invalid/eu\"\norg_key = \"ORGKEY01\"\nwatchlist = \"opentide\"\n",
    ] {
        let ws = cbc_two_tenants(prod, "");
        let (registry, seen) = scripted("carbon_black_cloud", Vec::new());
        let (sent, _) = deploy(ws.path(), "carbon_black_cloud", &env, &registry, CBC_NOW);
        assert_eq!(seen.seen.lock().unwrap().len(), 2, "{prod}");
        assert_eq!(
            rows(&sent),
            [("deployed".to_owned(), None), ("deployed".to_owned(), None)],
            "{prod}"
        );
    }
    // A url this run cannot resolve, written unlike `lab`'s, is compared as
    // written, as `validate` compares it: `lab` deploys, and `prod` fails
    // only for its unset variable.
    let ws = cbc_two_tenants(
        "url = \"$CBC_PROD_URL\"\norg_key = \"ORGKEY01\"\nwatchlist = \"opentide\"\n",
        "",
    );
    let (registry, seen) = scripted("carbon_black_cloud", Vec::new());
    let (sent, _) = deploy(ws.path(), "carbon_black_cloud", &env, &registry, CBC_NOW);
    assert_eq!(seen.seen.lock().unwrap().len(), 1);
    let rows = rows(&sent);
    assert!(rows.contains(&("deployed".to_owned(), None)), "{rows:?}");
    assert!(
        !rows.iter().any(|(_, error)| error
            .as_deref()
            .is_some_and(|error| error.contains("carbon_black_tenant_watchlist_shared"))),
        "{rows:?}"
    );
}

/// A HarfangLab write's answer that says it stored the rule: its `status` list's first entry
/// is `true` (#4193). An answer without one is a refusal, not a deploy.
const HARFANGLAB_STORED: &str = r#"{"status": [{"status": true}]}"#;

const YARA_FILES: &str = "/api/data/threat_intelligence/YaraFile/";

/// A HarfangLab tenant listing `files` (harfanglab-1.0 1.18; the list's form is assumed) and
/// answering each create of a YARA file with the id `made`, in its `status` entry as HarfangLab
/// 6.3.25 does (#4604).
async fn harfanglab_yara(server: &wiremock::MockServer, files: &[serde_json::Value], made: &str) {
    use wiremock::matchers::{method, path};
    wiremock::Mock::given(method("GET"))
        .and(path(YARA_FILES))
        .respond_with(
            wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "count": files.len(), "next": null, "results": files,
            })),
        )
        .with_priority(1)
        .mount(server)
        .await;
    wiremock::Mock::given(method("POST"))
        .and(path(YARA_FILES))
        .respond_with(
            wiremock::ResponseTemplate::new(201)
                .set_body_json(serde_json::json!({"status": [{"status": true, "id": made}]})),
        )
        .with_priority(1)
        .mount(server)
        .await;
}

/// The id `uuid`'s shard records on the HarfangLab tenant `lab`.
fn harfanglab_id(ws: &Path, uuid: &str) -> Option<String> {
    let shard = ws.join(format!(".opentide/states/deployment/{uuid}.json"));
    let shard: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(shard).ok()?).unwrap();
    shard["platforms"]["harfanglab"]["lab"]
        .as_str()
        .map(str::to_owned)
}

/// A deploy of one new HarfangLab YARA rule on a tenant listing no file, whose create is
/// answered `status` with `body`: the result and the id the shard records.
fn harfanglab_creates_a_yara_file(status: u16, body: &serde_json::Value) -> (Sent, Option<String>) {
    use wiremock::matchers::{method, path};
    const YARA: &str = "00000000-0000-4000-8003-0000000000d0";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path(YARA_FILES))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"count": 0, "next": null, "results": []})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path(YARA_FILES))
            .respond_with(wiremock::ResponseTemplate::new(status).set_body_json(body))
            .expect(1)
            .mount(&server)
            .await;
        // The read of a Sigma rule of the uuid, after the write: none.
        wiremock::Mock::given(method("GET"))
            .respond_with(
                wiremock::ResponseTemplate::new(404)
                    .set_body_json(serde_json::json!({"detail": "Not found."})),
            )
            .with_priority(5)
            .mount(&server)
            .await;
    });
    let yara = "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        context: [file]\n        \
                os: Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n";
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nyara_source_id = \"src-y\"\n",
            server.uri()
        ),
        &[("a.yaml", rule("Loader", YARA, "A.", yara))],
    );
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let id = harfanglab_id(ws.path(), YARA);
    (sent, id)
}

/// #4595: a YARA create's answer gives its id at `status[0].id`, with no top-level `id`, as a
/// HarfangLab 6.3.25 tenant answered (#4227, row 1). The rule is deployed and that id recorded.
#[test]
fn harfanglab_records_the_id_a_yara_create_answers_in_its_status_entry() {
    let (sent, id) = harfanglab_creates_a_yara_file(
        200,
        &serde_json::json!({"status": [{
            "status": true,
            "id": "src-y-loader.yar",
            "content": "rule loader { condition: true }",
            "code": null,
            "filename": "loader.yar",
            "is_overwritten": false,
        }]}),
    );
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_eq!(id.as_deref(), Some("src-y-loader.yar"));
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// #4227, row 1: HarfangLab refuses a rule with HTTP 400, its compiler's message in `content`
/// or a member's messages under the member. The rule fails, the message in its error, and no id
/// is recorded.
#[test]
fn harfanglab_shows_the_tenant_s_message_of_a_refused_yara_file() {
    for (body, message) in [
        (
            serde_json::json!({"content": "line 3: syntax error, unexpected identifier"}),
            "line 3: syntax error, unexpected identifier",
        ),
        (
            serde_json::json!({"source_id": ["Invalid pk - object does not exist."]}),
            "Invalid pk - object does not exist.",
        ),
    ] {
        let (sent, id) = harfanglab_creates_a_yara_file(400, &body);
        let [(status, error)] = rows(&sent).try_into().unwrap();
        assert_eq!(status, "failed", "{body}");
        let error = error.unwrap();
        assert!(error.contains(message), "{error}");
        assert_eq!(id, None, "{body}");
        assert_ne!(sent.result.exit, ExitCode::Success, "{body}");
    }
}

#[test]
fn harfanglab_deletes_a_yara_file_with_the_documented_requests() {
    use wiremock::matchers::{method, path};
    const YARA: &str = "00000000-0000-4000-8003-000000000007";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("DELETE"))
            .and(path(format!("{YARA_FILES}yara-7/")))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(1)
            .mount(&server),
    );
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
            server.uri()
        ),
        &[(
            "a-loader.yaml",
            rule(
                "HarfangLab YARA Loader",
                YARA,
                "Retired.",
                "  harfanglab:\n    status: REMOVED\n    yara:\n      meta:\n        os: \
                 Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n",
            ),
        )],
    );
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{YARA}.json")),
        format!(
            "{{\"object_uuid\": \"{YARA}\", \"platforms\": {{\"harfanglab\": {{\"lab\": \
             \"yara-7\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_eq!(harfanglab_id(ws.path(), YARA), None, "the id is forgotten");
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// #4399: the push that merges pull request 41 folds the record's YARA file id
/// into the shard of a tenant that takes RELEASE, displacing production's
/// earlier id, not into the record's `duplicates`, where `retire-staging`
/// would delete the file production now runs; the rule is then updated at that
/// id, with no create and no delete. The record's id is shaped like a uuid but
/// is not the rule's, and only the forge's answer displaces: the version
/// fallback would list it as a duplicate.
#[test]
fn harfanglab_a_merged_yara_binding_folds_into_the_shard() {
    use wiremock::matchers::{method, path};
    const YARA: &str = "00000000-0000-4000-8003-000000000008";
    // A YARA file id the tenant gave the change's copy.
    const FILE: &str = "00000000-0000-4000-8003-0000000000f8";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("PUT"))
            .and(path(format!("{YARA_FILES}{FILE}/")))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(HARFANGLAB_STORED))
            .expect(1)
            .mount(&server)
            .await;
        for write in ["POST", "DELETE"] {
            wiremock::Mock::given(method(write))
                .respond_with(wiremock::ResponseTemplate::new(204))
                .expect(0)
                .mount(&server)
                .await;
        }
    });
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
            server.uri()
        ),
        &[(
            "a-loader.yaml",
            rule(
                "HarfangLab YARA Loader",
                YARA,
                "Merged.",
                "  harfanglab:\n    status: PRODUCTION\n    yara:\n      meta:\n        \
                 context: [file]\n        os: Windows\n      strings: '$a = \"loader\"'\n      \
                 condition: $a\n",
            ),
        )],
    );
    let shards = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(
        shards.join(format!("{YARA}.json")),
        format!(
            "{{\"object_uuid\": \"{YARA}\", \"platforms\": {{\"harfanglab\": {{\"lab\": \
             \"16\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let inflight = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&inflight).unwrap();
    let record = inflight.join(format!("{YARA}.json"));
    std::fs::write(
        &record,
        format!(
            "{{\"changes\": {{\"harfanglab\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{YARA}\", \"platforms\": {{\"harfanglab\": {{\"lab\": \"{FILE}\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    let states = ws.path().join("states.json");
    std::fs::write(&states, r#"{"github": {"41": "merged"}}"#).unwrap();
    let env = Env::from_pairs([
        ("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
    ]);
    let args = Args {
        strategies: vec!["RELEASE".into()],
        all: true,
        platform: Some("harfanglab".to_owned()),
        change_states: Some(states.to_str().unwrap().to_owned()),
        ..Args::default()
    };
    let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)], "{err}");
    assert_eq!(sent.result.exit, ExitCode::Success, "{err}");
    assert_eq!(
        harfanglab_id(ws.path(), YARA).as_deref(),
        Some(FILE),
        "{err}"
    );
    // The record keeps only production's displaced id, for `retire-staging`
    // to delete: nothing under `duplicates`, no binding.
    let kept: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
    assert_eq!(
        kept["displaced"],
        serde_json::json!({"harfanglab": {"lab": ["16"]}}),
        "{kept}"
    );
    let empty = |key: &str| {
        kept.get(key)
            .is_none_or(|value| value.as_object().is_some_and(serde_json::Map::is_empty))
    };
    assert!(empty("duplicates") && empty("platforms"), "{kept}");
}

/// #4224: deploys one HarfangLab YARA rule to a stub tenant whose `SigmaRule/{uuid}/` answers
/// `status` with `body`, through the command line with `json` or not: the YARA PUT is sent once
/// and the Sigma rule read once, never retried, and the run exits 0. Its stdout and stderr.
fn harfanglab_beside_a_sigma_rule(status: u16, body: &str, json: bool) -> (String, String) {
    harfanglab_beside_a_sigma_rule_with(status, body, if json { &["--json"] } else { &[] })
}

/// [`harfanglab_beside_a_sigma_rule`] with the global flags `flags`.
fn harfanglab_beside_a_sigma_rule_with(
    status: u16,
    body: &str,
    flags: &[&str],
) -> (String, String) {
    use wiremock::matchers::{method, path};
    const UUID: &str = "00000000-0000-4000-8003-0000000000c1";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        // The file has no recorded id: it is looked up by its marker, then created.
        harfanglab_yara(&server, &[], "41").await;
        wiremock::Mock::given(method("GET"))
            .and(path(format!(
                "/api/data/threat_intelligence/SigmaRule/{UUID}/"
            )))
            .respond_with(wiremock::ResponseTemplate::new(status).set_body_string(body))
            .expect(1)
            .mount(&server)
            .await;
    });
    let yara = "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        context: [file]\n        \
                os: Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n";
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
            server.uri()
        ),
        &[("a.yaml", rule("Loader", UUID, "A.", yara))],
    );
    let mut argv = flags.to_vec();
    argv.extend([
        "deploy",
        "--platform",
        "harfanglab",
        "--strategy",
        "PREVIEW",
        "--all",
    ]);
    let (code, out, err) = cli(
        ws.path(),
        &argv,
        &[("HARFANGLAB_API_TOKEN", "token".to_owned())],
    );
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{out}{err}");
    (out, err)
}

const HARFANGLAB_HELD: &str =
    r#"{"id": "00000000-0000-4000-8003-0000000000c1", "source_id": "src-0001"}"#;

/// #4224: a YARA rule whose uuid the tenant's own Sigma source still holds deploys, and the run
/// shows the warning `harfanglab_rule_leftover` with the rule; `--json` says the run warned.
#[test]
fn harfanglab_shows_the_sigma_rule_a_yara_rule_left() {
    let (_, err) = harfanglab_beside_a_sigma_rule(200, HARFANGLAB_HELD, false);
    let line = err
        .lines()
        .find(|line| line.contains("harfanglab_rule_leftover"))
        .unwrap_or_else(|| panic!("no leftover warning in {err}"));
    assert!(
        line.contains("warning")
            && line.contains("00000000-0000-4000-8003-0000000000c1")
            && line.contains("still holds the Sigma rule"),
        "{line}"
    );
    let (out, err) = harfanglab_beside_a_sigma_rule(200, HARFANGLAB_HELD, true);
    let json: serde_json::Value = serde_json::from_str(&out).unwrap_or_else(|_| panic!("{out}"));
    assert!(
        json["warnings"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(
                "Some rules reported deployment warnings"
            )),
        "{out}"
    );
    assert!(err.contains("harfanglab_rule_leftover"), "{err}");
}

/// #4224: another source's Sigma rule is logged at information level (`--debug`) and warns
/// nothing; a tenant that answers 503 is read once, never retried, and the rule still deploys.
#[test]
fn harfanglab_logs_another_sources_sigma_rule_and_reads_once() {
    // The warning's code, or the event's title as the log writes it.
    let leftover = |err: &str| {
        err.lines()
            .find(|line| {
                line.contains("harfanglab_rule_leftover") || line.contains("rule leftover")
            })
            .map(str::to_owned)
    };
    let foreign = HARFANGLAB_HELD.replace("src-0001", "src-other");
    let (_, err) = harfanglab_beside_a_sigma_rule(200, &foreign, false);
    assert_eq!(leftover(&err), None, "{err}");
    let (_, err) = harfanglab_beside_a_sigma_rule_with(200, &foreign, &["--debug"]);
    let line = leftover(&err).unwrap_or_else(|| panic!("no leftover event in {err}"));
    assert!(
        line.contains(" info: ")
            && line.contains("sigma_rule: 00000000-0000-4000-8003-0000000000c1"),
        "{line}"
    );
    let (_, err) = harfanglab_beside_a_sigma_rule_with(503, "busy", &["--debug"]);
    assert_eq!(leftover(&err), None, "{err}");
}

/// #4369: one run deploys a YARA rule, whose create lists the tenant's YARA files, then a Sigma
/// rule whose uuid one of those files still carries as its marker. With `flags`, its stdout and
/// stderr; the run exits 0. The file is in `source`.
fn harfanglab_sigma_beside_a_yara_file(source: &str, flags: &[&str]) -> (String, String) {
    use wiremock::matchers::{method, path};
    // The YARA rule sorts before the Sigma rule: it is deployed first and makes the listing.
    const YARA: &str = "00000000-0000-4000-8003-0000000000c0";
    const SIGMA: &str = "00000000-0000-4000-8003-0000000000c2";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        let left = serde_json::json!({
            "id": "yara-9",
            "source_id": source,
            "content": format!("rule old {{ meta: id = \"{SIGMA}\" condition: true }}"),
        });
        harfanglab_yara(&server, &[left], "41").await;
        wiremock::Mock::given(method("PUT"))
            .and(path(format!(
                "/api/data/threat_intelligence/SigmaRule/{SIGMA}/"
            )))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(HARFANGLAB_STORED))
            .expect(1)
            .mount(&server)
            .await;
        // Nothing is deleted.
        wiremock::Mock::given(method("DELETE"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(0)
            .mount(&server)
            .await;
    });
    let yara = "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        context: [file]\n        \
                os: Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n";
    let sigma = "  harfanglab:\n    status: STAGING\n    sigma:\n      logsource:\n        \
                 category: process_creation\n        product: windows\n      selections:\n        \
                 - name: selection\n          field: Image\n          value: cmd.exe\n      \
                 condition: selection\n";
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsigma_source_id = \"src-s\"\n\
             yara_source_id = \"src-y\"\n",
            server.uri()
        ),
        &[
            ("a.yaml", rule("Loader", YARA, "A.", yara)),
            ("b.yaml", rule("Shell", SIGMA, "B.", sigma)),
        ],
    );
    let mut argv = flags.to_vec();
    argv.extend([
        "deploy",
        "--platform",
        "harfanglab",
        "--strategy",
        "PREVIEW",
        "--all",
    ]);
    let (code, out, err) = cli(
        ws.path(),
        &argv,
        &[("HARFANGLAB_API_TOKEN", "token".to_owned())],
    );
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{out}{err}");
    (out, err)
}

/// #4369: a YARA file of the tenant's own YARA source that carries a Sigma rule's marker is the
/// warning `harfanglab_rule_leftover`, naming the file; nothing is deleted.
#[test]
fn harfanglab_shows_the_yara_file_a_sigma_rule_left() {
    let (_, err) = harfanglab_sigma_beside_a_yara_file("src-y", &[]);
    let line = err
        .lines()
        .find(|line| line.contains("still holds the YARA file"))
        .unwrap_or_else(|| panic!("no leftover warning in {err}"));
    assert!(
        line.contains("yara-9") && line.contains("00000000-0000-4000-8003-0000000000c2"),
        "{line}"
    );
    let (out, _) = harfanglab_sigma_beside_a_yara_file("src-y", &["--json"]);
    let json: serde_json::Value = serde_json::from_str(&out).unwrap_or_else(|_| panic!("{out}"));
    assert!(
        json["warnings"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(
                "Some rules reported deployment warnings"
            )),
        "{out}"
    );
}

/// #4369: another source's file warns nothing and is logged at information level (`--debug`)
/// with its id.
#[test]
fn harfanglab_logs_another_sources_yara_file() {
    let (_, err) = harfanglab_sigma_beside_a_yara_file("src-other", &[]);
    assert!(!err.contains("still holds the YARA file"), "{err}");
    assert!(!err.contains("rule leftover"), "{err}");
    let (_, err) = harfanglab_sigma_beside_a_yara_file("src-other", &["--debug"]);
    let line = err
        .lines()
        .find(|line| line.contains("rule leftover") && line.contains("yara_file"))
        .unwrap_or_else(|| panic!("no leftover event in {err}"));
    assert!(
        line.contains(" info: ") && line.contains("yara_file: yara-9"),
        "{line}"
    );
}

/// A HarfangLab tenant that still sets the removed `type` fails before
/// anything is sent or resolved, with the message `validate` reports: an
/// unset `$NAME` there is not looked up.
#[test]
fn harfanglab_refuses_a_tenant_that_still_sets_type() {
    let removed = "harfanglab tenant 'lab' setup: type: `type` is removed: a HarfangLab tenant \
                   takes both Sigma and YARA rules, and each rule's own `sigma` or `yara` block \
                   picks its kind; delete this key";
    for kind in ["Sigma", "$HARFANGLAB_TYPE"] {
        let ws = workspace(
            "harfanglab",
            "lab",
            &format!(
                "ssl = true\ntype = \"{kind}\"\nurl = \"https://hl-tenant.invalid/\"\napi_token = \
                 \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n"
            ),
            &[(
                "a.yaml",
                rule(
                    "HarfangLab YARA Loader",
                    "00000000-0000-4000-8003-000000000007",
                    "Retired.",
                    "  harfanglab:\n    status: REMOVED\n    yara:\n      meta:\n        os: \
                     Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n",
                ),
            )],
        );
        let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
        let (sent, stderr) = deploy(
            ws.path(),
            "harfanglab",
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(sent.result.status, Status::Failed, "{kind}");
        assert_eq!(rows(&sent), [("not_attempted".to_owned(), None)], "{kind}");
        let Json::Array(failures) = value(&sent, "failures") else {
            panic!("no failures")
        };
        let error = failures[0].get("error").and_then(Json::as_str).unwrap();
        assert_eq!(error, removed, "{kind}");
        assert!(!stderr.contains("HARFANGLAB_TYPE"), "{kind}: {stderr}");
    }
}

/// One HarfangLab tenant deploys Sigma rules and YARA files in one run
/// (platform-harfanglab 1.6): each rule goes to the endpoint of its own
/// block's kind, created, updated or deleted there; nothing is skipped for
/// its kind.
#[test]
#[expect(clippy::too_many_lines, reason = "one tenant, two runs, both kinds")]
fn harfanglab_deploys_sigma_and_yara_to_one_tenant() {
    use wiremock::matchers::{method, path};
    const SIGMA: &str = "00000000-0000-4000-8003-0000000000a1";
    const YARA: &str = "00000000-0000-4000-8003-0000000000a2";
    const GONE_SIGMA: &str = "00000000-0000-4000-8003-0000000000a3";
    const GONE_YARA: &str = "00000000-0000-4000-8003-0000000000a4";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let endpoint = "/api/data/threat_intelligence";
    rt.block_on(async {
        for (verb, at, status) in [
            ("PUT", format!("{endpoint}/SigmaRule/{SIGMA}/"), 200),
            ("DELETE", format!("{endpoint}/SigmaRule/{GONE_SIGMA}/"), 204),
            // The file found by its marker, and the one this run creates, put by the second.
            ("DELETE", format!("{endpoint}/YaraFile/old-yara/"), 204),
            ("PUT", format!("{endpoint}/YaraFile/yara-1/"), 200),
        ] {
            wiremock::Mock::given(method(verb))
                .and(path(at))
                .respond_with(
                    wiremock::ResponseTemplate::new(status).set_body_string(HARFANGLAB_STORED),
                )
                .mount(&server)
                .await;
        }
        let marked = serde_json::json!({
            "id": "old-yara",
            "source_id": "src-0001",
            "content": format!("rule r {{ meta: id = \"{GONE_YARA}\" condition: true }}"),
        });
        harfanglab_yara(&server, &[marked], "yara-1").await;
    });
    let sigma = |status: &str| {
        format!(
            "  harfanglab:\n    status: {status}\n    sigma:\n      logsource:\n        \
             category: process_creation\n        product: windows\n      selections:\n        \
             - name: selection\n          field: Image\n          value: cmd.exe\n      \
             condition: selection\n"
        )
    };
    let yara = |status: &str| {
        format!(
            "  harfanglab:\n    status: {status}\n    yara:\n      meta:\n        context: [file]\n        os: \
             Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n"
        )
    };
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
            server.uri()
        ),
        &[
            ("a.yaml", rule("Sigma rule", SIGMA, "A.", &sigma("STAGING"))),
            ("b.yaml", rule("YARA file", YARA, "B.", &yara("STAGING"))),
            (
                "c.yaml",
                rule("Gone Sigma", GONE_SIGMA, "C.", &sigma("REMOVED")),
            ),
            (
                "d.yaml",
                rule("Gone YARA", GONE_YARA, "D.", &yara("REMOVED")),
            ),
        ],
    );
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None); 4]);
    assert_eq!(sent.result.status, Status::Completed);
    // A YARA file's id is the tenant's and is kept; a Sigma rule keeps none.
    assert_eq!(harfanglab_id(ws.path(), YARA).as_deref(), Some("yara-1"));
    assert_eq!(harfanglab_id(ws.path(), GONE_YARA), None);
    assert_eq!(harfanglab_id(ws.path(), SIGMA), None);
    let lines = || -> Vec<String> {
        rt.block_on(server.received_requests())
            .unwrap()
            .iter()
            .map(|request| format!("{} {}", request.method, request.url.path()))
            .collect()
    };
    let first = lines();
    assert_eq!(
        first
            .iter()
            .filter(|line| **line == format!("GET {YARA_FILES}"))
            .count(),
        1,
        "{first:?}"
    );
    assert!(first.contains(&format!("POST {YARA_FILES}")), "{first:?}");
    assert!(
        first.contains(&format!("DELETE {YARA_FILES}old-yara/")),
        "{first:?}"
    );
    // The next run addresses the file by the recorded id.
    let (again, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(again.result.status, Status::Completed, "{:?}", rows(&again));
    let second = lines().split_off(first.len());
    assert!(
        second.contains(&format!("PUT {YARA_FILES}yara-1/")),
        "{second:?}"
    );
    assert!(
        !second.contains(&format!("POST {YARA_FILES}")),
        "{second:?}"
    );
}

/// Two HarfangLab YARA rules that are one YARA rule name (`a b`, `a-b`) fail
/// alone, each naming both, and send nothing; a rule of another name is
/// deployed (#3267).
#[test]
fn harfanglab_refuses_two_yara_rules_of_one_name_and_deploys_the_rest() {
    const A: &str = "00000000-0000-4000-8003-0000000000b1";
    const B: &str = "00000000-0000-4000-8003-0000000000b2";
    const C: &str = "00000000-0000-4000-8003-0000000000b3";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    // The one deployed rule is the only write the platform gets.
    rt.block_on(harfanglab_yara(&server, &[], "yara-1"));
    let yara = "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        context: [file]\n        \
                os: Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n";
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
            server.uri()
        ),
        &[
            ("a.yaml", rule("a b", A, "A.", yara)),
            ("b.yaml", rule("a-b", B, "B.", yara)),
            ("c.yaml", rule("a c", C, "C.", yara)),
        ],
    );
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let writes = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.method.as_str() == "POST")
        .count();
    assert_eq!(writes, 1);
    let rows = rows(&sent);
    let mut statuses: Vec<&str> = rows.iter().map(|(status, _)| status.as_str()).collect();
    statuses.sort_unstable();
    assert_eq!(statuses, ["deployed", "failed", "failed"], "{rows:?}");
    for (_, error) in rows.iter().filter(|(status, _)| status == "failed") {
        let error = error.as_deref().unwrap();
        for part in [A, B, "\"a b\"", "\"a-b\"", "`a_b`"] {
            assert!(error.contains(part), "{part}: {error}");
        }
    }
    assert_eq!(sent.result.status, Status::Failed);
}

/// A registered platform that forwards to a [`Scripted`] the test keeps.
struct Forward(&'static Scripted);

impl Platform for Forward {
    fn id(&self) -> &'static str {
        self.0.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// A deployer that answers each request in turn with `outcomes`: every
/// tenant's, or with `only` the requests of that tenant alone (the others
/// answered `Ok`), as tenants deploy at once.
struct Scripted {
    id: &'static str,
    outcomes: Mutex<std::collections::VecDeque<Result<(), ConnectorError>>>,
    seen: Mutex<Vec<(String, Operation)>>,
    only: Option<&'static str>,
}

impl Deployer for Scripted {
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.seen
            .lock()
            .unwrap()
            .push((request.rule_id.clone(), request.operation));
        let next = if self
            .only
            .is_none_or(|tenant| cx.tenant.label.tenant == tenant)
        {
            self.outcomes.lock().unwrap().pop_front().unwrap_or(Ok(()))
        } else {
            Ok(())
        };
        deploying(async move { next.map(|()| DeployOutcome::new(None, request.operation)) })
    }
}

impl Platform for Scripted {
    fn id(&self) -> &'static str {
        self.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

const SENTINEL_STAGING: &str = "  sentinel:\n    status: STAGING\n    query: SecurityEvent\n    \
     scheduling:\n      frequency: PT1H\n      lookback: PT1H\n    alert:\n      suppression: \
     false\n    grouping:\n      event: SingleAlert\n      alert:\n        enabled: false\n";

const SPLUNK_BLOCK: &str = "  splunk:\n    status: STAGING\n    query: index=main\n";

/// Three rules of `block`: First, Second and Third.
fn three_rules(block: &str) -> Vec<(&'static str, String)> {
    [
        ("a.yaml", "First", 1),
        ("b.yaml", "Second", 2),
        ("c.yaml", "Third", 3),
    ]
    .into_iter()
    .map(|(file, name, n)| {
        let uuid = format!("00000000-0000-4000-8099-00000000000{n}");
        (file, rule(name, &uuid, &format!("{name}."), block))
    })
    .collect()
}

/// A scripted `platform` deployer answering with `outcomes`, then `Ok`.
fn scripted(
    platform: &'static str,
    outcomes: Vec<Result<(), ConnectorError>>,
) -> (Registry, &'static Scripted) {
    scripted_on(platform, None, outcomes)
}

/// [`scripted`], `outcomes` answering only the requests of the tenant
/// `only` when it is set.
fn scripted_on(
    platform: &'static str,
    only: Option<&'static str>,
    outcomes: Vec<Result<(), ConnectorError>>,
) -> (Registry, &'static Scripted) {
    let scripted: &'static Scripted = Box::leak(Box::new(Scripted {
        id: platform,
        outcomes: Mutex::new(outcomes.into()),
        seen: Mutex::new(Vec::new()),
        only,
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Forward(scripted))).unwrap();
    (registry, scripted)
}

/// A Sentinel rule whose objective maps an id newer than ATT&CK v18 deploys
/// with the technique warning: the run's `warnings` say so, and the log has
/// it once for the rule, not once for each tenant.
#[test]
fn a_sentinel_technique_warning_reaches_the_run_once_per_rule() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;

    const OBJECTIVE: &str = "00000000-0000-4000-8002-000000000001";
    let text = rule(
        "Newer technique",
        "00000000-0000-4000-8099-000000000001",
        "d.",
        SENTINEL_STAGING,
    )
    .replacen(
        "response:",
        &format!("detection_model: {OBJECTIVE}\nresponse:"),
        1,
    );
    let ws = workspace("sentinel", "soc", SENTINEL_SETUP, &[("a.yaml", text)]);
    std::fs::create_dir_all(ws.path().join("objects/objectives")).unwrap();
    std::fs::write(
        ws.path().join("objects/objectives/o.yaml"),
        format!(
            "name: Objective\nmetadata:\n  uuid: {OBJECTIVE}\n  schema: objective::1.0\n  \
             version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
             objective:\n  priority: High\n  type: Threat\n  mitre_attack: [T1685.002, T1562.001]\n"
        ),
    )
    .unwrap();
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let first = std::fs::read_to_string(&config).unwrap();
    let second = first.replacen(
        "[[tenants]]\nname = \"soc\"",
        "[[tenants]]\nname = \"lab\"",
        1,
    );
    let tenants = &second[second.find("[[tenants]]").unwrap()..];
    std::fs::write(&config, format!("{first}\n{tenants}")).unwrap();

    let (registry, deployer) = scripted("sentinel", Vec::new());
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let captured = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let (sent, _) = tracing::subscriber::with_default(subscriber(layer), || {
        deploy(ws.path(), "sentinel", &env, &registry, 0)
    });
    assert_eq!(
        deployer.seen.lock().unwrap().len(),
        2,
        "one request each tenant"
    );
    assert_eq!(
        sent.result.warnings,
        ["Some rules reported deployment warnings"]
    );
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    assert_eq!(
        log.matches("technique_newer_than_sentinel_attack").count(),
        1,
        "{log}"
    );
    assert!(
        log.contains("sending T1562.008 in place of T1685.002"),
        "{log}"
    );
}

/// A refused rule fails alone: the rules after it are still sent, the run
/// reports the failure and exits 1. The Python deployer stopped the run at
/// the first refusal (`DEPLOYMENT_ERROR_RAISED` raised): opentide deploys
/// everything that can deploy.
#[test]
fn a_refused_rule_fails_alone_and_the_rules_after_it_are_deployed() {
    let splunk_setup = "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\n";
    for (platform, setup, block) in [
        ("sentinel", SENTINEL_SETUP, SENTINEL_STAGING),
        ("splunk", splunk_setup, SPLUNK_BLOCK),
    ] {
        let ws = workspace(platform, "soc", setup, &three_rules(block));
        let (registry, deployer) = scripted(
            platform,
            vec![
                Ok(()),
                Err(ConnectorError::refused(
                    platform,
                    "soc",
                    None,
                    "PUT https://x failed with HTTP 400 BadRequest: no",
                    None,
                )),
            ],
        );
        let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET), ("SPLUNK_TOKEN", SECRET)]);
        let (sent, stderr) = deploy(ws.path(), platform, &env, &registry, 0);
        let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
        assert_eq!(statuses, ["deployed", "failed", "deployed"], "{platform}");
        assert_eq!(deployer.seen.lock().unwrap().len(), 3, "{platform}");
        assert!(
            stderr.contains(&format!(
                "✗ {platform} · 2 deployed, 1 failed, 0 not attempted · "
            )),
            "{stderr}"
        );
        assert_eq!(sent.result.exit, ExitCode::Failure, "{platform}");
        assert_eq!(sent.result.status, Status::Failed, "{platform}");
        assert_eq!(
            value(&sent, "error"),
            &Json::str(
                "Deployment to {platform} failed on Second: PUT https://x failed with HTTP 400 \
                 BadRequest: no"
                    .replace("{platform}", platform)
            ),
            "{platform}"
        );
        assert_eq!(
            value(&sent, "failures"),
            &Json::Array(vec![Json::object([
                ("platform", Json::str(platform)),
                ("tenant", Json::str("soc")),
                ("id", Json::str("00000000-0000-4000-8099-000000000002")),
                ("name", Json::str("Second")),
                (
                    "error",
                    Json::str("PUT https://x failed with HTTP 400 BadRequest: no")
                ),
            ])]),
            "{platform}"
        );
        assert_eq!(
            value(&sent, "deployed"),
            &Json::Array(vec![Json::str(platform)]),
            "{platform}"
        );
    }
}

/// A tenant that refuses the credentials stops only its own rules: the
/// next tenant gets every rule. The refusal came on the tenant's first
/// rule, before it took anything, so no rule was sent to it: each of its
/// rules is `not attempted`, and the failure is the tenant's (#1701).
#[test]
fn a_tenant_refusing_the_credentials_stops_only_its_own_rules() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let second = text.replacen(
        "[[tenants]]\nname = \"soc\"",
        "[[tenants]]\nname = \"lab\"",
        1,
    );
    let tenants = &second[second.find("[[tenants]]").unwrap()..];
    std::fs::write(&config, format!("{text}\n{tenants}")).unwrap();
    let (registry, deployer) = scripted_on(
        "sentinel",
        Some("soc"),
        vec![Err(ConnectorError::Authentication {
            status: None,
            platform: "sentinel".into(),
            tenant: "soc".into(),
            message: "the credentials were refused".into(),
            detail: None,
        })],
    );
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let (sent, stderr) = deploy(ws.path(), "sentinel", &env, &registry, 0);
    let mut by_tenant: Vec<(String, String)> = match value(&sent, "results") {
        Json::Array(rows) => rows
            .iter()
            .map(|row| {
                let text = |key| {
                    row.get(key)
                        .and_then(Json::as_str)
                        .unwrap_or_default()
                        .to_owned()
                };
                (text("tenant"), text("status"))
            })
            .collect(),
        other => panic!("{other:?}"),
    };
    by_tenant.sort();
    assert_eq!(
        by_tenant,
        [
            ("lab", "deployed"),
            ("lab", "deployed"),
            ("lab", "deployed"),
            ("soc", "not_attempted"),
            ("soc", "not_attempted"),
            ("soc", "not_attempted"),
        ]
        .map(|(tenant, status)| (tenant.to_owned(), status.to_owned()))
    );
    assert_eq!(deployer.seen.lock().unwrap().len(), 4);
    assert!(
        stderr.contains("not attempted: tenant soc failed"),
        "{stderr}"
    );
    // One cause, one failure: the tenant's.
    assert_failed_before_any_rule(
        &sent,
        "sentinel",
        "soc",
        "sentinel tenant 'soc': the credentials were refused",
    );
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    assert_eq!(failures.len(), 1, "{failures:?}");
    assert_eq!(
        value(&sent, "error"),
        &Json::str(
            "Deployment to sentinel failed on tenant soc: sentinel tenant 'soc': the credentials were refused"
        )
    );
    // No rule failed, and the one tenant that failed refused its credential:
    // `authentication_failed` naming it, not `issues_found`.
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("authentication_failed"),
        "{:?}",
        sent.result
    );
    assert_eq!(value(&sent, "tenant"), &Json::str("soc"));
    assert!(sent.result.get("refused_tenants").is_none());
    assert_eq!(
        value(&sent, "deployed"),
        &Json::Array(vec![Json::str("sentinel")])
    );
}

/// A Sentinel workspace with the tenants `soc` and `lab`, whose deployer
/// answers each tenant's first request with the next of `outcomes`.
fn two_tenants_failing(outcomes: Vec<Result<(), ConnectorError>>) -> Sent {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let second = text.replacen(
        "[[tenants]]\nname = \"soc\"",
        "[[tenants]]\nname = \"lab\"",
        1,
    );
    let tenants = &second[second.find("[[tenants]]").unwrap()..];
    std::fs::write(&config, format!("{text}\n{tenants}")).unwrap();
    let (registry, _) = scripted("sentinel", outcomes);
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    deploy(ws.path(), "sentinel", &env, &registry, 0).0
}

fn refused_by(tenant: &str) -> ConnectorError {
    ConnectorError::Authentication {
        status: Some(401),
        platform: "sentinel".into(),
        tenant: tenant.into(),
        message: "the credentials were refused".into(),
        detail: None,
    }
}

/// Every tenant that failed refused the credentials: `authentication_failed`
/// names the first and lists them all, as `validate query --live` does.
#[test]
fn several_tenants_refusing_the_credentials_are_authentication_failed_naming_them() {
    let sent = two_tenants_failing(vec![Err(refused_by("soc")), Err(refused_by("lab"))]);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("authentication_failed"),
        "{:?}",
        sent.result
    );
    assert_eq!(value(&sent, "tenant"), &Json::str("soc"));
    assert_eq!(
        value(&sent, "refused_tenants"),
        &Json::Array(vec![Json::str("soc"), Json::str("lab")])
    );
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    assert_eq!(failures.len(), 2, "{failures:?}");
}

/// A tenant that failed another way beside the refused one: the run has no
/// one cause, and is `command_failed` as before, naming no tenant.
#[test]
fn a_refusal_beside_another_tenant_failure_is_not_authentication_failed() {
    let unreachable = ConnectorError::Unreachable {
        platform: "sentinel".into(),
        tenant: "lab".into(),
        address: "https://management.azure.com".into(),
        reason: "connection refused".into(),
    };
    let sent = two_tenants_failing(vec![Err(refused_by("soc")), Err(unreachable)]);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert!(sent.result.failure.code.is_none(), "{:?}", sent.result);
    assert!(sent.result.get("tenant").is_none());
    assert!(sent.result.get("refused_tenants").is_none());
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    assert_eq!(failures.len(), 2, "{failures:?}");
}

fn unreachable_at(tenant: &str) -> ConnectorError {
    ConnectorError::Unreachable {
        platform: "sentinel".into(),
        tenant: tenant.into(),
        address: "https://management.azure.com".into(),
        reason: "connection refused".into(),
    }
}

/// Every tenant that failed could not be reached (a refused connection, DNS,
/// a certificate it is not trusted for): `tenant_unreachable` names the
/// first and lists them all, as `validate query --live` names its tenant.
#[test]
fn several_tenants_unreachable_are_tenant_unreachable_naming_them() {
    let sent = two_tenants_failing(vec![Err(unreachable_at("soc")), Err(unreachable_at("lab"))]);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("tenant_unreachable"),
        "{:?}",
        sent.result
    );
    assert_eq!(value(&sent, "tenant"), &Json::str("soc"));
    assert_eq!(
        value(&sent, "unreachable_tenants"),
        &Json::Array(vec![Json::str("soc"), Json::str("lab")])
    );
    assert!(sent.result.get("refused_tenants").is_none());
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    assert_eq!(failures.len(), 2, "{failures:?}");
}

/// One unreachable tenant beside one that refused the credential: no one
/// cause, `command_failed` whichever comes first.
#[test]
fn an_unreachable_tenant_beside_a_refusal_is_not_tenant_unreachable() {
    for outcomes in [
        vec![Err(unreachable_at("soc")), Err(refused_by("lab"))],
        vec![Err(refused_by("soc")), Err(unreachable_at("lab"))],
    ] {
        let sent = two_tenants_failing(outcomes);
        assert_eq!(sent.result.exit, ExitCode::Failure);
        assert!(sent.result.failure.code.is_none(), "{:?}", sent.result);
        assert!(sent.result.get("tenant").is_none());
        assert!(sent.result.get("unreachable_tenants").is_none());
        assert!(sent.result.get("refused_tenants").is_none());
    }
}

/// A tenant that answered too slowly is not one that could not be reached:
/// the run stays `command_failed`, as `validate query --live` keeps a single
/// timeout apart.
#[test]
fn a_tenant_that_timed_out_is_not_tenant_unreachable() {
    let timeout = ConnectorError::Timeout {
        platform: "sentinel".into(),
        tenant: "soc".into(),
        address: "https://management.azure.com".into(),
        seconds: 30,
    };
    let sent = two_tenants_failing(vec![Err(timeout), Err(unreachable_at("lab"))]);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert!(sent.result.failure.code.is_none(), "{:?}", sent.result);
    assert!(sent.result.get("tenant").is_none());
    assert!(sent.result.get("unreachable_tenants").is_none());
}

/// A tenant on a port nothing listens on, through the real connectors of two
/// kinds (Elastic's own connection errors, Datadog's own code): the run is
/// `tenant_unreachable` naming the tenant, nothing was deployed, and the exit
/// code is `1`. Port 1 is below every ephemeral range, which a port bound and
/// released is not (#3749).
#[test]
fn a_deploy_to_a_closed_port_is_tenant_unreachable() {
    let elastic = elastic_workspace(
        "http://127.0.0.1:1",
        &[(
            "a.yaml",
            "First rule",
            "00000000-0000-4000-8099-000000000f01",
            elastic_block("STAGING", ""),
        )],
    );
    let datadog_setup = "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \
                         \"$DD_APP_KEY\"\napi_url = \"http://127.0.0.1:1/\"\n\
                         [tenants.setup.notifications]\nsoc = \"@slack-soc\"\n";
    let datadog = workspace(
        "datadog",
        "eu",
        datadog_setup,
        &[(
            "a.yaml",
            rule(
                "Failed logins",
                "00000000-0000-4000-8099-000000000f02",
                "Failed logins.",
                DATADOG_BLOCK,
            ),
        )],
    );
    let env = Env::from_pairs([
        ("ELASTIC_API_KEY".to_owned(), "key".to_owned()),
        ("DD_API_KEY".to_owned(), "api".to_owned()),
        ("DD_APP_KEY".to_owned(), "app".to_owned()),
    ]);
    for (ws, platform, tenant) in [(&elastic, "elastic", "lab"), (&datadog, "datadog", "eu")] {
        let (sent, text) = deploy(
            ws.path(),
            platform,
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(sent.result.exit, ExitCode::Failure, "{platform}: {text}");
        assert_eq!(
            sent.result.failure.code.as_deref(),
            Some("tenant_unreachable"),
            "{platform}: {:?}",
            sent.result
        );
        assert_eq!(value(&sent, "tenant"), &Json::str(tenant), "{platform}");
        assert!(sent.result.get("unreachable_tenants").is_none());
        assert_eq!(value(&sent, "deployed"), &Json::Array(Vec::new()));
        assert_failed_before_any_rule(&sent, platform, tenant, "");
    }
}

/// A rule refused before planning (vendor ids on the rule) is a failure
/// the result lists, while the other rules deploy.
#[test]
fn a_rule_refused_before_planning_is_listed_with_the_failures() {
    let mut rules = three_rules(SENTINEL_STAGING);
    rules[1].1.push_str("    rule_id: legacy-1\n");
    let ws = workspace("sentinel", "soc", SENTINEL_SETUP, &rules);
    let (registry, deployer) = scripted("sentinel", Vec::new());
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &registry, 0);
    assert_eq!(deployer.seen.lock().unwrap().len(), 2);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    assert_eq!(failures.len(), 1, "{failures:?}");
    assert_eq!(
        failures[0].get("id"),
        Some(&Json::str("00000000-0000-4000-8099-000000000002"))
    );
}

/// Two deploys of one workspace never overlap (#4023): while another run
/// holds the workspace's deployment state the deploy sends nothing, says it
/// waits, and when the lock is released it plans from the state the other
/// wrote and goes on.
#[test]
fn a_deploy_waits_while_another_holds_the_deployment_state() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;
    use opentide_workspace::state::lock;

    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let (registry, deployer) = scripted("sentinel", Vec::new());
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let held = lock::acquire(ws.path(), &|| false, &mut |_| {}).unwrap();
    let captured = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let sent = std::thread::scope(|scope| {
        let run = scope.spawn(|| {
            tracing::subscriber::with_default(subscriber(layer), || {
                deploy(ws.path(), "sentinel", &env, &registry, 0)
            })
            .0
        });
        std::thread::sleep(Duration::from_millis(600));
        assert!(
            deployer.seen.lock().unwrap().is_empty(),
            "the deploy sent while the lock was held"
        );
        assert!(
            !run.is_finished(),
            "the deploy ended while the lock was held"
        );
        drop(held);
        run.join().unwrap()
    });
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert_eq!(deployer.seen.lock().unwrap().len(), 3);
    assert!(
        captured.text().contains("deployment_state_wait")
            || captured.text().contains("Deployment state wait"),
        "{}",
        captured.text()
    );
}

/// Ctrl-C while the deploy waits for the lock ends it, interrupted, before
/// anything is sent.
#[test]
fn an_interrupt_while_the_deploy_waits_for_the_state_sends_nothing() {
    use opentide_workspace::state::lock;

    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let (registry, deployer) = scripted("sentinel", Vec::new());
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let _held = lock::acquire(ws.path(), &|| false, &mut |_| {}).unwrap();
    let started = std::time::Instant::now();
    let pressed = move || started.elapsed() > Duration::from_millis(300);
    let (sent, _) = deploy_watched(
        ws.path(),
        &Args {
            all: true,
            strategies: vec!["PREVIEW".into(), "RELEASE".into()],
            platform: Some("sentinel".into()),
            ..Args::default()
        },
        &env,
        (&registry, 0),
        &Buffer::default(),
        &pressed,
    );
    assert_eq!(sent.result.exit, ExitCode::Interrupted);
    assert!(deployer.seen.lock().unwrap().is_empty());
}

/// A directory that is no workspace is refused as before, and the lock does
/// not make a `.opentide/` there.
#[test]
fn a_folder_that_is_no_workspace_is_not_locked() {
    let dir = tempfile::tempdir().unwrap();
    let (registry, deployer) = scripted("sentinel", Vec::new());
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let _ = deploy(dir.path(), "sentinel", &env, &registry, 0);
    assert!(deployer.seen.lock().unwrap().is_empty());
    assert!(!dir.path().join(".opentide").exists());
}

/// An interrupt still stops the run: the rule it came on fails, nothing
/// after it is sent, and the failures before it are still listed.
#[test]
fn an_interrupt_stops_the_run_and_keeps_the_failures_before_it() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let (registry, deployer) = scripted(
        "sentinel",
        vec![
            Err(ConnectorError::refused(
                "sentinel",
                "soc",
                None,
                "PUT https://x failed with HTTP 400",
                None,
            )),
            Err(ConnectorError::Cancelled),
        ],
    );
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &registry, 0);
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["failed", "failed", "not_attempted"]);
    assert_eq!(deployer.seen.lock().unwrap().len(), 2);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(
        value(&sent, "error"),
        &Json::str("Deployment to sentinel failed on Second: interrupted")
    );
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    let names: Vec<_> = failures
        .iter()
        .filter_map(|failure| failure.get("name"))
        .collect();
    assert_eq!(names, [&Json::str("First"), &Json::str("Second")]);
}

/// A rule refused on one platform leaves the next platform's rules to
/// deploy.
#[test]
fn a_refused_rule_on_one_platform_leaves_the_next_platform_to_deploy() {
    let ws = workspace("sentinel", "soc", SENTINEL_SETUP, &[]);
    let platforms = ws.path().join(".opentide/configurations/platforms");
    std::fs::write(
        platforms.join("splunk.toml"),
        "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"lab\"\n\
         strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nurl = \"splunk.invalid\"\n\
         token = \"$SPLUNK_TOKEN\"\n",
    )
    .unwrap();
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        rule(
            "Both",
            "00000000-0000-4000-8099-000000000001",
            "Both.",
            &format!("{SENTINEL_STAGING}{SPLUNK_BLOCK}"),
        ),
    )
    .unwrap();
    let refused = ConnectorError::refused(
        "sentinel",
        "soc",
        None,
        "PUT https://x failed with HTTP 400",
        None,
    );
    let sentinel: &'static Scripted = Box::leak(Box::new(Scripted {
        id: "sentinel",
        outcomes: Mutex::new([Err(refused)].into()),
        seen: Mutex::new(Vec::new()),
        only: None,
    }));
    let splunk: &'static Scripted = Box::leak(Box::new(Scripted {
        id: "splunk",
        outcomes: Mutex::new(std::collections::VecDeque::new()),
        seen: Mutex::new(Vec::new()),
        only: None,
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Forward(sentinel))).unwrap();
    registry.register(Box::new(Forward(splunk))).unwrap();
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET), ("SPLUNK_TOKEN", SECRET)]);
    let (sent, _) = deploy_with(ws.path(), &args, &env, &registry, 0);
    let mut statuses: Vec<(String, String)> = match value(&sent, "results") {
        Json::Array(rows) => rows
            .iter()
            .map(|row| {
                let text = |key| {
                    row.get(key)
                        .and_then(Json::as_str)
                        .unwrap_or_default()
                        .to_owned()
                };
                (text("platform"), text("status"))
            })
            .collect(),
        other => panic!("{other:?}"),
    };
    statuses.sort();
    assert_eq!(
        statuses,
        [("sentinel", "failed"), ("splunk", "deployed")]
            .map(|(platform, status)| (platform.to_owned(), status.to_owned()))
    );
    assert_eq!(splunk.seen.lock().unwrap().len(), 1);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    // Both platforms' sends ran on the process's one runtime (#1558).
    assert_eq!(opentide_connectors::runtime::started(), 1);
}

#[test]
fn a_platform_without_tenants_is_refused_before_anything_is_sent() {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel.toml"),
        "[platform]\nenabled = true\nname = \"Stand-in\"\n",
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join("a.yaml"),
        rule(
            "Only",
            "00000000-0000-4000-8099-000000000009",
            "Only.",
            SENTINEL_BLOCK,
        ),
    )
    .unwrap();
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let (sent, stderr) = deploy(dir.path(), "sentinel", &env, &Registry::new(), 0);
    assert_eq!(stderr, "");
    assert_eq!(sent.result.status, Status::Failed);
    assert_eq!(
        sent.result.message.as_deref(),
        Some(
            "Cannot deploy: sentinel has no tenants configured in \
             .opentide/configurations/platforms/sentinel.toml"
        )
    );
    assert_eq!(sent.result.exit, ExitCode::Failure);
    let report = sent.report();
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(
        report.outcome.failure.map(|failure| failure.code),
        Some("command_failed".to_owned())
    );
}

#[test]
fn a_platform_with_no_rule_to_deploy_is_skipped_and_counts_the_blocks_left_out() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &[(
            "design.yaml",
            rule(
                "Designed",
                "00000000-0000-4000-8099-000000000010",
                "Designed.",
                &SENTINEL_BLOCK.replace("REMOVED", "DESIGN"),
            ),
        )],
    );
    let env = Env::from_pairs([("GITHUB_ACTIONS", "true")]);
    let (sent, stderr) = deploy(ws.path(), "sentinel", &env, &Registry::new(), 0);
    assert_eq!(stderr, "");
    assert_eq!(sent.result.status, Status::Skipped);
    assert_eq!(
        sent.result.message.as_deref(),
        Some("No rules to deploy for this platform")
    );
    let report = sent.report();
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        report.outcome_line.as_deref(),
        Some("No rule has a status PREVIEW or RELEASE deploys · 1 rule in DESIGN")
    );
}

const S1_SETUP: &str = "ssl = true\nurl = \"https://s1.invalid\"\naccount_id = 1001\napi_token = \
     \"$S1_API_TOKEN\"\n";

fn s1_block(status: &str) -> String {
    format!(
        "  sentinel_one:\n    status: {status}\n    condition:\n      type: Single Event\n      \
         single_event:\n        query: src.process.name = 'cmd.exe'\n    response:\n      \
         treat_as_threat: Malicious\n      network_quarantine: false\n"
    )
}

/// SentinelOne rules every one of which deployment state refuses or skips
/// before any request: no tenant is contacted.
fn s1_workspace(rules: &[(&str, &str, &str)]) -> tempfile::TempDir {
    let files: Vec<(&str, String)> = rules
        .iter()
        .map(|(file, uuid, status)| (*file, rule("S1 rule", uuid, "S1.", &s1_block(status))))
        .collect();
    workspace("sentinel_one", "lab", S1_SETUP, &files)
}

#[test]
fn deployment_state_refuses_or_skips_rules_before_any_request() {
    let ws = s1_workspace(&[
        ("a.yaml", "00000000-0000-4000-8099-000000000021", "STAGING"),
        ("b.yaml", "00000000-0000-4000-8099-000000000022", "DISABLED"),
        ("c.yaml", "00000000-0000-4000-8099-000000000023", "STAGING"),
    ]);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    // A shard that names another rule.
    std::fs::write(
        states.join("00000000-0000-4000-8099-000000000023.json"),
        "{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"x\", \"platforms\": {}}",
    )
    .unwrap();
    // A PREVIEW run in a pull request's CI cannot keep a created id.
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        keep_deprecated: Some(true),
        platform: Some("sentinel_one".into()),
        ..Args::default()
    };
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &Registry::new(), 0);
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed");
    assert!(
        rows[0]
            .1
            .as_deref()
            .unwrap()
            .contains("in CI cannot keep the id a create would return")
    );
    assert_eq!(rows[1].0, "skipped");
    assert_eq!(rows[2].0, "failed");
    assert!(
        rows[2]
            .1
            .as_deref()
            .unwrap()
            .contains("records object_uuid \"x\""),
        "{rows:?}"
    );
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert!(stderr.contains("[2/3] · skipped "), "{stderr}");
    // `--persist-state-externally` lifts the CI refusal: the create would be sent.
    let persist = Args {
        persist_state_externally: true,
        uuids: vec!["00000000-0000-4000-8099-000000000022".into()],
        all: false,
        ..args
    };
    let (sent, _) = deploy_with(ws.path(), &persist, &env, &Registry::new(), 0);
    assert_eq!(rows_of(&sent), ["skipped"]);
    assert_eq!(value(&sent, "scope"), &Json::str("selected"));
}

fn rows_of(sent: &Sent) -> Vec<String> {
    rows(sent).into_iter().map(|(status, _)| status).collect()
}

#[test]
fn a_create_is_refused_while_git_ignores_deployment_state() {
    let ws = s1_workspace(&[("a.yaml", "00000000-0000-4000-8099-000000000031", "STAGING")]);
    std::fs::write(ws.path().join(".gitignore"), ".opentide/states/\n").unwrap();
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let (sent, _) = deploy(ws.path(), "sentinel_one", &env, &Registry::new(), 0);
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed");
    assert!(
        rows[0].1.as_deref().unwrap().starts_with(
            "git ignores .opentide/states/deployment/ (.gitignore:1: .opentide/states/)"
        ),
        "{rows:?}"
    );
}

#[test]
fn usage_errors_and_selections_that_match_nothing_are_refused_before_planning() {
    let ws = s1_workspace(&[("a.yaml", "00000000-0000-4000-8099-000000000041", "STAGING")]);
    let none = Env::from_pairs(Vec::<(String, String)>::new());
    let base = Args {
        platform: Some("sentinel_one".into()),
        all: true,
        ..Args::default()
    };
    let (sent, _) = deploy_with(ws.path(), &base, &none, &Registry::new(), 0);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("usage_missing_option")
    );
    let typo = Args {
        strategies: vec!["PREVEW".into()],
        ..base.clone()
    };
    let (sent, _) = deploy_with(ws.path(), &typo, &none, &Registry::new(), 0);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("usage_invalid_choice")
    );
    assert_eq!(sent.result.failure.suggestion.as_deref(), Some("PREVIEW"));
    let plan = Env::from_pairs([("DEPLOYMENT_PLAN", "STAGING")]);
    let preview = Args {
        strategies: vec!["PREVIEW".into()],
        ..base.clone()
    };
    let (sent, _) = deploy_with(ws.path(), &preview, &plan, &Registry::new(), 0);
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("usage_invalid_value")
    );
    let unmatched = Args {
        all: false,
        uuids: vec!["00000000-0000-4000-8099-00000000ffff".into()],
        ..preview.clone()
    };
    let (sent, _) = deploy_with(ws.path(), &unmatched, &none, &Registry::new(), 0);
    assert_eq!(value(&sent, "scope"), &Json::str("selected"));
    assert_eq!(sent.result.exit, ExitCode::Failure);
    // No git checkout: the changed rules cannot be read.
    let changed = Args {
        all: false,
        ..preview.clone()
    };
    let (sent, _) = deploy_with(ws.path(), &changed, &none, &Registry::new(), 0);
    let Some(message) = &sent.result.message else {
        panic!("a message")
    };
    assert!(message.contains("needs a git checkout"), "{message}");
    // A platform the plan does not reach.
    let other = Args {
        platform: Some("crowdstrike".into()),
        ..preview.clone()
    };
    let (sent, _) = deploy_with(ws.path(), &other, &none, &Registry::new(), 0);
    assert_eq!(sent.result.status, Status::Skipped);
    assert_eq!(value(&sent, "platform"), &Json::str("crowdstrike"));
}

#[test]
fn every_platform_without_tenants_can_be_skipped_with_skip_unconfigured() {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel_one.toml"),
        "[platform]\nenabled = true\nname = \"Stand-in\"\n",
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join("a.yaml"),
        rule(
            "S1",
            "00000000-0000-4000-8099-000000000051",
            "S1.",
            &s1_block("STAGING"),
        ),
    )
    .unwrap();
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("sentinel_one".into()),
        skip_unconfigured: true,
        ..Args::default()
    };
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let (sent, _) = deploy_with(dir.path(), &args, &env, &Registry::new(), 0);
    assert_eq!(sent.result.status, Status::Skipped);
    assert!(matches!(&sent.result.message, Some(text) if text.starts_with("Skipped deploy: ")));
    assert_eq!(sent.report().outcome.exit_code, ExitCode::Success);
}

/// A workspace of `platform` whose rules each have their id `state` on the
/// tenant `lab`: (file, uuid, block, recorded id); a Sysdig binding records
/// the name `Recorded rule` in no policy.
fn stated(platform: &str, setup: &str, rules: &[(&str, &str, String, &str)]) -> tempfile::TempDir {
    let files: Vec<(&str, String)> = rules
        .iter()
        .map(|(file, uuid, block, _)| (*file, rule("Recorded rule", uuid, "Recorded.", block)))
        .collect();
    let ws = workspace(platform, "lab", setup, &files);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    for (_, uuid, _, id) in rules {
        // A Sysdig binding is an object: the rule's name and policies too.
        let binding = if platform == "sysdig" {
            format!("{{\"id\": \"{id}\", \"name\": \"Recorded rule\", \"policies\": []}}")
        } else {
            format!("\"{id}\"")
        };
        std::fs::write(
            states.join(format!("{uuid}.json")),
            format!(
                "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"{platform}\": {{\"lab\": {binding}}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
            ),
        )
        .unwrap();
    }
    ws
}

/// The CrowdStrike sign-in of `crowdstrike/deploy` and its `DELETE` of
/// `cs-rule-missing` answered `404`, then the read of that rule the deploy
/// sends next (#3849), answered `200` with `body`, and, when `listed`, the
/// listing of the tenant's rules a rule confirmed gone is looked up in by its
/// marker (the adoption seam, row 3b), with none carrying it.
fn crowdstrike_delete_replay(body: &str, listed: bool) -> (Proxy, Env, tempfile::NamedTempFile) {
    let text =
        std::fs::read_to_string(repo().join("tests/cassettes/crowdstrike/deploy.json")).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    let delete = cassette.interactions[7].clone();
    let mut read = delete.clone();
    read.request.method = "GET".into();
    read.response.status = 200;
    read.response.body = opentide_cassette::cassette::Body::Text(body.to_owned());
    let mut listing = read.clone();
    listing.request.url = "https://api.eu-1.crowdstrike.com/correlation-rules/queries/rules/v1?\
                           limit=100&offset=0"
        .into();
    listing.response.body = opentide_cassette::cassette::Body::Text(
        r#"{"meta":{"pagination":{"total":0}},"resources":[],"errors":[]}"#.to_owned(),
    );
    let token = cassette.interactions[0].clone();
    cassette.interactions = if listed {
        vec![token, delete, read, listing]
    } else {
        vec![token, delete, read]
    };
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
            .chain([("CROWDSTRIKE_CLIENT_SECRET".to_owned(), SECRET.to_owned())]),
    );
    (proxy, env, ca)
}

/// The workspace of one CrowdStrike rule to delete (`REMOVED`), recorded as
/// `cs-rule-missing`, and its uuid.
fn crowdstrike_removed_workspace() -> (tempfile::TempDir, &'static str) {
    let block = "  crowdstrike:\n    status: REMOVED\n    query: \"#event_simpleName=ProcessRollup2\"\n    \
         details:\n      trigger: verbose\n      outcome: detection\n    schedule:\n      frequency: \
         1h\n      lookback: 2h\n"
        .to_owned();
    let uuid = "00000000-0000-4000-8099-000000000061";
    let ws = stated(
        "crowdstrike",
        "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\nclient_secret = \
         \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
        &[("a.yaml", uuid, block, "cs-rule-missing")],
    );
    (ws, uuid)
}

#[test]
fn crowdstrike_stops_on_a_delete_the_tenant_refuses() {
    let (ws, uuid) = crowdstrike_removed_workspace();
    // The token, the DELETE the tenant answers 404, then the read of the
    // rule, which the tenant still lists.
    let (proxy, env, _ca) = crowdstrike_delete_replay(
        r#"{"meta":{},"resources":[{"id":"cs-rule-missing","status":"active"}],"errors":[]}"#,
        false,
    );
    let (sent, _) = deploy(
        ws.path(),
        "crowdstrike",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(
        rows(&sent),
        [(
            "failed".to_owned(),
            Some(
                "could not delete the rule: Was not able to delete rule with ID cs-rule-missing \
                 against tenant lab - Error Code 404"
                    .to_owned()
            )
        )]
    );
    // The shard is kept: the platform did not confirm the delete.
    assert!(
        ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json"))
            .is_file()
    );
}

/// A removed rule CrowdStrike no longer holds (#3849): its `DELETE` answers
/// `404` and the read of the rule, `200` with CrowdStrike's `404` error,
/// confirms it gone. The row is skipped as already gone, nothing is counted
/// under `delete`, and the id is forgotten.
#[test]
fn crowdstrike_a_removed_rule_the_tenant_no_longer_holds_is_skipped() {
    let (ws, uuid) = crowdstrike_removed_workspace();
    let (proxy, env, _ca) = crowdstrike_delete_replay(
        r#"{"meta":{},"resources":[],"errors":[{"code":404,"message":"rule not found"}]}"#,
        true,
    );
    let (sent, _) = deploy(
        ws.path(),
        "crowdstrike",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("skipped".to_owned(), None)]);
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[0].get("reason"),
        Some(&Json::str("already gone from the tenant"))
    );
    assert_eq!(summary(&sent, "delete"), Some(&Json::Int(0)));
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert!(shard_of(ws.path(), uuid).is_empty());
}

/// A request `method` of `url` with `body`, answered `status` with `answer`:
/// one exchange of a CrowdStrike stand-in's cassette, built here.
fn crowdstrike_exchange(
    method: &str,
    url: &str,
    body: &str,
    status: u16,
    answer: &str,
) -> opentide_cassette::cassette::Interaction {
    use opentide_cassette::cassette::{Body, Interaction, Request, Response};
    let headers = vec![
        ("accept".to_owned(), "application/json".to_owned()),
        ("authorization".to_owned(), "Bearer REDACTED".to_owned()),
        ("content-type".to_owned(), "application/json".to_owned()),
    ];
    Interaction {
        request: Request {
            method: method.to_owned(),
            url: format!("https://api.eu-1.crowdstrike.com/{url}"),
            headers: headers.clone(),
            body: Body::Text(body.to_owned()),
        },
        response: Response {
            status,
            headers,
            body: Body::Text(answer.to_owned()),
        },
    }
}

/// The rule the stand-in tenant of
/// [`a_pull_request_preview_adopts_crowdstrike_rules_by_marker`] holds with
/// the first rule's marker, and the one it holds without any.
const CS_HELD_ID: &str = "cs-rule-held";
const CS_HAND_MADE_ID: &str = "cs-rule-hand-made";

/// The REST path of the correlation rules, under the EU-1 cloud.
const CS_RULES: &str = "correlation-rules/entities/rules/v1";

/// A CrowdStrike stand-in that holds [`CS_HELD_ID`], marked for `staged`, and
/// a rule with no marker, and answers the calls of a deploy that adopts
/// `staged` and creates `fresh` (rules `Staged rule` and `Fresh rule`): the
/// sign-in of `crowdstrike/deploy`, the listing of the ids and of the rules,
/// the read before the update, the update and the create, whose bodies the
/// replay checks.
fn crowdstrike_adopting_replay(staged: &str, fresh: &str) -> (Proxy, Env, tempfile::NamedTempFile) {
    let meta = r#""meta":{"query_time":0.012,"trace_id":"00000000-0000-4000-8000-0000000000aa"}"#;
    let marked = format!(r#""rule_id":"{CS_HELD_ID}","description":"Staged.\nopentide: {staged}""#);
    let listed = format!(
        r#"{{"meta":{{"query_time":0.012,"pagination":{{"offset":0,"limit":100,"total":2}}}},"resources":["{CS_HELD_ID}","{CS_HAND_MADE_ID}"],"errors":[]}}"#
    );
    let both = format!(
        r#"{{{meta},"resources":[{{"id":"version-of-held",{marked}}},{{"id":"version-of-hand-made","rule_id":"{CS_HAND_MADE_ID}","description":"Hand-made."}}],"errors":[]}}"#
    );
    let held = format!(
        r#"{{{meta},"resources":[{{"id":"version-of-held","name":"Held under another name",{marked}}}],"errors":[]}}"#
    );
    // A rule as the deploy sends it, `extra` the fields an update adds.
    let sent = |name: &str, description: &str, uuid: &str, extra: &str| {
        format!(
            r##"{{"name":"{name}","description":"{description}\nopentide: {uuid}","customer_id":"0123456789abcdef","severity":70,"search":{{"outcome":"detection","filter":"#event_simpleName=ProcessRollup2","lookback":"2h","trigger_mode":"verbose"}},"operation":{{"schedule":{{"definition":"@every 1h"}}}},"status":"active","comment":"Updated by opentide Crowdstrike Deployer - Author(s) : "{extra}}}"##
        )
    };
    let update = format!(
        "[{}]",
        sent(
            "Staged rule",
            "Staged.",
            staged,
            &format!(r#","tactic":"","technique":"","id":"{CS_HELD_ID}""#)
        )
    );
    let create = sent("Fresh rule", "Fresh.", fresh, "");
    let written = |id: &str| {
        format!(r#"{{{meta},"resources":[{{"id":"{id}","status":"active"}}],"errors":[]}}"#)
    };
    let mut cassette = Cassette::parse(
        &std::fs::read_to_string(repo().join("tests/cassettes/crowdstrike/deploy.json")).unwrap(),
    )
    .unwrap();
    cassette.interactions = vec![
        cassette.interactions[0].clone(),
        crowdstrike_exchange(
            "GET",
            "correlation-rules/queries/rules/v1?limit=100&offset=0",
            "",
            200,
            &listed,
        ),
        crowdstrike_exchange(
            "GET",
            &format!("{CS_RULES}?ids={CS_HELD_ID}&ids={CS_HAND_MADE_ID}"),
            "",
            200,
            &both,
        ),
        crowdstrike_exchange(
            "GET",
            &format!("{CS_RULES}?ids={CS_HELD_ID}"),
            "",
            200,
            &held,
        ),
        crowdstrike_exchange("PATCH", CS_RULES, &update, 200, &written(CS_HELD_ID)),
        crowdstrike_exchange("POST", CS_RULES, &create, 200, &written("cs-rule-new")),
    ];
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
            .chain([
                ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
                ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
                ("CROWDSTRIKE_CLIENT_SECRET".to_owned(), SECRET.to_owned()),
            ]),
    );
    (proxy, env, ca)
}

/// In a pull request's CI, a PREVIEW run keeps no state, so a CrowdStrike rule
/// with no recorded id is looked up by the marker its description ends with
/// (`opentide: <uuid>`) instead of refused as `deployment_state_unpersisted`
/// (#4233): the rule a former run staged is adopted (updated by its
/// `rule_id`, `adopted: true`), another created. The tenant's rules are
/// listed once, before the first write.
#[test]
fn a_pull_request_preview_adopts_crowdstrike_rules_by_marker() {
    const STAGED: &str = "00000000-0000-4000-8094-000000000001";
    const FRESH: &str = "00000000-0000-4000-8094-000000000002";
    let block = "  crowdstrike:\n    status: STAGING\n    query: \"#event_simpleName=ProcessRollup2\"\n    \
         details:\n      trigger: verbose\n      outcome: detection\n    schedule:\n      frequency: \
         1h\n      lookback: 2h\n";
    let ws = workspace(
        "crowdstrike",
        "lab",
        "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\nclient_secret = \
         \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
        &[
            ("a.yaml", rule("Staged rule", STAGED, "Staged.", block)),
            ("b.yaml", rule("Fresh rule", FRESH, "Fresh.", block)),
        ],
    );
    let (proxy, env, _ca) = crowdstrike_adopting_replay(STAGED, FRESH);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("crowdstrike".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(
        rows(&sent),
        vec![("deployed".to_owned(), None); 2],
        "{text}"
    );
    assert!(!text.contains("deployment_state_unpersisted"), "{text}");
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let adopted: Vec<Option<&Json>> = results.iter().map(|row| row.get("adopted")).collect();
    assert_eq!(adopted, [Some(&Json::Bool(true)), None], "{results:?}");
    // The calls, in order: the listing of the tenant's rules (the ids, then
    // the rules read) before any write, the read before the adopted rule's
    // update, the update by `rule_id`, the other rule's create.
    let calls: Vec<(String, String)> = replayed(&proxy)
        .into_iter()
        .map(|(method, url, _)| (method, url.replace("https://api.eu-1.crowdstrike.com/", "")))
        .collect();
    let call = |method: &str, url: &str| (method.to_owned(), url.to_owned());
    assert_eq!(
        calls,
        [
            call("POST", "oauth2/token"),
            call(
                "GET",
                "correlation-rules/queries/rules/v1?limit=100&offset=0"
            ),
            call(
                "GET",
                &format!("{CS_RULES}?ids={CS_HELD_ID}&ids={CS_HAND_MADE_ID}")
            ),
            call("GET", &format!("{CS_RULES}?ids={CS_HELD_ID}")),
            call("PATCH", CS_RULES),
            call("POST", CS_RULES),
        ],
        "{text}"
    );
    // The bodies (the update's `id` the adopted rule's `rule_id`) are the
    // cassette's: a request that differs is a mismatch.
    assert_eq!(proxy.verify(), Vec::new(), "{text}");
}

/// The recorded `DELETE` of SentinelOne rule 1900000000000000001
/// (`sentinel_one/deploy`), answered `400` "Could not find rule with id", as
/// the console answers a filter naming an id it does not hold, then the read
/// of that rule the deploy sends next (#3849), answered `200` with `data`.
fn sentinel_one_delete_replay(data: &str, listed: bool) -> (Proxy, Env, tempfile::NamedTempFile) {
    let text =
        std::fs::read_to_string(repo().join("tests/cassettes/sentinel_one/deploy.json")).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    let mut delete = cassette.interactions[5].clone();
    assert_eq!(delete.request.method, "DELETE");
    delete.response.status = 400;
    delete.response.body = opentide_cassette::cassette::Body::Text(
        r#"{"errors": [{"code": 4000010, "title": "Validation Error", "detail": "Could not find rule with id: 1900000000000000001"}]}"#
            .to_owned(),
    );
    let mut read = delete.clone();
    read.request.method = "GET".into();
    read.request.url = format!("{}?ids=1900000000000000001", read.request.url);
    read.request.body = opentide_cassette::cassette::Body::Text(String::new());
    read.response.status = 200;
    read.response.body = opentide_cassette::cassette::Body::Text(format!(
        r#"{{"data": {data}, "pagination": {{"totalItems": 0, "nextCursor": null}}}}"#
    ));
    // A rule confirmed gone is looked up by its marker (the adoption seam, row
    // 3b): the listing of the site's rules, with none carrying it.
    let mut listing = read.clone();
    listing.request.url = "https://s1.invalid/web/api/v2.1/cloud-detection/rules?siteIds=77&\
                           isLegacy=false&limit=100"
        .into();
    listing.response.body = opentide_cassette::cassette::Body::Text(
        r#"{"data": [], "pagination": {"totalItems": 0, "nextCursor": null}}"#.to_owned(),
    );
    cassette.interactions = if listed {
        vec![delete, read, listing]
    } else {
        vec![delete, read]
    };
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
            .chain([("S1_API_TOKEN".to_owned(), SECRET.to_owned())]),
    );
    (proxy, env, ca)
}

/// A removed rule SentinelOne no longer holds (#3849): its `DELETE` answers
/// `400` "Could not find rule with id", and the read of the rule, `200`
/// without it, confirms it gone. The row is skipped as already gone, nothing
/// is counted under `delete`, and the id is forgotten; a read that still
/// lists the rule fails it and keeps the id.
#[test]
fn sentinel_one_a_removed_rule_the_console_no_longer_holds_is_skipped() {
    let uuid = "00000000-0000-4000-8099-000000000071";
    let removed = || {
        stated(
            "sentinel_one",
            "ssl = true\nurl = \"https://s1.invalid\"\naccount_id = 4242\nsite_id = 77\n\
             api_token = \"$S1_API_TOKEN\"\n",
            &[("a.yaml", uuid, s1_block("REMOVED"), "1900000000000000001")],
        )
    };
    let ws = removed();
    let (proxy, env, _ca) = sentinel_one_delete_replay("[]", true);
    let (sent, _) = deploy(
        ws.path(),
        "sentinel_one",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("skipped".to_owned(), None)]);
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[0].get("reason"),
        Some(&Json::str("already gone from the tenant"))
    );
    assert_eq!(summary(&sent, "delete"), Some(&Json::Int(0)));
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert!(shard_of(ws.path(), uuid).is_empty());

    let ws = removed();
    let (proxy, env, _ca) = sentinel_one_delete_replay(r#"[{"id": "1900000000000000001"}]"#, false);
    let (sent, _) = deploy(
        ws.path(),
        "sentinel_one",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new());
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed");
    assert!(
        rows[0]
            .1
            .as_deref()
            .unwrap()
            .contains("; the console still lists the rule"),
        "{rows:?}"
    );
    assert!(!shard_of(ws.path(), uuid).is_empty());
}

#[test]
fn sysdig_forgets_a_rule_to_disable_the_tenant_lost_and_stops_on_a_refused_read() {
    let block = |status: &str| {
        format!(
            "  sysdig:\n    schema: platform::sysdig::1.0\n    status: {status}\n    condition: \
             spawned_process and container\n    tags: [container]\n"
        )
    };
    let lost = "00000000-0000-4000-8099-000000000081";
    let denied = "00000000-0000-4000-8099-000000000082";
    let after = "00000000-0000-4000-8099-000000000084";
    let ws = stated(
        "sysdig",
        "ssl = true\nurl = \"https://sysdig-tenant.invalid/\"\napi_token = \
         \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{ id = 7 }]\n",
        &[
            ("a.yaml", lost, block("DISABLED"), "99"),
            ("b.yaml", denied, block("STAGING"), "401"),
            ("c.yaml", after, block("STAGING"), "402"),
        ],
    );
    // Rule 99 is gone (404); the token may not read rule 401 (403), which
    // stops the tenant: rule 402 is never sent.
    // The lost rule to disable is looked up by its name and marker before it
    // is forgotten (sysdig-1.1, Lifecycle): no rule holds the name.
    let text = std::fs::read_to_string(repo().join("tests/cassettes/sysdig/deploy.json")).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    let mut lookup = cassette.interactions[1].clone();
    lookup.request.url =
        "https://sysdig-tenant.invalid/api/secure/rules/groups?name=Recorded+rule".to_owned();
    cassette.interactions = [37, 36, 43]
        .iter()
        .map(|index| cassette.interactions[*index].clone())
        .collect();
    cassette.interactions.insert(2, lookup);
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
            .chain([("SYSDIG_SECURE_API_TOKEN".to_owned(), SECRET.to_owned())]),
    );
    let (sent, _) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new());
    let rows = rows(&sent);
    // Gone, and no rule carries its marker: nothing to disable
    // (`external_id_missing`, row 3b), and its id is forgotten.
    assert_eq!(rows[0], ("skipped".to_owned(), None), "{rows:?}");
    assert_eq!(rows[1].0, "failed");
    assert_eq!(rows[2].0, "not_attempted", "{rows:?}");
    assert_eq!(rows.len(), 3, "{rows:?}");
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{lost}.json"))
            .exists()
    );
    assert!(
        ws.path()
            .join(format!(".opentide/states/deployment/{denied}.json"))
            .is_file()
    );
    assert_eq!(sent.result.status, Status::Failed);
    assert_eq!(
        sent.result.warnings,
        ["Some rules reported deployment warnings"]
    );
}

/// A removed Sysdig rule the tenant no longer has (#3849): its read answers
/// `404` (`sysdig/deploy`'s rule 99) and the rule-name lookup, `200`, lists
/// no rule of its id, which confirms it gone. Nothing is written: no policy
/// is left, no `DELETE` is sent. The row is skipped as already gone,
/// nothing is counted under `delete`, and the binding is forgotten. Another
/// rule of the name (44) is no reason to leave its policy.
#[test]
fn sysdig_a_removed_rule_the_tenant_no_longer_has_is_skipped() {
    let uuid = "00000000-0000-4000-8099-000000000091";
    let block =
        "  sysdig:\n    schema: platform::sysdig::1.0\n    status: REMOVED\n    condition: \
                 spawned_process and container\n    tags: [container]\n"
            .to_owned();
    let ws = stated(
        "sysdig",
        "ssl = true\nurl = \"https://sysdig-tenant.invalid/\"\napi_token = \
         \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{ id = 7 }]\n",
        &[("a.yaml", uuid, block, "99")],
    );
    let text = std::fs::read_to_string(repo().join("tests/cassettes/sysdig/deploy.json")).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    let listing = cassette.interactions[37].clone();
    let read = cassette.interactions[36].clone();
    assert!(read.request.url.ends_with("/api/secure/rules/99"));
    let mut lookup = cassette.interactions[1].clone();
    lookup.request.url =
        "https://sysdig-tenant.invalid/api/secure/rules/groups?name=Recorded+rule".to_owned();
    lookup.response.body = opentide_cassette::cassette::Body::Text(
        r#"[{"id": 44, "name": "Recorded rule"}]"#.to_owned(),
    );
    cassette.interactions = vec![listing, read, lookup];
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
            .chain([("SYSDIG_SECURE_API_TOKEN".to_owned(), SECRET.to_owned())]),
    );
    let (sent, _) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    // The run's listing, the read, the lookup: nothing written.
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("skipped".to_owned(), None)]);
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[0].get("reason"),
        Some(&Json::str("already gone from the tenant"))
    );
    assert_eq!(summary(&sent, "delete"), Some(&Json::Int(0)));
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert!(shard_of(ws.path(), uuid).is_empty());
}

/// A Sysdig rule created, then refused its runtime policy (the policy's
/// read fails): its new id is still recorded, and the rule fails as a partial
/// deploy (B16, #3451) with Sysdig's answer.
#[test]
fn sysdig_records_a_rule_created_before_its_policies_failed() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"[{"id": 7, "name": "managed", "type": "falco"}]"#),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43}"#))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/7"))
            .respond_with(wiremock::ResponseTemplate::new(500).set_body_string("down"))
            .mount(&server)
            .await;
    });
    let uuid = "00000000-0000-4000-8099-000000000083";
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7, name = \"managed\" }}]\n",
            server.uri()
        ),
        &[("a.yaml", rule("Created rule", uuid, "Created.", block))],
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed");
    assert!(
        rows[0]
            .1
            .as_deref()
            .unwrap_or_default()
            .contains("HTTP 500"),
        "{rows:?}"
    );
    // The code leads the row's error, as every other platform's does
    // (#1909).
    assert!(
        rows[0].1.as_deref().unwrap_or_default().starts_with(
            "sysdig_deploy_partial: applied: rule 43 created; not applied \
                 (sysdig_request_failed): read policy 'managed': HTTP 500: down"
        ),
        "{rows:?}"
    );
    let state = std::fs::read_to_string(
        ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json")),
    )
    .unwrap();
    // Recorded at once, in no policy: the join failed (#3448).
    assert!(
        state.contains("\"lab\": {\n        \"id\": \"43\",\n        \"name\": \"Created rule\",\n        \"policies\": []"),
        "{state}"
    );
}

/// A Sysdig rule created, then its token refused on the policy join (found
/// by the #3449 session): the created rule's id is still recorded, so the
/// next deploy updates it rather than fail on its own name; the rule fails
/// as a partial deploy, and the refused token stops the tenant at the next
/// rule's first request.
#[test]
fn sysdig_records_a_rule_created_before_its_token_was_refused() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"[{"id": 7, "name": "managed", "type": "falco"}]"#),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43}"#))
            .expect(1)
            .mount(&server)
            .await;
        // From the policy read on, the token is refused.
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/7"))
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string("expired"))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/42"))
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string("expired"))
            .mount(&server)
            .await;
    });
    let created = "00000000-0000-4000-8099-00000000008b";
    let next = "00000000-0000-4000-8099-00000000008c";
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7, name = \"managed\" }}]\n",
            server.uri()
        ),
        &[
            ("a.yaml", rule("Created rule", created, "Created.", block)),
            ("b.yaml", rule("Next rule", next, "Next.", block)),
        ],
    );
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{next}.json")),
        format!(
            "{{\"object_uuid\": \"{next}\", \"platforms\": {{\"sysdig\": {{\"lab\": \
             {{\"id\": \"42\", \"name\": \"Next rule\", \"policies\": [7]}}}}}}, \"schema\": \
             \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed", "{rows:?}");
    assert!(
        rows[0].1.as_deref().unwrap_or_default().starts_with(
            "sysdig_deploy_partial: applied: rule 43 created; not applied \
                 (sysdig_tenant_unauthorized): "
        ),
        "{rows:?}"
    );
    assert_eq!(rows[1].0, "failed", "{rows:?}");
    assert!(
        shard_of(ws.path(), created).contains("\"lab\": {\n        \"id\": \"43\","),
        "{}",
        shard_of(ws.path(), created)
    );
}

/// One deploy of [`sysdig_reports_a_lost_rule_created_again_as_a_create_with_its_reason_and_id`]:
/// a fresh workspace whose rule's recorded id on tenant `eu3-production` is
/// 42. The exit code, stdout, stderr and the rule's shard afterwards.
fn sysdig_recreate_run(uri: &str, token: &str, json: bool) -> (i32, String, String, String) {
    let uuid = "00000000-0000-4000-8099-000000000085";
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let setup = format!(
        "url = \"{uri}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7 }}]\n"
    );
    let ws = workspace(
        "sysdig",
        "eu3-production",
        &setup,
        &[("a.yaml", rule("Lost rule", uuid, "Lost.", block))],
    );
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{uuid}.json")),
        format!(
            "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"sysdig\": \
             {{\"eu3-production\": {{\"id\": \"42\", \"name\": \"Lost rule\", \"policies\": []}}}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let mut argv = vec![
        "deploy",
        "--platform",
        "sysdig",
        "--strategy",
        "PREVIEW",
        "--strategy",
        "RELEASE",
        "--all",
    ];
    if json {
        argv.insert(0, "--json");
        // The information-level log lines too.
        argv.push("--debug");
    }
    let (code, out, err) = cli(
        ws.path(),
        &argv,
        &[("SYSDIG_SECURE_API_TOKEN", token.to_owned())],
    );
    (code, out, err, shard_of(ws.path(), uuid))
}

/// A Sysdig rule deleted in the console is created again by the next
/// deploy (#3455): its row reads `create`, with the reason and the new id,
/// not the `update` the run planned; no `warning:` line says an id was
/// recorded; and the log lines name the tenant while its token stays hidden.
#[test]
fn sysdig_reports_a_lost_rule_created_again_as_a_create_with_its_reason_and_id() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/42"))
            .respond_with(wiremock::ResponseTemplate::new(404))
            .expect(2)
            .mount(&server)
            .await;
        // The preflight's name check: no rule holds the name.
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .expect(2)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43}"#))
            .expect(2)
            .mount(&server)
            .await;
    });
    sysdig_policy_holding(&rt, &server, &["Lost rule"]);
    let token = "sysdig-token-0123456789".to_owned();
    rt.block_on(serve_policy_seven(&server, None));
    let run = |json: bool| sysdig_recreate_run(&server.uri(), &token, json);
    let (code, _, err, shard) = run(false);
    assert_eq!(code, 0, "{err}");
    assert!(
        shard.contains("\"eu3-production\": {\n        \"id\": \"43\","),
        "{shard}"
    );
    // The row: what was done, the new id and why.
    let row = err
        .lines()
        .find(|line| line.contains("Lost rule"))
        .unwrap_or_else(|| panic!("no row in {err}"));
    assert!(row.contains("✓ created"), "{row}");
    assert!(
        row.contains("id 43 · recreated: missing on tenant · "),
        "{row}"
    );
    assert!(!err.contains("✓ updated"), "{err}");
    // Recording an id is no warning.
    assert!(!err.contains("External id recorded"), "{err}");
    assert!(!err.contains("warning: External id"), "{err}");
    // The recreate's own warning names the tenant, not `***`; the token
    // never shows.
    let warned = err
        .lines()
        .find(|line| line.contains("Sysdig rule recreated"))
        .unwrap_or_else(|| panic!("no recreate warning in {err}"));
    assert!(warned.contains("eu3-production"), "{warned}");
    assert!(!err.contains("tenant: ***"), "{err}");
    assert!(!err.contains(&token), "{err}");

    let (code, out, err, _) = run(true);
    assert_eq!(code, 0, "{err}");
    let document = Json::parse(&out).unwrap();
    let Some(Json::Array(results)) = document.get("results") else {
        panic!("no results in {out}")
    };
    let field = |key: &str| results[0].get(key).and_then(Json::as_str);
    assert_eq!(field("action"), Some("create"), "{out}");
    assert_eq!(
        field("reason"),
        Some("recreated: missing on tenant"),
        "{out}"
    );
    assert_eq!(field("external_id"), Some("43"), "{out}");
    assert_eq!(field("tenant"), Some("eu3-production"), "{out}");
    // The log names what the deploy did to the rule.
    assert!(err.contains("sysdig_rule_created"), "{err}");
    assert!(!out.contains(&token) && !err.contains(&token), "{out}{err}");
    let summary = document.get("summary").unwrap();
    assert_eq!(
        summary.get("create").and_then(Json::as_u64),
        Some(1),
        "{out}"
    );
    assert_eq!(
        summary.get("update").and_then(Json::as_u64),
        Some(0),
        "{out}"
    );
    rt.block_on(server.verify());
}

/// One deploy of two new Sysdig rules for
/// [`each_rule_and_its_recorded_id_reach_stderr_before_the_next_rule_is_sent`]:
/// stdout, stderr, and what stderr held when the second create reached the
/// tenant.
fn two_sysdig_creates(argv: &[&str], progress: bool) -> (String, String, String) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use wiremock::matchers::{method, path};
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let stderr = Buffer::default();
    let seen: Arc<Mutex<Option<String>>> = Arc::default();
    let calls = Arc::new(AtomicUsize::new(0));
    rt.block_on(mount_name_free(&server));
    {
        let (stderr, seen, calls) = (stderr.clone(), Arc::clone(&seen), Arc::clone(&calls));
        rt.block_on(
            wiremock::Mock::given(method("POST"))
                .and(path("/api/secure/rules"))
                .respond_with(move |_: &wiremock::Request| {
                    let call = calls.fetch_add(1, Ordering::SeqCst) + 1;
                    if call == 2 {
                        *seen.lock().unwrap() = Some(stderr.text());
                    }
                    wiremock::ResponseTemplate::new(201)
                        .set_body_string(format!("{{\"id\": {}}}", 40 + call))
                })
                .expect(2)
                .mount(&server),
        );
    }
    sysdig_policy_holding(&rt, &server, &["First rule", "Second rule"]);
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7 }}]\n",
            server.uri()
        ),
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000086",
                    "A.",
                    block,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-000000000087",
                    "B.",
                    block,
                ),
            ),
        ],
    );
    let mut env = vec![("SYSDIG_SECURE_API_TOKEN", "token".to_owned())];
    if progress {
        env.push(("OPENTIDE_PROGRESS", "json".to_owned()));
    }
    let (code, out, err) = cli_into(ws.path(), argv, &env, &stderr);
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{out}{err}");
    let seen = seen.lock().unwrap().clone().unwrap();
    (out, err, seen)
}

/// Each rule's row, and under `OPENTIDE_PROGRESS=json` its `rule` event,
/// is on stderr as soon as the rule finishes, with the vendor id it
/// recorded: a CI job killed during the next rule still has the id in its
/// log (#3455, docs/usage/workflows/ci-cd.md). The stand-in tenant reads
/// what stderr holds when the second rule's create reaches it.
#[test]
fn each_rule_and_its_recorded_id_reach_stderr_before_the_next_rule_is_sent() {
    let run = two_sysdig_creates;
    let deploy = [
        "deploy",
        "--platform",
        "sysdig",
        "--strategy",
        "PREVIEW",
        "--strategy",
        "RELEASE",
        "--all",
    ];

    // Plain: the first row, with its id, before the second create.
    let (_, err, seen) = run(&deploy, false);
    let first = seen
        .lines()
        .find(|line| line.contains("✓ created") && line.contains("id 41"))
        .unwrap_or_else(|| panic!("no first row in what stderr held: {seen}"));
    assert!(!first.contains("id 42"), "{first}");
    assert!(err.contains("id 42"), "{err}");

    // --json: the document comes at the end, so the line that carries the
    // id as the rule finishes is its `rule` event.
    let mut json = vec!["--json"];
    json.extend(deploy);
    let (out, _, seen) = run(&json, true);
    let event = seen
        .lines()
        .find(|line| line.starts_with("{\"event\":\"rule\""))
        .unwrap_or_else(|| panic!("no rule event in what stderr held: {seen}"));
    let event = Json::parse(event).unwrap();
    assert_eq!(event.get("external_id").and_then(Json::as_str), Some("41"));
    assert_eq!(event.get("status").and_then(Json::as_str), Some("deployed"));
    assert_eq!(event.get("action").and_then(Json::as_str), Some("create"));
    assert_eq!(event.get("tenant").and_then(Json::as_str), Some("lab"));
    assert_eq!(event.get("platform").and_then(Json::as_str), Some("sysdig"));
    // stdout is still the one document, with both ids.
    let document = Json::parse(&out).unwrap();
    let Some(Json::Array(results)) = document.get("results") else {
        panic!("{out}")
    };
    let ids: Vec<Option<&str>> = results
        .iter()
        .map(|row| row.get("external_id").and_then(Json::as_str))
        .collect();
    assert_eq!(ids, [Some("41"), Some("42")]);

    // Without OPENTIDE_PROGRESS, a --json run writes no event.
    let (_, err, _) = run(&json, false);
    assert!(!err.contains("\"event\":\"rule\""), "{err}");
}

/// A Sysdig rule created, then refused its runtime policy, keeps its
/// recorded id, and its failed row in the plain log says it: the id is in
/// no warning any more (#3455, the review of #3463).
#[test]
fn a_failed_rule_whose_id_was_recorded_names_it_on_its_row() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"[{"id": 8, "name": "managed", "type": "falco"}]"#),
            )
            .mount(&server)
            .await;
        mount_name_free(&server).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 4343}"#))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/8"))
            .respond_with(wiremock::ResponseTemplate::new(500).set_body_string("down"))
            .mount(&server)
            .await;
    });
    let uuid = "00000000-0000-4000-8099-000000000088";
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 8, name = \"managed\" }}]\n",
            server.uri()
        ),
        &[("a.yaml", rule("Created rule", uuid, "Created.", block))],
    );
    let (code, _, err) = cli(
        ws.path(),
        &[
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
        ],
        &[("SYSDIG_SECURE_API_TOKEN", "token".to_owned())],
    );
    rt.block_on(server.verify());
    assert_eq!(code, 1, "{err}");
    assert!(shard_of(ws.path(), uuid).contains("\"lab\": {\n        \"id\": \"4343\","));
    let row = err
        .lines()
        .find(|line| line.contains("✗ failed") && line.contains("Created rule"))
        .unwrap_or_else(|| panic!("no failed row in {err}"));
    assert!(row.contains("id 4343 · sysdig_deploy_partial: "), "{row}");
}

/// sysdig-1.1, Tenant setup: a rule whose block names no policies joins the
/// tenant's of its source's type, by id, and a label that is not the
/// tenant's name for the policy is the warning `sysdig_policy_renamed` on
/// the rule's row; the run still succeeds.
#[test]
fn sysdig_a_stale_tenant_policy_label_is_a_warning_and_the_rule_joins_by_id() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 51}"#))
            .expect(1)
            .mount(&server)
            .await;
        serve_policy_seven(&server, Some(1)).await;
        mount_name_free(&server).await;
    });
    let uuid = "00000000-0000-4000-8099-0000000000b7";
    let block = "  sysdig:\n    schema: platform::sysdig::1.1\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\
             policies = [{{ id = 7, name = \"stale label\" }}]\n",
            server.uri()
        ),
        &[("a.yaml", rule("Labelled rule", uuid, "Labelled.", block))],
    );
    let (code, _, err) = cli(
        ws.path(),
        &[
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--all",
        ],
        &[("SYSDIG_SECURE_API_TOKEN", "token".to_owned())],
    );
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{err}");
    assert!(shard_of(ws.path(), uuid).contains("\"lab\": {\n        \"id\": \"51\","));
    assert!(err.contains("warning: Sysdig policy renamed"), "{err}");
    assert!(
        err.contains("policy 7 is named 'Blöck 😀' on tenant lab, not 'stale label'"),
        "{err}"
    );
}

/// sysdig-1.1, Policy resolution: a rule that would join no policy (the
/// tenant lists only policy 9, an `okta` one on the tenant, and the rule's
/// source is `syscall`) is refused before any write, from the tenant's one
/// policy listing, and the row's error leads with `sysdig_policy_required`,
/// as the connector's codes do.
#[test]
fn sysdig_a_rule_that_would_join_no_policy_fails_its_row_by_code() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
                serde_json::json!([{"id": 9, "name": "Okta", "type": "okta", "version": 1, "ruleNames": []}]),
            ))
            .mount(&server),
    );
    // The rule has no id, so it is looked up by its name first (read only).
    rt.block_on(mount_name_free(&server));
    let uuid = "00000000-0000-4000-8099-0000000000b8";
    let block = "  sysdig:\n    schema: platform::sysdig::1.1\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\
             policies = [{{ id = 9 }}]\n",
            server.uri()
        ),
        &[(
            "a.yaml",
            rule("Policyless rule", uuid, "Policyless.", block),
        )],
    );
    let (code, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--all",
        ],
        &[("SYSDIG_SECURE_API_TOKEN", "token".to_owned())],
    );
    assert_eq!(code, 1, "{err}");
    // The listing is read; nothing is written.
    let requests = rt.block_on(server.received_requests()).unwrap();
    assert!(
        requests
            .iter()
            .all(|request| request.method.as_str() == "GET"),
        "{requests:?}"
    );
    let document: serde_json::Value = serde_json::from_str(&out).unwrap();
    let error = document["results"][0]["error"].as_str().unwrap_or_default();
    assert!(
        error.starts_with(
            "sysdig_policy_required: the rule 'Policyless rule' names no runtime policy"
        ),
        "{out}"
    );
}

/// sysdig-1.1, Tenant policy checks: `opentide deploy` begins the tenant, so a
/// policy the tenant setup lists that the tenant lacks (`sysdig_policy_missing`)
/// or that Sysdig manages (`sysdig_policy_managed`) fails the tenant once,
/// before any write: no rule is sent, and each is not attempted.
#[test]
fn sysdig_a_listed_policy_the_tenant_lacks_or_manages_sends_nothing() {
    use wiremock::matchers::{method, path};
    for (listing, code, text) in [
        (
            serde_json::json!([{"id": 7, "name": "p7", "type": "falco", "version": 1, "ruleNames": []}]),
            "sysdig_policy_missing",
            "policy 99 is not on the tenant",
        ),
        (
            serde_json::json!([
                {"id": 7, "name": "p7", "type": "falco", "version": 1, "ruleNames": []},
                {"id": 99, "name": "Sysdig's", "type": "falco", "isDefault": true, "templateId": 6, "version": 1, "ruleNames": []}
            ]),
            "sysdig_policy_managed",
            "policy 99 ('Sysdig's') is Sysdig-managed",
        ),
    ] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(
            wiremock::Mock::given(method("GET"))
                .and(path("/api/v2/policies"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(listing))
                .mount(&server),
        );
        let uuid = "00000000-0000-4000-8099-0000000000b9";
        let block = "  sysdig:\n    schema: platform::sysdig::1.1\n    status: STAGING\n    condition: \
                     spawned_process and container\n    tags: [container]\n";
        let ws = workspace(
            "sysdig",
            "lab",
            &format!(
                "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\
                 policies = [{{ id = 7 }}, {{ id = 99 }}]\n",
                server.uri()
            ),
            &[("a.yaml", rule("Listed rule", uuid, "Listed.", block))],
        );
        let (exit, out, err) = cli(
            ws.path(),
            &[
                "--json",
                "deploy",
                "--platform",
                "sysdig",
                "--strategy",
                "PREVIEW",
                "--all",
            ],
            &[("SYSDIG_SECURE_API_TOKEN", "token".to_owned())],
        );
        assert_eq!(exit, 1, "{err}\n{out}");
        let requests = rt.block_on(server.received_requests()).unwrap();
        assert!(
            requests
                .iter()
                .all(|request| request.method.as_str() == "GET"),
            "{requests:?}"
        );
        assert!(out.contains(code), "{code}: {out}");
        assert!(out.contains(text), "{text}: {out}");
        assert!(out.contains("not_attempted"), "{out}");
    }
}

/// Under `OPENTIDE_PROGRESS=json` every row of `results` has its `rule`
/// event, the rules not attempted after their tenant failed included, each
/// with the `status`, `action`, `reason` and `error` its row has.
#[test]
fn every_row_of_the_results_has_its_rule_event() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(mount_name_free(&server));
    rt.block_on(serve_policy_seven(&server, None));
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string("no"))
            .mount(&server),
    );
    sysdig_policy_holding(&rt, &server, &[]);
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7 }}]\n",
            server.uri()
        ),
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000089",
                    "A.",
                    block,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-00000000008a",
                    "B.",
                    block,
                ),
            ),
        ],
    );
    let (_, out, err) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
        ],
        &[
            ("SYSDIG_SECURE_API_TOKEN", "token".to_owned()),
            ("OPENTIDE_PROGRESS", "json".to_owned()),
        ],
    );
    let document = Json::parse(&out).unwrap();
    let Some(Json::Array(results)) = document.get("results") else {
        panic!("{out}")
    };
    let events: Vec<Json> = err
        .lines()
        .filter(|line| line.starts_with("{\"event\":\"rule\""))
        .map(|line| Json::parse(line).unwrap())
        .collect();
    assert_eq!(events.len(), results.len(), "{err}");
    for row in results {
        let id = row.get("id").and_then(Json::as_str);
        let event = events
            .iter()
            .find(|event| event.get("id").and_then(Json::as_str) == id)
            .unwrap_or_else(|| panic!("no event for {id:?} in {err}"));
        for key in ["status", "action", "reason", "error"] {
            assert_eq!(event.get(key), row.get(key), "{key}: {event:?} {row:?}");
        }
    }
    let statuses: Vec<Option<&str>> = events
        .iter()
        .map(|event| event.get("status").and_then(Json::as_str))
        .collect();
    // The tenant refused the token: both rules are reported, unreached, with
    // the reason their rows give.
    assert_eq!(statuses, [Some("not_attempted"), Some("not_attempted")]);
    assert!(
        events
            .iter()
            .all(|event| event.get("reason").and_then(Json::as_str).is_some())
    );
}

/// An Exabeam tenant on `server`, its token answered, and the environment
/// with its credentials.
fn exabeam_stand(server: &wiremock::MockServer, rt: &tokio::runtime::Runtime) -> (String, Env) {
    use wiremock::matchers::{method, path};
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/auth/v1/token"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"{"access_token": "t1", "token_type": "Bearer", "expires_in": 14400}"#,
            ))
            // One token for the tenant, across its rules.
            .expect(1)
            .mount(server),
    );
    let setup = format!(
        "region = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\nclient_secret = \
         \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"{}/\"\n",
        server.uri()
    );
    let env = Env::from_pairs([
        ("EXABEAM_CLIENT_ID".to_owned(), "id".to_owned()),
        ("EXABEAM_CLIENT_SECRET".to_owned(), "secret".to_owned()),
    ]);
    (setup, env)
}

const EXABEAM_BLOCK: &str = "  exabeam:\n    schema: platform::exabeam::1.0\n    status: \
                             STAGING\n    sequences:\n      - query: \
                             activity_type:\"process-create\"\n";

/// Exabeam through the command line: a created rule's id is recorded; a
/// rule whose name another rule has fails with Exabeam's code and the
/// other rule's id, and the next rule still deploys.
#[test]
fn exabeam_records_a_created_rule_and_fails_one_whose_name_is_taken() {
    use wiremock::matchers::{method, path, query_param};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = exabeam_stand(&server, &rt);
    let created = "016dbc1d-a727-43df-a143-9546dcc81a5a";
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/correlation-rules/v2/rules"))
            .and(query_param("nameContains", "Taken rule"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"[{"id": "z", "name": "Taken rule"}]"#),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(format!(r#"{{"id": "{created}", "name": "Fresh rule"}}"#)),
            )
            .expect(1)
            .mount(&server)
            .await;
    });
    let taken = "00000000-0000-4000-8099-000000000091";
    let fresh = "00000000-0000-4000-8099-000000000092";
    let ws = workspace(
        "exabeam",
        "lab",
        &setup,
        &[
            ("a.yaml", rule("Taken rule", taken, "Taken.", EXABEAM_BLOCK)),
            ("b.yaml", rule("Fresh rule", fresh, "Fresh.", EXABEAM_BLOCK)),
        ],
    );
    let (sent, _) = deploy(
        ws.path(),
        "exabeam",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let mut rows = rows(&sent);
    rows.sort();
    assert_eq!(rows[0].0, "deployed", "{rows:?}");
    assert_eq!(rows[1].0, "failed", "{rows:?}");
    let error = rows[1].1.as_deref().unwrap_or_default();
    assert!(error.starts_with("exabeam_name_conflict: "), "{error}");
    assert!(error.contains("(id z)"), "{error}");
    let state = std::fs::read_to_string(
        ws.path()
            .join(format!(".opentide/states/deployment/{fresh}.json")),
    )
    .unwrap();
    assert!(state.contains(created), "{state}");
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{taken}.json"))
            .exists()
    );
}

/// A pull-request run (`GITHUB_ACTIONS` and a `pull_request` event) on an
/// Exabeam tenant with no id recorded does not fail
/// `deployment_state_unpersisted`: it looks the rule up by its marker,
/// creates it with the marker in its description, and a rerun whose record
/// was lost finds it by that marker, adopts it, and sends no second create.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "two runs of one scenario, mounts included"
)]
fn exabeam_a_pull_request_run_creates_a_new_rule_and_a_rerun_adopts_it() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, _) = exabeam_stand(&server, &rt);
    let env = Env::from_pairs([
        ("EXABEAM_CLIENT_ID".to_owned(), "id".to_owned()),
        ("EXABEAM_CLIENT_SECRET".to_owned(), "secret".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
    ]);
    let uuid = "00000000-0000-4000-8099-0000000000e7";
    let marker = format!("opentide: {uuid}");
    let created = "016dbc1d-a727-43df-a143-9546dcc81a5a";
    let ws = workspace(
        "exabeam",
        "lab",
        &setup,
        &[(
            "a.yaml",
            rule("Failed logins", uuid, "Failed logins.", EXABEAM_BLOCK),
        )],
    );
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("exabeam".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let sent_body: std::sync::Arc<std::sync::Mutex<Option<serde_json::Value>>> =
        std::sync::Arc::default();
    let kept = std::sync::Arc::clone(&sent_body);
    rt.block_on(async {
        // The unfiltered listing and the name check both answer no rule.
        wiremock::Mock::given(method("GET"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .expect(2)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(move |request: &wiremock::Request| {
                *kept.lock().unwrap() = serde_json::from_slice(&request.body).ok();
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(format!(r#"{{"id": "{created}", "name": "Failed logins"}}"#))
            })
            .expect(1)
            .mount(&server)
            .await;
    });
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    assert!(!stderr.contains("deployment_state_unpersisted"), "{stderr}");
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_eq!(sent.result.exit, ExitCode::Success);
    let created_body = sent_body.lock().unwrap().clone().unwrap();
    let description = created_body["description"].as_str().unwrap();
    assert_eq!(
        description.lines().last(),
        Some(marker.as_str()),
        "{description}"
    );
    // The rerun: no id recorded anywhere (the inflight record lost), and the
    // tenant holds the rule the first run made, marked.
    let shard = ws
        .path()
        .join(format!(".opentide/states/deployment/{uuid}.json"));
    let _ = std::fs::remove_file(&shard);
    rt.block_on(async {
        server.reset().await;
        wiremock::Mock::given(method("POST"))
            .and(path("/auth/v1/token"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"{"access_token": "t2", "token_type": "Bearer", "expires_in": 14400}"#,
            ))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!([
                    {"id": "ffffffff-0000-4000-8000-000000000000", "name": "x",
                     "description": "opentide: 00000000-0000-4000-8099-0000000000e8"},
                    {"id": created, "name": "Failed logins", "description": description},
                ])),
            )
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path(format!("/correlation-rules/v2/rules/{created}")))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(format!(r#"{{"id": "{created}"}}"#)),
            )
            .expect(1)
            .mount(&server)
            .await;
        for verb in ["POST", "DELETE"] {
            wiremock::Mock::given(method(verb))
                .and(path("/correlation-rules/v2/rules"))
                .respond_with(wiremock::ResponseTemplate::new(500))
                .expect(0)
                .mount(&server)
                .await;
        }
    });
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(results.len(), 1, "{results:?} {stderr}");
    assert_eq!(
        results[0].get("adopted").and_then(Json::as_bool),
        Some(true),
        "{results:?}"
    );
    assert_eq!(
        results[0].get("external_id").and_then(Json::as_str),
        Some(created),
        "{results:?}"
    );
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// A Datadog tenant on `server`, and the environment with its keys.
fn datadog_stand(server: &wiremock::MockServer) -> (String, Env) {
    let setup = format!(
        "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\napi_url = \
         \"{}/\"\n[tenants.setup.notifications]\nsoc = \"@slack-soc\"\n",
        server.uri()
    );
    let env = Env::from_pairs([
        ("DD_API_KEY".to_owned(), "api".to_owned()),
        ("DD_APP_KEY".to_owned(), "app".to_owned()),
    ]);
    (setup, env)
}

/// Mounts the adoption listing a Datadog run takes before it creates a rule
/// with no id recorded (#4228): page 0 of the org's custom rules, holding
/// *rules* (fewer than a hundred, so the last page), asked for *times*
/// times. One a tenant and run, whatever the number of new rules and however
/// many are sent at once; none when every rule has its id recorded.
async fn datadog_listing(
    server: &wiremock::MockServer,
    rules: serde_json::Value,
    times: impl Into<wiremock::Times>,
) {
    use wiremock::matchers::{method, path, query_param};
    let total = rules.as_array().map_or(0, Vec::len);
    wiremock::Mock::given(method("GET"))
        .and(path("/api/v2/security_monitoring/rules"))
        .and(query_param("page[number]", "0"))
        .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
            serde_json::json!({"data": rules, "meta": {"page": {"total_count": total}}}),
        ))
        .expect(times)
        .mount(server)
        .await;
}

const DATADOG_BLOCK: &str = "  datadog:\n    schema: platform::datadog::1.0\n    status: \
                             PRODUCTION\n    queries:\n      - query: source:okta \
                             @evt.outcome:FAILURE\n    cases:\n      - condition: a > 5\n        \
                             notify: [soc]\n";

/// Datadog through the command line (RFC rfc-datadog-cloud-siem §8.2): a
/// created rule is validated first and its id recorded; the next run reads
/// the rule by that id, finds it unchanged and sends no `PUT`, and its row
/// says `unchanged`.
#[test]
fn datadog_records_a_created_rule_and_leaves_an_unchanged_one_alone() {
    use wiremock::matchers::{body_partial_json, header, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    let uuid = "00000000-0000-4000-8099-0000000000d1";
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[(
            "a.yaml",
            rule("Failed logins", uuid, "Failed logins.", DATADOG_BLOCK),
        )],
    );
    let body: std::sync::Arc<std::sync::Mutex<Option<serde_json::Value>>> =
        std::sync::Arc::default();
    let kept = std::sync::Arc::clone(&body);
    rt.block_on(async {
        // One adoption listing, which holds no rule of this one's tag.
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .and(header("DD-API-KEY", "api"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .and(body_partial_json(serde_json::json!({
                "name": "Failed logins",
                "type": "log_detection",
                "cases": [{"status": "high", "condition": "a > 5",
                           "notifications": ["@slack-soc"]}],
            })))
            .respond_with(move |request: &wiremock::Request| {
                let sent: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                *kept.lock().unwrap() = Some(sent.clone());
                let mut stored = sent;
                stored["id"] = "abc-def-ghi".into();
                stored["version"] = 1.into();
                wiremock::ResponseTemplate::new(200).set_body_json(stored)
            })
            .expect(1)
            .mount(&server)
            .await;
    });
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent)[0].0, "deployed", "{:?}", rows(&sent));
    let state = std::fs::read_to_string(
        ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json")),
    )
    .unwrap();
    assert!(state.contains("\"eu\": \"abc-def-ghi\""), "{state}");
    // The second run: the rule Datadog holds is the one the run would write.
    let mut stored = body.lock().unwrap().clone().unwrap();
    stored["id"] = "abc-def-ghi".into();
    stored["version"] = 1.into();
    stored["isDefault"] = false.into();
    rt.block_on(async {
        server.reset().await;
        // The id is recorded: no adoption listing.
        datadog_listing(&server, serde_json::json!([]), 0).await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/security_monitoring/rules/abc-def-ghi"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(stored))
            .expect(1)
            .mount(&server)
            .await;
        for verb in ["PUT", "POST", "DELETE"] {
            wiremock::Mock::given(method(verb))
                .respond_with(wiremock::ResponseTemplate::new(500))
                .expect(0)
                .mount(&server)
                .await;
        }
    });
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[0].get("action").and_then(Json::as_str),
        Some("unchanged"),
        "{results:?}"
    );
}

/// #4228, contract item 7, through the command line, on Sysdig: a pull
/// request's staging run (`--strategy PREVIEW` under GitHub Actions on a
/// `pull_request` event) with no id recorded no longer fails
/// `deployment_state_unpersisted`: it looks the rule up by name, creates it
/// with the `opentide_uuid` tag last, and a rerun whose record was lost finds
/// it by that tag, adopts it (`"adopted": true`, its id recorded) and sends no
/// second create.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "two runs of one scenario, mounts included"
)]
fn sysdig_a_pull_request_run_creates_a_new_rule_and_a_rerun_adopts_it() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let setup = format!(
        "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7 }}]\n",
        server.uri()
    );
    let env = Env::from_pairs([
        (
            "SYSDIG_SECURE_API_TOKEN".to_owned(),
            "sysdig-token-0123456789".to_owned(),
        ),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
    ]);
    let uuid = "00000000-0000-4000-8099-0000000000e7";
    let tag = format!("opentide_uuid:{uuid}");
    let block = "  sysdig:\n    schema: platform::sysdig::1.1\n    status: STAGING\n    \
                 condition: spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "eu3",
        &setup,
        &[("a.yaml", rule("Staged rule", uuid, "Staged.", block))],
    );
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let created: std::sync::Arc<std::sync::Mutex<Option<serde_json::Value>>> =
        std::sync::Arc::default();
    let kept = std::sync::Arc::clone(&created);
    rt.block_on(async {
        // The one lookup by name: nothing of that name yet.
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(move |request: &wiremock::Request| {
                *kept.lock().unwrap() = Some(serde_json::from_slice(&request.body).unwrap());
                wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43, "version": 1}"#)
            })
            .expect(1)
            .mount(&server)
            .await;
        serve_policy_seven(&server, None).await;
    });
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    assert!(!stderr.contains("deployment_state_unpersisted"), "{stderr}");
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_eq!(sent.result.exit, ExitCode::Success);
    let body = created.lock().unwrap().clone().unwrap();
    let tags = body["tags"].as_array().unwrap();
    assert_eq!(
        tags.last().unwrap(),
        &serde_json::Value::from(tag.clone()),
        "{body}"
    );
    assert!(tags.contains(&"container".into()), "{body}");
    let shard = ws
        .path()
        .join(format!(".opentide/states/deployment/{uuid}.json"));
    assert!(
        std::fs::read_to_string(&shard)
            .unwrap()
            .contains("\"id\": \"43\"")
    );

    // The rerun: no id recorded anywhere, and the tenant holds the rule the
    // first run made, tagged.
    std::fs::remove_file(&shard).unwrap();
    let mut stored = body;
    stored["id"] = 43.into();
    stored["version"] = 1.into();
    stored["origin"] = "Secure UI".into();
    rt.block_on(async {
        server.reset().await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!([
                {"id": 44, "name": "Staged rule", "origin": "Secure UI", "tags": ["opentide_uuid:other"]},
                stored.clone(),
            ])))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/43"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(stored.clone()))
            .expect(1)
            .mount(&server)
            .await;
        for verb in ["POST", "DELETE"] {
            wiremock::Mock::given(method(verb))
                .and(path("/api/secure/rules"))
                .respond_with(wiremock::ResponseTemplate::new(500))
                .expect(0)
                .mount(&server)
                .await;
        }
        serve_policy_seven(&server, None).await;
    });
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(results.len(), 1, "{results:?}");
    assert_eq!(
        results[0].get("adopted").and_then(Json::as_bool),
        Some(true),
        "{results:?}"
    );
    assert_ne!(
        results[0].get("action").and_then(Json::as_str),
        Some("create"),
        "{results:?}"
    );
    assert_eq!(
        results[0].get("external_id").and_then(Json::as_str),
        Some("43"),
        "{results:?}"
    );
    // Adopting is logged at WARNING and raises nothing.
    assert!(
        stderr.contains("adopted: found on tenant by its opentide marker"),
        "{stderr}"
    );
    assert_eq!(sent.result.exit, ExitCode::Success, "{stderr}");
    assert!(
        std::fs::read_to_string(&shard)
            .unwrap()
            .contains("\"id\": \"43\"")
    );
}

/// #4228, contract item 7, through the command line: a pull request's
/// staging run (`--strategy PREVIEW` under GitHub Actions on a
/// `pull_request` event) on a tenant with no id recorded no longer fails
/// `deployment_state_unpersisted`: it looks the rule up by its tag, creates
/// it with the tag, and a rerun whose record was lost finds it by that tag,
/// adopts it, and sends no second create.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "two runs of one scenario, mounts included"
)]
fn datadog_a_pull_request_run_creates_a_new_rule_and_a_rerun_adopts_it() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, _) = datadog_stand(&server);
    let env = Env::from_pairs([
        ("DD_API_KEY".to_owned(), "api".to_owned()),
        ("DD_APP_KEY".to_owned(), "app".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
    ]);
    let uuid = "00000000-0000-4000-8099-0000000000d7";
    let tag = format!("opentide_uuid:{uuid}");
    let block = DATADOG_BLOCK.replace("PRODUCTION", "STAGING");
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[(
            "a.yaml",
            rule("Failed logins", uuid, "Failed logins.", &block),
        )],
    );
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("datadog".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let created: std::sync::Arc<std::sync::Mutex<Option<serde_json::Value>>> =
        std::sync::Arc::default();
    let kept = std::sync::Arc::clone(&created);
    rt.block_on(async {
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .respond_with(move |request: &wiremock::Request| {
                let sent: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                *kept.lock().unwrap() = Some(sent.clone());
                let mut stored = sent;
                stored["id"] = "dd-1".into();
                stored["version"] = 1.into();
                wiremock::ResponseTemplate::new(200).set_body_json(stored)
            })
            .expect(1)
            .mount(&server)
            .await;
    });
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    assert!(!stderr.contains("deployment_state_unpersisted"), "{stderr}");
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_eq!(sent.result.exit, ExitCode::Success);
    let sent_body = created.lock().unwrap().clone().unwrap();
    assert!(
        sent_body["tags"]
            .as_array()
            .unwrap()
            .contains(&serde_json::Value::from(tag.clone())),
        "{sent_body}"
    );
    // The rerun: no id recorded anywhere (the inflight record lost), and
    // the tenant holds the rule the first run made, tagged.
    let shard = ws
        .path()
        .join(format!(".opentide/states/deployment/{uuid}.json"));
    let _ = std::fs::remove_file(&shard);
    let mut stored = sent_body;
    stored["id"] = "dd-1".into();
    stored["version"] = 1.into();
    stored["isDefault"] = false.into();
    rt.block_on(async {
        server.reset().await;
        datadog_listing(
            &server,
            serde_json::json!([
                {"id": "other", "tags": ["opentide_uuid:00000000-0000-4000-8099-0000000000d8"]},
                {"id": "dd-1", "tags": [tag]},
            ]),
            1,
        )
        .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/security_monitoring/rules/dd-1"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(stored))
            .expect(1)
            .mount(&server)
            .await;
        for verb in ["PUT", "POST", "DELETE"] {
            wiremock::Mock::given(method(verb))
                .respond_with(wiremock::ResponseTemplate::new(500))
                .expect(0)
                .mount(&server)
                .await;
        }
    });
    let (sent, _) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(results.len(), 1, "{results:?}");
    assert_eq!(
        results[0].get("adopted").and_then(Json::as_bool),
        Some(true),
        "{results:?}"
    );
    assert_eq!(
        results[0].get("action").and_then(Json::as_str),
        Some("unchanged"),
        "{results:?}"
    );
    assert_eq!(
        results[0].get("external_id").and_then(Json::as_str),
        Some("dd-1"),
        "{results:?}"
    );
    assert_eq!(sent.result.exit, ExitCode::Success);
}

/// A Datadog block whose signals query names rule `named` (datadog-1.2).
fn datadog_signals_block(named: &str) -> String {
    format!(
        "  datadog:\n    schema: platform::datadog::1.0\n    status: PRODUCTION\n    queries:\n      \
         - name: seen\n        from: signals\n        rules: [{named}]\n        query: \"*\"\n    \
         detection:\n      window: 1h\n    cases:\n      - condition: seen > 0\n"
    )
}

/// A rule whose `from: signals` query names another rule of the run
/// (datadog-1.2): the rule named deploys first, though its file comes
/// later, and the query filters on the id its create recorded. The two
/// would share a window of four (#3415): the rule naming the other waits for
/// the next one, so it is compiled once that id is in deployment state.
#[test]
fn datadog_deploys_a_named_rule_first_and_filters_on_its_id() {
    use wiremock::matchers::{body_partial_json, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    let named = "00000000-0000-4000-8099-0000000000e1";
    let naming = "00000000-0000-4000-8099-0000000000e2";
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "Correlated",
                    naming,
                    "Correlated.",
                    &datadog_signals_block(named),
                ),
            ),
            (
                "b.yaml",
                rule("Failed logins", named, "Failed logins.", DATADOG_BLOCK),
            ),
        ],
    );
    let order: std::sync::Arc<std::sync::Mutex<Vec<String>>> = std::sync::Arc::default();
    let kept = std::sync::Arc::clone(&order);
    rt.block_on(async {
        // Both rules are new on the tenant: one listing serves them both.
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(2)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .and(body_partial_json(serde_json::json!({
                "name": "Correlated",
                "queries": [{"query": "@workflow.rule.id:(id-named)", "dataSource": "security_signals"}],
            })))
            .respond_with({
                let kept = std::sync::Arc::clone(&kept);
                move |request: &wiremock::Request| {
                    kept.lock().unwrap().push("Correlated".to_owned());
                    let mut stored: serde_json::Value =
                        serde_json::from_slice(&request.body).unwrap();
                    stored["id"] = "id-naming".into();
                    stored["version"] = 1.into();
                    wiremock::ResponseTemplate::new(200).set_body_json(stored)
                }
            })
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .and(body_partial_json(serde_json::json!({"name": "Failed logins"})))
            .respond_with(move |request: &wiremock::Request| {
                kept.lock().unwrap().push("Failed logins".to_owned());
                let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                stored["id"] = "id-named".into();
                stored["version"] = 1.into();
                wiremock::ResponseTemplate::new(200).set_body_json(stored)
            })
            .expect(1)
            .mount(&server)
            .await;
    });
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert!(
        rows(&sent).iter().all(|(status, _)| status == "deployed"),
        "{:?}",
        rows(&sent)
    );
    assert_eq!(*order.lock().unwrap(), ["Failed logins", "Correlated"]);
}

/// A rule whose `from: signals` query names a rule with no id on the
/// tenant (its create failed) is refused with `datadog_rule_reference`
/// before any request of its own.
#[test]
fn datadog_refuses_a_rule_naming_one_with_no_id_before_any_request() {
    use wiremock::matchers::{body_partial_json, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    let named = "00000000-0000-4000-8099-0000000000e3";
    let naming = "00000000-0000-4000-8099-0000000000e4";
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "Correlated",
                    naming,
                    "Correlated.",
                    &datadog_signals_block(named),
                ),
            ),
            (
                "b.yaml",
                rule("Failed logins", named, "Failed logins.", DATADOG_BLOCK),
            ),
        ],
    );
    rt.block_on(async {
        // The tenant's one adoption listing is the run's, not the rule's own.
        datadog_listing(&server, serde_json::json!([]), 1).await;
        // Only the named rule is validated and sent; Datadog refuses it.
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .and(body_partial_json(
                serde_json::json!({"name": "Failed logins"}),
            ))
            .respond_with(
                wiremock::ResponseTemplate::new(400)
                    .set_body_json(serde_json::json!({"errors": ["refused"]})),
            )
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(body_partial_json(serde_json::json!({"name": "Correlated"})))
            .respond_with(wiremock::ResponseTemplate::new(500))
            .expect(0)
            .mount(&server)
            .await;
    });
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let rows = rows(&sent);
    assert_eq!(rows.len(), 2, "{rows:?}");
    let refused = rows
        .iter()
        .find(|(_, error)| {
            error
                .as_deref()
                .is_some_and(|e| e.contains("datadog_rule_reference"))
        })
        .unwrap_or_else(|| panic!("{rows:?}"));
    assert_eq!(refused.0, "failed");
    assert!(refused.1.as_deref().unwrap().contains(named), "{refused:?}");
}

/// A Datadog rule the tenant lost is created again (#3415): its row says
/// `create`, what was done, not the `update` the run planned, and the new
/// id is recorded.
#[test]
fn datadog_creates_again_a_lost_rule_and_its_row_says_create() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    let uuid = "00000000-0000-4000-8099-0000000000d7";
    let ws = stated(
        "datadog",
        &setup,
        &[("a.yaml", uuid, DATADOG_BLOCK.to_owned(), "gone-id")],
    );
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/security_monitoring/rules/gone-id"))
            .respond_with(wiremock::ResponseTemplate::new(404))
            .expect(1)
            .mount(&server)
            .await;
        // The lost rule is looked up by its tag before it is created again:
        // the tenant holds only an unrelated rule.
        datadog_listing(
            &server,
            serde_json::json!([{"id": "other", "tags": ["opentide_uuid:00000000-0000-4000-8099-0000000000ff"]}]),
            1,
        )
        .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .respond_with(|request: &wiremock::Request| {
                let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                stored["id"] = "new-id".into();
                stored["version"] = 1.into();
                wiremock::ResponseTemplate::new(200).set_body_json(stored)
            })
            .expect(1)
            .mount(&server)
            .await;
    });
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[0].get("action").and_then(Json::as_str),
        Some("create"),
        "{results:?}"
    );
    let state = std::fs::read_to_string(
        ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json")),
    )
    .unwrap();
    assert!(state.contains("\"lab\": \"new-id\""), "{state}");
}

/// `--all` names the blocks it leaves out whose status maps to DISABLEMENT
/// or DELETION (#3415); `--all --drop-deprecated` leaves them out as asked
/// and says nothing of them.
#[test]
fn only_a_bare_all_notes_the_deprecated_blocks_it_leaves_out() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &[(
            "removed.yaml",
            rule(
                "Removed",
                "00000000-0000-4000-8099-0000000000d8",
                "Removed.",
                SENTINEL_BLOCK,
            ),
        )],
    );
    let env = Env::from_pairs([("GITHUB_ACTIONS", "true")]);
    let noted = |keep_deprecated: Option<bool>| {
        let args = Args {
            strategies: vec!["PREVIEW".into(), "RELEASE".into()],
            all: true,
            platform: Some("sentinel".to_owned()),
            keep_deprecated,
            ..Args::default()
        };
        let (sent, _) = deploy_with(ws.path(), &args, &env, &Registry::new(), 0);
        sent.result
            .warnings
            .iter()
            .filter(|warning| warning.starts_with("--all left out "))
            .count()
    };
    assert_eq!(noted(None), 1);
    assert_eq!(noted(Some(false)), 0);
}

/// #3415: a tenant's Datadog rules go four at a time. The creates of the
/// first four are on the wire together and answer in reverse; the fifth is
/// sent only once all four answered; the rows, their log lines and the ids
/// recorded follow the plan's order whatever order the answers came in.
#[test]
fn datadog_sends_four_rules_at_once_and_reports_them_in_plan_order() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    let names = ["R1", "R2", "R3", "R4", "R5", "R6"];
    let rules: Vec<(String, String)> = names
        .iter()
        .enumerate()
        .map(|(at, name)| {
            let uuid = format!("00000000-0000-4000-8099-0000000000e{at}");
            (
                format!("{at}.yaml"),
                rule(name, &uuid, &format!("{name}."), DATADOG_BLOCK),
            )
        })
        .collect();
    let files: Vec<(&str, String)> = rules
        .iter()
        .map(|(file, text)| (file.as_str(), text.clone()))
        .collect();
    let ws = workspace("datadog", "eu", &setup, &files);
    // When each create arrived, and how long its answer took.
    let received: Arc<Mutex<Vec<(std::time::Instant, Duration)>>> = Arc::default();
    let seen = Arc::clone(&received);
    rt.block_on(async {
        // Six new rules, one tenant, four sent at once: one listing serves
        // them all.
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(6)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .respond_with(move |request: &wiremock::Request| {
                let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                let name = stored["name"].as_str().unwrap().to_owned();
                let at: u64 = name[1..].parse().unwrap();
                // R1 answers last in its window, R4 first.
                let delay = Duration::from_millis(if at <= 4 { (5 - at) * 250 } else { 100 });
                seen.lock()
                    .unwrap()
                    .push((std::time::Instant::now(), delay));
                stored["id"] = format!("id-{name}").into();
                stored["version"] = 1.into();
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(stored)
                    .set_delay(delay)
            })
            .expect(6)
            .mount(&server)
            .await;
    });
    let buffer = Buffer::default();
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("datadog".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let (sent, lines) = deploy_into(
        ws.path(),
        &args,
        &env,
        &opentide_connectors::builtin(),
        0,
        &buffer,
    );
    rt.block_on(server.verify());
    // At most four creates were ever on the wire at once, and four were.
    let spans = on_the_wire(&received.lock().unwrap());
    assert_eq!(most_at_once(&spans), 4, "{spans:?}");
    // The fifth went only after the slowest of the first four answered.
    assert!(
        spans[4].0 >= spans[0].0 + Duration::from_millis(1000),
        "{spans:?}"
    );
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let order: Vec<&str> = results
        .iter()
        .map(|row| row.get("name").and_then(Json::as_str).unwrap())
        .collect();
    assert_eq!(order, names);
    for row in results {
        let name = row.get("name").and_then(Json::as_str).unwrap();
        assert_eq!(
            row.get("external_id").and_then(Json::as_str),
            Some(format!("id-{name}").as_str()),
            "{row:?}"
        );
    }
    let printed: Vec<usize> = names
        .iter()
        .map(|name| lines.find(&format!("{name} ")).unwrap_or(usize::MAX))
        .collect();
    let mut sorted = printed.clone();
    sorted.sort_unstable();
    assert_eq!(printed, sorted, "{lines}");
    assert!(!printed.contains(&usize::MAX), "{lines}");
}

/// When each request was on the wire, from its arrival and how long its
/// answer took, in order of arrival.
fn on_the_wire(
    received: &[(std::time::Instant, Duration)],
) -> Vec<(std::time::Instant, std::time::Instant)> {
    let mut spans: Vec<_> = received
        .iter()
        .map(|(at, delay)| (*at, *at + *delay))
        .collect();
    spans.sort();
    spans
}

/// The most requests of *spans* on the wire at one time.
fn most_at_once(spans: &[(std::time::Instant, std::time::Instant)]) -> usize {
    spans
        .iter()
        .map(|(start, _)| {
            spans
                .iter()
                .filter(|(from, to)| from <= start && start < to)
                .count()
        })
        .max()
        .unwrap_or(0)
}

/// #3415: a Datadog rule that fails before it is sent (its compile for the
/// tenant fails) is reported in its turn, between the rules sent at once
/// around it.
#[test]
fn a_datadog_rule_that_fails_before_it_is_sent_is_reported_in_its_turn() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    // An alias the tenant's notifications do not hold: the compile for the
    // tenant fails, before any request.
    let broken = DATADOG_BLOCK.replace("notify: [soc]", "notify: [nobody]");
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "First",
                    "00000000-0000-4000-8099-0000000000f1",
                    "First.",
                    DATADOG_BLOCK,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Broken",
                    "00000000-0000-4000-8099-0000000000f2",
                    "Broken.",
                    &broken,
                ),
            ),
            (
                "c.yaml",
                rule(
                    "Third",
                    "00000000-0000-4000-8099-0000000000f3",
                    "Third.",
                    DATADOG_BLOCK,
                ),
            ),
        ],
    );
    rt.block_on(async {
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .respond_with(|request: &wiremock::Request| {
                let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                let first = stored["name"] == "First";
                stored["id"] = format!("id-{}", stored["name"].as_str().unwrap()).into();
                stored["version"] = 1.into();
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(stored)
                    .set_delay(Duration::from_millis(if first { 300 } else { 0 }))
            })
            .expect(2)
            .mount(&server)
            .await;
    });
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let rows: Vec<(&str, &str)> = results
        .iter()
        .map(|row| {
            (
                row.get("name").and_then(Json::as_str).unwrap(),
                row.get("status").and_then(Json::as_str).unwrap(),
            )
        })
        .collect();
    assert_eq!(
        rows,
        [
            ("First", "deployed"),
            ("Broken", "failed"),
            ("Third", "deployed")
        ],
        "{results:?}"
    );
}

/// #4597: four Datadog rules sent at once, of which the first fails the tenant
/// (its key is refused), the second is refused and the third fails before it is
/// sent. The fourth, which the tenant took, is the row that says deployed, with
/// its own id: none of the rules left out takes its place.
#[test]
fn a_datadog_rule_taken_beside_a_tenant_failure_is_reported_under_its_own_name() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    let broken = DATADOG_BLOCK.replace("notify: [soc]", "notify: [nobody]");
    let uuid = |at: usize| format!("00000000-0000-4000-8099-0000000000d{at}");
    let file = |at: usize, name: &str, block: &str| rule(name, &uuid(at), "D.", block);
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[
            ("a.yaml", file(1, "Unauthorized", DATADOG_BLOCK)),
            ("b.yaml", file(2, "Refused", DATADOG_BLOCK)),
            ("c.yaml", file(3, "Broken", &broken)),
            ("d.yaml", file(4, "Taken", DATADOG_BLOCK)),
        ],
    );
    rt.block_on(async {
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .respond_with(|request: &wiremock::Request| {
                let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                let status = match stored["name"].as_str().unwrap() {
                    "Unauthorized" => 401,
                    "Refused" => 400,
                    _ => 200,
                };
                stored["id"] = "id-taken".into();
                stored["version"] = 1.into();
                wiremock::ResponseTemplate::new(status).set_body_json(if status == 200 {
                    stored
                } else {
                    serde_json::json!({"errors": ["no"]})
                })
            })
            .expect(3)
            .mount(&server)
            .await;
    });
    let registry = opentide_connectors::builtin();
    let (sent, _) = deploy(ws.path(), "datadog", &env, &registry, 0);
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
    let deployed: Vec<_> = results
        .iter()
        .filter(|row| text(row, "status").as_deref() == Some("deployed"))
        .map(|row| (text(row, "name"), text(row, "external_id")))
        .collect();
    assert_eq!(
        deployed,
        [(Some("Taken".to_owned()), Some("id-taken".to_owned()))],
        "{results:?}"
    );
    assert_eq!(
        datadog_recorded(ws.path(), &uuid(4)).as_deref(),
        Some("id-taken")
    );
}

/// The id the deployment state records for *uuid* on the Datadog tenant
/// `eu`, if any.
fn datadog_recorded(ws: &Path, uuid: &str) -> Option<String> {
    let text = std::fs::read_to_string(ws.join(format!(".opentide/states/deployment/{uuid}.json")))
        .ok()?;
    let shard: serde_json::Value = serde_json::from_str(&text).unwrap();
    shard["platforms"]["datadog"]["eu"]
        .as_str()
        .map(str::to_owned)
}

/// A Datadog workspace on *server* holding one rule, *uuid*, and the
/// environment with its keys.
fn datadog_one(server: &wiremock::MockServer, uuid: &str) -> (tempfile::TempDir, Env) {
    let (setup, env) = datadog_stand(server);
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[(
            "a.yaml",
            rule("Failed logins", uuid, "Failed logins.", DATADOG_BLOCK),
        )],
    );
    (ws, env)
}

/// Mounts what an unconfirmed create meets on *server*: validation, a
/// create answered 503 then `then` (none: no second create expected), and
/// the org's rules listed twice, one page each: empty for the adoption
/// listing before the create, then holding *listed* (id, tag) for the one
/// taken after it.
async fn unconfirmed_create(
    server: &wiremock::MockServer,
    then: Option<&str>,
    listed: &[(&str, String)],
) {
    use wiremock::matchers::{method, path};
    wiremock::Mock::given(method("POST"))
        .and(path("/api/v2/security_monitoring/rules/validation"))
        .respond_with(wiremock::ResponseTemplate::new(204))
        .mount(server)
        .await;
    wiremock::Mock::given(method("POST"))
        .and(path("/api/v2/security_monitoring/rules"))
        .respond_with(wiremock::ResponseTemplate::new(503))
        .up_to_n_times(1)
        .with_priority(1)
        .expect(1)
        .mount(server)
        .await;
    let second =
        wiremock::Mock::given(method("POST")).and(path("/api/v2/security_monitoring/rules"));
    match then {
        Some(id) => {
            let id = id.to_owned();
            second
                .respond_with(move |request: &wiremock::Request| {
                    let mut stored: serde_json::Value =
                        serde_json::from_slice(&request.body).unwrap();
                    stored["id"] = id.clone().into();
                    stored["version"] = 1.into();
                    wiremock::ResponseTemplate::new(200).set_body_json(stored)
                })
                .with_priority(2)
                .expect(1)
                .mount(server)
                .await;
        }
        None => {
            second
                .respond_with(wiremock::ResponseTemplate::new(500))
                .with_priority(2)
                .expect(0)
                .mount(server)
                .await;
        }
    }
    let rules: Vec<serde_json::Value> = listed
        .iter()
        .map(|(id, tag)| serde_json::json!({"id": id, "isDefault": false, "tags": [tag]}))
        .collect();
    // Two listings: the adoption one, before the create, finds nothing (the
    // rule does not exist yet); the one begun after the unanswered create
    // holds *listed*.
    wiremock::Mock::given(method("GET"))
        .and(path("/api/v2/security_monitoring/rules"))
        .respond_with(
            wiremock::ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"data": [], "meta": {"page": {"total_count": 0}}}),
            ),
        )
        .up_to_n_times(1)
        .with_priority(1)
        .expect(1)
        .mount(server)
        .await;
    wiremock::Mock::given(method("GET"))
        .and(path("/api/v2/security_monitoring/rules"))
        .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
            serde_json::json!({"data": rules, "meta": {"page": {"total_count": rules.len()}}}),
        ))
        .with_priority(2)
        .expect(1)
        .mount(server)
        .await;
}

/// #3433: a create answered 503 whose rule the org's listing holds once:
/// the shard records that rule's id, through the deploy's one state write,
/// and the row is a create with the confirmation's warning.
#[test]
fn datadog_records_the_rule_an_unconfirmed_create_made() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uuid = "00000000-0000-4000-8099-0000000000a1";
    let (ws, _) = datadog_one(&server, uuid);
    rt.block_on(unconfirmed_create(
        &server,
        None,
        &[
            ("found-id", format!("opentide_uuid:{uuid}")),
            (
                "other-id",
                "opentide_uuid:00000000-0000-4000-8099-0000000000ff".to_owned(),
            ),
        ],
    ));
    let (code, out, err) = cli(
        ws.path(),
        &[
            "deploy",
            // The stand holds the writes only.
            "--no-verify",
            "--platform",
            "datadog",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--json",
        ],
        &[
            ("DD_API_KEY", "api".to_owned()),
            ("DD_APP_KEY", "app".to_owned()),
        ],
    );
    rt.block_on(server.verify());
    assert_eq!(
        datadog_recorded(ws.path(), uuid).as_deref(),
        Some("found-id"),
        "{out}{err}"
    );
    assert!(
        err.contains(r#""code":"datadog_create_confirmed""#),
        "{err}"
    );
    let document: serde_json::Value = serde_json::from_str(&out).unwrap();
    let row = &document["results"][0];
    assert_eq!(row["status"], "deployed", "{out}");
    assert_eq!(row["external_id"], "found-id", "{out}");
    assert_ne!(code, 1, "{err}");
}

/// #3433: a create answered 503 that no rule of the org matches is sent
/// once more, and the shard records the second create's id.
#[test]
fn datadog_records_the_id_of_an_unconfirmed_create_sent_once_more() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uuid = "00000000-0000-4000-8099-0000000000a2";
    let (ws, env) = datadog_one(&server, uuid);
    rt.block_on(unconfirmed_create(&server, Some("second-id"), &[]));
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(
        datadog_recorded(ws.path(), uuid).as_deref(),
        Some("second-id")
    );
    assert_eq!(rows(&sent)[0].0, "deployed");
}

/// #3433: two rules of the org hold the uuid tag: the rule fails naming
/// both, and the deployment state records nothing.
#[test]
fn datadog_records_nothing_when_two_rules_hold_the_unconfirmed_create_s_tag() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uuid = "00000000-0000-4000-8099-0000000000a3";
    let (ws, env) = datadog_one(&server, uuid);
    let tag = format!("opentide_uuid:{uuid}");
    rt.block_on(unconfirmed_create(
        &server,
        None,
        &[("first-id", tag.clone()), ("second-id", tag)],
    ));
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(datadog_recorded(ws.path(), uuid), None);
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json"))
            .exists()
    );
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed");
    let error = rows[0].1.as_deref().unwrap();
    assert!(error.contains("datadog_rule_duplicated"), "{error}");
    assert!(error.contains("first-id, second-id"), "{error}");
}

/// While git ignores deployment state, a Datadog create is refused before
/// any request: nothing is created, so nothing is ever looked for or sent
/// once more (#3433 recovers only a create that was sent).
#[test]
fn datadog_sends_no_create_while_git_ignores_deployment_state() {
    use wiremock::matchers::any;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uuid = "00000000-0000-4000-8099-0000000000a4";
    let (ws, env) = datadog_one(&server, uuid);
    std::fs::write(ws.path().join(".gitignore"), ".opentide/states/\n").unwrap();
    rt.block_on(
        wiremock::Mock::given(any())
            .respond_with(wiremock::ResponseTemplate::new(500))
            .expect(0)
            .mount(&server),
    );
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed");
    assert!(
        rows[0]
            .1
            .as_deref()
            .unwrap()
            .starts_with("git ignores .opentide/states/deployment/"),
        "{rows:?}"
    );
    assert_eq!(datadog_recorded(ws.path(), uuid), None);
}

/// `deploy --platform datadog --strategy PREVIEW --strategy RELEASE --all
/// --keep-deprecated`.
fn datadog_args() -> Args {
    Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("datadog".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    }
}

/// Two Datadog rules on *server*: `First` (`uuid` …b1) and `Second` (…b2).
fn datadog_two(server: &wiremock::MockServer) -> (tempfile::TempDir, Env) {
    let (setup, env) = datadog_stand(server);
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "First",
                    "00000000-0000-4000-8099-0000000000b1",
                    "First.",
                    DATADOG_BLOCK,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second",
                    "00000000-0000-4000-8099-0000000000b2",
                    "Second.",
                    DATADOG_BLOCK,
                ),
            ),
        ],
    );
    (ws, env)
}

/// Answers the create of the rule called *name* with the id `id-<name>`,
/// after *delay*.
async fn create_answered(server: &wiremock::MockServer, name: &str, delay: Duration) {
    use wiremock::matchers::{body_partial_json, method, path};
    let id = format!("id-{name}");
    wiremock::Mock::given(method("POST"))
        .and(path("/api/v2/security_monitoring/rules"))
        .and(body_partial_json(serde_json::json!({"name": name})))
        .respond_with(move |request: &wiremock::Request| {
            let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
            stored["id"] = id.clone().into();
            stored["version"] = 1.into();
            wiremock::ResponseTemplate::new(200)
                .set_body_json(stored)
                .set_delay(delay)
        })
        .mount(server)
        .await;
}

/// #3415: a rule sent at once with one that stops the tenant (a refused
/// key, earlier in the plan) keeps the id its create got: the shard records
/// it, and its row says it was created.
#[test]
fn a_datadog_create_sent_with_a_rule_that_stops_the_tenant_keeps_its_id() {
    use wiremock::matchers::{body_partial_json, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (ws, env) = datadog_two(&server);
    rt.block_on(async {
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .and(body_partial_json(serde_json::json!({"name": "First"})))
            .respond_with(
                wiremock::ResponseTemplate::new(403)
                    .set_body_json(serde_json::json!({"errors": ["Forbidden"]}))
                    .set_delay(Duration::from_millis(300)),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .and(body_partial_json(serde_json::json!({"name": "Second"})))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        create_answered(&server, "Second", Duration::ZERO).await;
    });
    let (sent, _) = deploy_into(
        ws.path(),
        &datadog_args(),
        &env,
        &opentide_connectors::builtin(),
        0,
        &Buffer::default(),
    );
    assert_eq!(
        datadog_recorded(ws.path(), "00000000-0000-4000-8099-0000000000b2").as_deref(),
        Some("id-Second")
    );
    assert_eq!(
        datadog_recorded(ws.path(), "00000000-0000-4000-8099-0000000000b1"),
        None
    );
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    // One row a rule, in plan order: Second's not-attempted row, written
    // when First failed the tenant, is replaced by what the tenant did.
    let names: Vec<&str> = results
        .iter()
        .map(|row| row.get("name").and_then(Json::as_str).unwrap())
        .collect();
    assert_eq!(names, ["First", "Second"], "{results:?}");
    let second = &results[1];
    assert_eq!(
        second.get("status").and_then(Json::as_str),
        Some("deployed"),
        "{results:?}"
    );
    assert_eq!(
        second.get("external_id").and_then(Json::as_str),
        Some("id-Second")
    );
}

/// #3415: Ctrl-C while a window is on the wire: the create that already
/// answered keeps its id in the shard, and the one still waiting records
/// nothing.
#[test]
fn a_datadog_create_that_answered_before_ctrl_c_keeps_its_id() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (ws, env) = datadog_two(&server);
    // Pressed once the slow create has been waiting for half a second: the
    // fast one answered long before.
    let waiting: Arc<Mutex<Option<std::time::Instant>>> = Arc::default();
    let seen = Arc::clone(&waiting);
    rt.block_on(async {
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        create_answered(&server, "First", Duration::ZERO).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules"))
            .respond_with(move |_: &wiremock::Request| {
                *seen.lock().unwrap() = Some(std::time::Instant::now());
                wiremock::ResponseTemplate::new(200).set_delay(Duration::from_secs(30))
            })
            .with_priority(10)
            .mount(&server)
            .await;
    });
    let pressed = move || {
        waiting
            .lock()
            .unwrap()
            .is_some_and(|since| since.elapsed() > Duration::from_millis(500))
    };
    let started = std::time::Instant::now();
    let (sent, _) = deploy_watched(
        ws.path(),
        &datadog_args(),
        &env,
        (&opentide_connectors::builtin(), 0),
        &Buffer::default(),
        &pressed,
    );
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "the run waited for the slow create"
    );
    assert_eq!(
        datadog_recorded(ws.path(), "00000000-0000-4000-8099-0000000000b1").as_deref(),
        Some("id-First")
    );
    assert_eq!(
        datadog_recorded(ws.path(), "00000000-0000-4000-8099-0000000000b2"),
        None
    );
    assert_ne!(sent.report().outcome.exit_code, ExitCode::Success);
}

/// An Exabeam rule the tenant lost, while git ignores deployment state: it
/// is not created again, the run warns that it was missing and fails the
/// rule with the state's refusal.
#[test]
fn exabeam_does_not_create_again_a_lost_rule_git_would_not_keep() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, _) = exabeam_stand(&server, &rt);
    let stored = "016dbc1d-a727-43df-a143-9546dcc81a5a";
    rt.block_on(async {
        wiremock::Mock::given(method("PUT"))
            .and(path(format!("/correlation-rules/v2/rules/{stored}")))
            .respond_with(wiremock::ResponseTemplate::new(404))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200))
            .expect(0)
            .mount(&server)
            .await;
    });
    let uuid = "00000000-0000-4000-8099-000000000093";
    let ws = stated(
        "exabeam",
        &setup,
        &[("a.yaml", uuid, EXABEAM_BLOCK.to_owned(), stored)],
    );
    std::fs::write(ws.path().join(".gitignore"), ".opentide/states/\n").unwrap();
    let (code, _, err) = cli(
        ws.path(),
        &[
            "deploy",
            "--platform",
            "exabeam",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
        ],
        &[
            ("EXABEAM_CLIENT_ID", "id".to_owned()),
            ("EXABEAM_CLIENT_SECRET", "secret".to_owned()),
        ],
    );
    rt.block_on(server.verify());
    assert_eq!(code, 1, "{err}");
    // The state's refusal itself (`report_failure`'s `detail`), never a rule
    // error; nothing is created again, so nothing says it was.
    assert!(
        err.contains("error: Deployment state ignored · detail: git ignores"),
        "{err}"
    );
    assert!(!err.contains("code: exabeam_rule_recreated"), "{err}");
    assert!(!err.contains("· error: git ignores"), "{err}");
}

/// Bitdefender through the command line, against a stand-in GravityZone: a
/// created rule's id is recorded, a rule whose name another has fails with
/// GravityZone's code, and a recorded rule the tenant lost is created again
/// (a warning) and its new id recorded.
#[test]
fn bitdefender_records_created_rules_and_fails_one_whose_name_is_taken() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let ids = Arc::new(Mutex::new(vec![
        "bbbbbbbbbbbbbbbbbbbbbbbb".to_owned(),
        "aaaaaaaaaaaaaaaaaaaaaaaa".to_owned(),
    ]));
    let respond = move |request: &wiremock::Request| {
        let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
        let (call, params, id) = (&body["method"], &body["params"], &body["id"]);
        let answer = match call.as_str().unwrap() {
            "createCustomRule" if params["name"] == "Taken rule" => serde_json::json!({
                "jsonrpc": "2.0", "id": id, "error": {"code": -32602, "message": "Invalid params",
                "data": {"details": "A rule with this name already exists"}}
            }),
            "createCustomRule" => {
                serde_json::json!({"jsonrpc": "2.0", "id": id, "result": ids.lock().unwrap().pop()})
            }
            // No rule carries a marker: each rule without an id is created.
            "getCustomRulesList" => serde_json::json!({
                "jsonrpc": "2.0", "id": id, "result": {"items": [], "pagesCount": 1}
            }),
            _ => serde_json::json!({
                "jsonrpc": "2.0", "id": id, "error": {"code": -32002, "message": "Resource not found"}
            }),
        };
        wiremock::ResponseTemplate::new(200).set_body_json(answer)
    };
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v1.0/jsonrpc/incidents"))
            .respond_with(respond)
            .mount(&server),
    );
    let block = bitdefender_block(false);
    let (fresh, taken, lost) = (
        "00000000-0000-4000-8099-000000000101",
        "00000000-0000-4000-8099-000000000102",
        "00000000-0000-4000-8099-000000000103",
    );
    let setup = format!(
        "ssl = false\nurl = \"{}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n",
        server.uri()
    );
    let ws = stated(
        "bitdefender",
        &setup,
        &[("c.yaml", lost, block.clone(), "cccccccccccccccccccccccc")],
    );
    for (file, uuid, name) in [
        ("a.yaml", fresh, "Fresh rule"),
        ("b.yaml", taken, "Taken rule"),
    ] {
        std::fs::write(
            ws.path().join("objects/rules").join(file),
            rule(name, uuid, "A rule.", &block),
        )
        .unwrap();
    }
    let env = Env::from_pairs([("GRAVITYZONE_API_KEY".to_owned(), "key".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "bitdefender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let shard = |uuid: &str| {
        std::fs::read_to_string(
            ws.path()
                .join(format!(".opentide/states/deployment/{uuid}.json")),
        )
        .unwrap_or_default()
    };
    let rows = rows(&sent);
    let failed: Vec<&str> = rows
        .iter()
        .filter(|(status, _)| status == "failed")
        .filter_map(|(_, error)| error.as_deref())
        .collect();
    assert_eq!(failed.len(), 1, "{rows:?}");
    assert!(
        failed[0].starts_with("bitdefender_name_conflict: "),
        "{rows:?}"
    );
    assert!(shard(taken).is_empty());
    let recorded = [shard(fresh), shard(lost)].join("\n");
    assert!(recorded.contains("aaaaaaaaaaaaaaaaaaaaaaaa"), "{recorded}");
    assert!(recorded.contains("bbbbbbbbbbbbbbbbbbbbbbbb"), "{recorded}");
    assert!(!recorded.contains("cccccccccccccccccccccccc"), "{recorded}");
    // The lost rule, found by no marker, is created again with the
    // `bitdefender_rule_recreated` warning (bitdefender-1.0, Errors).
    assert_eq!(
        sent.result.warnings,
        ["Some rules reported deployment warnings"]
    );
}

/// Bitdefender through the command line: a disabled rule the tenant lost,
/// with no rule carrying its marker, is skipped and forgotten (with
/// `bitdefender_rule_missing`); a tenant that refuses the key fails at its first
/// rule and no other request is sent to it.
#[test]
fn bitdefender_forgets_a_lost_rule_to_disable_and_stops_a_tenant_refusing_the_key() {
    use wiremock::matchers::{body_partial_json, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v1.0/jsonrpc/incidents"))
            .and(body_partial_json(serde_json::json!({"method": "updateCustomRule"})))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"{"jsonrpc": "2.0", "id": "1", "error": {"code": -32002, "message": "Resource not found"}}"#,
            ))
            .mount(&server),
    );
    // No other rule carries the lost rule's marker.
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v1.0/jsonrpc/incidents"))
            .and(body_partial_json(
                serde_json::json!({"method": "getCustomRulesList"}),
            ))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"{"jsonrpc": "2.0", "id": "1", "result": {"items": [], "pagesCount": 1}}"#,
            ))
            .mount(&server),
    );
    let disabled = bitdefender_block(false).replace("status: STAGING", "status: DISABLED");
    let lost = "00000000-0000-4000-8099-000000000111";
    let setup = |url: &str| {
        format!("ssl = false\nurl = \"{url}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n")
    };
    let env = Env::from_pairs([("GRAVITYZONE_API_KEY".to_owned(), "key".to_owned())]);
    let ws = stated(
        "bitdefender",
        &setup(&server.uri()),
        &[("a.yaml", lost, disabled, "cccccccccccccccccccccccc")],
    );
    let (sent, _) = deploy(
        ws.path(),
        "bitdefender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    // Nothing to disable (the seam's `external_id_missing`): skipped, and
    // the stale binding forgotten.
    assert_eq!(rows(&sent)[0].0, "skipped", "{:?}", rows(&sent));
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{lost}.json"))
            .exists()
    );
    // `bitdefender_rule_missing`, then the seam's `external_id_missing`.
    assert_eq!(
        sent.result.warnings,
        ["Some rules reported deployment warnings"]
    );

    let refusing = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .respond_with(wiremock::ResponseTemplate::new(401))
            .expect(1)
            .mount(&refusing),
    );
    let block = bitdefender_block(false);
    let ws = workspace(
        "bitdefender",
        "lab",
        &setup(&refusing.uri()),
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000112",
                    "A.",
                    &block,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-000000000113",
                    "B.",
                    &block,
                ),
            ),
        ],
    );
    let (sent, _) = deploy(
        ws.path(),
        "bitdefender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(refusing.verify());
    // The key was refused on the tenant's first request: no rule was sent
    // (#1701).
    assert_failed_before_any_rule(
        &sent,
        "bitdefender",
        "lab",
        "bitdefender_tenant_unauthorized: ",
    );
    assert_tenant_stopped(&sent, "lab");
}

/// The run of a platform whose tenant `tenant` failed before any rule was
/// sent to it (#1701): each of its rules is `not attempted`, naming the
/// tenant, the one failure that names it is the tenant's own (no rule), its
/// error starting with `error`, and the run fails with exit 1.
fn assert_failed_before_any_rule(sent: &Sent, platform: &str, tenant: &str, error: &str) {
    let Json::Array(results) = value(sent, "results") else {
        panic!("no results")
    };
    let reason = format!("not attempted: tenant {tenant} failed");
    let mine: Vec<&Json> = results
        .iter()
        .filter(|row| row.get("tenant").and_then(Json::as_str) == Some(tenant))
        .collect();
    assert!(!mine.is_empty(), "{results:?}");
    for row in mine {
        assert_eq!(
            row.get("status").and_then(Json::as_str),
            Some("not_attempted"),
            "{results:?}"
        );
        assert_eq!(
            row.get("reason").and_then(Json::as_str),
            Some(reason.as_str()),
            "{results:?}"
        );
    }
    let Json::Array(failures) = value(sent, "failures") else {
        panic!("no failures")
    };
    let theirs: Vec<&Json> = failures
        .iter()
        .filter(|failure| failure.get("tenant").and_then(Json::as_str) == Some(tenant))
        .collect();
    assert_eq!(theirs.len(), 1, "{failures:?}");
    assert_eq!(theirs[0].get("platform"), Some(&Json::str(platform)));
    assert_eq!(theirs[0].get("id"), None, "{failures:?}");
    let text = theirs[0].get("error").and_then(Json::as_str).unwrap();
    assert!(text.starts_with(error), "{text}");
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(sent.result.status, Status::Failed);
}

/// The run of a platform whose only tenant, `tenant`, failed on a rule: the
/// platform is not in `deployed`, and every rule after it says which tenant
/// failed.
fn assert_tenant_stopped(sent: &Sent, tenant: &str) {
    assert_eq!(value(sent, "deployed"), &Json::Array(Vec::new()));
    let Json::Array(results) = value(sent, "results") else {
        panic!("no results")
    };
    let unsent: Vec<&Json> = results
        .iter()
        .filter(|row| row.get("status").and_then(Json::as_str) == Some("not_attempted"))
        .collect();
    assert!(!unsent.is_empty(), "{results:?}");
    let reason = format!("not attempted: tenant {tenant} failed");
    for row in unsent {
        assert_eq!(
            row.get("reason").and_then(Json::as_str),
            Some(reason.as_str())
        );
    }
}

/// Runs `opentide <argv>` on the command line, in `ws`, with `env`: the
/// exit code, stdout and stderr.
fn cli(ws: &Path, argv: &[&str], env: &[(&str, String)]) -> (i32, String, String) {
    cli_into(ws, argv, env, &Buffer::default())
}

/// [`cli`] writing its stderr into `stderr`, which a stand-in tenant can
/// read while the run goes on.
fn cli_into(
    ws: &Path,
    argv: &[&str],
    env: &[(&str, String)],
    stderr: &Buffer,
) -> (i32, String, String) {
    use opentide_cli::logging::Sink;
    use opentide_cli::{Host, run as run_cli};
    let stderr = stderr.clone();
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
    let argv: Vec<String> = argv.iter().map(|arg| (*arg).to_owned()).collect();
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain(env.iter().map(|(k, v)| ((*k).to_owned(), v.clone()))),
    );
    let code = run_cli(&argv, &env, &host, &mut out, &mut err);
    (
        code,
        output_schema::checked_stdout(String::from_utf8(out).unwrap()),
        stderr.text(),
    )
}

/// A rule file that does not parse has no uuid or platform to name, only its
/// place: the published schema takes that diagnostic beside the run's own keys
/// (`scope`), which `cli` checks (#4639).
#[test]
fn a_named_rule_file_that_does_not_parse_prints_a_document_the_schema_takes() {
    let ws = cbc_workspace();
    let broken = "objects/rules/broken.yaml";
    std::fs::write(ws.path().join(broken), "name: [\n").unwrap();
    let argv = [
        "--json",
        "deploy",
        "--strategy",
        "RELEASE",
        "--file",
        broken,
    ];
    let (code, out, err) = cli(ws.path(), &argv, &[]);
    assert_eq!(code, 1, "{out}{err}");
    let document = Json::parse(&out).unwrap();
    assert_eq!(
        document.get("scope").and_then(Json::as_str),
        Some("selected"),
        "{out}"
    );
    let found = document.get("diagnostics").and_then(Json::as_array);
    let first = found.and_then(|rows| rows.first()).unwrap();
    assert_eq!(first.get("code").and_then(Json::as_str), Some("yaml_parse"));
    assert!(first.get("platform").is_none(), "{out}");
}

/// In a GitHub Actions job, a deploy that failed writes each failure to the
/// job's summary: what failed, where, and why, without the log.
#[test]
fn a_failed_deploy_lists_its_failures_in_the_job_summary() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let summary = ws.path().join("step-summary.md");
    let refusing = "http://127.0.0.1:9".to_owned();
    let (code, _, _) = cli(
        ws.path(),
        &[
            "deploy",
            "--platform",
            "sentinel",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[
            ("GITHUB_ACTIONS", "true".to_owned()),
            ("GITHUB_STEP_SUMMARY", summary.display().to_string()),
            ("AZURE_CLIENT_SECRET", SECRET.to_owned()),
            ("HTTPS_PROXY", refusing.clone()),
            ("HTTP_PROXY", refusing.clone()),
            ("ALL_PROXY", refusing),
        ],
    );
    assert_eq!(code, 1);
    let text = std::fs::read_to_string(&summary).unwrap();
    assert!(text.contains("| `sentinel` | not deployed | 3 |"), "{text}");
    // The sign-in, before any rule, could not reach Entra ID: the failure is
    // the tenant's, on every rule (#1701).
    assert!(
        text.contains(
            "**1 failure**\n\n| Platform | Tenant | Rule | Error |\n|---|---|---|---|\n\
             | `sentinel` | soc | every rule | Cannot reach sentinel tenant 'soc' at \
             https://login.microsoftonline.com"
        ),
        "{text}"
    );
}

/// `ws` as a git checkout of two commits, the second changing `file`.
fn pushed(ws: &Path, file: &str) {
    pushed_files(ws, &[file]);
}

/// `ws` as a repository whose last commit changed each of `files`.
fn pushed_files(ws: &Path, files: &[&str]) {
    let git = |args: &[&str]| {
        let output = isolate::command(&mut std::process::Command::new("git"))
            .args([
                "-c",
                "init.defaultBranch=main",
                "-c",
                "commit.gpgsign=false",
            ])
            .args(args)
            .current_dir(ws)
            .envs([
                ("GIT_AUTHOR_NAME", "t"),
                ("GIT_AUTHOR_EMAIL", "t@opentide.invalid"),
                ("GIT_COMMITTER_NAME", "t"),
                ("GIT_COMMITTER_EMAIL", "t@opentide.invalid"),
            ])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    };
    git(&["init", "-q"]);
    git(&["add", "-A"]);
    git(&["commit", "-q", "-m", "base"]);
    for file in files {
        let path = ws.join(file);
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::write(
            &path,
            text.replace("description: ", "description: Changed. "),
        )
        .unwrap();
    }
    git(&["commit", "-q", "-a", "-m", "push"]);
}

/// A RELEASE deploy on a push promotes the rule the push changed (UC-4.6c,
/// #979); an invalid promotion target ends the run as opentide 0.23.0's
/// `sys.exit(1)` does: exit 1, no document, the failed step on stderr.
#[test]
fn a_push_promotes_its_rules_and_an_invalid_target_exits_without_a_document() {
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\n",
        &[(
            "r.yaml",
            rule(
                "Promoted",
                "00000000-0000-4000-8047-000000000901",
                "A rule.",
                "  splunk:\n    status: STAGING\n    query: index=main\n",
            ),
        )],
    );
    pushed(ws.path(), "objects/rules/r.yaml");
    let push = || -> Vec<(&str, String)> {
        vec![
            ("GITHUB_ACTIONS", "true".to_owned()),
            ("GITHUB_EVENT_NAME", "push".to_owned()),
            ("GITHUB_REF", "refs/heads/main".to_owned()),
            ("OPENTIDE_DEFAULT_BRANCH", "main".to_owned()),
            ("GITHUB_SHA", "HEAD".to_owned()),
            ("GITHUB_WORKSPACE", ws.path().display().to_string()),
        ]
    };
    let argv = [
        "--json",
        "deploy",
        "--platform",
        "splunk",
        "--strategy",
        "RELEASE",
    ];
    let config = ws.path().join(".opentide/configurations/deployment.toml");
    std::fs::write(&config, "[promotion]\npromotion_target = \"LIVE\"\n").unwrap();
    let (code, out, err) = cli(ws.path(), &argv, &push());
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(err.contains("invalid_promotion_target"), "{err}");
    let rule = ws.path().join("objects/rules/r.yaml");
    assert!(
        std::fs::read_to_string(&rule)
            .unwrap()
            .contains("status: STAGING")
    );
    let plain = ["deploy", "--platform", "splunk", "--strategy", "RELEASE"];
    let (code, out, err) = cli(ws.path(), &plain, &push());
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(err.contains("✗ status promotion · 1 rule"), "{err}");

    std::fs::remove_file(&config).unwrap();
    let (code, out, err) = cli(ws.path(), &argv, &push());
    // The promoted rule goes to the tenant, which does not resolve here:
    // the failure is that tenant's own, and since no tenant received the
    // rule its promotion is put back (#1653).
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.contains("\"tenant\":\"lab\""), "{out}");
    assert!(out.contains("\"failures\":[{"), "{out}");
    let text = std::fs::read_to_string(&rule).unwrap();
    assert!(text.contains("    status: STAGING\n"), "{text}");
}

/// The rule a RELEASE push promotes is deployed to the tenants that take
/// RELEASE, with its new status: the run reads the workspace again after the
/// promotion rewrote the file. It used to plan the rule from the status it
/// had before, route it to no tenant, send nothing and report it deployed.
#[test]
fn a_push_deploys_the_rule_it_promotes_to_its_release_tenants() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = graylog_stand(&rt, "7.1.0");
    let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri());
    let uuid = "00000000-0000-4000-8047-000000000904";
    let ws = workspace(
        "graylog",
        "lab",
        &setup,
        &[(
            "r.yaml",
            rule(
                "Promoted",
                uuid,
                "A rule.",
                &graylog_block("STAGING", "EventID:1"),
            ),
        )],
    );
    pushed(ws.path(), "objects/rules/r.yaml");
    let env = vec![
        ("GITHUB_ACTIONS", "true".to_owned()),
        ("GITHUB_EVENT_NAME", "push".to_owned()),
        ("GITHUB_REF", "refs/heads/main".to_owned()),
        ("OPENTIDE_DEFAULT_BRANCH", "main".to_owned()),
        ("GITHUB_SHA", "HEAD".to_owned()),
        ("GITHUB_WORKSPACE", ws.path().display().to_string()),
        ("GRAYLOG_TOKEN", "token".to_owned()),
    ];
    let argv = [
        "--json",
        "deploy",
        // The stand holds the version and the writes only.
        "--no-verify",
        "--platform",
        "graylog",
        "--strategy",
        "RELEASE",
    ];
    let (code, out, err) = cli(ws.path(), &argv, &env);
    // The tenant's version was read: the run reached the tenant.
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{out}{err}");
    let text = std::fs::read_to_string(ws.path().join("objects/rules/r.yaml")).unwrap();
    assert!(text.contains("    status: PRODUCTION\n"), "{text}");
    let received = rt.block_on(server.received_requests()).unwrap();
    let created = received
        .iter()
        .filter(|request| {
            request.method == wiremock::http::Method::POST
                && request.url.path() == "/api/events/definitions"
        })
        .count();
    assert_eq!(created, 1, "{out}{err}");
    assert!(out.contains("\"tenant\":\"lab\""), "{out}");
    assert!(shard_of(ws.path(), uuid).contains(GRAYLOG_CREATED), "{err}");
}

/// A `RELEASE` push of `r.yaml` with *extra* in the environment: the changed
/// rule is promoted; returns whether the other rule file in the rules folder
/// (`s.yaml`) was promoted too (whole-folder promotion).
fn push_promotes_the_whole_folder(extra: &[(&str, &str)]) -> bool {
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    let disabled = "  splunk:\n    status: DISABLED\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[
            (
                "r.yaml",
                rule(
                    "Promoted",
                    "00000000-0000-4000-8047-000000000902",
                    "A rule.",
                    block,
                ),
            ),
            (
                "s.yaml",
                rule(
                    "Untouched",
                    "00000000-0000-4000-8047-000000000903",
                    "Another rule.",
                    block,
                ),
            ),
            (
                "t.yaml",
                rule(
                    "Disabled",
                    "00000000-0000-4000-8047-000000000905",
                    "A disabled rule.",
                    disabled,
                ),
            ),
        ],
    );
    pushed(ws.path(), "objects/rules/r.yaml");
    let mut pairs: Vec<(String, String)> = github_push(ws.path())
        .into_iter()
        .map(|(name, value)| (name.to_owned(), value))
        .collect();
    pairs.extend(
        extra
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
    );
    let env = Env::from_pairs(pairs);
    let (registry, deployer) = scripted("splunk", Vec::new());
    let args = Args {
        strategies: vec!["RELEASE".into()],
        platform: Some("splunk".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_with(ws.path(), &args, &env, &registry, 0);
    assert!(
        rows(&sent).iter().all(|(status, _)| status == "deployed"),
        "{text}"
    );
    let read = |name: &str| std::fs::read_to_string(ws.path().join("objects/rules").join(name));
    let changed = read("r.yaml").unwrap();
    assert!(changed.contains("    status: PRODUCTION\n"), "{changed}");
    let other = read("s.yaml").unwrap();
    let promoted = other.contains("    status: PRODUCTION\n");
    // Whole-folder promotion deploys what it promoted, s.yaml too, and
    // nothing else of the folder: never the disabled rule (#1653).
    let seen: Vec<String> = deployer
        .seen
        .lock()
        .unwrap()
        .iter()
        .map(|(name, _)| name.clone())
        .collect();
    assert_eq!(seen.contains(&"Untouched".to_owned()), promoted, "{seen:?}");
    assert!(!seen.contains(&"Disabled".to_owned()), "{seen:?}");
    assert!(seen.contains(&"Promoted".to_owned()), "{seen:?}");
    promoted
}

/// VS Code's integrated terminal (`TERM_PROGRAM=vscode`) does not turn on
/// debug promotion: a push promotes the rule it changed and leaves the other
/// rule files in the rules folder as they are, as it does from any terminal.
/// Opentide 0.23.0 promoted every rule file from that terminal.
#[test]
fn a_push_from_vs_codes_terminal_promotes_only_the_changed_rules() {
    assert!(!push_promotes_the_whole_folder(&[(
        "TERM_PROGRAM",
        "vscode"
    )]));
}

/// Whole-folder promotion rewrites every rule file: it follows `--debug` or
/// `OPENTIDE_DEBUG`, never a bare `DEBUG`, which CI systems and tools set
/// for their own logging (the Python CLI promoted every rule under
/// `DEBUG=True`).
#[test]
fn only_opentide_debug_promotes_the_whole_folder_not_debug() {
    assert!(!push_promotes_the_whole_folder(&[]));
    assert!(!push_promotes_the_whole_folder(&[("DEBUG", "1")]));
    assert!(!push_promotes_the_whole_folder(&[("DEBUG", "true")]));
    assert!(push_promotes_the_whole_folder(&[("OPENTIDE_DEBUG", "1")]));
}

/// A Bitdefender block: a YARA rule, or a custom detection rule.
fn bitdefender_block(yara: bool) -> String {
    let rule = if yara {
        "    yara:\n      signature: |\n        rule A {\n          strings:\n            $a = \"evil\"\n          condition:\n            $a\n        }\n"
    } else {
        "    detection:\n      target: process\n      criteria:\n        - field: Process.Name\n          is: evil.exe\n"
    };
    format!(
        "  bitdefender:\n    enabled: true\n    schema: platform::bitdefender::1.0\n    status: STAGING\n{rule}"
    )
}

const BITDEFENDER_SETUP: &str = "api_key = \"key\"\nurl = \"https://127.0.0.1:9\"\n";

/// The rows of the run, each `(status, message)`: `count` of them.
fn rows_for(sent: &Sent, count: usize) -> Vec<(String, Option<String>)> {
    let rows = rows(sent);
    assert_eq!(rows.len(), count, "{rows:?}");
    rows
}

/// GravityZone holds at most 50 YARA rules per company (bitdefender-1.0): a
/// deploy that would leave more refuses its YARA creates before anything is
/// sent (the tenant here is unreachable), naming the count, instead of
/// letting the API fail part-way.
#[test]
fn bitdefender_refuses_yara_creates_past_fifty_rules() {
    let block = bitdefender_block(true);
    let files: Vec<(String, String)> = (0..51)
        .map(|i| {
            let uuid = format!("00000000-0000-4000-8099-{i:012}");
            (
                format!("r{i}.yaml"),
                rule("YARA rule", &uuid, "A YARA rule.", &block),
            )
        })
        .collect();
    let refs: Vec<(&str, String)> = files.iter().map(|(f, t)| (f.as_str(), t.clone())).collect();
    let ws = workspace("bitdefender", "lab", BITDEFENDER_SETUP, &refs);
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let (sent, _) = deploy(ws.path(), "bitdefender", &env, &Registry::new(), 0);
    for (status, message) in rows_for(&sent, 51) {
        assert_eq!(status, "failed");
        let message = message.unwrap();
        assert!(
            message
                .starts_with("the deploy would leave 51 YARA rules on tenant \"lab\" (0 recorded"),
            "{message}"
        );
        assert!(message.contains("at most 50 per company"), "{message}");
    }
}

/// The YARA rules deployment state records on the tenant count with those
/// the run creates; a recorded custom detection rule (a valid block, so the
/// count reads its kind) does not.
#[test]
fn bitdefender_counts_the_yara_rules_deployment_state_records() {
    let yara = bitdefender_block(true);
    let mut rules: Vec<(String, String, String, String)> = (0..50)
        .map(|i| {
            (
                format!("s{i}.yaml"),
                format!("00000000-0000-4000-8098-{i:012}"),
                yara.clone(),
                format!("{i:024x}"),
            )
        })
        .collect();
    // A custom detection rule recorded on the tenant does not count.
    rules.push((
        "d.yaml".into(),
        "00000000-0000-4000-8097-000000000001".into(),
        bitdefender_block(false),
        format!("{:024x}", 99),
    ));
    let refs: Vec<(&str, &str, String, &str)> = rules
        .iter()
        .map(|(f, u, b, id)| (f.as_str(), u.as_str(), b.clone(), id.as_str()))
        .collect();
    let ws = stated("bitdefender", BITDEFENDER_SETUP, &refs);
    let new = "00000000-0000-4000-8096-000000000001";
    let dir = ws.path().join("objects/rules");
    std::fs::write(
        dir.join("new.yaml"),
        rule("New YARA rule", new, "New.", &yara),
    )
    .unwrap();
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        uuids: vec![new.into()],
        platform: Some("bitdefender".into()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let (sent, text) = deploy_with(ws.path(), &args, &env, &Registry::new(), 0);
    let rows = rows_for(&sent, 1);
    assert_eq!(rows[0].0, "failed", "{text}");
    assert!(
        rows[0].1.as_deref().unwrap().starts_with(
            "the deploy would leave 51 YARA rules on tenant \"lab\" (50 recorded in deployment \
             state, 1 to create)"
        ),
        "{rows:?}"
    );
}

/// A PREVIEW run in a pull request's CI keeps no state, so a rule with no
/// recorded id is looked up by its marker tag (`opentide:<uuid>`) instead of
/// refused as `deployment_state_unpersisted` (#4228): the rule a former run
/// staged is adopted (updated by its id, `adopted: true`), another created.
#[test]
fn a_pull_request_preview_adopts_bitdefender_rules_by_marker() {
    use wiremock::{Request, ResponseTemplate};
    const STAGED: &str = "00000000-0000-4000-8095-000000000001";
    const FRESH: &str = "00000000-0000-4000-8095-000000000002";
    const HELD_ID: &str = "6372b7a3897aaa77ee021650";
    const NEW_ID: &str = "6372b7a3897aaa77ee021651";
    let calls: Arc<Mutex<Vec<(String, Json)>>> = Arc::default();
    let seen = Arc::clone(&calls);
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::method("POST"))
            .and(wiremock::matchers::path("/api/v1.0/jsonrpc/incidents"))
            .respond_with(move |request: &Request| {
                let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                let method = body["method"].as_str().unwrap().to_owned();
                let result = match method.as_str() {
                    "getCustomRulesList" => serde_json::json!({
                        "items": [
                            {"id": HELD_ID, "name": "Staged", "tags": [format!("opentide:{STAGED}")]},
                            {"id": "6372b7a3897aaa77ee021652", "name": "Hand-made", "tags": []},
                        ],
                        "pagesCount": 1,
                    }),
                    "updateCustomRule" => serde_json::json!(true),
                    "createCustomRule" => serde_json::json!(NEW_ID),
                    other => panic!("unexpected {other}"),
                };
                seen.lock()
                    .unwrap()
                    .push((method, Json::from(body["params"]["ruleId"].as_str().unwrap_or(""))));
                ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"jsonrpc": "2.0", "id": body["id"], "result": result}))
            })
            .mount(&server),
    );
    let block = bitdefender_block(false);
    let ws = workspace(
        "bitdefender",
        "lab",
        &format!(
            "ssl = false\nurl = \"{}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n",
            server.uri()
        ),
        &[
            ("a.yaml", rule("Staged rule", STAGED, "Staged.", &block)),
            ("b.yaml", rule("Fresh rule", FRESH, "Fresh.", &block)),
        ],
    );
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GRAVITYZONE_API_KEY", "key"),
        ("NO_PROXY", "*"),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("bitdefender".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(
        rows(&sent),
        vec![("deployed".to_owned(), None); 2],
        "{text}"
    );
    assert!(!text.contains("deployment_state_unpersisted"), "{text}");
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let adopted: Vec<Option<&Json>> = results.iter().map(|row| row.get("adopted")).collect();
    assert_eq!(adopted, [Some(&Json::Bool(true)), None], "{results:?}");
    // One listing for the tenant, then the staged rule updated by its id and
    // the other created.
    assert_eq!(
        calls.lock().unwrap().clone(),
        [
            ("getCustomRulesList".to_owned(), Json::from("")),
            ("updateCustomRule".to_owned(), Json::from(HELD_ID)),
            ("createCustomRule".to_owned(), Json::from("")),
        ]
    );
}

/// In a pull request's CI, a YARA rule with no recorded id is adopted or
/// created: either way the tenant holds it, so it counts against
/// GravityZone's 50 as a create does (#4228).
#[test]
fn a_pull_request_preview_counts_yara_adoptions_against_the_limit() {
    let block = bitdefender_block(true);
    let files: Vec<(String, String)> = (0..51)
        .map(|i| {
            let uuid = format!("00000000-0000-4000-8094-{i:012}");
            (
                format!("r{i}.yaml"),
                rule("YARA rule", &uuid, "A YARA rule.", &block),
            )
        })
        .collect();
    let refs: Vec<(&str, String)> = files.iter().map(|(f, t)| (f.as_str(), t.clone())).collect();
    let ws = workspace("bitdefender", "lab", BITDEFENDER_SETUP, &refs);
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("bitdefender".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    for (status, message) in rows_for(&sent, 51) {
        assert_eq!(status, "failed", "{text}");
        let message = message.unwrap();
        assert!(
            message.starts_with(
                "the deploy would leave 51 YARA rules on tenant \"lab\" (0 recorded in \
                 deployment state, 51 to create)"
            ),
            "{message}"
        );
    }
}

/// A YARA rule under DISABLEMENT with no recorded id never creates (a disable
/// that finds no marked rule has nothing to disable), so it does not count
/// against GravityZone's 50: past the limit, it is still sent (#4228).
#[test]
fn yara_disables_with_no_recorded_id_are_left_out_of_the_limit() {
    let block = bitdefender_block(true).replace("status: STAGING", "status: DISABLED");
    let files: Vec<(String, String)> = (0..51)
        .map(|i| {
            let uuid = format!("00000000-0000-4000-8095-{i:012}");
            (
                format!("r{i}.yaml"),
                rule("YARA rule", &uuid, "A YARA rule.", &block),
            )
        })
        .collect();
    let refs: Vec<(&str, String)> = files.iter().map(|(f, t)| (f.as_str(), t.clone())).collect();
    let ws = workspace("bitdefender", "lab", BITDEFENDER_SETUP, &refs);
    let env = Env::from_pairs([("GITHUB_ACTIONS", "true")]);
    let (sent, text) = deploy(
        ws.path(),
        "bitdefender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let rows = rows_for(&sent, 51);
    for (_, message) in &rows {
        let message = message.as_deref().unwrap_or_default();
        assert!(
            !message.contains("YARA rules on tenant"),
            "{message}\n{text}"
        );
    }
}

/// One page of SentinelOne's rule listing for account 1001: the rule `held`,
/// whose description ends with the marker of rule `staged`; a rule made by
/// hand; and a rule of another account that carries the marker of `other`.
fn s1_listing(held: &str, staged: &str, other: &str) -> serde_json::Value {
    serde_json::json!({
        "data": [
            {"id": held, "accountId": "1001", "description": format!("Staged.\nopentide: {staged}")},
            {"id": "1900000000000000009", "accountId": "1001", "description": "Hand-made."},
            {
                "id": "1900000000000000010",
                "accountId": "2002",
                "description": format!("Elsewhere.\nopentide: {other}"),
            },
        ],
        "pagination": {"nextCursor": null, "totalItems": 3},
    })
}

/// A PREVIEW run in a pull request's CI keeps no state, so a SentinelOne rule
/// with no recorded id is looked up by the marker its description ends with
/// (`opentide: <uuid>`) instead of refused as `deployment_state_unpersisted`
/// (#4233): the rule a former run staged is adopted (updated by its id,
/// `adopted: true`), another created.
#[test]
fn a_pull_request_preview_adopts_sentinel_one_rules_by_marker() {
    use wiremock::{Request, ResponseTemplate};
    const STAGED: &str = "00000000-0000-4000-8096-000000000001";
    const FRESH: &str = "00000000-0000-4000-8096-000000000002";
    const HELD_ID: &str = "1900000000000000007";
    const NEW_ID: &str = "1900000000000000008";
    let calls: Arc<Mutex<Vec<(String, String, String)>>> = Arc::default();
    let seen = Arc::clone(&calls);
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(move |request: &Request| {
                let url = &request.url;
                seen.lock().unwrap().push((
                    request.method.to_string(),
                    url.path().to_owned(),
                    url.query().unwrap_or_default().to_owned(),
                ));
                let body = match request.method.as_str() {
                    "GET" => s1_listing(HELD_ID, STAGED, FRESH),
                    "PUT" => serde_json::json!({"data": {"id": HELD_ID}}),
                    "POST" => serde_json::json!({"data": {"id": NEW_ID}}),
                    other => panic!("unexpected {other}"),
                };
                ResponseTemplate::new(200).set_body_json(body)
            })
            .mount(&server),
    );
    let setup = format!(
        "url = \"{}\"\naccount_id = 1001\napi_token = \"$S1_API_TOKEN\"\n",
        server.uri()
    );
    let ws = workspace(
        "sentinel_one",
        "lab",
        &setup,
        &[
            (
                "a.yaml",
                rule("Staged rule", STAGED, "Staged.", &s1_block("STAGING")),
            ),
            (
                "b.yaml",
                rule("Fresh rule", FRESH, "Fresh.", &s1_block("STAGING")),
            ),
        ],
    );
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("S1_API_TOKEN", "token"),
        ("NO_PROXY", "*"),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("sentinel_one".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(
        rows(&sent),
        vec![("deployed".to_owned(), None); 2],
        "{text}"
    );
    assert!(!text.contains("deployment_state_unpersisted"), "{text}");
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let adopted: Vec<Option<&Json>> = results.iter().map(|row| row.get("adopted")).collect();
    assert_eq!(adopted, [Some(&Json::Bool(true)), None], "{results:?}");
    // One listing of the account's rules, then the staged rule updated by its
    // id and the other created: the rule of another account is not a match.
    let rules = "/web/api/v2.1/cloud-detection/rules";
    assert_eq!(
        calls.lock().unwrap().clone(),
        [
            (
                "GET".to_owned(),
                rules.to_owned(),
                "accountIds=1001&isLegacy=false&limit=100".to_owned()
            ),
            (
                "PUT".to_owned(),
                format!("{rules}/{HELD_ID}"),
                String::new()
            ),
            ("POST".to_owned(), rules.to_owned(), String::new()),
        ]
    );
}

/// A Graylog rule block of `status` whose query is `query`.
fn graylog_block(status: &str, query: &str) -> String {
    format!(
        "  graylog:\n    schema: platform::graylog::1.0\n    status: {status}\n    query: \
         '{query}'\n"
    )
}

/// A stand-in Graylog of `version`: the query check refuses a query that
/// says `refused` and warns on one that says `odd`; a create answers
/// `CREATED_ID`; an update of `LOST_ID` is a 404, of any other id a 200; a
/// delete a 204.
fn graylog_stand(rt: &tokio::runtime::Runtime, version: &str) -> wiremock::MockServer {
    use wiremock::matchers::{method, path, path_regex};
    let server = rt.block_on(wiremock::MockServer::start());
    let verdict = |request: &wiremock::Request| {
        let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
        let query = body["query"].as_str().unwrap_or_default();
        let verdict = if query.contains("refused") {
            serde_json::json!({"status": "ERROR", "explanations": [
                {"error_type": "QUERY_PARSING_ERROR", "error_message": "cannot parse"}]})
        } else if query.contains("odd") {
            serde_json::json!({"status": "WARNING", "explanations": [
                {"error_type": "UNKNOWN_FIELD", "error_message": "no field odd"}]})
        } else {
            serde_json::json!({"status": "OK"})
        };
        wiremock::ResponseTemplate::new(200).set_body_json(verdict)
    };
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"version": version})),
            )
            // Read once for the tenant, whatever its rules.
            .expect(1)
            .mount(&server)
            .await;
        // The tenant holds no definition a marker could find (a rule with no
        // recorded id, or whose definition is lost, is looked up here).
        graylog_reads_all(&server).await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/events/definitions/paginated"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(graylog_page(&serde_json::json!([]))),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/search/validate"))
            .respond_with(verdict)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(
                wiremock::ResponseTemplate::new(201)
                    .set_body_json(serde_json::json!({"id": GRAYLOG_CREATED})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{GRAYLOG_BROKEN}")))
            .respond_with(
                wiremock::ResponseTemplate::new(500).set_body_json(
                    serde_json::json!({"type": "ApiError", "message": "storage down"}),
                ),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{GRAYLOG_LOST}")))
            .respond_with(
                wiremock::ResponseTemplate::new(404)
                    .set_body_json(serde_json::json!({"type": "ApiError", "message": "Not found"})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path_regex("^/api/events/definitions/[0-9a-f]{24}$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"id": GRAYLOG_KEPT})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("DELETE"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        // The read a delete makes first: Graylog no longer has `GRAYLOG_GONE`.
        wiremock::Mock::given(method("GET"))
            .and(path(format!("/api/events/definitions/{GRAYLOG_GONE}")))
            .respond_with(
                wiremock::ResponseTemplate::new(404).set_body_json(serde_json::json!({
                    "type": "ApiError",
                    "message": format!("Event definition <{GRAYLOG_GONE}> doesn't exist"),
                })),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path_regex("^/api/events/definitions/[0-9a-f]{24}$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"id": GRAYLOG_KEPT})),
            )
            .mount(&server)
            .await;
    });
    server
}

/// The token may read every event definition: Graylog's own `404` for an id
/// no definition has, which deploy reads before it lists the definitions.
async fn graylog_reads_all(server: &wiremock::MockServer) {
    use wiremock::matchers::{method, path};
    const UNKNOWN: &str = "000000000000000000000000";
    wiremock::Mock::given(method("GET"))
        .and(path(format!("/api/events/definitions/{UNKNOWN}")))
        .respond_with(
            wiremock::ResponseTemplate::new(404).set_body_json(serde_json::json!({
                "type": "ApiError",
                "message": format!("Event definition <{UNKNOWN}> doesn't exist"),
            })),
        )
        .mount(server)
        .await;
}

/// A whole listing of `definitions` in one page, as Graylog answers
/// `GET /api/events/definitions/paginated` (recorded from 6.3.5 and 7.2.2:
/// `crates/opentide-connectors/tests/fixtures/graylog/`).
fn graylog_page(definitions: &serde_json::Value) -> serde_json::Value {
    let total = definitions.as_array().map_or(0, Vec::len);
    serde_json::json!({
        "query": "",
        "pagination": {"total": total, "count": total, "page": 1, "per_page": 100},
        "total": total,
        "sort": "title",
        "order": "asc",
        "elements": definitions,
        "attributes": [],
        "defaults": {"sort": {"id": "title", "direction": "ASC"}},
    })
}

/// The listing of a tenant that holds no event definition: where a rule
/// with no recorded id is looked up by its marker.
async fn graylog_empty_listing(server: &wiremock::MockServer) {
    use wiremock::matchers::{method, path};
    graylog_reads_all(server).await;
    wiremock::Mock::given(method("GET"))
        .and(path("/api/events/definitions/paginated"))
        .respond_with(
            wiremock::ResponseTemplate::new(200)
                .set_body_json(graylog_page(&serde_json::json!([]))),
        )
        .mount(server)
        .await;
}

const GRAYLOG_CREATED: &str = "65f1c0de2a3b4c5d6e7f8091";
const GRAYLOG_LOST: &str = "65f1c0de2a3b4c5d6e7f0000";
const GRAYLOG_KEPT: &str = "65f1c0de2a3b4c5d6e7f1111";
const GRAYLOG_REMOVED: &str = "65f1c0de2a3b4c5d6e7f2222";
const GRAYLOG_BROKEN: &str = "65f1c0de2a3b4c5d6e7f5000";
const GRAYLOG_GONE: &str = "65f1c0de2a3b4c5d6e7f6000";

/// `opentide deploy --platform graylog` in `ws`, both strategies, every rule.
fn graylog_deploy(ws: &Path) -> (i32, String) {
    let (code, _, err) = cli(
        ws,
        &[
            "--verbose",
            "deploy",
            // The stand holds the writes only.
            "--no-verify",
            "--platform",
            "graylog",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[("GRAYLOG_TOKEN", "token".to_owned())],
    );
    (code, err)
}

/// The deployment state's shard of `uuid` in `ws`, empty when there is none.
fn shard_of(ws: &Path, uuid: &str) -> String {
    std::fs::read_to_string(ws.join(format!(".opentide/states/deployment/{uuid}.json")))
        .unwrap_or_default()
}

/// Graylog through the command line, on a version that does not revoke
/// tokens: the version is read and warned about once; a created definition's
/// id is recorded; a query Graylog warns about is updated with the warning;
/// a disabled definition the tenant lost is forgotten; a refused query fails
/// its rule alone; a removed one is deleted and forgotten.
#[test]
fn graylog_logs_records_and_forgets_as_it_deploys() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = graylog_stand(&rt, "7.1.0");
    let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri());
    let (created, warned, lost, refused, removed, broken) = (
        "00000000-0000-4000-8099-000000000121",
        "00000000-0000-4000-8099-000000000122",
        "00000000-0000-4000-8099-000000000123",
        "00000000-0000-4000-8099-000000000124",
        "00000000-0000-4000-8099-000000000125",
        "00000000-0000-4000-8099-000000000126",
    );
    let ws = stated(
        "graylog",
        &setup,
        &[
            (
                "b.yaml",
                warned,
                graylog_block("STAGING", "odd:1"),
                GRAYLOG_KEPT,
            ),
            (
                "c.yaml",
                lost,
                graylog_block("DISABLED", "EventID:1"),
                GRAYLOG_LOST,
            ),
            (
                "d.yaml",
                refused,
                graylog_block("STAGING", "refused"),
                GRAYLOG_KEPT,
            ),
            (
                "e.yaml",
                removed,
                graylog_block("REMOVED", "EventID:1"),
                GRAYLOG_REMOVED,
            ),
            (
                "f.yaml",
                broken,
                graylog_block("STAGING", "EventID:1"),
                GRAYLOG_BROKEN,
            ),
        ],
    );
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        rule(
            "Created rule",
            created,
            "Created.",
            &graylog_block("STAGING", "EventID:1"),
        ),
    )
    .unwrap();
    let (code, err) = graylog_deploy(ws.path());
    rt.block_on(server.verify());
    assert_eq!(code, 1, "{err}");
    // Once for the tenant, before any rule.
    assert_eq!(
        err.matches("Graylog version vulnerable").count(),
        1,
        "{err}"
    );
    let ordered = [
        "warning: Graylog version vulnerable",
        // The new id on the row, not in a warning (#3455).
        "✓ created   Created rule   id 65f1c0de2a3b4c5d6e7f8091 · ",
        "warning: Graylog unknown field",
        "✓ updated   Recorded rule",
        // Gone, and no definition carries its marker: nothing to disable,
        // and the id is forgotten (row 3b).
        "warning: External id missing",
        "· skipped   Recorded rule",
        "code: graylog_query_invalid · error: Graylog refuses the query, so nothing is saved: \
         QUERY_PARSING_ERROR: cannot parse",
        "✓ deleted   Recorded rule",
        "status_code: 500 · code: graylog_request_failed",
    ];
    let at: Vec<usize> = ordered
        .iter()
        .map(|line| {
            err.find(line)
                .unwrap_or_else(|| panic!("no {line} in {err}"))
        })
        .collect();
    assert!(at.windows(2).all(|pair| pair[0] < pair[1]), "{err}");
    assert!(
        shard_of(ws.path(), created).contains(GRAYLOG_CREATED),
        "{err}"
    );
    assert!(shard_of(ws.path(), warned).contains(GRAYLOG_KEPT));
    assert!(shard_of(ws.path(), lost).is_empty());
    assert!(shard_of(ws.path(), refused).contains(GRAYLOG_KEPT));
    assert!(shard_of(ws.path(), removed).is_empty());
}

/// A removed rule whose definition Graylog no longer has: the deploy reads
/// it, sends no `DELETE` (Graylog would answer `204` all the same), counts
/// nothing under `delete`, skips the row as already gone and forgets the id;
/// a removed rule Graylog holds is still deleted (#3849).
#[test]
fn graylog_a_removed_rule_graylog_no_longer_has_is_skipped() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = graylog_stand(&rt, "7.1.0");
    let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri());
    let (removed, gone) = (
        "00000000-0000-4000-8099-000000000125",
        "00000000-0000-4000-8099-000000000127",
    );
    let ws = stated(
        "graylog",
        &setup,
        &[
            (
                "e.yaml",
                removed,
                graylog_block("REMOVED", "EventID:1"),
                GRAYLOG_KEPT,
            ),
            (
                "g.yaml",
                gone,
                graylog_block("REMOVED", "EventID:1"),
                GRAYLOG_GONE,
            ),
        ],
    );
    let (code, err) = graylog_deploy(ws.path());
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{err}");
    assert_eq!(err.matches("✓ deleted").count(), 1, "{err}");
    assert_eq!(
        err.matches("already gone from the tenant").count(),
        1,
        "{err}"
    );
    assert!(shard_of(ws.path(), removed).is_empty());
    assert!(shard_of(ws.path(), gone).is_empty());
    let deletes = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.method.as_str() == "DELETE")
        .map(|request| request.url.path().to_owned())
        .collect::<Vec<_>>();
    assert_eq!(
        deletes,
        [format!("/api/events/definitions/{GRAYLOG_KEPT}")],
        "{err}"
    );
}

/// A deploy resolves the tenant's stream and notification aliases through
/// its `stream_ids` and `notification_ids`, as the dry run does, in every
/// request it builds from the rule: the query check, a create and an update
/// name the ids, never an empty list (which Graylog reads as every stream and
/// no notification). An alias the tenant does not define fails its rule
/// alone, before any request for it.
#[test]
fn graylog_deploy_resolves_the_tenants_stream_and_notification_aliases() {
    const STREAM: &str = "65f1c0de2a3b4c5d6e7f2222";
    const NOTIFICATION: &str = "65f1c0de2a3b4c5d6e7f3333";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = graylog_stand(&rt, "7.1.0");
    let setup = format!(
        "url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = [\"endpoint\"]\n\
         [tenants.setup.stream_ids]\nendpoint = \"{STREAM}\"\n\
         [tenants.setup.notification_ids]\npager = \"{NOTIFICATION}\"\n",
        server.uri()
    );
    let (created, recorded, unknown) = (
        "00000000-0000-4000-8099-000000000127",
        "00000000-0000-4000-8099-000000000128",
        "00000000-0000-4000-8099-000000000129",
    );
    let notify = |alias: &str| {
        format!(
            "{}    notifications:\n      - {alias}\n",
            graylog_block("STAGING", "EventID:1")
        )
    };
    let ws = stated(
        "graylog",
        &setup,
        &[("b.yaml", recorded, notify("pager"), GRAYLOG_KEPT)],
    );
    let rules = ws.path().join("objects/rules");
    std::fs::write(
        rules.join("a.yaml"),
        rule("Aliased rule", created, "Aliased.", &notify("pager")),
    )
    .unwrap();
    std::fs::write(
        rules.join("c.yaml"),
        rule("Unknown alias rule", unknown, "Unknown.", &notify("nobody")),
    )
    .unwrap();
    let (code, err) = graylog_deploy(ws.path());
    rt.block_on(server.verify());
    // The unknown alias fails its rule, and the run; the others deploy.
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("graylog_alias_unknown"), "{err}");
    assert!(err.contains("nobody"), "{err}");
    // The failure keeps the compiler's hint, as the dry run shows it.
    assert!(
        err.contains("add the alias to the tenant's stream_ids or notification_ids table"),
        "{err}"
    );
    let received = rt.block_on(server.received_requests()).unwrap();
    let bodies = |verb: wiremock::http::Method, prefix: &str| -> Vec<serde_json::Value> {
        received
            .iter()
            .filter(|request| request.method == verb && request.url.path().starts_with(prefix))
            .map(|request| serde_json::from_slice(&request.body).unwrap())
            .collect()
    };
    // Graylog 7 takes a created definition under `entity`; an update is bare.
    let created_bodies = bodies(wiremock::http::Method::POST, "/api/events/definitions");
    let updated = bodies(
        wiremock::http::Method::PUT,
        &format!("/api/events/definitions/{GRAYLOG_KEPT}"),
    );
    let checked = bodies(wiremock::http::Method::POST, "/api/search/validate");
    assert_eq!((created_bodies.len(), updated.len()), (1, 1), "{err}");
    // The query is checked for the two rules that resolve, never the third.
    assert_eq!(checked.len(), 2, "{err}");
    for definition in [&created_bodies[0]["entity"], &updated[0]] {
        assert_eq!(
            definition["config"]["streams"],
            serde_json::json!([STREAM]),
            "{definition}"
        );
        assert_eq!(
            definition["notifications"],
            serde_json::json!([{"notification_id": NOTIFICATION}]),
            "{definition}"
        );
    }
    for body in &checked {
        assert_eq!(body["streams"], serde_json::json!([STREAM]), "{body}");
    }
    assert!(shard_of(ws.path(), unknown).is_empty(), "{err}");
}

/// The `api_request` of each rule `deploy --dry-run --json` shows for
/// `platform` in `ws`, as compact JSON text (`Json` keeps the members'
/// order: the text is the bytes a deploy would send), with the tenant the
/// entry names.
fn dry_run_requests(ws: &Path, platform: &str) -> Vec<(String, Option<String>)> {
    let (code, stdout, stderr) = cli(
        ws,
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            platform,
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[],
    );
    assert_eq!(code, 0, "{stdout}\n{stderr}");
    let document = Json::parse(&stdout).unwrap();
    let result = document.get("result").unwrap_or(&document);
    result
        .get("payloads")
        .and_then(|payloads| payloads.get(platform))
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .map(|entry| {
            let request = entry
                .get("api_request")
                .unwrap_or_else(|| panic!("no api_request: {}", entry.to_compact()));
            (
                request.to_compact(),
                entry
                    .get("tenant")
                    .and_then(Json::as_str)
                    .map(str::to_owned),
            )
        })
        .collect()
}

/// The body a Sentinel deploy sends to each tenant is, byte for byte, the
/// `api_request` the dry run shows for that tenant (#1952: both compile
/// through `compiler::Sentinel`; #2081: the dry run compiles for the run's
/// tenants, not a placeholder): the exclusions that apply everywhere, the one
/// scoped to that tenant, their `let` statements, the non-ASCII text of the
/// query, and an exclusion scoped to a tenant the run does not reach, left
/// out of both; and the `[[modifiers]]` scoped to that tenant, which the dry
/// run ignored before. The dry run shows the first tenant's body and
/// names it, so each tenant of the run is put first in turn.
#[test]
fn a_sentinel_deploy_sends_the_body_its_dry_run_shows() {
    let block = format!(
        "{SENTINEL_STAGING}    exclusions:\n      - name: everywhere\n        owner: soc\n        raw: '| where Account != \"é😀\"'\n        \
         reason: Everywhere\n        let:\n          allowed: \"svc é\"\n      - name: elsewhere\n        owner: soc\n        raw: '| \
         where Computer != \"elsewhere\"'\n        reason: Another tenant\n        tenants: \
         [elsewhere]\n      - name: soc\n        owner: soc\n        raw: '| where Computer != \"soc-only é\"'\n        reason: The \
         SOC\n        tenants: [soc]\n      - name: lab\n        owner: soc\n        raw: '| where Computer != \"lab-only 😀\"'\n        \
         reason: The lab\n        tenants: [lab]\n"
    )
    .replace(
        "query: SecurityEvent\n",
        "query: SecurityEvent | where Account == 'é😀'\n",
    );
    let text = rule(
        "Ünïcode rule 😀",
        "00000000-0000-4000-8099-000000000201",
        "d.",
        &block,
    );
    for (first, second) in [("soc", "lab"), ("lab", "soc")] {
        let ws = workspace(
            "sentinel",
            first,
            SENTINEL_SETUP,
            &[("a.yaml", text.clone())],
        );
        let config = ws
            .path()
            .join(".opentide/configurations/platforms/sentinel.toml");
        let mut toml = std::fs::read_to_string(&config).unwrap();
        // A modifier scoped to `soc` alone: in `soc`'s body, not `lab`'s.
        toml.push_str(&format!(
            "\n[[tenants]]\nname = \"{second}\"\nstrategies = [\"PREVIEW\", \
             \"RELEASE\"]\n[tenants.setup]\n{SENTINEL_SETUP}\n[[modifiers]]\nname = \"soc \
             every two hours\"\n[modifiers.conditions]\ntenants = [\"soc\"]\n\
             [modifiers.set]\nscheduling.frequency = \"PT2H\"\n\
             scheduling.lookback = \"PT2H\"\n"
        ));
        std::fs::write(&config, toml).unwrap();
        let shown = dry_run_requests(ws.path(), "sentinel");
        let recording: &'static TenantRecording =
            Box::leak(Box::new(TenantRecording(Mutex::new(Vec::new()))));
        let mut registry = Registry::new();
        registry
            .register(Box::new(TenantRecorded("sentinel", recording)))
            .unwrap();
        let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
        let (sent, err) = deploy(ws.path(), "sentinel", &env, &registry, 0);
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None); 2], "{err}");
        let bodies = recording.0.lock().unwrap().clone();
        assert_eq!(bodies.len(), 2, "{err}");
        let body_of = |tenant: &str| -> String {
            let (_, body) = bodies.iter().find(|(name, _)| name == tenant).unwrap();
            String::from_utf8(body.clone()).unwrap()
        };
        let (body, other) = (body_of(first), body_of(second));
        let (own, foreign) = if first == "soc" {
            ("soc-only é", "lab-only 😀")
        } else {
            ("lab-only 😀", "soc-only é")
        };
        assert!(
            body.contains("é😀") && body.contains("let allowed") && body.contains(own),
            "{body}"
        );
        assert!(
            !body.contains("elsewhere") && !body.contains(foreign),
            "{body}"
        );
        assert!(other.contains(foreign) && !other.contains(own), "{other}");
        let soc = if first == "soc" { &body } else { &other };
        let lab = if first == "soc" { &other } else { &body };
        let every_two_hours = "\"queryFrequency\":\"PT02H00M00S\"";
        assert!(soc.contains(every_two_hours), "{soc}");
        assert!(!lab.contains(every_two_hours), "{lab}");
        assert_eq!(shown, vec![(body, Some(first.to_owned()))]);
    }
}

/// The create body a Graylog deploy sends is, byte for byte, the body of the
/// `api_request` the dry run shows for that tenant (#1952: both compile
/// through `compiler::Graylog`), on a server of the version a dry run
/// compiles for: the tenant's stream and notification ids, its tags, and the
/// non-ASCII text of the rule.
#[test]
fn a_graylog_deploy_sends_the_body_its_dry_run_shows() {
    const STREAM: &str = "65f1c0de2a3b4c5d6e7f2222";
    const NOTIFICATION: &str = "65f1c0de2a3b4c5d6e7f3333";
    let preview = opentide_compile::graylog::PREVIEW_VERSION;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = graylog_stand(&rt, &format!("{}.{}.{}", preview.0, preview.1, preview.2));
    let setup = format!(
        "url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = [\"endpoint\"]\ntags = \
         [\"tenant-tag\"]\n[tenants.setup.stream_ids]\nendpoint = \"{STREAM}\"\n\
         [tenants.setup.notification_ids]\npager = \"{NOTIFICATION}\"\n",
        server.uri()
    );
    let block = format!(
        "{}    notifications:\n      - pager\n",
        graylog_block("STAGING", "message:\"é😀\"")
    );
    let text = rule(
        "Ünïcode rule 😀",
        "00000000-0000-4000-8099-000000000202",
        "Dé😀.",
        &block,
    );
    let ws = workspace("graylog", "lab", &setup, &[("a.yaml", text)]);
    let shown = dry_run_requests(ws.path(), "graylog");
    let (code, err) = graylog_deploy(ws.path());
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{err}");
    let received = rt.block_on(server.received_requests()).unwrap();
    let created: Vec<&[u8]> = received
        .iter()
        .filter(|request| {
            request.method == wiremock::http::Method::POST
                && request.url.path() == "/api/events/definitions"
        })
        .map(|request| request.body.as_slice())
        .collect();
    assert_eq!(created.len(), 1, "{err}");
    let body = String::from_utf8(created[0].to_vec()).unwrap();
    for part in [STREAM, NOTIFICATION, "tenant-tag", "é😀"] {
        assert!(body.contains(part), "{part} not in {body}");
    }
    assert_eq!(shown.len(), 1);
    assert_eq!(shown[0].1.as_deref(), Some("lab"));
    let request = Json::parse(&shown[0].0).unwrap();
    assert_eq!(request.get("body").unwrap().to_compact(), body);
}

/// The bodies of the requests `server` received with `verb` on `path`, as
/// text.
fn bodies_on(
    rt: &tokio::runtime::Runtime,
    server: &wiremock::MockServer,
    verb: &wiremock::http::Method,
    path: &str,
) -> Vec<String> {
    rt.block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.method == *verb && request.url.path() == path)
        .map(|request| String::from_utf8(request.body.clone()).unwrap())
        .collect()
}

/// The create body an Exabeam deploy sends is, byte for byte, the body of
/// the `api_request` the dry run shows for that tenant (#1952: both compile
/// through `compiler::Exabeam`): the tenant's `test_mode`, and the non-ASCII
/// text of the rule.
#[test]
fn an_exabeam_deploy_sends_the_body_its_dry_run_shows() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = exabeam_stand(&server, &rt);
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"{"id": "016dbc1d-a727-43df-a143-9546dcc81a5a", "name": "Ünïcode rule 😀"}"#,
            ))
            .expect(1)
            .mount(&server)
            .await;
    });
    let block = EXABEAM_BLOCK.replace(
        "activity_type:\"process-create\"",
        "activity_type:\"process-create\" AND user:\"é😀\"",
    );
    let text = rule(
        "Ünïcode rule 😀",
        "00000000-0000-4000-8099-000000000203",
        "Dé😀.",
        &block,
    );
    let ws = workspace(
        "exabeam",
        "lab",
        &format!("{setup}test_mode = true\n"),
        &[("a.yaml", text)],
    );
    let shown = dry_run_requests(ws.path(), "exabeam");
    let (sent, err) = deploy(
        ws.path(),
        "exabeam",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    let created = bodies_on(
        &rt,
        &server,
        &wiremock::http::Method::POST,
        "/correlation-rules/v2/rules",
    );
    assert_eq!(created.len(), 1, "{err}");
    let body = &created[0];
    assert!(
        body.contains("é😀") && body.contains(r#""testMode":true"#),
        "{body}"
    );
    assert_eq!(shown.len(), 1);
    assert_eq!(shown[0].1.as_deref(), Some("lab"));
    let request = Json::parse(&shown[0].0).unwrap();
    assert_eq!(&request.get("body").unwrap().to_compact(), body);
}

/// The create body a Datadog deploy sends, and the validation that comes
/// before it, are, byte for byte, the body of the `api_request` the dry run
/// shows for that tenant (#1952: both compile through `compiler::Datadog`):
/// the handle the tenant gives the case's notification alias, its tags, and
/// the non-ASCII text of the rule.
#[test]
fn a_datadog_deploy_sends_the_body_its_dry_run_shows() {
    use wiremock::matchers::{method, path};
    const RULES: &str = "/api/v2/security_monitoring/rules";
    const VALIDATION: &str = "/api/v2/security_monitoring/rules/validation";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = datadog_stand(&server);
    rt.block_on(async {
        datadog_listing(&server, serde_json::json!([]), 1).await;
        wiremock::Mock::given(method("POST"))
            .and(path(VALIDATION))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path(RULES))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"{"id": "abc-def-ghi", "version": 1}"#),
            )
            .expect(1)
            .mount(&server)
            .await;
    });
    let block = DATADOG_BLOCK.replace("@evt.outcome:FAILURE", "@usr.name:\"é😀\"");
    let text = rule(
        "Ünïcode rule 😀",
        "00000000-0000-4000-8099-000000000204",
        "Dé😀.",
        &block,
    );
    let setup = setup.replace(
        "[tenants.setup.notifications]",
        "tags = [\"team:soc\"]\n[tenants.setup.notifications]",
    );
    let ws = workspace("datadog", "eu", &setup, &[("a.yaml", text)]);
    let shown = dry_run_requests(ws.path(), "datadog");
    let (sent, err) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    let created = bodies_on(&rt, &server, &wiremock::http::Method::POST, RULES);
    let validated = bodies_on(&rt, &server, &wiremock::http::Method::POST, VALIDATION);
    assert_eq!((created.len(), validated.len()), (1, 1), "{err}");
    let body = &created[0];
    for part in ["@slack-soc", "team:soc", "é😀"] {
        assert!(body.contains(part), "{part} not in {body}");
    }
    assert_eq!(&validated[0], body);
    assert_eq!(shown.len(), 1);
    assert_eq!(shown[0].1.as_deref(), Some("eu"));
    let request = Json::parse(&shown[0].0).unwrap();
    assert_eq!(&request.get("body").unwrap().to_compact(), body);
}

/// `lab`'s `[[modifiers]]` for [`a_sysdig_deploy_sends_the_body_its_dry_run_shows`]:
/// one on each of `macros`, `lists` and `exceptions`, in non-ASCII text.
const SYSDIG_MODIFIERS: &str = "[[modifiers]]\nname = \"lab\"\n[modifiers.conditions]\ntenants = \
     [\"lab\"]\n[modifiers.set]\nmacros = [{ name = \"m\", condition = \
     \"proc.exe = \\\"/ü/😀\\\"\" }]\nlists = [{ name = \"l\", items = [\"é😀\", \"ünï\"] }]\n\
     exceptions = [{ name = \"e\", fields = \"proc.name\", values = [\"ß😀\"] }]\n";

/// The body carries the values [`SYSDIG_MODIFIERS`] set, not the file's.
fn assert_sysdig_modifiers_applied(body: &str) {
    for part in [
        "proc.exe = \\\"/ü/😀\\\"",
        "proc.pname in ( é😀, ünï )",
        "\"values\":[\"ß😀\"]",
    ] {
        assert!(body.contains(part), "{part} not in {body}");
    }
    for part in ["base", "bash", "\"sh\""] {
        assert!(!body.contains(part), "{part} in {body}");
    }
}

/// The preflight's name check on a stand-in Sysdig tenant (#3451): no rule
/// holds any name.
async fn mount_name_free(server: &wiremock::MockServer) {
    use wiremock::matchers::{method, path};
    wiremock::Mock::given(method("GET"))
        .and(path("/api/secure/rules/groups"))
        .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
        .mount(server)
        .await;
}

/// Policy 7 of `a_sysdig_deploy_sends_the_body_its_dry_run_shows`, read by id
/// before its one write and after (#3450): it holds what the write sent.
async fn mount_policy_seven(server: &wiremock::MockServer) {
    serve_policy_seven(server, Some(1)).await;
}

/// Policy 7, of type `falco`, the tenant setups' policy: listed, read by
/// id and written, the write held, `expected` times when given.
async fn serve_policy_seven(server: &wiremock::MockServer, expected: Option<u64>) {
    use wiremock::matchers::{method, path};
    let policy = std::sync::Arc::new(std::sync::Mutex::new(serde_json::json!(
        {"id": 7, "name": "Blöck 😀", "type": "falco", "version": 1, "ruleNames": []}
    )));
    let listed = std::sync::Arc::clone(&policy);
    wiremock::Mock::given(method("GET"))
        .and(path("/api/v2/policies"))
        .respond_with(move |_: &wiremock::Request| {
            let held = listed.lock().unwrap().clone();
            wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!([held]))
        })
        .mount(server)
        .await;
    let read = std::sync::Arc::clone(&policy);
    wiremock::Mock::given(method("GET"))
        .and(path("/api/v2/policies/7"))
        .respond_with(move |_: &wiremock::Request| {
            wiremock::ResponseTemplate::new(200).set_body_json(read.lock().unwrap().clone())
        })
        .mount(server)
        .await;
    let write = wiremock::Mock::given(method("PUT"))
        .and(path("/api/v2/policies/7"))
        .respond_with(move |request: &wiremock::Request| {
            let sent: serde_json::Value = request.body_json().unwrap();
            *policy.lock().unwrap() = sent.clone();
            wiremock::ResponseTemplate::new(200).set_body_json(sent)
        });
    match expected {
        Some(times) => write.expect(times).mount(server).await,
        None => write.mount(server).await,
    }
}

/// The rule body a Sysdig deploy sends is, byte for byte, the `api_request`
/// the dry run shows for that tenant (#1952: both compile through
/// `compiler::Sysdig`), and the policy the rule is added to is the one the
/// dry run shows beside it. The dry run compiles for the run's first tenant,
/// so the body carries the tenant's tags; it used to compile for no tenant
/// and leave them out. The rule's non-ASCII text goes through as written, and
/// so does the tenant's `[[modifiers]]` on `macros`, `lists` and `exceptions`
/// (#2196), which the compile reads from the rule's node.
#[test]
fn a_sysdig_deploy_sends_the_body_its_dry_run_shows() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43}"#))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"[{"id": 7, "name": "Blöck 😀", "type": "falco", "ruleNames": []}, {"id": 8, "name": "managed", "type": "falco"}]"#,
            ))
            .mount(&server)
            .await;
        mount_name_free(&server).await;
        mount_policy_seven(&server).await;
    });
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and proc.name = \"é😀\" and m and proc.pname in (l)\n    \
                 tags: [container]\n    policies: [7]  # Blöck 😀\n    macros:\n      - name: m\n        \
                 condition: proc.exe = base\n    lists:\n      - name: l\n        items: [bash]\n    \
                 exceptions:\n      - name: e\n        fields: proc.name\n        values: [sh]\n";
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 8, name = \"managed\" }}]\n\
             tags = [\"team:é😀\"]\n\n{SYSDIG_MODIFIERS}",
            server.uri()
        ),
        &[(
            "a.yaml",
            rule(
                "Ünïcode rule 😀",
                "00000000-0000-4000-8099-000000000205",
                "Dé😀.",
                block,
            ),
        )],
    );
    let (code, stdout, stderr) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
        ],
        &[],
    );
    assert_eq!(code, 0, "{stdout}\n{stderr}");
    let document = Json::parse(&stdout).unwrap();
    let entry = document
        .get("result")
        .unwrap_or(&document)
        .get("payloads")
        .and_then(|payloads| payloads.get("sysdig"))
        .and_then(Json::as_array)
        .and_then(|entries| entries.first())
        .unwrap()
        .clone();
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    let created = bodies_on(
        &rt,
        &server,
        &wiremock::http::Method::POST,
        "/api/secure/rules",
    );
    assert_eq!(created.len(), 1, "{err}");
    let body = &created[0];
    assert!(body.contains("team:é😀") && body.contains("é😀"), "{body}");
    assert_sysdig_modifiers_applied(body);
    assert_eq!(&entry.get("api_request").unwrap().to_compact(), body);
    assert_eq!(entry.get("tenant").and_then(Json::as_str), Some("lab"));
    assert_eq!(
        entry.get("policies").map(Json::to_compact).as_deref(),
        Some("[7]")
    );
}

/// The API root of the Google SecOps instance the stand serves.
const SECOPS_INSTANCE: &str = "/v1/projects/p/locations/eu/instances/i";

/// Mounts on `server` what a Google SecOps create reaches: the token, one
/// `verify`, one create on `rules` that answers `rule_id`, and one
/// `deployment` update.
fn mount_secops_create(
    rt: &tokio::runtime::Runtime,
    server: &wiremock::MockServer,
    verify: &str,
    rules: &str,
    deployment: &str,
    rule_id: &str,
) {
    use wiremock::matchers::{method, path, path_regex};
    rt.block_on(async {
        let ok = |body: serde_json::Value| wiremock::ResponseTemplate::new(200).set_body_json(body);
        wiremock::Mock::given(method("POST"))
            .and(path("/token"))
            .respond_with(ok(
                serde_json::json!({"access_token": "t", "expires_in": 3600}),
            ))
            .mount(server)
            .await;
        // A rule with no recorded id is looked up by its marker first
        // (#4228): the instance holds no rule.
        wiremock::Mock::given(method("GET"))
            .and(path(rules))
            .respond_with(ok(serde_json::json!({})))
            .expect(1)
            .mount(server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path(verify))
            .respond_with(ok(serde_json::json!({
                "success": true,
                "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]
            })))
            .expect(1)
            .mount(server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path(rules))
            .respond_with(ok(
                serde_json::json!({"name": format!("{}/rules/{rule_id}", &SECOPS_INSTANCE[4..])}),
            ))
            .expect(1)
            .mount(server)
            .await;
        wiremock::Mock::given(method("PATCH"))
            .and(path_regex(format!("^{deployment}$")))
            .respond_with(ok(serde_json::json!({})))
            .expect(1)
            .mount(server)
            .await;
    });
}

/// A Google SecOps instance at *server* whose listing holds the rule *held*,
/// marked with *staged*, and a rule without a marker; it creates *new*.
/// Each call but the token's is kept in *calls* as `METHOD path`.
fn mount_secops_adopting(
    rt: &tokio::runtime::Runtime,
    server: &wiremock::MockServer,
    calls: &Arc<Mutex<Vec<String>>>,
    staged: &'static str,
    held_id: &'static str,
    new_id: &'static str,
) {
    use wiremock::{Request, ResponseTemplate};
    let seen = Arc::clone(calls);
    let name = |id: &str| format!("{}/rules/{id}", &SECOPS_INSTANCE[4..]);
    let marked = |uuid: &str| {
        format!(
            "rule staged {{\n  meta:\n    opentide_uuid = \"{uuid}\"\n  condition:\n    $e\n}}\n"
        )
    };
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(move |request: &Request| {
                let call = format!("{} {}", request.method, request.url.path());
                let rules = format!("{SECOPS_INSTANCE}/rules");
                let held = format!("{rules}/{held_id}");
                let path = request.url.path();
                let body = match (request.method.as_str(), path) {
                    ("POST", "/token") => {
                        serde_json::json!({"access_token": "t", "expires_in": 3600})
                    }
                    ("GET", p) if p == rules => serde_json::json!({"rules": [
                        {"name": name(held_id), "text": marked(staged)},
                        {"name": name("ru_00000000-0000-4000-8096-0000000000a3"),
                         "text": "rule hand_made {\n  condition:\n    $e\n}\n"},
                    ]}),
                    ("GET", p) if p == held => {
                        serde_json::json!({"name": name(held_id), "text": marked(staged), "etag": "e"})
                    }
                    ("GET", p) if p.ends_with("/deployment") => serde_json::json!({}),
                    ("POST", p) if p.ends_with(":verifyRuleText") => serde_json::json!({
                        "success": true,
                        "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]
                    }),
                    ("POST", p) if p == rules => serde_json::json!({"name": name(new_id)}),
                    ("PATCH", _) => serde_json::json!({}),
                    _ => panic!("unexpected {call}"),
                };
                if path != "/token" {
                    seen.lock().unwrap().push(call);
                }
                ResponseTemplate::new(200).set_body_json(body)
            })
            .mount(server),
    );
}

/// A PREVIEW run in a pull request's CI keeps no state, so a rule with no
/// recorded id is looked up by its marker (`opentide_uuid` in its `meta:`)
/// instead of refused as `deployment_state_unpersisted` (#4228): the rule a
/// former run staged is adopted (updated by its id, `adopted: true`), another
/// created.
#[test]
fn a_pull_request_preview_adopts_google_secops_rules_by_marker() {
    const STAGED: &str = "00000000-0000-4000-8096-000000000001";
    const FRESH: &str = "00000000-0000-4000-8096-000000000002";
    const HELD: &str = "ru_00000000-0000-4000-8096-0000000000a1";
    const NEW: &str = "ru_00000000-0000-4000-8096-0000000000a2";
    let calls: Arc<Mutex<Vec<String>>> = Arc::default();
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    mount_secops_adopting(&rt, &server, &calls, STAGED, HELD, NEW);
    let fixture = std::fs::read_to_string(
        repo().join("tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml"),
    )
    .unwrap();
    let fixture_uuid = "00000000-0000-4000-8003-000000000061";
    let uri = server.uri();
    let setup = format!(
        "ssl = false\nproject = \"p\"\nlocation = \"eu\"\ninstance = \"i\"\nendpoint = \"{uri}\"\n"
    );
    let ws = workspace(
        "google_secops",
        "lab",
        &setup,
        &[
            ("a.yaml", fixture.replace(fixture_uuid, STAGED)),
            ("b.yaml", fixture.replace(fixture_uuid, FRESH)),
        ],
    );
    let adc = ws.path().join("adc.json");
    std::fs::write(
        &adc,
        format!(
            r#"{{"type": "authorized_user", "client_id": "c", "client_secret": "s",
                "refresh_token": "r", "token_uri": "{uri}/token"}}"#
        ),
    )
    .unwrap();
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
        (
            "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
            adc.display().to_string(),
        ),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("google_secops".into()),
        ..Args::default()
    };
    let registry = opentide_connectors::builtin_with(
        &opentide_connectors::Environment::from_pairs(env.iter()),
    );
    let (sent, text) = deploy_with(ws.path(), &args, &env, &registry, 0);
    assert_eq!(
        rows(&sent),
        vec![("deployed".to_owned(), None); 2],
        "{text}"
    );
    assert!(!text.contains("deployment_state_unpersisted"), "{text}");
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let adopted: Vec<Option<&Json>> = results.iter().map(|row| row.get("adopted")).collect();
    assert_eq!(adopted, [Some(&Json::Bool(true)), None], "{results:?}");
    let calls = calls.lock().unwrap().clone();
    let rules = format!("{SECOPS_INSTANCE}/rules");
    // One listing for the tenant, first; the staged rule is read and written
    // by its id, the other created; nothing else is created.
    assert_eq!(calls[0], format!("GET {rules}"), "{calls:?}");
    assert_eq!(
        calls
            .iter()
            .filter(|call| **call == format!("GET {rules}"))
            .count(),
        1,
        "{calls:?}"
    );
    assert!(calls.contains(&format!("GET {rules}/{HELD}")), "{calls:?}");
    assert_eq!(
        calls
            .iter()
            .filter(|call| **call == format!("POST {rules}"))
            .count(),
        1,
        "{calls:?}"
    );
}

/// What a Google SecOps deploy sends is, byte for byte, what the dry run
/// shows (#1952: both compile through `compiler::GoogleSecops`): the
/// `rules.create` body is the shown `text` (the tenant names no scope), the
/// text verified is that text, and the deployment the new rule gets is the
/// shown `run_state` (its body, and its mask as `updateMask`). The rule's
/// non-ASCII text goes through as written.
#[test]
fn a_google_secops_deploy_sends_the_body_its_dry_run_shows() {
    const RULE_ID: &str = "ru_0a1b2c3d-4e5f-4a6b-8c7d-9e0f1a2b3c4d";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let uri = server.uri();
    let rules = format!("{SECOPS_INSTANCE}/rules");
    let verify = format!("{SECOPS_INSTANCE}:verifyRuleText");
    let deployment = format!("{SECOPS_INSTANCE}/rules/{RULE_ID}/deployment");
    mount_secops_create(&rt, &server, &verify, &rules, &deployment, RULE_ID);
    let text = std::fs::read_to_string(
        repo().join("tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml"),
    )
    .unwrap()
    .replace("Microsoft Sysmon", "Sysmon é😀")
    .replace("// Office parent", "// Parent Office (Wörd 😀)");
    let setup = format!(
        "ssl = false\nproject = \"p\"\nlocation = \"eu\"\ninstance = \"i\"\nendpoint = \"{uri}\"\n"
    );
    let ws = workspace("google_secops", "lab", &setup, &[("a.yaml", text)]);
    let adc = ws.path().join("adc.json");
    std::fs::write(
        &adc,
        format!(
            r#"{{"type": "authorized_user", "client_id": "c", "client_secret": "s",
                "refresh_token": "r", "token_uri": "{uri}/token"}}"#
        ),
    )
    .unwrap();
    let env = Env::from_pairs([(
        "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
        adc.display().to_string(),
    )]);
    let shown = dry_run_requests(ws.path(), "google_secops");
    let (sent, err) = deploy(
        ws.path(),
        "google_secops",
        &env,
        &opentide_connectors::builtin_with(&opentide_connectors::Environment::from_pairs(
            env.iter(),
        )),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(shown.len(), 1);
    let payload = Json::parse(&shown[0].0).unwrap();
    let shown_text = payload.get("text").unwrap().to_compact();
    assert!(
        shown_text.contains("é😀") && shown_text.contains("Wörd 😀"),
        "{shown_text}"
    );
    let created = bodies_on(&rt, &server, &wiremock::http::Method::POST, &rules);
    assert_eq!(created, [format!("{{\"text\":{shown_text}}}")], "{err}");
    let verified = bodies_on(&rt, &server, &wiremock::http::Method::POST, &verify);
    assert_eq!(verified, [format!("{{\"ruleText\":{shown_text}}}")]);
    let run_state = payload.get("run_state").unwrap();
    let deployed = rt.block_on(server.received_requests()).unwrap();
    let patch = deployed
        .iter()
        .find(|request| request.url.path() == deployment)
        .unwrap();
    assert_eq!(
        String::from_utf8(patch.body.clone()).unwrap(),
        run_state.get("body").unwrap().to_compact()
    );
    let mask = patch
        .url
        .query_pairs()
        .find(|(key, _)| key == "updateMask")
        .map(|(_, value)| value.into_owned());
    assert_eq!(
        mask.as_deref(),
        run_state.get("mask").and_then(Json::as_str)
    );
}

/// The `createCustomRule` request a Bitdefender deploy sends is, byte for
/// byte and but for its per-request `id`, the `api_request` the dry run
/// shows for that tenant (#1952: both compile through
/// `compiler::Bitdefender`): the tenant's tags and `companyId`, and the
/// non-ASCII text of the rule.
#[test]
fn a_bitdefender_deploy_sends_the_body_its_dry_run_shows() {
    use wiremock::matchers::{method, path};
    const RPC: &str = "/api/v1.0/jsonrpc/incidents";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path(RPC))
            .and(wiremock::matchers::body_partial_json(
                serde_json::json!({"method": "createCustomRule"}),
            ))
            .respond_with(|request: &wiremock::Request| {
                let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
                    "jsonrpc": "2.0", "id": body["id"], "result": "aaaaaaaaaaaaaaaaaaaaaaaa"
                }))
            })
            .expect(1)
            .mount(&server),
    );
    // The lookup by marker before the create: no rule carries it.
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path(RPC))
            .and(wiremock::matchers::body_partial_json(
                serde_json::json!({"method": "getCustomRulesList"}),
            ))
            .respond_with(|request: &wiremock::Request| {
                let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
                    "jsonrpc": "2.0", "id": body["id"], "result": {"items": [], "pagesCount": 1}
                }))
            })
            .expect(1)
            .mount(&server),
    );
    let block = bitdefender_block(false).replace("evil.exe", "é😀.exe");
    let setup = format!(
        "ssl = false\nurl = \"{}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\ncompany_id = \
         \"c0ffee\"\ntags = [\"équipe 😀\"]\n",
        server.uri()
    );
    let ws = workspace(
        "bitdefender",
        "lab",
        &setup,
        &[(
            "a.yaml",
            rule(
                "Ünïcode rule 😀",
                "00000000-0000-4000-8099-000000000206",
                "Dé😀.",
                &block,
            ),
        )],
    );
    let shown = dry_run_requests(ws.path(), "bitdefender");
    let env = Env::from_pairs([("GRAVITYZONE_API_KEY".to_owned(), "key".to_owned())]);
    let (sent, err) = deploy(
        ws.path(),
        "bitdefender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    let posted: Vec<String> = bodies_on(&rt, &server, &wiremock::http::Method::POST, RPC)
        .into_iter()
        .filter(|body| body.contains("\"createCustomRule\""))
        .collect();
    assert_eq!(posted.len(), 1, "{err}");
    let Json::Object(mut members) = Json::parse(&posted[0]).unwrap() else {
        panic!("not an object: {}", posted[0]);
    };
    assert!(members.shift_remove("id").is_some(), "{}", posted[0]);
    let body = Json::Object(members).to_compact();
    for part in ["c0ffee", "équipe 😀", "é😀.exe", "Ünïcode rule 😀"] {
        assert!(body.contains(part), "{part} not in {body}");
    }
    assert_eq!(shown.len(), 1);
    assert_eq!(shown[0].1.as_deref(), Some("lab"));
    assert_eq!(shown[0].0, body);
}

/// The Kibana rule an Elastic deploy creates is, byte for byte, the
/// `payload` of the `api_request` the dry run shows for that tenant (#1952:
/// both compile through `compiler::Elastic`): the tenant's `tags` and
/// `index`, the `[[modifiers]]` scoped to it, and the non-ASCII text of the
/// rule. The `block` beside it is the rule's block with the modifier.
#[test]
fn an_elastic_deploy_sends_the_body_its_dry_run_shows() {
    use wiremock::matchers::{method, path, path_regex};
    const RULES: &str = "/api/detection_engine/rules";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["soc-1"], "fields": {}})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path(RULES))
            .respond_with(wiremock::ResponseTemplate::new(404))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path(RULES))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .expect(1)
            .mount(&server)
            .await;
    });
    // No index of its own: the tenant's applies.
    let block = "  elastic:\n    status: STAGING\n    type: query\n    language: kuery\n    \
                 query: 'user.name: \"é😀\"'\n    scheduling:\n      interval: 5m\n";
    let text = rule(
        "Ünïcode rule 😀",
        "00000000-0000-4000-8099-000000000204",
        "Dé😀.",
        block,
    );
    let setup = format!(
        "url = \"{0}\"\nelasticsearch_url = \"{0}\"\napi_key = \"$ELASTIC_API_KEY\"\ntags = \
         [\"équipe 😀\"]\nindex = [\"soc-*\"]\n\n[[modifiers]]\nname = \"lab hourly\"\n\
         [modifiers.conditions]\ntenants = [\"lab\"]\n[modifiers.set]\n\
         scheduling.interval = \"1h\"\n",
        server.uri()
    );
    let ws = workspace("elastic", "lab", &setup, &[("a.yaml", text)]);
    let shown = dry_run_requests(ws.path(), "elastic");
    let (code, err) = elastic_deploy(ws.path());
    rt.block_on(server.verify());
    assert_eq!(code, 0, "{err}");
    let created = bodies_on(&rt, &server, &wiremock::http::Method::POST, RULES);
    assert_eq!(created.len(), 1, "{err}");
    let body = &created[0];
    for part in [
        "é😀",
        "Ünïcode rule 😀",
        "\"équipe 😀\"",
        "\"index\":[\"soc-*\"]",
        "\"interval\":\"1h\"",
    ] {
        assert!(body.contains(part), "{part} not in {body}");
    }
    assert_eq!(shown.len(), 1);
    assert_eq!(shown[0].1.as_deref(), Some("lab"));
    let request = Json::parse(&shown[0].0).unwrap();
    assert_eq!(&request.get("payload").unwrap().to_compact(), body);
    let shown_block = request.get("block").unwrap().to_compact();
    assert!(shown_block.contains("\"interval\":\"1h\""), "{shown_block}");
}

/// A definition the tenant lost while git ignores deployment state is not
/// created again: the warning, then the state's refusal; and a tenant that
/// refuses the token on a rule stops there.
#[test]
fn graylog_does_not_create_again_a_lost_definition_and_stops_on_a_refused_token() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = graylog_stand(&rt, "7.2.1");
    let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri());
    let lost = "00000000-0000-4000-8099-000000000131";
    let ws = stated(
        "graylog",
        &setup,
        &[(
            "a.yaml",
            lost,
            graylog_block("STAGING", "EventID:1"),
            GRAYLOG_LOST,
        )],
    );
    std::fs::write(ws.path().join(".gitignore"), ".opentide/states/\n").unwrap();
    let (code, err) = graylog_deploy(ws.path());
    rt.block_on(server.verify());
    assert_eq!(code, 1, "{err}");
    // The state's refusal, and nothing created, so nothing says it was.
    assert!(
        err.contains("✗ failed    Recorded rule  git ignores"),
        "{err}"
    );
    assert!(!err.contains("Graylog definition recreated"), "{err}");
    // Logged as the request it stopped.
    assert!(
        err.contains("code: graylog_request_failed · error: git ignores"),
        "{err}"
    );
    assert!(!err.contains("External id recorded"), "{err}");
    assert!(!err.contains("Graylog version vulnerable"), "{err}");
    assert!(shard_of(ws.path(), lost).contains(GRAYLOG_LOST));

    let refusing = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"version": "7.2.1"})),
            )
            .expect(1)
            .mount(&refusing)
            .await;
        graylog_empty_listing(&refusing).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/search/validate"))
            .respond_with(wiremock::ResponseTemplate::new(401))
            .expect(1)
            .mount(&refusing)
            .await;
    });
    let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", refusing.uri());
    let block = graylog_block("STAGING", "EventID:1");
    let ws = workspace(
        "graylog",
        "lab",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000132",
                    "A.",
                    &block,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-000000000133",
                    "B.",
                    &block,
                ),
            ),
        ],
    );
    let (code, err) = graylog_deploy(ws.path());
    rt.block_on(refusing.verify());
    assert_eq!(code, 1, "{err}");
    // The token is refused on the tenant's first request: no rule was sent,
    // each is not attempted (#1701).
    assert!(
        err.contains("code: graylog_tenant_unauthenticated"),
        "{err}"
    );
    assert!(!err.contains("✗ failed"), "{err}");
    assert!(
        err.contains("· skipped   First rule") && err.contains("not attempted: tenant lab failed"),
        "{err}"
    );
}

/// A tenant whose version read fails stops there, with each rule `not
/// attempted`, and the log names the failure by the code and the reason the
/// read has always had (#1954): a refused token (401), a user without the permission
/// (403), a version below 6.3, any other refusal (500) and a tenant
/// that does not answer.
#[test]
fn a_graylog_version_read_that_fails_stops_the_tenant_with_its_own_code() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let cases: [(wiremock::ResponseTemplate, &str, &str); 4] = [
        (
            wiremock::ResponseTemplate::new(401),
            "graylog_tenant_unauthenticated",
            "graylog_tenant_unauthorized: tenant lab refused the access token: HTTP 401",
        ),
        (
            wiremock::ResponseTemplate::new(403)
                .set_body_json(serde_json::json!({"type": "ApiError", "message": "no"})),
            "graylog_forbidden",
            "GET /api/ was refused (HTTP 403)",
        ),
        (
            wiremock::ResponseTemplate::new(200)
                .set_body_json(serde_json::json!({"version": "6.2.9"})),
            "graylog_version_unsupported",
            "graylog_version_unsupported: tenant lab runs Graylog \"6.2.9\"",
        ),
        (
            wiremock::ResponseTemplate::new(500)
                .set_body_json(serde_json::json!({"type": "ApiError", "message": "down"})),
            "graylog_request_failed",
            "GET /api/",
        ),
    ];
    for (answer, code_logged, reason) in cases {
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(
            wiremock::Mock::given(method("GET"))
                .and(path("/api/"))
                .respond_with(answer)
                .expect(1)
                .mount(&server),
        );
        let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri());
        let ws = workspace(
            "graylog",
            "lab",
            &setup,
            &[(
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000141",
                    "A.",
                    &graylog_block("STAGING", "EventID:1"),
                ),
            )],
        );
        let (code, err) = graylog_deploy(ws.path());
        // Nothing but the version was asked of the tenant.
        rt.block_on(server.verify());
        assert_eq!(code, 1, "{code_logged}: {err}");
        assert!(
            err.contains(&format!("code: {code_logged}")),
            "{code_logged}: {err}"
        );
        assert!(err.contains(reason), "{code_logged}: {err}");
        assert!(!err.contains("✗ failed"), "{code_logged}: {err}");
        assert!(
            err.contains("· skipped   First rule")
                && err.contains("not attempted: tenant lab failed"),
            "{code_logged}: {err}"
        );
    }
    // A tenant that does not answer: port 1, which nothing listens on and no
    // server of a test running at the same time can take (below every
    // ephemeral range), as a port bound and released can be (#3749).
    let port = 1;
    let setup = format!("url = \"http://127.0.0.1:{port}\"\ntoken = \"$GRAYLOG_TOKEN\"\n");
    let ws = workspace(
        "graylog",
        "lab",
        &setup,
        &[(
            "a.yaml",
            rule(
                "First rule",
                "00000000-0000-4000-8099-000000000142",
                "A.",
                &graylog_block("STAGING", "EventID:1"),
            ),
        )],
    );
    let (code, err) = graylog_deploy(ws.path());
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("code: graylog_tenant_unreachable"), "{err}");
    assert!(!err.contains("✗ failed"), "{err}");
    assert!(
        err.contains("· skipped   First rule") && err.contains("not attempted: tenant lab failed"),
        "{err}"
    );
}

/// An Elastic rule block of `status`, on `logs-*`, with `extra` lines.
fn elastic_block(status: &str, extra: &str) -> String {
    format!(
        "  elastic:\n    status: {status}\n    type: query\n    language: kuery\n    query: \
         'process.name: \"cmd.exe\"'\n    index: [\"logs-*\"]\n    scheduling:\n      interval: \
         5m\n{extra}"
    )
}

/// `opentide deploy --platform elastic` in `ws`, both strategies, every rule.
fn elastic_deploy(ws: &Path) -> (i32, String) {
    let (code, _, err) = cli(
        ws,
        &[
            "--verbose",
            "deploy",
            "--platform",
            "elastic",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[("ELASTIC_API_KEY", "key".to_owned())],
    );
    (code, err)
}

/// A workspace of one Elastic tenant, `lab`, on `server` (Kibana and
/// Elasticsearch both), with `rules` (file, name, uuid, block).
fn elastic_workspace(server: &str, rules: &[(&str, &str, &str, String)]) -> tempfile::TempDir {
    let setup = format!(
        "url = \"{server}\"\nelasticsearch_url = \"{server}\"\napi_key = \"$ELASTIC_API_KEY\"\n"
    );
    let files: Vec<(&str, String)> = rules
        .iter()
        .map(|(file, name, uuid, block)| (*file, rule(name, uuid, "A rule.", block)))
        .collect();
    workspace("elastic", "lab", &setup, &files)
}

/// The stand-in Kibana and Elasticsearch of the Elastic deploy test: the
/// mappings lack every field; Kibana has `present` and the prebuilt
/// `prebuilt`, deletes `removed`, refuses to create `broken` (500) and
/// creates any other rule.
fn mount_elastic(
    rt: &tokio::runtime::Runtime,
    server: &wiremock::MockServer,
    [present, prebuilt, removed, broken]: [&str; 4],
) {
    use wiremock::matchers::{method, path, path_regex, query_param};
    rt.block_on(async {
        // The timestamp override is not in the mappings yet: a warning.
        wiremock::Mock::given(method("GET"))
            .and(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
            )
            .mount(server)
            .await;
        let rules = "/api/detection_engine/rules";
        for (uuid, answer) in [
            (
                present,
                serde_json::json!({"rule_id": present, "type": "query"}),
            ),
            (
                prebuilt,
                serde_json::json!({"rule_id": prebuilt, "type": "query", "immutable": true}),
            ),
        ] {
            wiremock::Mock::given(method("GET"))
                .and(path(rules))
                .and(query_param("rule_id", uuid))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(answer))
                .mount(server)
                .await;
        }
        wiremock::Mock::given(method("GET"))
            .and(path(rules))
            .respond_with(wiremock::ResponseTemplate::new(404))
            .mount(server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path(rules))
            .and(wiremock::matchers::body_partial_json(
                serde_json::json!({"rule_id": broken}),
            ))
            .respond_with(
                wiremock::ResponseTemplate::new(500)
                    .set_body_json(serde_json::json!({"message": "storage down"})),
            )
            .mount(server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path(rules))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .mount(server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path(rules))
            .and(query_param("rule_id", present))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .expect(1)
            .mount(server)
            .await;
        wiremock::Mock::given(method("DELETE"))
            .and(path(rules))
            .and(query_param("rule_id", removed))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .expect(1)
            .mount(server)
            .await;
    });
}

/// Elastic through the command line: a rule the checks warn about is
/// created, one Kibana has is updated, a prebuilt one is refused, a removed
/// one deleted, and a create Kibana refuses fails alone with its status.
#[test]
fn elastic_creates_updates_refuses_and_deletes_as_it_deploys() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (fresh, present, prebuilt, removed, broken) = (
        "00000000-0000-4000-8099-000000000141",
        "00000000-0000-4000-8099-000000000142",
        "00000000-0000-4000-8099-000000000143",
        "00000000-0000-4000-8099-000000000144",
        "00000000-0000-4000-8099-000000000145",
    );
    mount_elastic(&rt, &server, [present, prebuilt, removed, broken]);
    let overridden = "    overrides:\n      timestamp: event.ingested\n";
    let ws = elastic_workspace(
        &server.uri(),
        &[
            (
                "a.yaml",
                "Fresh rule",
                fresh,
                elastic_block("STAGING", overridden),
            ),
            (
                "b.yaml",
                "Present rule",
                present,
                elastic_block("STAGING", ""),
            ),
            (
                "c.yaml",
                "Prebuilt rule",
                prebuilt,
                elastic_block("STAGING", ""),
            ),
            (
                "d.yaml",
                "Removed rule",
                removed,
                elastic_block("REMOVED", ""),
            ),
            (
                "e.yaml",
                "Broken rule",
                broken,
                elastic_block("STAGING", overridden),
            ),
        ],
    );
    let (code, err) = elastic_deploy(ws.path());
    rt.block_on(server.verify());
    assert_eq!(code, 1, "{err}");
    let ordered = [
        "Timestamp field 'event.ingested' not found in mappings yet",
        // Kibana said which: a create, an update (#1662, E10).
        "✓ created   Fresh rule",
        "✓ updated   Present rule",
        "refusing to modify prebuilt rule",
        "✓ deleted   Removed rule",
        // The checks' warning, then Kibana's refusal.
        "rule_id: 00000000-0000-4000-8099-000000000145 · rule: Broken rule · warning: Timestamp \
         field",
        "status_code: 500",
        "HTTP 500: storage down",
    ];
    let at: Vec<usize> = ordered
        .iter()
        .map(|line| {
            err.find(line)
                .unwrap_or_else(|| panic!("no {line} in {err}"))
        })
        .collect();
    assert!(at.windows(2).all(|pair| pair[0] < pair[1]), "{err}");
}

/// A tenant whose key Kibana refuses on its first request fails before any
/// rule was sent: each rule is not attempted, and no other request is sent
/// (#1701).
#[test]
fn elastic_stops_a_tenant_refusing_the_key() {
    use wiremock::matchers::method;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .respond_with(wiremock::ResponseTemplate::new(401))
            .expect(1)
            .mount(&server),
    );
    let ws = elastic_workspace(
        &server.uri(),
        &[
            (
                "a.yaml",
                "First rule",
                "00000000-0000-4000-8099-000000000151",
                elastic_block("STAGING", ""),
            ),
            (
                "b.yaml",
                "Second rule",
                "00000000-0000-4000-8099-000000000152",
                elastic_block("STAGING", ""),
            ),
        ],
    );
    let (code, err) = elastic_deploy(ws.path());
    rt.block_on(server.verify());
    assert_eq!(code, 1, "{err}");
    assert!(!err.contains("✗ failed    First rule"), "{err}");
    assert!(
        err.contains("· skipped   First rule") && err.contains("not attempted: tenant lab failed"),
        "{err}"
    );
    assert!(
        err.contains("error: Elastic tenant deployment failed · tenant: lab · error: Tenant lab auth error: HTTP 401"),
        "{err}"
    );
}

/// A SentinelOne tenant that refuses the key (401) on its first request, the
/// listing of its rules that looks a rule up by its marker (#4233), fails as
/// the SDK's `sentinel_one_unauthorized` (tenant scope) says, before any rule
/// was sent: each rule is not attempted, and nothing more is sent to it
/// (#1701).
#[test]
fn sentinel_one_stops_a_tenant_refusing_the_key() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(
                wiremock::ResponseTemplate::new(401)
                    .set_body_json(serde_json::json!({"errors": [{"title": "Unauthorized"}]})),
            )
            .expect(1)
            .mount(&server),
    );
    let setup = format!(
        "url = \"{}\"\naccount_id = 1001\napi_token = \"$S1_API_TOKEN\"\n",
        server.uri()
    );
    let ws = workspace(
        "sentinel_one",
        "lab",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000171",
                    "A.",
                    &s1_block("STAGING"),
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-000000000172",
                    "B.",
                    &s1_block("STAGING"),
                ),
            ),
        ],
    );
    let env = Env::from_pairs([("S1_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "sentinel_one",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    let rows = rows(&sent);
    assert_eq!(rows.len(), 2, "{rows:?}");
    // The key was refused on the tenant's first request: no rule was sent
    // (#1701).
    assert_failed_before_any_rule(
        &sent,
        "sentinel_one",
        "lab",
        "sentinel_one_unauthorized: could not adopt the rule on tenant 'lab': SentinelOne \
         refused the API token (HTTP 401): {\"errors\":[{\"title\":\"Unauthorized\"}]}",
    );
}

/// A platform none of whose tenants deployed is not in `deployed`, even when
/// its tenant failed mid-batch, on a rule (here Graylog's refused token on
/// the second rule, after the first was created): a failed deploy never
/// looks deployed. The rule it came on is `failed`, and the tenant's other
/// rules are not attempted, naming the tenant.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one stand-in Graylog, its listing and two rules, read in order"
)]
fn a_platform_whose_every_tenant_failed_on_a_rule_is_not_deployed() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"version": "7.2.1"})),
            )
            .mount(&server)
            .await;
        graylog_empty_listing(&server).await;
        // The first rule's query check passes and the rule is created; the
        // token is refused on the second.
        wiremock::Mock::given(method("POST"))
            .and(path("/api/search/validate"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"status": "OK"})),
            )
            .up_to_n_times(1)
            .with_priority(1)
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(
                wiremock::ResponseTemplate::new(201)
                    .set_body_json(serde_json::json!({"id": GRAYLOG_CREATED})),
            )
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/search/validate"))
            .respond_with(wiremock::ResponseTemplate::new(401))
            .expect(1)
            .mount(&server)
            .await;
    });
    let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri());
    let block = graylog_block("STAGING", "EventID:1");
    let ws = workspace(
        "graylog",
        "lab",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000191",
                    "A.",
                    &block,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-000000000192",
                    "B.",
                    &block,
                ),
            ),
            (
                "c.yaml",
                rule(
                    "Third rule",
                    "00000000-0000-4000-8099-000000000193",
                    "C.",
                    &block,
                ),
            ),
        ],
    );
    let env = Env::from_pairs([("GRAYLOG_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "graylog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(value(&sent, "deployed"), &Json::Array(Vec::new()));
    assert_eq!(sent.result.status, Status::Failed);
    let rows = rows(&sent);
    let statuses: Vec<&str> = rows.iter().map(|(status, _)| status.as_str()).collect();
    assert_eq!(
        statuses,
        ["deployed", "failed", "not_attempted"],
        "{rows:?}"
    );
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[2].get("reason").and_then(Json::as_str),
        Some("not attempted: tenant lab failed")
    );
}

/// An Exabeam tenant that signs in, then refuses the token on the first
/// rule's first request (a read), has taken nothing: each rule is not
/// attempted, naming the tenant, and Exabeam is not deployed (#1701).
#[test]
fn exabeam_stops_a_tenant_refusing_the_token_on_a_rule() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = exabeam_stand(&server, &rt);
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .and(path("/correlation-rules/v2/rules"))
            .respond_with(wiremock::ResponseTemplate::new(401))
            .expect(1)
            .mount(&server),
    );
    let ws = workspace(
        "exabeam",
        "lab",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000211",
                    "A.",
                    EXABEAM_BLOCK,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-000000000212",
                    "B.",
                    EXABEAM_BLOCK,
                ),
            ),
        ],
    );
    let (sent, _) = deploy(
        ws.path(),
        "exabeam",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_failed_before_any_rule(&sent, "exabeam", "lab", "");
    assert_tenant_stopped(&sent, "lab");
}

/// An Exabeam tenant that signs in and then never answers the first rule's
/// first request (the connection closes once it is read) fails with
/// `exabeam_tenant_unreachable`, and the code leads the tenant's error, as a
/// rule's failure's does (#1909). The connector's text carries no code of
/// its own for a request that got no answer.
#[test]
fn exabeam_names_the_code_of_a_tenant_that_never_answers() {
    use std::io::{Read as _, Write as _};
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    std::thread::spawn(move || {
        // The sign-in is answered; every later request is read, then dropped.
        let mut answered = false;
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut buffer = vec![0_u8; 65536];
            let _ = stream.read(&mut buffer);
            if !answered {
                answered = true;
                let body = r#"{"access_token": "t1", "token_type": "Bearer", "expires_in": 14400}"#;
                let _ = write!(
                    stream,
                    "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: \
                     {}\r\nconnection: close\r\n\r\n{body}",
                    body.len()
                );
            }
        }
    });
    let setup = format!(
        "region = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\nclient_secret = \
         \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"http://{address}/\"\n"
    );
    let env = Env::from_pairs([
        ("EXABEAM_CLIENT_ID".to_owned(), "id".to_owned()),
        ("EXABEAM_CLIENT_SECRET".to_owned(), "secret".to_owned()),
    ]);
    let ws = workspace(
        "exabeam",
        "lab",
        &setup,
        &[(
            "a.yaml",
            rule(
                "First rule",
                "00000000-0000-4000-8099-000000000213",
                "A.",
                EXABEAM_BLOCK,
            ),
        )],
    );
    let (sent, text) = deploy(
        ws.path(),
        "exabeam",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_failed_before_any_rule(&sent, "exabeam", "lab", "exabeam_tenant_unreachable: ");
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("tenant_unreachable"),
        "{:?}",
        sent.result
    );
    assert_eq!(value(&sent, "tenant"), &Json::str("lab"));
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    let error = failures[0].get("error").and_then(Json::as_str).unwrap();
    assert_eq!(
        error.matches("exabeam_tenant_unreachable").count(),
        1,
        "{text}"
    );
}

/// A Datadog tenant that never answers (the connection closes once the
/// request is read) fails with `datadog_tenant_unreachable`, and the code
/// leads the tenant's error, as a rule's failure's does (#1909). The
/// connector's text carries no code of its own for a request that got no
/// answer.
#[test]
fn datadog_names_the_code_of_a_tenant_that_never_answers() {
    use std::io::Read as _;
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut buffer = vec![0_u8; 65536];
            let _ = stream.read(&mut buffer);
        }
    });
    let setup = format!(
        "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\napi_url = \
         \"http://{address}/\"\n[tenants.setup.notifications]\nsoc = \"@slack-soc\"\n"
    );
    let env = Env::from_pairs([
        ("DD_API_KEY".to_owned(), "api".to_owned()),
        ("DD_APP_KEY".to_owned(), "app".to_owned()),
    ]);
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[(
            "a.yaml",
            rule(
                "Failed logins",
                "00000000-0000-4000-8099-0000000000d2",
                "Failed logins.",
                DATADOG_BLOCK,
            ),
        )],
    );
    let (sent, text) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_failed_before_any_rule(&sent, "datadog", "eu", "datadog_tenant_unreachable: ");
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("tenant_unreachable"),
        "{:?}",
        sent.result
    );
    assert_eq!(value(&sent, "tenant"), &Json::str("eu"));
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    let error = failures[0].get("error").and_then(Json::as_str).unwrap();
    assert_eq!(
        error.matches("datadog_tenant_unreachable").count(),
        1,
        "{text}"
    );
}

/// An Elastic rule Kibana refuses (a create that answers `500`) fails with
/// the code of its step, which leads the row's error before the status, as a
/// rule's failure's does on the other platforms (#1909).
#[test]
fn elastic_names_the_code_of_a_rule_kibana_refuses() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let broken = "00000000-0000-4000-8099-000000000146";
    {
        use wiremock::matchers::{method, path, path_regex};
        rt.block_on(async {
            wiremock::Mock::given(method("GET"))
                .and(path_regex("/_field_caps$"))
                .respond_with(
                    wiremock::ResponseTemplate::new(200)
                        .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
                )
                .mount(&server)
                .await;
            wiremock::Mock::given(method("GET"))
                .and(path("/api/detection_engine/rules"))
                .respond_with(wiremock::ResponseTemplate::new(404))
                .mount(&server)
                .await;
            wiremock::Mock::given(method("POST"))
                .and(path("/api/detection_engine/rules"))
                .respond_with(
                    wiremock::ResponseTemplate::new(500)
                        .set_body_json(serde_json::json!({"message": "storage down"})),
                )
                .expect(1)
                .mount(&server)
                .await;
        });
    }
    let ws = elastic_workspace(
        &server.uri(),
        &[(
            "a.yaml",
            "Broken rule",
            broken,
            elastic_block("STAGING", ""),
        )],
    );
    let env = Env::from_pairs([("ELASTIC_API_KEY".to_owned(), "key".to_owned())]);
    let (sent, text) = deploy(
        ws.path(),
        "elastic",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(
        rows(&sent),
        [(
            "failed".to_owned(),
            Some("create_elastic_rule_failed: HTTP 500: storage down".to_owned())
        )],
        "{text}"
    );
}

/// A Graylog rule Graylog refuses (an update that answers `500`) fails with
/// `graylog_request_failed`, and the code leads the row's error (#1909).
#[test]
fn graylog_names_the_code_of_a_rule_graylog_refuses() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = graylog_stand(&rt, "7.2.1");
    let ws = stated(
        "graylog",
        &format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri()),
        &[(
            "a.yaml",
            "00000000-0000-4000-8099-000000000127",
            graylog_block("STAGING", "EventID:1"),
            GRAYLOG_BROKEN,
        )],
    );
    let env = Env::from_pairs([("GRAYLOG_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, text) = deploy(
        ws.path(),
        "graylog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let rows = rows(&sent);
    assert_eq!(rows[0].0, "failed", "{text}");
    assert!(
        rows[0]
            .1
            .as_deref()
            .unwrap_or_default()
            .starts_with("graylog_request_failed: "),
        "{rows:?}"
    );
}

/// A push's environment in GitHub Actions for `ws`.
fn github_push(ws: &Path) -> Vec<(&'static str, String)> {
    vec![
        ("GITHUB_ACTIONS", "true".to_owned()),
        ("GITHUB_EVENT_NAME", "push".to_owned()),
        ("GITHUB_REF", "refs/heads/main".to_owned()),
        ("OPENTIDE_DEFAULT_BRANCH", "main".to_owned()),
        ("GITHUB_SHA", "HEAD".to_owned()),
        ("GITHUB_WORKSPACE", ws.display().to_string()),
    ]
}

/// A rule a RELEASE push promotes but no tenant takes (the tenant accepts
/// PREVIEW only) is not sent: it is reported skipped, with why, never
/// `deployed`, and its file keeps the status it had, so the write-back
/// commits no status that was never deployed (#1653).
#[test]
fn a_promoted_rule_no_tenant_takes_is_skipped_and_keeps_its_status() {
    let uuid = "00000000-0000-4000-8047-000000000911";
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("r.yaml", rule("Unrouted", uuid, "A rule.", block))],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        text.replace(
            "strategies = [\"PREVIEW\", \"RELEASE\"]",
            "strategies = [\"PREVIEW\"]",
        ),
    )
    .unwrap();
    pushed(ws.path(), "objects/rules/r.yaml");
    let before = std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap();
    let argv = [
        "--json",
        "deploy",
        "--platform",
        "splunk",
        "--strategy",
        "RELEASE",
    ];
    let (code, out, err) = cli(ws.path(), &argv, &github_push(ws.path()));
    assert_eq!(code, 0, "{out}{err}");
    let document: serde_json::Value = serde_json::from_str(&out).unwrap();
    let results = document["results"].as_array().unwrap();
    assert_eq!(results.len(), 1, "{out}");
    assert_eq!(results[0]["status"], "skipped", "{out}");
    assert_eq!(results[0]["tenant"], serde_json::Value::Null, "{out}");
    assert!(
        results[0]["reason"]
            .as_str()
            .unwrap()
            .contains("no splunk tenant takes its status PRODUCTION"),
        "{out}"
    );
    assert_eq!(
        std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap(),
        before,
        "the promotion was put back"
    );
}

/// #2618: a rule whose status is a number is routed by the status the plan
/// read (its text), where the routing once read no status, found no
/// strategy and dropped the rule without a word: nothing sent, nothing
/// reported. It now reaches its tenant and has a result there.
#[test]
fn a_rule_the_routing_reads_is_never_dropped() {
    let uuid = "00000000-0000-4000-8047-000000000918";
    let block = "  splunk:\n    status: 1\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("r.yaml", rule("Numbered", uuid, "A rule.", block))],
    );
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[[statuses]]\nname = \"1\"\ndescription = \"d\"\nstrategy = \"PREVIEW\"\n",
    )
    .unwrap();
    let argv = [
        "--json",
        "deploy",
        "--platform",
        "splunk",
        "--strategy",
        "PREVIEW",
        "--all",
    ];
    let (_, out, err) = cli(ws.path(), &argv, &[]);
    let document: serde_json::Value = serde_json::from_str(&out).unwrap_or_else(|_| {
        panic!("{out}{err}");
    });
    let results = document["results"].as_array().unwrap();
    assert_eq!(results.len(), 1, "{out}");
    assert_eq!(results[0]["id"], uuid, "{out}");
    assert_eq!(results[0]["tenant"], "lab", "{out}");
}

/// A RELEASE push skipped for want of tenants (`--skip-unconfigured`) sends
/// nothing, so the rules it promoted keep the status they had: the
/// write-back commits no PRODUCTION status for a rule never deployed
/// (#1653, smoke A4).
#[test]
fn a_skipped_push_keeps_the_status_it_would_have_promoted() {
    let ws = tempfile::tempdir().unwrap();
    let platforms = ws.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("splunk.toml"),
        "[platform]\nenabled = true\nname = \"Stand-in\"\n",
    )
    .unwrap();
    let rules = ws.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    std::fs::write(
        rules.join("r.yaml"),
        rule(
            "Unconfigured",
            "00000000-0000-4000-8047-000000000912",
            "A rule.",
            block,
        ),
    )
    .unwrap();
    pushed(ws.path(), "objects/rules/r.yaml");
    let before = std::fs::read(rules.join("r.yaml")).unwrap();
    let argv = [
        "--json",
        "deploy",
        "--strategy",
        "RELEASE",
        "--skip-unconfigured",
    ];
    let (code, out, err) = cli(ws.path(), &argv, &github_push(ws.path()));
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("\"status\":\"skipped\""), "{out}");
    assert_eq!(
        std::fs::read(rules.join("r.yaml")).unwrap(),
        before,
        "{err}"
    );
}

/// The dry run of a RELEASE push previews the status promotion the push's
/// deploy makes first (#1653, smoke E13): the changed STAGING rule is
/// planned as promoted, for the tenant that takes RELEASE, with a warning
/// saying so, and nothing is written. It used to say no rule would deploy.
#[test]
fn a_release_pushs_dry_run_plans_the_rules_it_will_promote() {
    let uuid = "00000000-0000-4000-8047-000000000913";
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("r.yaml", rule("Previewed", uuid, "A rule.", block))],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        text.replace(
            "strategies = [\"PREVIEW\", \"RELEASE\"]",
            "strategies = [\"RELEASE\"]",
        ),
    )
    .unwrap();
    pushed(ws.path(), "objects/rules/r.yaml");
    let before = std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap();
    let argv = [
        "--json",
        "deploy",
        "--dry-run",
        "--platform",
        "splunk",
        "--strategy",
        "RELEASE",
    ];
    let (code, out, err) = cli(ws.path(), &argv, &github_push(ws.path()));
    assert_eq!(code, 0, "{out}{err}");
    let document: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        document["plan"],
        serde_json::json!({"splunk": [uuid]}),
        "{out}"
    );
    assert!(
        document["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|warning| warning
                .as_str()
                .unwrap()
                .contains("promotes 1 rule to PRODUCTION first")),
        "{out}"
    );
    // The plan reads the promoted file: its change carries the new status.
    assert_eq!(document["changes"][0]["status"], "PRODUCTION", "{out}");
    assert_eq!(document["changes"][0]["tenant"], "lab", "{out}");
    assert_eq!(
        std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap(),
        before,
        "a dry run writes nothing"
    );
    // --skip-promotion previews none: nothing in STAGING goes to RELEASE.
    let mut skipped = argv.to_vec();
    skipped.push("--skip-promotion");
    let (code, out, _) = cli(ws.path(), &skipped, &github_push(ws.path()));
    assert_eq!(code, 0, "{out}");
    let document: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert!(document["plan"].get("splunk").is_none(), "{out}");
}

/// A promoted rule whose tenant the run cannot use (its credential is
/// unset) was sent nowhere: its file is put back, so the write-back commits
/// no status that was never deployed (#1653).
#[test]
fn a_promoted_rule_whose_tenant_fails_keeps_its_status() {
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\n",
        &[(
            "r.yaml",
            rule(
                "Unsent",
                "00000000-0000-4000-8047-000000000914",
                "A rule.",
                block,
            ),
        )],
    );
    pushed(ws.path(), "objects/rules/r.yaml");
    let before = std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap();
    let argv = [
        "--json",
        "deploy",
        "--platform",
        "splunk",
        "--strategy",
        "RELEASE",
    ];
    let (code, out, err) = cli(ws.path(), &argv, &github_push(ws.path()));
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.contains("SPLUNK_TOKEN"), "{out}");
    assert_eq!(
        std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap(),
        before,
        "the promotion was put back"
    );
}

/// A run that ends before it plans anything puts back what it promoted:
/// `--platform` naming a platform the promoted rule has no block for, and
/// a promoted rule whose only platform is not enabled (#1653).
#[test]
fn a_push_that_plans_nothing_keeps_the_status_it_promoted() {
    for (argv, rule_block) in [
        (
            vec![
                "--json",
                "deploy",
                "--platform",
                "sentinel",
                "--strategy",
                "RELEASE",
            ],
            "  splunk:\n    status: STAGING\n    query: index=main\n",
        ),
        (
            vec!["--json", "deploy", "--strategy", "RELEASE"],
            "  graylog:\n    status: STAGING\n    query: 'EventID:1'\n",
        ),
    ] {
        let ws = workspace(
            "splunk",
            "lab",
            "url = \"splunk.invalid\"\ntoken = \"token\"\n",
            &[(
                "r.yaml",
                rule(
                    "Unplanned",
                    "00000000-0000-4000-8047-000000000915",
                    "A rule.",
                    rule_block,
                ),
            )],
        );
        pushed(ws.path(), "objects/rules/r.yaml");
        let before = std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap();
        let (code, out, err) = cli(ws.path(), &argv, &github_push(ws.path()));
        assert_eq!(code, 0, "{argv:?}: {out}{err}");
        assert_eq!(
            std::fs::read(ws.path().join("objects/rules/r.yaml")).unwrap(),
            before,
            "{argv:?}: the promotion was put back"
        );
    }
}

/// A dry run whose push's promotion would stop the run (a promotion target
/// that names no status) says so, rather than preview nothing (#1653).
#[test]
fn a_release_pushs_dry_run_warns_of_a_promotion_that_would_stop() {
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[(
            "r.yaml",
            rule(
                "Stopping",
                "00000000-0000-4000-8047-000000000916",
                "A rule.",
                block,
            ),
        )],
    );
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[promotion]\nenabled = true\npromotion_target = \"NOWHERE\"\n",
    )
    .unwrap();
    pushed(ws.path(), "objects/rules/r.yaml");
    let argv = [
        "--json",
        "deploy",
        "--dry-run",
        "--platform",
        "splunk",
        "--strategy",
        "RELEASE",
    ];
    let (_, out, err) = cli(ws.path(), &argv, &github_push(ws.path()));
    assert!(
        out.contains("would stop at its status promotion: Invalid promotion target"),
        "{out}{err}"
    );
}

/// The dry run reports a rule no tenant takes as the deploy skips it, with
/// the reason, and previews no promotion for it (#1653).
#[test]
fn a_dry_run_reports_a_rule_no_tenant_takes() {
    let uuid = "00000000-0000-4000-8047-000000000917";
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n    tenants: [other]\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("r.yaml", rule("Listed elsewhere", uuid, "A rule.", block))],
    );
    let argv = [
        "--json",
        "deploy",
        "--dry-run",
        "--all",
        "--platform",
        "splunk",
        "--strategy",
        "PREVIEW",
    ];
    let (code, out, err) = cli(ws.path(), &argv, &[]);
    assert_eq!(code, 0, "{out}{err}");
    let document: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(document["changes"], serde_json::json!([]), "{out}");
    assert_eq!(document["unrouted"][0]["uuid"], uuid, "{out}");
    assert!(
        document["unrouted"][0]["reason"]
            .as_str()
            .unwrap()
            .contains("its tenants list names no splunk tenant"),
        "{out}"
    );
}

/// #2936: the dry run routes a rule as the deploy does. A status the
/// workspace defines under a name YAML reads as a number (`status: 1`) is
/// the plan's `"1"`, and the deploy's routing reads it so: the rule goes to
/// `lab` (where Splunk's compile then refuses the number). The dry run read
/// it as `""`, which names no strategy, and dropped the rule: no change on
/// any tenant, and not listed as unrouted either.
#[test]
fn a_dry_run_routes_a_numeric_status_as_the_deploy_does() {
    let uuid = "00000000-0000-4000-8047-000000000918";
    let block = "  splunk:\n    status: 1\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("r.yaml", rule("Numbered", uuid, "A rule.", block))],
    );
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[[statuses]]\nname = \"1\"\ndescription = \"Numbered\"\nstrategy = \"PREVIEW\"\n",
    )
    .unwrap();
    let argv = [
        "--json",
        "deploy",
        "--dry-run",
        "--all",
        "--platform",
        "splunk",
        "--strategy",
        "PREVIEW",
    ];
    let (_, out, err) = cli(ws.path(), &argv, &[]);
    let document: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(document.get("unrouted"), None, "{out}{err}");
    let changes = document["changes"].as_array().unwrap();
    let previewed: Vec<(&str, &str)> = changes
        .iter()
        .map(|change| {
            (
                change["uuid"].as_str().unwrap_or_default(),
                change["tenant"].as_str().unwrap_or_default(),
            )
        })
        .collect();
    assert_eq!(previewed, [(uuid, "lab")], "{out}");
    assert_eq!(
        document["tenants"]["splunk"]["lab"],
        serde_json::json!([uuid]),
        "{out}"
    );
}

/// #3149: the deploy's change list reads a status YAML reads as a number
/// (`status: 1`, which `deployment.toml` maps to DELETION) as the routing
/// does, `"1"`: the change is a delete, not failing. It read `""`, which
/// names no strategy: `"status":"","action":"upsert","fails":true`. A
/// real deploy (not `--dry-run`): the change list is `deploy_send`'s
/// planning (`planning.rs`), and Splunk's compile, which reads the status
/// the same way, sends nothing for the delete.
#[test]
fn a_deploy_plans_a_numeric_status_as_the_routing_reads_it() {
    let uuid = "00000000-0000-4000-8047-000000000919";
    let block = "  splunk:\n    status: 1\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("r.yaml", rule("Numbered", uuid, "A rule.", block))],
    );
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[[statuses]]\nname = \"1\"\ndescription = \"d\"\nstrategy = \"DELETION\"\n",
    )
    .unwrap();
    let argv = [
        "--json",
        "deploy",
        "--platform",
        "splunk",
        "--strategy",
        "RELEASE",
        "--keep-deprecated",
        "--all",
    ];
    let (_, out, err) = cli(ws.path(), &argv, &[]);
    let document: serde_json::Value = serde_json::from_str(&out).unwrap_or_else(|_| {
        panic!("{out}{err}");
    });
    let changes = document["changes"].as_array().unwrap();
    assert_eq!(changes.len(), 1, "{out}");
    assert_eq!(changes[0]["uuid"], uuid, "{out}");
    assert_eq!(changes[0]["status"], "1", "{out}");
    assert_eq!(changes[0]["action"], "delete", "{out}");
    assert_ne!(changes[0]["fails"], true, "{out}");
    assert!(!out.contains("compile_failed"), "{out}");
}

/// A Splunk stand-in that runs `during` on its first request, then answers
/// each request in turn with `answers`, then `Ok`.
struct HookedSplunk {
    during: Mutex<Option<Box<dyn FnOnce() + Send>>>,
    answers: Mutex<std::collections::VecDeque<Result<(), ConnectorError>>>,
}

impl Deployer for HookedSplunk {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        let during = self.during.lock().unwrap().take();
        if let Some(during) = during {
            during();
        }
        let next = self.answers.lock().unwrap().pop_front().unwrap_or(Ok(()));
        deploying(async move { next.map(|()| DeployOutcome::new(None, request.operation)) })
    }
}

/// Registers a [`HookedSplunk`] as `splunk`.
struct Hooked(&'static HookedSplunk);

impl Platform for Hooked {
    fn id(&self) -> &'static str {
        "splunk"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// A RELEASE push in `ws` deployed to Splunk by a [`HookedSplunk`].
fn hooked_push(
    ws: &Path,
    during: Box<dyn FnOnce() + Send>,
    answers: Vec<Result<(), ConnectorError>>,
) -> (Sent, String) {
    let splunk: &'static HookedSplunk = Box::leak(Box::new(HookedSplunk {
        during: Mutex::new(Some(during)),
        answers: Mutex::new(answers.into()),
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Hooked(splunk))).unwrap();
    let args = Args {
        strategies: vec!["RELEASE".into()],
        platform: Some("splunk".into()),
        ..Args::default()
    };
    let env = Env::from_pairs(
        github_push(ws)
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value)),
    );
    deploy_with(ws, &args, &env, &registry, 0)
}

/// Two promoted rules: `a.yaml`, which the tenant receives, and `b.yaml`,
/// which no tenant takes (it lists another tenant), so its file is put back.
fn sent_and_unsent() -> tempfile::TempDir {
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    let elsewhere = format!("{block}    tenants: [other]\n");
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[
            (
                "a.yaml",
                rule(
                    "Sent",
                    "00000000-0000-4000-8047-000000000920",
                    "A rule.",
                    block,
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Unsent",
                    "00000000-0000-4000-8047-000000000921",
                    "A rule.",
                    &elsewhere,
                ),
            ),
        ],
    );
    pushed_files(ws.path(), &["objects/rules/a.yaml", "objects/rules/b.yaml"]);
    ws
}

/// A promoted file the run cannot put back fails the run (exit 1), naming
/// the file: its commit would carry a status no tenant received (#1653).
/// The rules folder is made read-only while the rule is sent; a privileged
/// user writes there all the same, and the test then has nothing to show.
#[test]
fn a_promotion_the_run_cannot_undo_fails_the_run() {
    use std::os::unix::fs::PermissionsExt as _;
    let ws = sent_and_unsent();
    let rules = ws.path().join("objects/rules");
    let mode = |bits| std::fs::set_permissions(&rules, std::fs::Permissions::from_mode(bits));
    mode(0o555).unwrap();
    let privileged = std::fs::write(rules.join("probe"), "").is_ok();
    mode(0o755).unwrap();
    if !skip::run(
        !privileged,
        &["ci.yml:rust-tests"],
        "a user a read-only folder refuses (not root)",
    ) {
        return;
    }
    let shut = rules.clone();
    let (sent, text) = hooked_push(
        ws.path(),
        Box::new(move || {
            std::fs::set_permissions(&shut, std::fs::Permissions::from_mode(0o555)).unwrap();
        }),
        Vec::new(),
    );
    mode(0o755).unwrap();
    assert_eq!(sent.result.exit, ExitCode::Failure, "{text}");
    assert_eq!(sent.result.status, Status::Failed, "{text}");
    let message = sent.result.message.clone().unwrap_or_default();
    assert!(
        message.contains("Could not undo the status promotion of") && message.contains("b.yaml"),
        "{message}"
    );
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("{:?}", sent.result)
    };
    assert!(
        failures.iter().any(|failure| failure
            .get("path")
            .and_then(Json::as_str)
            .is_some_and(|path| path.ends_with("b.yaml"))),
        "{failures:?}"
    );
    for file in ["a.yaml", "b.yaml"] {
        let now = std::fs::read_to_string(rules.join(file)).unwrap();
        assert!(now.contains("status: PRODUCTION"), "{file}: {now}");
    }
}

/// A promoted file edited or deleted while the run sends is left as it is:
/// the run never overwrites an edit, nor makes a deleted file again
/// (#1653). An edited file fails the run (exit 1), since the write-back
/// would commit a status no tenant received; a deleted one is a warning.
#[test]
fn a_promoted_file_changed_during_the_run_is_left_as_it_is() {
    for deleted in [false, true] {
        let ws = sent_and_unsent();
        let unsent = ws.path().join("objects/rules/b.yaml");
        let touched = unsent.clone();
        let (sent, text) = hooked_push(
            ws.path(),
            Box::new(move || {
                if deleted {
                    std::fs::remove_file(&touched).unwrap();
                } else {
                    let mut file = std::fs::OpenOptions::new()
                        .append(true)
                        .open(&touched)
                        .unwrap();
                    file.write_all(b"# edited\n").unwrap();
                }
            }),
            Vec::new(),
        );
        if deleted {
            assert_eq!(sent.result.exit, ExitCode::Success, "{text}");
            let warnings = &sent.result.warnings;
            assert!(
                warnings.iter().any(|warning| {
                    warning.contains("was deleted during the deploy") && warning.contains("b.yaml")
                }),
                "{warnings:?}"
            );
            assert!(!unsent.exists(), "the deleted file was made again");
        } else {
            assert_eq!(sent.result.exit, ExitCode::Failure, "{text}");
            let message = sent.result.message.clone().unwrap_or_default();
            assert!(
                message.contains("b.yaml") && message.contains("changed during the deploy"),
                "{message}"
            );
            let now = std::fs::read_to_string(&unsent).unwrap();
            assert!(now.ends_with("# edited\n"), "{now}");
        }
    }
}

/// A rule that reached one tenant and failed on another was deployed: its
/// file stays promoted, and `deploy --uuid` sends it again (#1653).
#[test]
fn a_promoted_rule_that_reached_one_tenant_of_two_stays_promoted() {
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[(
            "r.yaml",
            rule(
                "Partial",
                "00000000-0000-4000-8047-000000000922",
                "A rule.",
                block,
            ),
        )],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str(
        "\n[[tenants]]\nname = \"backup\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
         [tenants.setup]\nurl = \"backup.invalid\"\ntoken = \"token\"\n",
    );
    std::fs::write(&config, text).unwrap();
    pushed(ws.path(), "objects/rules/r.yaml");
    let (sent, text) = hooked_push(
        ws.path(),
        Box::new(|| {}),
        vec![
            Ok(()),
            Err(ConnectorError::refused(
                "splunk",
                "backup",
                None,
                "POST https://x failed with HTTP 400 Bad Request: no",
                None,
            )),
        ],
    );
    assert_eq!(sent.result.exit, ExitCode::Failure, "{text}");
    let mut statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    statuses.sort();
    assert_eq!(statuses, ["deployed", "failed"], "{text}");
    let now = std::fs::read_to_string(ws.path().join("objects/rules/r.yaml")).unwrap();
    assert!(now.contains("status: PRODUCTION"), "{now}");
}

/// A `--platform` run (not a dry run) with no rule of its strategies counts
/// only its own platform's left-out rules, and names its strategies in its
/// advice, never "this run" (#1662, D11): the result names the platform,
/// not the strategies.
#[test]
fn a_platform_run_with_nothing_to_deploy_names_its_strategies() {
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n",
        &[(
            "production.yaml",
            rule(
                "Production rule",
                "00000000-0000-4000-8046-000000000401",
                "A rule in production.",
                "  splunk:\n    status: PRODUCTION\n    query: index=main\n",
            ),
        )],
    );
    // Another platform's left-out rule, which a `--platform splunk` run does
    // not count (#1662, D11).
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/sentinel.toml"),
        "[platform]\nenabled = true\n",
    )
    .unwrap();
    std::fs::write(
        ws.path().join("objects/rules/sentinel.yaml"),
        rule(
            "Sentinel production rule",
            "00000000-0000-4000-8046-000000000402",
            "Another platform's rule.",
            "  sentinel:\n    status: PRODUCTION\n    query: SecurityEvent\n",
        ),
    )
    .unwrap();
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("splunk".to_owned()),
        ..Args::default()
    };
    let (sent, _) = deploy_with(
        ws.path(),
        &args,
        &Env::from_pairs::<&str, &str>([]),
        &Registry::new(),
        0,
    );
    assert_eq!(sent.result.status, Status::Skipped);
    let Json::Str(advice) = value(&sent, "advice") else {
        panic!("advice")
    };
    assert!(
        advice.starts_with("set a platform block's status to ")
            && advice.ends_with(" for PREVIEW to deploy it"),
        "{advice}"
    );
    assert_eq!(
        sent.result.outcome_line.as_deref(),
        Some("No rule has a status PREVIEW deploys · 1 rule in PRODUCTION")
    );
    let Json::Array(skipped) = value(&sent, "skipped") else {
        panic!("skipped")
    };
    assert_eq!(skipped.len(), 1, "{skipped:?}");
    assert_eq!(skipped[0].get("platform"), Some(&Json::str("splunk")));
}

/// A setup of one platform's tenant whose credential is `credential` (a
/// `$NAME`) and whose every address is `address`.
type Setup = fn(credential: &str, address: &str) -> String;

/// A platform, its tenant setup and the rule files (name, text) it deploys.
type Case = (&'static str, Setup, Vec<(String, String)>);

/// Each platform's tenant setup and one rule it deploys, for
/// `a_tenant_failing_before_any_rule_leaves_each_of_its_rules_not_attempted`.
fn first_request_cases() -> Vec<Case> {
    let mut cases = first_request_cases_of_the_first_platforms();
    cases.extend(first_request_cases_of_the_middle_platforms());
    cases.extend(first_request_cases_of_the_last_platforms());
    cases
}

/// The rule file `file` of the `deploy-tenants` fixture.
fn deploy_tenants_rule(file: &str) -> Vec<(String, String)> {
    let text = std::fs::read_to_string(repo().join(format!(
        "tests/golden/fixtures/deploy-tenants/objects/rules/{file}"
    )))
    .unwrap();
    vec![(file.to_owned(), text)]
}

/// A rule of `platform` with the configuration `block`.
fn own_platform_rule(platform: &str, block: &str) -> Vec<(String, String)> {
    vec![(
        format!("{platform}.yaml"),
        rule(
            &format!("{platform} rule"),
            "00000000-0000-4000-8099-000000000901",
            "A rule.",
            block,
        ),
    )]
}

/// Sentinel to HarfangLab.
fn first_request_cases_of_the_first_platforms() -> Vec<Case> {
    let fixture = deploy_tenants_rule;
    vec![
        (
            "sentinel",
            |credential, _| SENTINEL_SETUP.replace("$AZURE_CLIENT_SECRET", credential),
            fixture("sentinel-a-create.yaml"),
        ),
        (
            "microsoft_defender",
            |credential, _| {
                format!("tenant_id = \"t\"\nclient_id = \"c\"\nclient_secret = \"{credential}\"\n")
            },
            fixture("microsoft-defender-a-create.yaml"),
        ),
        (
            "splunk",
            |credential, _| format!("url = \"127.0.0.1\"\nport = 9\ntoken = \"{credential}\"\n"),
            fixture("splunk-a-create.yaml"),
        ),
        (
            "sentinel_one",
            |credential, address| {
                format!("url = \"{address}\"\naccount_id = 1001\napi_token = \"{credential}\"\n")
            },
            fixture("sentinel-one-a-create.yaml"),
        ),
        (
            "crowdstrike",
            |credential, _| {
                format!("api = \"EU-1\"\nclient_id = \"c\"\nclient_secret = \"{credential}\"\n")
            },
            fixture("crowdstrike-a-create.yaml"),
        ),
        (
            "harfanglab",
            |credential, address| {
                format!("url = \"{address}\"\napi_token = \"{credential}\"\nsource_id = \"s\"\n")
            },
            fixture("harfanglab-a-sigma.yaml"),
        ),
    ]
}

/// Carbon Black Cloud to Sysdig.
fn first_request_cases_of_the_middle_platforms() -> Vec<Case> {
    let fixture = deploy_tenants_rule;
    let own = own_platform_rule;
    vec![
        (
            "carbon_black_cloud",
            |credential, address| {
                // The two tenants are one organization: each takes its own
                // watchlist, or the rule is refused on both before either
                // fails (`carbon_black_tenant_watchlist_shared`).
                let watchlist = if credential.contains("UNSET") {
                    "opentide-unset"
                } else {
                    "opentide"
                };
                format!(
                    "url = \"{address}\"\norg_key = \"ORG\"\ntoken = \"{credential}\"\nwatchlist \
                     = \"{watchlist}\"\n"
                )
            },
            own(
                "carbon_black_cloud",
                "  carbon_black_cloud:\n    status: STAGING\n    query: process_name:cmd.exe\n",
            ),
        ),
        (
            "elastic",
            |credential, address| {
                format!(
                    "url = \"{address}\"\nelasticsearch_url = \"{address}\"\napi_key = \
                     \"{credential}\"\nindex = [\"logs-*\"]\n"
                )
            },
            fixture("elastic-a-create.yaml"),
        ),
        (
            "sysdig",
            |credential, address| {
                format!(
                    "url = \"{address}\"\napi_token = \"{credential}\"\npolicies = [{{ id = 8 }}]\n"
                )
            },
            fixture("sysdig-a-create.yaml"),
        ),
    ]
}

/// Bitdefender to Google SecOps.
fn first_request_cases_of_the_last_platforms() -> Vec<Case> {
    let own = own_platform_rule;
    let secops = std::fs::read_to_string(
        repo().join("tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml"),
    )
    .unwrap();
    vec![
        (
            "bitdefender",
            |credential, address| format!("url = \"{address}\"\napi_key = \"{credential}\"\n"),
            own("bitdefender", &bitdefender_block(false)),
        ),
        (
            "graylog",
            |credential, address| format!("url = \"{address}\"\ntoken = \"{credential}\"\n"),
            own("graylog", &graylog_block("STAGING", "EventID:1")),
        ),
        (
            "exabeam",
            |credential, address| {
                format!(
                    "region = \"eu\"\nclient_id = \"c\"\nclient_secret = \"{credential}\"\napi_url \
                     = \"{address}/\"\n"
                )
            },
            own("exabeam", EXABEAM_BLOCK),
        ),
        (
            "google_secops",
            // The unset tenant names its credentials; the unreachable one
            // takes Application Default Credentials, whose token endpoint
            // is unreachable too.
            |credential, address| {
                let credentials = if credential.contains("UNSET") {
                    format!("credentials = \"{credential}\"\n")
                } else {
                    String::new()
                };
                format!(
                    "project = \"p\"\nlocation = \"eu\"\ninstance = \"i\"\nendpoint = \
                     \"{address}\"\n{credentials}"
                )
            },
            vec![("process.yaml".to_owned(), secops)],
        ),
    ]
}

/// A workspace whose `platform` has two tenants of `setup` at `address`:
/// `unset`, whose credential variable is unset, and `unreachable`, whose
/// credential is set; and the rule files `rules`.
fn two_failing_tenants(
    platform: &str,
    setup: Setup,
    rules: &[(String, String)],
    address: &str,
) -> tempfile::TempDir {
    let ws = tempfile::tempdir().unwrap();
    let platforms = ws.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    let tenant = |name: &str, credential: &str| {
        format!(
            "[[tenants]]\nname = \"{name}\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
             [tenants.setup]\n{}\n",
            setup(credential, address)
        )
    };
    std::fs::write(
        platforms.join(format!("{platform}.toml")),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n{}{}",
            tenant("unset", "$OPENTIDE_TEST_UNSET"),
            tenant("unreachable", "$OPENTIDE_TEST_SECRET"),
        ),
    )
    .unwrap();
    let dir = ws.path().join("objects/rules");
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in rules {
        std::fs::write(dir.join(file), text).unwrap();
    }
    ws
}

/// A tenant that fails before any rule is sent to it, whatever the
/// platform: its credential variable unset, or the tenant unreachable
/// (every connection refused, through a proxy that is not there). Each of
/// its rules is `not attempted`, the failure is the tenant's (no rule
/// failed, so the code is not `issues_found`), the platform's next tenant is
/// tried all the same, and the run exits 1 (#1701, smoke D7). On ten
/// platforms the first rule used to be `failed` instead, and Bitdefender
/// went on to its next rule after an unset credential.
#[test]
fn a_tenant_failing_before_any_rule_leaves_each_of_its_rules_not_attempted() {
    let dead = "http://127.0.0.1:9".to_owned();
    let address = "https://127.0.0.1:9";
    let mut failed = Vec::new();
    for (platform, setup, rules) in first_request_cases() {
        let ws = two_failing_tenants(platform, setup, &rules, address);
        let adc = ws.path().join("adc.json");
        std::fs::write(
            &adc,
            format!(
                r#"{{"type": "authorized_user", "client_id": "c", "client_secret": "s",
                    "refresh_token": "r", "token_uri": "{address}/token"}}"#
            ),
        )
        .unwrap();
        let env = [
            ("OPENTIDE_TEST_SECRET", SECRET.to_owned()),
            ("GOOGLE_APPLICATION_CREDENTIALS", adc.display().to_string()),
            ("HTTPS_PROXY", dead.clone()),
            ("HTTP_PROXY", dead.clone()),
            ("ALL_PROXY", dead.clone()),
        ];
        let argv = [
            "--json",
            "deploy",
            "--platform",
            platform,
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ];
        let (code, out, err) = cli(ws.path(), &argv, &env);
        // Each platform is checked, then every one that failed is named.
        let checked = std::panic::catch_unwind(|| {
            assert_eq!(code, 1, "{platform}: {out}{err}");
            let document: serde_json::Value = serde_json::from_str(&out)
                .unwrap_or_else(|error| panic!("{platform}: {error}: {out}{err}"));
            let results = document["results"].as_array().unwrap();
            assert_eq!(results.len(), 2 * rules.len(), "{platform}: {out}");
            for row in results {
                let tenant = row["tenant"].as_str().unwrap();
                assert_eq!(row["status"], "not_attempted", "{platform}: {out}");
                assert_eq!(
                    row["reason"],
                    format!("not attempted: tenant {tenant} failed").as_str(),
                    "{platform}: {out}"
                );
            }
            let failures = document["failures"].as_array().unwrap();
            let tenants: Vec<&str> = failures
                .iter()
                .map(|failure| failure["tenant"].as_str().unwrap())
                .collect();
            assert_eq!(tenants, ["unset", "unreachable"], "{platform}: {out}");
            for failure in failures {
                assert_eq!(failure["platform"], platform, "{platform}: {out}");
                assert!(failure.get("id").is_none(), "{platform}: {out}");
            }
            assert!(
                failures[0]["error"]
                    .as_str()
                    .unwrap()
                    .contains("OPENTIDE_TEST_UNSET"),
                "{platform}: {out}"
            );
            assert_eq!(document["status"], "failed", "{platform}: {out}");
            assert_eq!(document["exit_code"], 1, "{platform}: {out}");
            assert_eq!(
                document["failure"]["code"], "command_failed",
                "{platform}: {out}"
            );
            assert_eq!(document["summary"]["failed"], 0, "{platform}: {out}");
            assert_eq!(
                document["summary"]["not_attempted"],
                2 * rules.len(),
                "{platform}: {out}"
            );
            assert_eq!(
                document["deployed"],
                serde_json::json!([]),
                "{platform}: {out}"
            );
        });
        if checked.is_err() {
            failed.push(platform);
        }
    }
    assert!(failed.is_empty(), "failed on {failed:?}");
}

/// A HarfangLab tenant that refuses the API token (401) on its first
/// request fails before any rule was sent: each rule is not attempted and
/// nothing more is sent to it. A 401 was the rule's refusal, so every rule
/// was sent and failed in turn (#1701).
#[test]
fn harfanglab_stops_a_tenant_refusing_the_token_before_any_rule() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(
                wiremock::ResponseTemplate::new(401)
                    .set_body_json(serde_json::json!({"detail": "Invalid token."})),
            )
            .expect(1)
            .mount(&server),
    );
    let setup = format!(
        "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"s\"\n",
        server.uri()
    );
    let fixture = |file: &str| {
        std::fs::read_to_string(repo().join(format!(
            "tests/golden/fixtures/deploy-tenants/objects/rules/{file}"
        )))
        .unwrap()
    };
    let ws = workspace(
        "harfanglab",
        "lab",
        &setup,
        &[
            ("a.yaml", fixture("harfanglab-a-sigma.yaml")),
            ("b.yaml", fixture("harfanglab-b-yara.yaml")),
        ],
    );
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert_eq!(rows(&sent).len(), 2, "{:?}", rows(&sent));
    assert_failed_before_any_rule(
        &sent,
        "harfanglab",
        "lab",
        "harfanglab tenant 'lab': HarfangLab tenant lab refused the API token (HTTP 401)",
    );
}

/// A stand-in Kibana that keeps the rules written to it: a lookup answers
/// the rule as last written, with the fields Kibana adds itself (its id,
/// times, revision, empty defaults); each create or replace is counted.
#[derive(Clone, Default)]
struct KeepingKibana {
    rules: Arc<Mutex<std::collections::HashMap<String, serde_json::Value>>>,
    writes: Arc<Mutex<Vec<String>>>,
}

impl wiremock::Respond for KeepingKibana {
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        let rule_id = request
            .url
            .query_pairs()
            .find(|(key, _)| key == "rule_id")
            .map(|(_, value)| value.into_owned());
        let mut rules = self.rules.lock().unwrap();
        match request.method.as_str() {
            "GET" => match rule_id.and_then(|id| rules.get(&id).cloned()) {
                Some(rule) => wiremock::ResponseTemplate::new(200).set_body_json(rule),
                None => wiremock::ResponseTemplate::new(404),
            },
            method @ ("POST" | "PUT") => {
                let mut rule: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                let id = rule["rule_id"].as_str().unwrap().to_owned();
                let revision = rules
                    .get(&id)
                    .map_or(0, |held| held["revision"].as_i64().unwrap() + 1);
                let added = serde_json::json!({
                    "id": "kb-1", "created_at": "2026-01-01T00:00:00Z",
                    "updated_at": format!("2026-01-01T00:00:{revision:02}Z"),
                    "revision": revision, "version": revision + 1, "immutable": false,
                    "rule_source": {"type": "internal"}, "max_signals": 100,
                    "references": [], "false_positives": [], "risk_score_mapping": [],
                    "severity_mapping": [], "exceptions_list": [], "actions": [],
                });
                for (key, value) in added.as_object().unwrap() {
                    rule.as_object_mut()
                        .unwrap()
                        .entry(key.clone())
                        .or_insert(value.clone());
                }
                self.writes.lock().unwrap().push(format!("{method} {id}"));
                rules.insert(id, rule.clone());
                wiremock::ResponseTemplate::new(200).set_body_json(rule)
            }
            _ => wiremock::ResponseTemplate::new(405),
        }
    }
}

/// `opentide --json deploy --platform elastic` in `ws`: the document.
fn elastic_json(ws: &Path) -> serde_json::Value {
    let (code, out, err) = cli(
        ws,
        &[
            "--json",
            "deploy",
            "--platform",
            "elastic",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[("ELASTIC_API_KEY", "key".to_owned())],
    );
    assert_eq!(code, 0, "{out}{err}");
    serde_json::from_str(&out).unwrap()
}

/// Deploying again with nothing changed writes nothing (#1711, smoke E10):
/// Kibana already holds each rule as a replace would write it, so each is
/// reported `unchanged`, in its row, the summary and the outcome line. A
/// rule whose block changed is still replaced.
#[test]
fn a_redeploy_with_nothing_changed_writes_nothing_and_reports_unchanged() {
    use wiremock::matchers::{path, path_regex};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let kibana = KeepingKibana::default();
    rt.block_on(async {
        wiremock::Mock::given(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(path("/api/detection_engine/rules"))
            .respond_with(kibana.clone())
            .mount(&server)
            .await;
    });
    let (first, second) = (
        "00000000-0000-4000-8099-000000000161",
        "00000000-0000-4000-8099-000000000162",
    );
    let ws = elastic_workspace(
        &server.uri(),
        &[
            ("a.yaml", "First rule", first, elastic_block("STAGING", "")),
            (
                "b.yaml",
                "Second rule",
                second,
                elastic_block("STAGING", ""),
            ),
        ],
    );
    let created = elastic_json(ws.path());
    assert_eq!(created["summary"]["create"], 2, "{created}");
    assert_eq!(kibana.writes.lock().unwrap().len(), 2);

    // Nothing changed: nothing is written.
    let again = elastic_json(ws.path());
    assert_eq!(kibana.writes.lock().unwrap().len(), 2, "{again}");
    for row in again["results"].as_array().unwrap() {
        assert_eq!(row["status"], "deployed", "{again}");
        assert_eq!(row["action"], "unchanged", "{again}");
    }
    assert_eq!(again["summary"]["unchanged"], 2, "{again}");
    assert_eq!(again["summary"]["update"], 0, "{again}");
    assert!(
        again["message"]
            .as_str()
            .unwrap()
            .contains("2 unchanged · 0 failed, 0 not attempted"),
        "{again}"
    );
    let (code, _, err) = cli(
        ws.path(),
        &[
            "deploy",
            "--platform",
            "elastic",
            "--strategy",
            "PREVIEW",
            "--all",
        ],
        &[("ELASTIC_API_KEY", "key".to_owned())],
    );
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("✓ unchanged First rule"), "{err}");
    assert_eq!(kibana.writes.lock().unwrap().len(), 2, "{err}");

    // A changed query is replaced; the other rule is still unchanged.
    let file = ws.path().join("objects/rules/a.yaml");
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, text.replace("cmd.exe", "powershell.exe")).unwrap();
    let changed = elastic_json(ws.path());
    assert_eq!(
        *kibana.writes.lock().unwrap(),
        [
            format!("POST {first}"),
            format!("POST {second}"),
            format!("PUT {first}")
        ],
        "{changed}"
    );
    assert_eq!(changed["summary"]["update"], 1, "{changed}");
    assert_eq!(changed["summary"]["unchanged"], 1, "{changed}");
}

/// A tenant that fails on the lookup that decides whether a rule is already
/// there follows #1701's rule: a lookup is a read, so it is not a rule sent.
/// When it is the first rule's, nothing was sent: every rule is `not
/// attempted`, the tenant is failed and the run exits 1. When an earlier
/// rule was looked up and found unchanged, the tenant was in use: that rule
/// is `unchanged`, the one whose lookup failed is `failed`, the rest are not
/// attempted.
#[test]
fn a_tenant_failing_the_unchanged_lookup_follows_the_failure_before_any_rule() {
    use wiremock::matchers::{method, path, path_regex, query_param};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let kibana = KeepingKibana::default();
    rt.block_on(async {
        wiremock::Mock::given(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(path("/api/detection_engine/rules"))
            .respond_with(kibana.clone())
            .mount(&server)
            .await;
    });
    let uuids = [
        "00000000-0000-4000-8099-000000000171",
        "00000000-0000-4000-8099-000000000172",
        "00000000-0000-4000-8099-000000000173",
    ];
    let ws = elastic_workspace(
        &server.uri(),
        &[
            (
                "a.yaml",
                "First rule",
                uuids[0],
                elastic_block("STAGING", ""),
            ),
            (
                "b.yaml",
                "Second rule",
                uuids[1],
                elastic_block("STAGING", ""),
            ),
            (
                "c.yaml",
                "Third rule",
                uuids[2],
                elastic_block("STAGING", ""),
            ),
        ],
    );
    // Kibana holds the three rules.
    let created = elastic_json(ws.path());
    assert_eq!(created["summary"]["create"], 3, "{created}");
    let writes = kibana.writes.lock().unwrap().len();
    let env = Env::from_pairs([("ELASTIC_API_KEY".to_owned(), "key".to_owned())]);

    // The first rule's lookup fails: nothing was sent.
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .and(path("/api/detection_engine/rules"))
            .and(query_param("rule_id", uuids[0]))
            .respond_with(wiremock::ResponseTemplate::new(503).set_body_string("<html>down</html>"))
            .with_priority(1)
            .mount(&server),
    );
    let (sent, text) = deploy(
        ws.path(),
        "elastic",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["not_attempted"; 3], "{text}");
    assert_failed_before_any_rule(&sent, "elastic", "lab", "");
    assert_eq!(kibana.writes.lock().unwrap().len(), writes, "{text}");

    // The second rule's lookup fails after the first was found unchanged.
    rt.block_on(server.reset());
    rt.block_on(async {
        wiremock::Mock::given(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(path("/api/detection_engine/rules"))
            .respond_with(kibana.clone())
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/detection_engine/rules"))
            .and(query_param("rule_id", uuids[1]))
            .respond_with(wiremock::ResponseTemplate::new(503).set_body_string("<html>down</html>"))
            .with_priority(1)
            .mount(&server)
            .await;
    });
    let (sent, text) = deploy(
        ws.path(),
        "elastic",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["deployed", "failed", "not_attempted"], "{text}");
    assert_eq!(sent.result.exit, ExitCode::Failure);
    assert_eq!(kibana.writes.lock().unwrap().len(), writes, "{text}");
}

/// A deployer that keeps the body of each request it receives.
struct Recording(Mutex<Vec<Vec<u8>>>);

impl Deployer for Recording {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.0.lock().unwrap().push(request.body.clone());
        deploying(async move { Ok(DeployOutcome::new(None, request.operation)) })
    }
}

/// [`Recording`] registered as the platform it names.
struct Recorded(&'static str, &'static Recording);

impl Platform for Recorded {
    fn id(&self) -> &'static str {
        self.0
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.1)
    }
}

/// A deployer that keeps the tenant and the body of each request it
/// receives.
struct TenantRecording(Mutex<Vec<(String, Vec<u8>)>>);

impl Deployer for TenantRecording {
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.0
            .lock()
            .unwrap()
            .push((cx.tenant.label.tenant.clone(), request.body.clone()));
        deploying(async move { Ok(DeployOutcome::new(None, request.operation)) })
    }
}

/// [`TenantRecording`] registered as the platform it names.
struct TenantRecorded(&'static str, &'static TenantRecording);

impl Platform for TenantRecorded {
    fn id(&self) -> &'static str {
        self.0
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.1)
    }
}

/// A Splunk rule whose schedule opentide draws (a daily frequency, no
/// custom time) gets the same minute and hour on every deploy, from its
/// UUID, so a redeploy of the same rule sends the same settings and the
/// tenant can hold it unchanged (#1711). It was drawn at random each run.
#[test]
fn a_drawn_splunk_schedule_is_the_same_on_every_deploy() {
    let block = "  splunk:\n    status: STAGING\n    query: index=main\n    scheduling:\n      \
                 schedule:\n        frequency: 1d\n";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\n",
        &three_rules(block),
    );
    let recording: &'static Recording = Box::leak(Box::new(Recording(Mutex::new(Vec::new()))));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Recorded("splunk", recording)))
        .unwrap();
    let env = Env::from_pairs([("SPLUNK_TOKEN", SECRET)]);
    let cron = |body: &[u8]| -> String {
        let settings: serde_json::Value = serde_json::from_slice(body).unwrap();
        settings["cron_schedule"].as_str().unwrap().to_owned()
    };
    deploy(ws.path(), "splunk", &env, &registry, 0);
    deploy(ws.path(), "splunk", &env, &registry, 3600 * 7 + 60 * 13);
    let bodies = recording.0.lock().unwrap().clone();
    assert_eq!(bodies.len(), 6);
    let mut crons = std::collections::BTreeSet::new();
    for rule in 0..3 {
        assert_eq!(bodies[rule], bodies[rule + 3], "rule {rule}");
        let cron = cron(&bodies[rule]);
        assert!(cron.ends_with(" */1 * *"), "{cron}");
        crons.insert(cron);
    }
    // The three UUIDs differ only in their last byte, and still get three
    // schedules: the whole UUID is hashed.
    assert_eq!(crons.len(), 3, "{crons:?}");
}

// #1712: a dry run's `api_request` is the requests a deploy sends. For each
// platform whose writes are built from the tenant, the dry run of a
// workspace is held to what the tenant's stand-in receives when the same
// workspace deploys: the recorded cassettes of the `send-*` golden cases (or
// the connector's own), or a wiremock tenant.

/// A copy of the golden fixture `name` (`tests/golden/fixtures/<name>`).
fn fixture(name: &str) -> tempfile::TempDir {
    fn copy(from: &Path, to: &Path) {
        std::fs::create_dir_all(to).unwrap();
        for entry in std::fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            let target = to.join(entry.file_name());
            if entry.file_type().unwrap().is_dir() {
                copy(&entry.path(), &target);
            } else {
                std::fs::copy(entry.path(), target).unwrap();
            }
        }
    }
    let dir = tempfile::tempdir().unwrap();
    copy(&repo().join("tests/golden/fixtures").join(name), dir.path());
    dir
}

/// Every write `deploy --dry-run --json` shows for `platform` in `ws`, rule
/// after rule, each `{"method", "url", "body"}`, members in their order; each
/// entry names the tenant `lab`.
fn planned_writes(ws: &Path, platform: &str) -> Vec<Json> {
    let (code, stdout, stderr) = cli(
        ws,
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            platform,
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[],
    );
    assert_eq!(code, 0, "{stdout}\n{stderr}");
    let document = Json::parse(&stdout).unwrap();
    let result = document.get("result").unwrap_or(&document);
    let mut writes = Vec::new();
    for entry in result
        .get("payloads")
        .and_then(|payloads| payloads.get(platform))
        .and_then(Json::as_array)
        .unwrap()
    {
        let Some(requests) = entry.get("api_request").and_then(Json::as_array) else {
            panic!("api_request is not the requests: {}", entry.to_compact())
        };
        assert_eq!(
            entry.get("tenant").and_then(Json::as_str),
            Some("lab"),
            "{}",
            entry.to_compact()
        );
        writes.extend(requests.iter().cloned());
    }
    writes
}

/// `url` cut in two: its scheme and authority (`https://host:port`, empty
/// for a relative URL), and the rest, as written.
fn url_parts(url: &str) -> (&str, &str) {
    let Some(scheme) = url.find("://") else {
        return ("", url);
    };
    let after = &url[scheme + 3..];
    let at = scheme + 3 + after.find('/').unwrap_or(after.len());
    (&url[..at], &url[at..])
}

/// Whether `shown`, a write's `url`, is `url`, a request's, character for
/// character: the scheme and authority (any, for a request a local stand-in
/// received), then the path, its trailing slash and percent-encoding, and
/// the query, a `<tenant-read:NAME>` placeholder standing for one path
/// segment.
fn same_url(shown: &str, url: &str) -> bool {
    let (shown_authority, shown) = url_parts(shown);
    let (authority, url) = url_parts(url);
    let stand_in = ["://localhost", "://127.0.0.1"]
        .iter()
        .any(|local| authority.contains(local));
    if shown_authority.is_empty() || (shown_authority != authority && !stand_in) {
        return false;
    }
    let Some(at) = shown.find("<tenant-read:") else {
        return shown == url;
    };
    let (head, tail) = (&shown[..at], &shown[at..]);
    let tail = tail.find('>').map_or("", |end| &tail[end + 1..]);
    let Some(rest) = url.strip_prefix(head) else {
        return false;
    };
    let segment = rest.find('/').unwrap_or(rest.len());
    segment > 0 && &rest[segment..] == tail
}

#[test]
fn a_shown_url_is_the_whole_url_sent() {
    let sent = "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/A%20b";
    assert!(same_url(sent, sent));
    // Not the path's end, nor the name as written, nor without its slash.
    assert!(!same_url("saved/searches/A b", sent));
    assert!(!same_url(
        "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/A b",
        sent
    ));
    assert!(!same_url(
        "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches",
        "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/"
    ));
    assert!(!same_url(
        "https://other.invalid:8089/servicesNS/nobody/search/saved/searches/A%20b",
        sent
    ));
    let org = "https://cbc.invalid/threathunter/watchlistmgr/v3/orgs/K";
    assert!(same_url(
        &format!("{org}/watchlists/<tenant-read:watchlist_id>"),
        &format!("{org}/watchlists/w-1")
    ));
    assert!(!same_url(
        "/threathunter/watchlistmgr/v3/orgs/K/watchlists/<tenant-read:watchlist_id>",
        &format!("{org}/watchlists/w-1")
    ));
}

/// A value as a Splunk form sends it (`json_text`).
fn form_text(value: &Json) -> String {
    value.to_text()
}

/// Whether `shown`, a write's body, is `body`, a request's: the same JSON,
/// `<send-time:timestamp>` read as `now` and a `<tenant-read:NAME>` body
/// standing for any; or, for a form (Splunk), the same pairs in order.
fn same_body(shown: &Json, body: &[u8], now: i64) -> bool {
    if shown
        .as_str()
        .is_some_and(|text| text.starts_with("<tenant-read:"))
    {
        return !body.is_empty();
    }
    if shown.is_null() {
        return body.is_empty();
    }
    if let Ok(sent) = Json::parse(&String::from_utf8_lossy(body)) {
        let mut shown = shown.clone();
        if let Some(stamp) = shown.get_mut("timestamp")
            && stamp.as_str() == Some("<send-time:timestamp>")
        {
            *stamp = Json::Int(now);
        }
        return shown == sent;
    }
    let Some(fields) = shown.as_object() else {
        return false;
    };
    let pairs: Vec<(String, String)> = url::form_urlencoded::parse(body)
        .map(|(key, value)| (key.into_owned(), value.into_owned()))
        .collect();
    let expected: Vec<(String, String)> = fields
        .iter()
        .map(|(key, value)| (key.clone(), form_text(value)))
        .collect();
    pairs == expected
}

/// A request a tenant received: method, URL and body.
type Received = (String, String, Vec<u8>);

/// The writes a tenant received (every request but reads and sign-ins), as
/// `(method, url, body)`.
fn received_writes(requests: Vec<Received>) -> Vec<Received> {
    requests
        .into_iter()
        .filter(|(method, url, _)| method != "GET" && !url.contains("/oauth2/"))
        .collect()
}

/// The dry run's writes are the writes the tenant received, in order.
fn assert_sent_as_planned(planned: &[Json], received: &[Received], now: i64) {
    let shown: Vec<String> = planned.iter().map(Json::to_compact).collect();
    let sent: Vec<String> = received
        .iter()
        .map(|(method, url, body)| format!("{method} {url} {}", String::from_utf8_lossy(body)))
        .collect();
    assert_eq!(
        planned.len(),
        received.len(),
        "planned:\n{}\nreceived:\n{}",
        shown.join("\n"),
        sent.join("\n")
    );
    for (write, (method, url, body)) in planned.iter().zip(received) {
        let shown = write.to_compact();
        let text = |key: &str| write.get(key).and_then(Json::as_str).unwrap_or_default();
        assert_eq!(text("method"), method.as_str(), "{shown}\n{url}");
        assert!(same_url(text("url"), url), "{shown}\n{url}");
        assert!(
            same_body(write.get("body").unwrap_or(&Json::Null), body, now),
            "{shown}\nreceived: {}",
            String::from_utf8_lossy(body)
        );
    }
}

/// The requests a replaying proxy received.
fn replayed(proxy: &Proxy) -> Vec<Received> {
    proxy
        .requests()
        .into_iter()
        .map(|request| (request.method, request.url, request.body.bytes()))
        .collect()
}

/// Runs the `send-<platform>` golden case's deploy of `deploy-tenants`
/// against its cassette, after its dry run: what each showed and the tenant
/// received.
fn golden_send(platform: &str, scenario: &str, variable: &str) -> (Vec<Json>, Vec<Received>) {
    let ws = fixture("deploy-tenants");
    let planned = planned_writes(ws.path(), platform);
    let text =
        std::fs::read_to_string(repo().join(format!("tests/cassettes/{scenario}.json"))).unwrap();
    let all: Vec<usize> = (0..Cassette::parse(&text).unwrap().interactions.len()).collect();
    let (proxy, env, _ca) = replay(scenario, &all, variable);
    let (sent, _) = deploy(
        ws.path(),
        platform,
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new(), "{:?}", sent.result);
    (planned, received_writes(replayed(&proxy)))
}

/// #1886: a rule whose create Graph refuses because another rule holds its
/// alert title (one 1.0.0 left under the bare uuid) fails with
/// `microsoft_defender_rule_conflict` in its row's `error`, and a delete that
/// finds no `opentide-<uuid>` says so rather than "already gone".
#[test]
fn a_defender_rule_another_rule_blocks_fails_with_its_code() {
    let scenario = "golden/deploy-defender-continues";
    let ws = fixture("deploy-tenants");
    let text =
        std::fs::read_to_string(repo().join(format!("tests/cassettes/{scenario}.json"))).unwrap();
    let all: Vec<usize> = (0..Cassette::parse(&text).unwrap().interactions.len()).collect();
    let (proxy, env, _ca) = replay(scenario, &all, "DEFENDER_CLIENT_SECRET");
    let (sent, _) = deploy(
        ws.path(),
        "microsoft_defender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new(), "{:?}", sent.result);
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let row = |uuid: &str| {
        results
            .iter()
            .find(|row| row.get("id").and_then(Json::as_str) == Some(uuid))
            .unwrap_or_else(|| panic!("no row {uuid}"))
    };
    let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
    let held = row("00000000-0000-4000-8047-0000000000d7");
    assert_eq!(text(held, "status").as_deref(), Some("failed"));
    let error = text(held, "error").unwrap_or_default();
    assert!(
        error.starts_with("microsoft_defender_rule_conflict: Graph refused to create"),
        "{error}"
    );
    let gone = row("00000000-0000-4000-8047-0000000000d5");
    assert_eq!(text(gone, "status").as_deref(), Some("skipped"));
    assert_eq!(
        text(gone, "reason").as_deref(),
        Some("no rule opentide-00000000-0000-4000-8047-0000000000d5 on the tenant")
    );
    // #3404: a rule changed on the tenant is read, then updated; one the
    // tenant holds as sent is read and not written.
    let changed = row("00000000-0000-4000-8047-0000000000d2");
    assert_eq!(text(changed, "action").as_deref(), Some("update"));
    let held_as_sent = row("00000000-0000-4000-8047-0000000000d8");
    assert_eq!(text(held_as_sent, "action").as_deref(), Some("unchanged"));
    assert_eq!(text(held_as_sent, "status").as_deref(), Some("deployed"));
    // A refusal with no code of its own keeps its message as it was.
    let refused = row("00000000-0000-4000-8047-0000000000d6");
    assert!(
        text(refused, "error")
            .unwrap_or_default()
            .starts_with("Graph refused to update"),
        "{refused:?}"
    );
}

/// #1894: a Splunk rule written under its name whose old saved search (an
/// earlier name of the rule) Splunk's stand-in tenant refuses to delete
/// fails with `splunk_renamed_search_not_deleted` leading its row's error,
/// not the refusal's message alone.
#[test]
fn a_splunk_rename_cleanup_the_tenant_refuses_fails_with_its_code() {
    use opentide_cassette::cassette::Body;
    let ws = fixture("deploy-tenants");
    let text =
        std::fs::read_to_string(repo().join("tests/cassettes/golden/deploy-splunk.json")).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    let recorded = cassette.interactions.clone();
    // The listing of the saved searches naming the created rule holds one
    // an earlier name of it left, owned by `nobody` as opentide's are.
    let at = recorded
        .iter()
        .position(|interaction| {
            interaction.request.method == "GET"
                && interaction
                    .request
                    .url
                    .ends_with("saved/searches?search=00000000-0000-4000-8047-000000000041&count=0")
        })
        .expect("the listing of the created rule's saved searches");
    let mut listed = recorded[at].clone();
    let Body::Text(feed) = &listed.response.body else {
        panic!("the listing is a feed")
    };
    let entry = &feed[feed.find("<entry>").unwrap()..feed.find("</entry>").unwrap() + 8];
    let old = entry
        .replace("Splunk create rule", "Old create rule")
        .replace("Splunk%20create%20rule", "Old%20create%20rule");
    listed.response.body = Body::Text(feed.replacen("</feed>", &format!("{old}</feed>"), 1));
    let mut delete = recorded[at].clone();
    delete.request.method = "DELETE".into();
    delete.request.url =
        "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches/Old+create+rule"
            .into();
    delete.response.status = 403;
    delete.response.body = Body::Text(
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<response>\n  <messages>\n    <msg \
         type=\"ERROR\">You do not have permission to delete this object</msg>\n  \
         </messages>\n</response>\n"
            .into(),
    );
    cassette.interactions = recorded[..at]
        .iter()
        .cloned()
        .chain([listed, delete])
        .chain(recorded[at + 1..].iter().cloned())
        .collect();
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
            .chain([("SPLUNK_TOKEN".to_owned(), SECRET.to_owned())]),
    );
    let (sent, text) = deploy(
        ws.path(),
        "splunk",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(proxy.verify(), Vec::new(), "{text}");
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results: {text}")
    };
    let created = results
        .iter()
        .find(|row| {
            row.get("id").and_then(Json::as_str) == Some("00000000-0000-4000-8047-000000000041")
        })
        .unwrap_or_else(|| panic!("{results:?}"));
    assert_eq!(
        created.get("status").and_then(Json::as_str),
        Some("failed"),
        "{text}"
    );
    let error = created
        .get("error")
        .and_then(Json::as_str)
        .unwrap_or_default();
    assert!(
        error.starts_with(
            "splunk_renamed_search_not_deleted: saved search \"Splunk create rule\" was \
             written, but \"Old create rule\""
        ),
        "{error}"
    );
}

/// A HarfangLab deployer that refuses every request as one it cannot read
/// (`harfanglab_request_invalid`, which its connector raises before any
/// request reaches the tenant).
struct HarfangLabRefusing;

impl Deployer for HarfangLabRefusing {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        use opentide_connectors::connector::DeployFailure;
        Box::pin(async move {
            Err(DeployError::rule(DeployFailure::new(
                opentide_connectors::harfanglab::REQUEST_INVALID,
                "A HarfangLab deploy request's body is {\"kind\": \"Sigma\" or \"YARA\", \
                 \"rule\": <the compiled rule>}: it is empty",
            )))
        })
    }
}

impl Platform for HarfangLabRefusing {
    fn id(&self) -> &'static str {
        "harfanglab"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

/// #1894: a HarfangLab rule its connector refuses with a code of its own
/// fails with that code leading its row's error.
#[test]
fn a_harfanglab_failure_with_its_own_code_keeps_it_in_the_row() {
    let fixture = |file: &str| {
        std::fs::read_to_string(repo().join(format!(
            "tests/golden/fixtures/deploy-tenants/objects/rules/{file}"
        )))
        .unwrap()
    };
    let ws = workspace(
        "harfanglab",
        "lab",
        "url = \"https://harfanglab.invalid\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
         source_id = \"s\"\n",
        &[("a.yaml", fixture("harfanglab-a-sigma.yaml"))],
    );
    let mut registry = Registry::new();
    registry.register(Box::new(HarfangLabRefusing)).unwrap();
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, text) = deploy(ws.path(), "harfanglab", &env, &registry, 0);
    let rows = rows(&sent);
    assert_eq!(rows.len(), 1, "{rows:?}\n{text}");
    assert_eq!(rows[0].0, "failed", "{text}");
    let error = rows[0].1.clone().unwrap_or_default();
    assert!(
        error.starts_with("harfanglab_request_invalid: A HarfangLab deploy request's body"),
        "{error}"
    );
}

#[test]
fn a_defender_dry_run_shows_the_requests_the_tenant_receives() {
    let (planned, received) = golden_send(
        "microsoft_defender",
        "golden/deploy-defender-continues",
        "DEFENDER_CLIENT_SECRET",
    );
    // Defender's dry run shows each rule's write: the PATCH of its rule id,
    // `opentide-<uuid>` (an upsert or a disablement), or the DELETE of a
    // deletion. A real run reads the rule first (#3404) and sends that
    // PATCH only when the tenant's rule differs; what follows on the
    // tenant's answer (a POST after a 404, one more PATCH after a 409) is
    // not planned. So each planned write is the first write the tenant
    // received at its URL, unless the rule was created (d1), absent (d4)
    // or held as sent (d8).
    let at = |write: &Json, key: &str| write.get(key).cloned().unwrap_or(Json::Null);
    assert_eq!(
        planned
            .iter()
            .map(|write| at(write, "method"))
            .collect::<Vec<_>>(),
        [
            "PATCH", "PATCH", "PATCH", "PATCH", "DELETE", "PATCH", "PATCH", "PATCH"
        ]
        .map(Json::str)
    );
    // #1886: every uuid here begins with a digit, which Graph refuses as an
    // id; each request names `opentide-<uuid>`.
    for (write, number) in planned
        .iter()
        .zip(["d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8"])
    {
        assert_eq!(
            write.get("url").and_then(Json::as_str),
            Some(
                format!(
                    "https://graph.microsoft.com/beta/security/rules/detectionRules/\
                     opentide-00000000-0000-4000-8047-0000000000{number}"
                )
                .as_str()
            )
        );
    }
    let mut unwritten = Vec::new();
    for write in &planned {
        let shown = write.to_compact();
        let text = |key: &str| write.get(key).and_then(Json::as_str).unwrap_or_default();
        let Some((method, _, body)) = received
            .iter()
            .find(|(_, url, _)| same_url(text("url"), url))
        else {
            unwritten.push(
                text("url")
                    .rsplit('-')
                    .next()
                    .unwrap_or_default()
                    .to_owned(),
            );
            continue;
        };
        assert_eq!(text("method"), method.as_str(), "{shown}");
        assert!(
            same_body(write.get("body").unwrap_or(&Json::Null), body, 0),
            "{shown}\nreceived: {}",
            String::from_utf8_lossy(body)
        );
    }
    assert_eq!(unwritten, ["0000000000d1", "0000000000d4", "0000000000d8"]);
}

#[test]
fn a_sentinel_one_dry_run_shows_the_requests_the_tenant_receives() {
    let (planned, received) =
        golden_send("sentinel_one", "golden/deploy-sentinel-one", "S1_API_TOKEN");
    // The tenant answers the update of the recorded rule 1800000000000000014
    // not found: nothing more is written to it, the adoption seam looks the
    // rule up by its marker (the run's one listing, none carrying it), and the
    // rule is created again (#4233, row 3b), with the body of the update.
    assert_eq!(planned.len(), 3);
    assert_eq!(received.len(), 4);
    assert_sent_as_planned(&planned, &received[..3], 0);
    let (method, url, body) = &received[3];
    assert_eq!(method, "POST");
    assert_eq!(url, &received[0].1);
    assert_eq!(body, &received[2].2);
}

#[test]
fn a_crowdstrike_dry_run_shows_the_requests_the_tenant_receives() {
    let (planned, received) = golden_send(
        "crowdstrike",
        "golden/deploy-crowdstrike",
        "CROWDSTRIKE_CLIENT_SECRET",
    );
    assert_sent_as_planned(&planned, &received, 0);
}

#[test]
fn a_splunk_dry_run_shows_the_requests_the_tenant_receives() {
    let (planned, received) = golden_send("splunk", "golden/deploy-splunk", "SPLUNK_TOKEN");
    // The creation's three writes, then the DELETE of the retired saved
    // search: a real run sends it because the tenant holds that saved search
    // (a deploy reads it first; the dry run plans what it tries).
    // The saved search created, then its settings, each update with the
    // search first, as Splunk receives them.
    assert_eq!(planned.len(), 4);
    let first = |write: &Json| {
        write
            .get("body")
            .and_then(Json::as_object)
            .and_then(|body| body.first().map(|(key, _)| key.clone()))
    };
    assert_eq!(first(&planned[1]).as_deref(), Some("search"));
    assert_eq!(first(&planned[2]).as_deref(), Some("search"));
    assert_eq!(
        planned[3].get("method").and_then(Json::as_str),
        Some("DELETE")
    );
    assert_sent_as_planned(&planned, &received, 0);
}

#[test]
fn a_carbon_black_dry_run_shows_the_requests_the_tenant_receives() {
    let ws = cbc_workspace();
    let planned = planned_writes(ws.path(), "carbon_black_cloud");
    // The report, stamped at send time, then the watchlist the deploy reads.
    let body = |write: &Json| write.get("body").cloned().unwrap_or(Json::Null);
    assert_eq!(
        body(&planned[0]).get("timestamp"),
        Some(&Json::str("<send-time:timestamp>"))
    );
    assert_eq!(body(&planned[1]), Json::str("<tenant-read:watchlist>"));
    let (proxy, env, _ca) = replay("carbon_black/deploy", &[0, 1, 2, 3], "CBC_TOKEN");
    let (sent, _) = deploy(
        ws.path(),
        "carbon_black_cloud",
        &env,
        &opentide_connectors::builtin(),
        CBC_NOW,
    );
    assert_eq!(proxy.verify(), Vec::new());
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)]);
    assert_sent_as_planned(&planned, &received_writes(replayed(&proxy)), CBC_NOW);
}

#[test]
fn a_harfanglab_dry_run_shows_the_requests_the_tenant_receives() {
    use wiremock::matchers::any;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(any())
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(HARFANGLAB_STORED))
            .mount(&server),
    );
    rt.block_on(harfanglab_yara(&server, &[], "yara-1"));
    let sigma = |status: &str| {
        format!(
            "  harfanglab:\n    status: {status}\n    sigma:\n      logsource:\n        \
             category: process_creation\n        product: windows\n      selections:\n        \
             - name: selection\n          field: Image\n          value: cmd.exe\n      \
             condition: selection\n"
        )
    };
    let yara = "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        context: [file]\n        os: \
                Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n";
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
            server.uri()
        ),
        &[
            (
                "a.yaml",
                rule(
                    "Sigma rule",
                    "00000000-0000-4000-8003-0000000000b1",
                    "A.",
                    &sigma("STAGING"),
                ),
            ),
            (
                "b.yaml",
                rule(
                    "YARA file",
                    "00000000-0000-4000-8003-0000000000b2",
                    "B.",
                    yara,
                ),
            ),
            (
                "c.yaml",
                rule(
                    "Gone Sigma",
                    "00000000-0000-4000-8003-0000000000b3",
                    "C.",
                    &sigma("REMOVED"),
                ),
            ),
        ],
    );
    let planned = planned_writes(ws.path(), "harfanglab");
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None); 3]);
    let received = rt
        .block_on(server.received_requests())
        .unwrap()
        .into_iter()
        // The lookup by marker is a read: the dry run plans writes.
        .filter(|request| request.method.as_str() != "GET")
        .map(|request| {
            (
                request.method.as_str().to_owned(),
                request.url.to_string(),
                request.body,
            )
        })
        .collect();
    assert_sent_as_planned(&planned, &received_writes(received), 0);
}

/// The dry run, with no variable set, of the `deploy-tenants` fixture rule
/// `file` (or `text`) on `platform` with one tenant, `lab`, of `setup`: its
/// exit code and the rule's payload entry.
fn dry_run_entry(platform: &str, setup: &str, file: &str, text: Option<String>) -> (i32, Json) {
    let text = text.unwrap_or_else(|| {
        std::fs::read_to_string(
            repo()
                .join("tests/golden/fixtures/deploy-tenants/objects/rules")
                .join(file),
        )
        .unwrap()
    });
    let ws = workspace(platform, "lab", setup, &[(file, text)]);
    let (code, stdout, stderr) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            platform,
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
        ],
        &[],
    );
    let document = Json::parse(&stdout).unwrap_or_else(|_| panic!("{stdout}\n{stderr}"));
    let result = document.get("result").unwrap_or(&document);
    let entry = result
        .get("payloads")
        .and_then(|payloads| payloads.get(platform))
        .and_then(Json::as_array)
        .and_then(|entries| entries.first())
        .cloned()
        .unwrap_or_else(|| panic!("{stdout}"));
    (code, entry)
}

/// The `n`th write of a payload entry, its `key`.
fn write_at(entry: &Json, n: usize, key: &str) -> Json {
    entry
        .get("api_request")
        .and_then(Json::as_array)
        .and_then(|writes| writes.get(n))
        .and_then(|write| write.get(key))
        .cloned()
        .unwrap_or_else(|| panic!("{}", entry.to_compact()))
}

/// The `setup` keys the entry's `unresolved` lists.
fn unresolved_setup(entry: &Json) -> Vec<Json> {
    entry
        .get("unresolved")
        .and_then(|unresolved| unresolved.get("setup"))
        .and_then(Json::as_array)
        .cloned()
        .unwrap_or_default()
}

// A setup value that names a variable is a placeholder in a dry run, which
// resolves none and needs no credential: a CrowdStrike tenant's `api =
// "$CS_API"` once failed the dry run with "Invalid API Domain" (#1719).
#[test]
fn a_dry_run_shows_a_crowdstrike_setup_variable_as_a_placeholder() {
    let (code, entry) = dry_run_entry(
        "crowdstrike",
        "api = \"$CS_API\"\ncustomer_id = \"${CS_CUSTOMER}\"\nclient_id = \"id\"\n\
         client_secret = \"$CS_SECRET\"\n",
        "crowdstrike-a-create.yaml",
        None,
    );
    assert_eq!(code, 0, "{}", entry.to_compact());
    assert_eq!(entry.get("tenant"), Some(&Json::str("lab")));
    assert_eq!(
        write_at(&entry, 0, "url"),
        Json::str("<tenant:api>/correlation-rules/entities/rules/v1")
    );
    assert_eq!(
        write_at(&entry, 0, "body").get("customer_id"),
        Some(&Json::str("<tenant:customer_id>"))
    );
    assert_eq!(
        unresolved_setup(&entry),
        ["api", "customer_id"].map(Json::str)
    );
}

#[test]
fn a_dry_run_shows_a_sentinel_one_setup_variable_as_a_placeholder() {
    let (code, entry) = dry_run_entry(
        "sentinel_one",
        "url = \"$S1_URL\"\naccount_id = \"$S1_ACCOUNT\"\napi_token = \"$S1_API_TOKEN\"\n",
        "sentinel-one-a-create.yaml",
        None,
    );
    assert_eq!(code, 0, "{}", entry.to_compact());
    assert_eq!(
        write_at(&entry, 0, "url"),
        Json::str("<tenant:url>/web/api/v2.1/cloud-detection/rules")
    );
    assert_eq!(
        write_at(&entry, 0, "body")
            .get("filter")
            .and_then(|filter| filter.get("accountIds"))
            .cloned(),
        Some(Json::Array(vec![Json::str("<tenant:account_id>")]))
    );
    assert_eq!(
        unresolved_setup(&entry),
        ["url", "account_id"].map(Json::str)
    );
}

#[test]
fn a_dry_run_shows_carbon_black_and_harfanglab_setup_variables_as_placeholders() {
    let (code, entry) = dry_run_entry(
        "carbon_black_cloud",
        "url = \"$CBC_URL\"\norg_key = \"$CBC_ORG_KEY\"\ntoken = \"$CBC_TOKEN\"\n\
         watchlist = \"Detections\"\n",
        "lucene.yaml",
        Some(rule(
            "Carbon Black Lucene Rule",
            "00000000-0000-4000-8003-000000000005",
            "A rule.",
            "  carbon_black_cloud:\n    status: STAGING\n    query: process_name:cmd.exe\n",
        )),
    );
    assert_eq!(code, 0, "{}", entry.to_compact());
    assert_eq!(
        write_at(&entry, 0, "url"),
        Json::str("<tenant:url>/threathunter/watchlistmgr/v3/orgs/<tenant:org_key>/reports")
    );
    assert_eq!(unresolved_setup(&entry), ["url", "org_key"].map(Json::str));
    let (code, entry) = dry_run_entry(
        "harfanglab",
        "url = \"$HL_URL\"\napi_token = \"$HL_TOKEN\"\nsource_id = \"src-0001\"\n",
        "harfanglab-a-sigma.yaml",
        None,
    );
    assert_eq!(code, 0, "{}", entry.to_compact());
    let url = write_at(&entry, 0, "url");
    assert!(
        url.as_str()
            .is_some_and(|url| url.starts_with("<tenant:url>/api/data/threat_intelligence/")),
        "{}",
        entry.to_compact()
    );
    assert_eq!(unresolved_setup(&entry), [Json::str("url")]);
}

// Splunk's writes go to the whole URL a deploy sends to (#1719): a variable
// is a placeholder in it, and the port and app default as the deploy's do.
// A setting the deploy reads as written still refuses a variable, with the
// deploy's own error.
#[test]
fn a_splunk_dry_run_shows_the_url_with_a_setup_variable_as_a_placeholder() {
    let (code, entry) = dry_run_entry(
        "splunk",
        "url = \"$SPLUNK_HOST\"\ntoken = \"$SPLUNK_TOKEN\"\n",
        "splunk-a-create.yaml",
        None,
    );
    assert_eq!(code, 0, "{}", entry.to_compact());
    let searches = "https://<tenant:url>:8089/servicesNS/nobody/search/saved/searches/";
    assert_eq!(write_at(&entry, 0, "url"), Json::str(searches));
    assert_eq!(
        write_at(&entry, 1, "url"),
        Json::str(format!("{searches}Splunk%20create%20rule"))
    );
    assert_eq!(unresolved_setup(&entry), [Json::str("url")]);
    let (code, entry) = dry_run_entry(
        "splunk",
        "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\nenterprise_security = \"$ES\"\n",
        "splunk-a-create.yaml",
        None,
    );
    assert_eq!(code, 1, "{}", entry.to_compact());
    assert!(
        entry
            .get("error")
            .and_then(Json::as_str)
            .is_some_and(|error| error.contains("enterprise_security is the placeholder \"$ES\"")),
        "{}",
        entry.to_compact()
    );
}

/// The summary's `skipped` counts the rows the run skipped (a rule no
/// tenant takes) besides the rules a status left out of the plan, which
/// once replaced them (#1653).
#[test]
fn the_summary_counts_skipped_rows_and_rules_left_out() {
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[
            (
                "a.yaml",
                rule(
                    "Elsewhere",
                    "00000000-0000-4000-8047-000000000923",
                    "A rule.",
                    "  splunk:\n    status: STAGING\n    query: index=main\n    tenants: [other]\n",
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Released",
                    "00000000-0000-4000-8047-000000000924",
                    "A rule.",
                    "  splunk:\n    status: PRODUCTION\n    query: index=main\n",
                ),
            ),
        ],
    );
    let (registry, _) = scripted("splunk", Vec::new());
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("splunk".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_with(
        ws.path(),
        &args,
        &Env::from_pairs(Vec::<(String, String)>::new()),
        &registry,
        0,
    );
    assert_eq!(rows(&sent), [("skipped".to_owned(), None)], "{text}");
    assert_eq!(
        summary(&sent, "skipped"),
        Some(&Json::Int(2)),
        "{:?}",
        sent.result
    );
}

/// The tenant setup on the stand-in at `uri` and the rule text of
/// `platform`, for `a_tenant_that_signs_in_then_refuses_the_first_rule_fails_before_any_rule`.
fn signed_in_case(platform: &str, uri: &str) -> (String, String) {
    let (setup, block) = match platform {
        "exabeam" => (
            format!(
                "region = \"eu\"\nclient_id = \"c\"\nclient_secret = \"$OPENTIDE_TEST_SECRET\"\napi_url = \"{uri}/\"\n"
            ),
            EXABEAM_BLOCK.to_owned(),
        ),
        "google_secops" => (
            format!(
                "ssl = false\nproject = \"p\"\nlocation = \"eu\"\ninstance = \"i\"\nendpoint = \"{uri}\"\n"
            ),
            String::new(),
        ),
        "graylog" => (
            format!("url = \"{uri}\"\ntoken = \"$OPENTIDE_TEST_SECRET\"\n"),
            graylog_block("STAGING", "EventID:1"),
        ),
        _ => (
            format!(
                "url = \"{uri}\"\nelasticsearch_url = \"{uri}\"\napi_key = \"$OPENTIDE_TEST_SECRET\"\nindex = [\"logs-*\"]\n"
            ),
            elastic_block("STAGING", ""),
        ),
    };
    let text = if platform == "google_secops" {
        std::fs::read_to_string(
            repo().join("tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml"),
        )
        .unwrap()
    } else {
        rule(
            "A rule",
            "00000000-0000-4000-8099-000000000931",
            "A.",
            &block,
        )
    };
    (setup, text)
}

/// A tenant that signs in, then refuses or cannot answer the first rule's
/// first write, has taken nothing: its rules are `not attempted` (#1701).
/// The sign-in and the read-only checks before the write (Elasticsearch's,
/// Graylog's query check, Google SecOps' `verifyRuleText`) do not count as
/// a rule sent. Exabeam and Google SecOps sign in before the first rule.
#[test]
fn a_tenant_that_signs_in_then_refuses_the_first_rule_fails_before_any_rule() {
    use wiremock::matchers::{method, path_regex};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let mut failed = Vec::new();
    for platform in ["exabeam", "google_secops", "graylog", "elastic"] {
        let server = rt.block_on(wiremock::MockServer::start());
        let uri = server.uri();
        rt.block_on(async {
            let ok = |body: serde_json::Value| {
                wiremock::ResponseTemplate::new(200).set_body_json(body)
            };
            for (verb, route, answer) in [
                ("POST", "^/auth/v1/token$", serde_json::json!({"access_token": "t", "expires_in": 3600})),
                ("POST", "^/token$", serde_json::json!({"access_token": "t", "expires_in": 3600})),
                ("POST", ":verifyRuleText$", serde_json::json!({"success": true, "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]})),
                ("GET", "^/api/$", serde_json::json!({"version": "7.2.1"})),
                ("POST", "^/api/search/validate$", serde_json::json!({"status": "OK"})),
                ("GET", "/_field_caps$", serde_json::json!({"indices": ["logs-1"], "fields": {}})),
                ("POST", "^/_query$", serde_json::json!({"columns": [], "values": []})),
            ] {
                wiremock::Mock::given(method(verb))
                    .and(path_regex(route))
                    .respond_with(ok(answer))
                    .mount(&server)
                    .await;
            }
            // Every other request: the tenant refuses the credentials.
            wiremock::Mock::given(path_regex(".*"))
                .respond_with(wiremock::ResponseTemplate::new(401))
                .mount(&server)
                .await;
        });
        let (setup, text) = signed_in_case(platform, &uri);
        let ws = workspace(platform, "lab", &setup, &[("a.yaml", text)]);
        let adc = ws.path().join("adc.json");
        std::fs::write(
            &adc,
            format!(
                r#"{{"type": "authorized_user", "client_id": "c", "client_secret": "s",
                    "refresh_token": "r", "token_uri": "{uri}/token"}}"#
            ),
        )
        .unwrap();
        let env = Env::from_pairs([
            ("OPENTIDE_TEST_SECRET".to_owned(), SECRET.to_owned()),
            (
                "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
                adc.display().to_string(),
            ),
        ]);
        let (sent, text) = deploy(
            ws.path(),
            platform,
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        let checked = std::panic::catch_unwind(|| {
            let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
            assert_eq!(statuses, ["not_attempted"], "{platform}: {text}");
            assert_eq!(sent.result.exit, ExitCode::Failure, "{platform}");
        });
        if checked.is_err() {
            failed.push(platform);
        }
    }
    assert!(failed.is_empty(), "failed on {failed:?}");
}

/// Google SecOps signs in, then its instance cannot be reached: nothing was
/// sent, so its rule is `not attempted` (#1701).
#[test]
fn a_secops_tenant_signed_in_but_unreachable_fails_before_any_rule() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/token"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"access_token": "t", "expires_in": 3600})),
            )
            .expect(1)
            .mount(&server),
    );
    let setup = "ssl = false\nproject = \"p\"\nlocation = \"eu\"\ninstance = \"i\"\nendpoint = \"http://127.0.0.1:9\"\n";
    let text = std::fs::read_to_string(
        repo().join("tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml"),
    )
    .unwrap();
    let ws = workspace("google_secops", "lab", setup, &[("a.yaml", text)]);
    let adc = ws.path().join("adc.json");
    std::fs::write(
        &adc,
        format!(
            r#"{{"type": "authorized_user", "client_id": "c", "client_secret": "s",
                "refresh_token": "r", "token_uri": "{}/token"}}"#,
            server.uri()
        ),
    )
    .unwrap();
    let env = Env::from_pairs([(
        "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
        adc.display().to_string(),
    )]);
    let (sent, _) = deploy(
        ws.path(),
        "google_secops",
        &env,
        &opentide_connectors::builtin_with(&opentide_connectors::Environment::from_pairs(
            env.iter(),
        )),
        0,
    );
    rt.block_on(server.verify());
    assert_failed_before_any_rule(&sent, "google_secops", "lab", "");
}

/// A write that left and got no answer (the connection closed once the
/// request was sent) may have landed: the rule it came on stays `failed`,
/// never `not attempted`, even as the tenant's first (#1701).
#[test]
fn a_first_write_whose_connection_dropped_stays_failed() {
    use std::io::{Read as _, Write as _};
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            // Read the request. The listing that looks a rule up by its marker
            // (#4233) is answered, with an empty page; a write is closed
            // without an answer.
            let mut buffer = vec![0_u8; 65536];
            let read = stream.read(&mut buffer).unwrap_or(0);
            if buffer[..read].starts_with(b"GET ") {
                let body = r#"{"data":[],"pagination":{"nextCursor":null}}"#;
                let _ = write!(
                    stream,
                    "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\nconnection: close\r\n\
                     content-length: {}\r\n\r\n{body}",
                    body.len()
                );
            }
        }
    });
    let setup =
        format!("url = \"http://{address}\"\naccount_id = 1001\napi_token = \"$S1_API_TOKEN\"\n");
    let ws = workspace(
        "sentinel_one",
        "lab",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "First rule",
                    "00000000-0000-4000-8099-000000000941",
                    "A.",
                    &s1_block("STAGING"),
                ),
            ),
            (
                "b.yaml",
                rule(
                    "Second rule",
                    "00000000-0000-4000-8099-000000000942",
                    "B.",
                    &s1_block("STAGING"),
                ),
            ),
        ],
    );
    let env = Env::from_pairs([("S1_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, text) = deploy(
        ws.path(),
        "sentinel_one",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses[0], "failed", "{text}");
}

/// Bitdefender's first rule is an update whose call got no answer (the
/// connection closed once the request was read): the connector reports the
/// tenant unreachable, but the update may have landed, so the rule stays
/// `failed` and only the rules after it are `not attempted` (#1701). The
/// connector's test `an_update_with_no_answer_counts_as_a_write_the_tenant_may_have_taken`
/// holds the same for a timeout.
#[test]
fn a_bitdefender_first_update_with_no_answer_stays_failed() {
    use std::io::Read as _;
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut buffer = vec![0_u8; 65536];
            let _ = stream.read(&mut buffer);
        }
    });
    let setup = format!(
        "ssl = false\nurl = \"http://{address}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n"
    );
    let ws = stated(
        "bitdefender",
        &setup,
        &[
            (
                "a.yaml",
                "00000000-0000-4000-8099-000000000971",
                bitdefender_block(false),
                "aaaaaaaaaaaaaaaaaaaaaaaa",
            ),
            (
                "b.yaml",
                "00000000-0000-4000-8099-000000000972",
                bitdefender_block(false),
                "bbbbbbbbbbbbbbbbbbbbbbbb",
            ),
        ],
    );
    let env = Env::from_pairs([("GRAVITYZONE_API_KEY".to_owned(), "key".to_owned())]);
    let (sent, text) = deploy(
        ws.path(),
        "bitdefender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["failed", "not_attempted"], "{text}");
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    assert_eq!(failures.len(), 1, "{failures:?}");
    assert_eq!(
        failures[0].get("id"),
        Some(&Json::str("00000000-0000-4000-8099-000000000971")),
        "{failures:?}"
    );
}

/// A tenant failure on a later rule, after an earlier rule was sent and
/// refused on its own, is a failure on a rule: that rule is `failed` and
/// the rest `not attempted` (#1701).
#[test]
fn a_tenant_failure_after_a_rule_was_sent_fails_its_rule() {
    use wiremock::matchers::method;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        // The listing that looks a rule up by its marker (#4233): no rule has one.
        wiremock::Mock::given(method("GET"))
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_body_json(
                    serde_json::json!({"data": [], "pagination": {"nextCursor": null}}),
                ),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .respond_with(
                wiremock::ResponseTemplate::new(400)
                    .set_body_json(serde_json::json!({"errors": [{"title": "invalid"}]})),
            )
            .up_to_n_times(1)
            .with_priority(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .respond_with(
                wiremock::ResponseTemplate::new(401)
                    .set_body_json(serde_json::json!({"errors": [{"title": "Unauthorized"}]})),
            )
            .mount(&server)
            .await;
    });
    let setup = format!(
        "url = \"{}\"\naccount_id = 1001\napi_token = \"$S1_API_TOKEN\"\n",
        server.uri()
    );
    let rules: Vec<(String, String)> = (1..=3)
        .map(|n| {
            (
                format!("r{n}.yaml"),
                rule(
                    &format!("Rule {n}"),
                    &format!("00000000-0000-4000-8099-00000000095{n}"),
                    "A.",
                    &s1_block("STAGING"),
                ),
            )
        })
        .collect();
    let refs: Vec<(&str, String)> = rules.iter().map(|(f, t)| (f.as_str(), t.clone())).collect();
    let ws = workspace("sentinel_one", "lab", &setup, &refs);
    let env = Env::from_pairs([("S1_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, text) = deploy(
        ws.path(),
        "sentinel_one",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["failed", "failed", "not_attempted"], "{text}");
}

/// Kibana answering the first rule's lookup (a `GET`) with a gateway's
/// 503, retried, has taken nothing: the tenant failed before any rule and
/// its rule is `not attempted` (#1701).
#[test]
fn an_elastic_gateway_error_on_the_first_lookup_fails_before_any_rule() {
    use wiremock::matchers::{method, path_regex};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path_regex("/api/detection_engine/rules$"))
            .respond_with(wiremock::ResponseTemplate::new(503).set_body_string("<html>down</html>"))
            .mount(&server)
            .await;
    });
    let ws = elastic_workspace(
        &server.uri(),
        &[(
            "a.yaml",
            "First rule",
            "00000000-0000-4000-8099-000000000961",
            elastic_block("STAGING", ""),
        )],
    );
    let env = Env::from_pairs([("ELASTIC_API_KEY".to_owned(), "key".to_owned())]);
    let (sent, text) = deploy(
        ws.path(),
        "elastic",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["not_attempted"], "{text}");
}

/// A tenant that refuses the key on its first request is listed with the
/// connector's own words, not the row's described ones (`elastic tenant`
/// before them): the run's `failures` keep what they said.
#[test]
fn an_elastic_tenant_refusing_the_key_is_listed_in_the_connectors_words() {
    use wiremock::matchers::method;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .respond_with(wiremock::ResponseTemplate::new(401))
            .mount(&server),
    );
    let ws = elastic_workspace(
        &server.uri(),
        &[(
            "a.yaml",
            "First rule",
            "00000000-0000-4000-8099-000000000962",
            elastic_block("STAGING", ""),
        )],
    );
    let env = Env::from_pairs([("ELASTIC_API_KEY".to_owned(), "key".to_owned())]);
    let (sent, text) = deploy(
        ws.path(),
        "elastic",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures: {text}")
    };
    let error = failures[0].get("error").and_then(Json::as_str).unwrap();
    assert!(error.contains("auth error: HTTP 401"), "{error}");
    assert!(!error.starts_with("elastic tenant"), "{error}");
}

/// A rule that has a skipped row (its Splunk block, which no tenant takes)
/// and a block a status left out (its Sentinel block) counts once in the
/// summary's `skipped`.
#[test]
fn the_summary_counts_a_skipped_rule_once() {
    let uuid = "00000000-0000-4000-8047-000000000925";
    let block = format!(
        "  splunk:\n    status: STAGING\n    query: index=main\n    tenants: [other]\n{}",
        SENTINEL_STAGING.replace("status: STAGING", "status: PRODUCTION")
    );
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("a.yaml", rule("Both", uuid, "A rule.", &block))],
    );
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/sentinel.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"soc\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n{SENTINEL_SETUP}"
        ),
    )
    .unwrap();
    let (registry, _) = scripted("splunk", Vec::new());
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        ..Args::default()
    };
    let (sent, text) = deploy_with(
        ws.path(),
        &args,
        &Env::from_pairs(Vec::<(String, String)>::new()),
        &registry,
        0,
    );
    let Json::Array(left) = value(&sent, "skipped") else {
        panic!("{:?}", sent.result)
    };
    assert_eq!(left.len(), 1, "the Sentinel block is left out: {left:?}");
    assert_eq!(
        summary(&sent, "skipped"),
        Some(&Json::Int(1)),
        "{text}\n{:?}",
        sent.result
    );
}

/// A Splunk tenant that answers an update with one old copy deleted, and a
/// delete with a cleanup that failed after one old copy was deleted; it
/// keeps each request's name, operation and body.
struct SplunkCleanup {
    seen: Mutex<Vec<(String, Operation, String)>>,
}

impl Deployer for SplunkCleanup {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        use opentide_connectors::connector::{DeployFailure, DeployWarning};
        use opentide_connectors::splunk::{RENAMED_CLEANUP_FAILED, RENAMED_DELETED};
        self.seen.lock().unwrap().push((
            request.rule_id.clone(),
            request.operation,
            String::from_utf8_lossy(&request.body).into_owned(),
        ));
        let operation = request.operation;
        Box::pin(async move {
            if operation == Operation::Delete {
                Err(DeployError::rule(DeployFailure::new(
                    RENAMED_CLEANUP_FAILED,
                    "saved search \"Retired\" was deleted (or already absent), but \"Old B 2\" \
                     could not be deleted",
                ))
                .with_partial(DeployOutcome::new(None, operation).with_warnings(vec![
                    DeployWarning::new(RENAMED_DELETED, "Old B 1").unraised(),
                ])))
            } else {
                Ok(
                    DeployOutcome::new(Some("Kept".into()), operation).with_warnings(vec![
                        DeployWarning::new(RENAMED_DELETED, "Old A").unraised(),
                    ]),
                )
            }
        })
    }
}

struct SplunkCleanupPlatform(&'static SplunkCleanup);

impl Platform for SplunkCleanupPlatform {
    fn id(&self) -> &'static str {
        "splunk"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// A retired Splunk rule's request names the rule (its description, whose
/// last line is `opentide rule <uuid>`), so the connector can delete the
/// copies an earlier name left; and the old saved searches a cleanup
/// deleted are listed under `removed`, on a deployed row and on a row whose
/// cleanup failed part way (#1657).
#[test]
fn a_splunk_retirement_names_the_rule_and_removed_survives_a_failed_cleanup() {
    const KEPT: &str = "00000000-0000-4000-8047-000000000a01";
    const RETIRED: &str = "00000000-0000-4000-8047-000000000a02";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[
            ("a.yaml", rule("Kept", KEPT, "A rule.", SPLUNK_BLOCK)),
            (
                "b.yaml",
                rule(
                    "Retired",
                    RETIRED,
                    "A retired rule.",
                    "  splunk:\n    status: REMOVED\n    query: index=main\n",
                ),
            ),
        ],
    );
    let deployer: &'static SplunkCleanup = Box::leak(Box::new(SplunkCleanup {
        seen: Mutex::new(Vec::new()),
    }));
    let mut registry = Registry::new();
    registry
        .register(Box::new(SplunkCleanupPlatform(deployer)))
        .unwrap();
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        platform: Some("splunk".into()),
        all: true,
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let (sent, text) = deploy_with(
        ws.path(),
        &args,
        &Env::from_pairs([("X", "y")]),
        &registry,
        0,
    );
    let seen = deployer.seen.lock().unwrap().clone();
    let retired = seen
        .iter()
        .find(|(name, ..)| name == "Retired")
        .unwrap_or_else(|| panic!("{seen:?}\n{text}"));
    assert_eq!(retired.1, Operation::Delete);
    let body: serde_json::Value = serde_json::from_str(&retired.2).unwrap();
    assert_eq!(
        body["description"].as_str(),
        Some(format!("A retired rule.\n\nopentide rule {RETIRED}").as_str()),
        "{body}"
    );
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results: {text}")
    };
    let row = |uuid: &str| {
        results
            .iter()
            .find(|row| row.get("id").and_then(Json::as_str) == Some(uuid))
            .unwrap_or_else(|| panic!("no row for {uuid}: {results:?}"))
    };
    let removed = |uuid: &str| -> Vec<String> {
        match row(uuid).get("removed") {
            Some(Json::Array(names)) => names
                .iter()
                .map(|name| name.as_str().unwrap().to_owned())
                .collect(),
            _ => Vec::new(),
        }
    };
    assert_eq!(
        row(KEPT).get("status").and_then(Json::as_str),
        Some("deployed")
    );
    assert_eq!(removed(KEPT), ["Old A"]);
    assert_eq!(
        row(RETIRED).get("status").and_then(Json::as_str),
        Some("failed"),
        "{text}"
    );
    assert_eq!(removed(RETIRED), ["Old B 1"]);
}

/// A cassette of the Sentinel sign-in, the `GET` of the one rule the
/// `deploy-tenants` workspace deploys (answered `status` with `held`) and,
/// when `put`, the `PUT` of its planned body (OT-3).
fn sentinel_read_replay(
    planned: &Json,
    status: u16,
    held: Option<&Json>,
    put: bool,
) -> (Proxy, Env, tempfile::NamedTempFile) {
    let text =
        std::fs::read_to_string(repo().join("tests/cassettes/sentinel/deploy.json")).unwrap();
    let mut cassette = Cassette::parse(&text).unwrap();
    let body = planned.to_compact();
    let at = |index: usize, rule: &str| {
        let mut interaction = cassette.interactions[index].clone();
        interaction.request.url = interaction
            .request
            .url
            .replace("soc%20workspace", "soc")
            .replace("00000000-0000-4000-8003-000000000001", rule);
        interaction
    };
    let deployed = "00000000-0000-4000-8047-000000000071";
    let mut read = at(6, deployed);
    read.request.method = "GET".into();
    read.response.status = status;
    read.response.body =
        opentide_cassette::cassette::Body::Text(held.map(Json::to_compact).unwrap_or_default());
    let mut interactions = vec![at(0, deployed), at(1, deployed), read];
    if put {
        let mut write = at(2, deployed);
        write.request.body = opentide_cassette::cassette::Body::Text(body);
        interactions.push(write);
    }
    // The workspace's other rule is retired: read, held, then a `DELETE` ARM
    // answers 200.
    let retired = "00000000-0000-4000-8047-000000000072";
    let mut held_retired = at(6, retired);
    held_retired.request.method = "GET".into();
    held_retired.response.body = opentide_cassette::cassette::Body::Text("{}".into());
    interactions.push(held_retired);
    interactions.push(at(6, retired));
    cassette.interactions = interactions;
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
            .chain([("AZURE_CLIENT_SECRET".to_owned(), SECRET.to_owned())]),
    );
    (proxy, env, ca)
}

/// The action of the one result row.
fn only_action(sent: &Sent) -> String {
    let Json::Array(results) = value(sent, "results") else {
        panic!("no results")
    };
    // The deployed rule's row; the other rule is retired.
    let row = results
        .iter()
        .find(|row| {
            row.get("id").and_then(Json::as_str) == Some("00000000-0000-4000-8047-000000000071")
        })
        .unwrap();
    row.get("action")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

#[test]
fn sentinel_reports_what_arm_did_for_a_rule_it_read_first() {
    let ws = fixture("deploy-tenants");
    let (code, stdout, stderr) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            "sentinel",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[],
    );
    assert_eq!(code, 0, "{stdout}\n{stderr}");
    let document = Json::parse(&stdout).unwrap();
    let result = document.get("result").unwrap_or(&document);
    let payloads = result
        .get("payloads")
        .and_then(|p| p.get("sentinel"))
        .and_then(Json::as_array)
        .unwrap();
    // The body a deploy sends is the dry run's `api_request`.
    let sent_body = payloads
        .iter()
        .find(|p| {
            p.get("uuid").and_then(Json::as_str) == Some("00000000-0000-4000-8047-000000000071")
        })
        .and_then(|p| p.get("api_request"))
        .unwrap()
        .clone();
    let planned = [sent_body.clone()];

    // Not there: a create, written once.
    let (proxy, env, _ca) = sentinel_read_replay(&planned[0], 404, None, true);
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &sentinel_registry(), 0);
    assert_eq!(proxy.verify(), Vec::new(), "{:?}", sent.result);
    assert_eq!(only_action(&sent), "create");

    // Held as sent, with what ARM adds: unchanged, deployed, nothing written.
    let mut held = sent_body.clone();
    held.as_object_mut()
        .unwrap()
        .insert("etag".into(), Json::str("\"e\""));
    let (proxy, env, _ca) = sentinel_read_replay(&planned[0], 200, Some(&held), false);
    let (sent, stderr) = deploy(ws.path(), "sentinel", &env, &sentinel_registry(), 0);
    assert_eq!(proxy.verify(), Vec::new(), "{:?}", sent.result);
    assert_eq!(only_action(&sent), "unchanged");
    assert!(
        sent.result
            .message
            .as_deref()
            .is_some_and(|message| message.contains("1 deleted, 1 unchanged")),
        "{:?}",
        sent.result
    );
    assert!(stderr.contains("unchanged"), "{stderr}");

    // Held with another name: an update.
    let mut other = sent_body;
    other
        .get_mut("properties")
        .unwrap()
        .as_object_mut()
        .unwrap()
        .insert("displayName".into(), Json::str("another name"));
    let (proxy, env, _ca) = sentinel_read_replay(&planned[0], 200, Some(&other), true);
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &sentinel_registry(), 0);
    assert_eq!(proxy.verify(), Vec::new(), "{:?}", sent.result);
    assert_eq!(only_action(&sent), "update");
}

/// A `DISABLED` rule the workspace holds enabled is written, and the row
/// keeps the plan's `disable` rather than an `update` (OT-3).
#[test]
fn sentinel_a_disabled_rule_held_enabled_is_written_and_stays_a_disable() {
    let ws = fixture("deploy-tenants");
    let file = ws.path().join("objects/rules/sentinel-a-create.yaml");
    let text = std::fs::read_to_string(&file).unwrap();
    assert!(text.contains("status: STAGING"), "{text}");
    std::fs::write(&file, text.replace("status: STAGING", "status: DISABLED")).unwrap();
    let (code, stdout, stderr) = cli(
        ws.path(),
        &[
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            "sentinel",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
        ],
        &[],
    );
    assert_eq!(code, 0, "{stdout}\n{stderr}");
    let document = Json::parse(&stdout).unwrap();
    let result = document.get("result").unwrap_or(&document);
    let sent_body = result
        .get("payloads")
        .and_then(|p| p.get("sentinel"))
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .find(|p| {
            p.get("uuid").and_then(Json::as_str) == Some("00000000-0000-4000-8047-000000000071")
        })
        .and_then(|p| p.get("api_request"))
        .unwrap()
        .clone();
    assert_eq!(
        sent_body.get("properties").and_then(|p| p.get("enabled")),
        Some(&Json::Bool(false)),
        "{}",
        sent_body.to_compact()
    );
    let mut held = sent_body.clone();
    held.get_mut("properties")
        .unwrap()
        .as_object_mut()
        .unwrap()
        .insert("enabled".into(), Json::Bool(true));
    let (proxy, env, _ca) = sentinel_read_replay(&sent_body, 200, Some(&held), true);
    let args = Args {
        strategies: vec!["RELEASE".into()],
        all: true,
        platform: Some("sentinel".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let (sent, _) = deploy_with(ws.path(), &args, &env, &sentinel_registry(), 0);
    assert_eq!(proxy.verify(), Vec::new(), "{:?}", sent.result);
    assert_eq!(only_action(&sent), "disable");
}

// #1721: the body a deploy sends is compiled from the tenant's `setup` with
// each `$NAME` replaced by what the variable holds. The `deploy-tenants`
// fixture's tenants are rewritten to name a variable where they wrote the
// value, and the cassette recorded with the value written out is replayed: it
// holds only when the body carries the value, never the text `$NAME`.

/// What a deploy of the `deploy-tenants` fixture's `platform` gave.
#[derive(Debug, PartialEq)]
struct Outcome {
    /// The cassette's mismatches: the requests the tenant did not expect.
    mismatches: Vec<String>,
    /// Each row's status and error.
    rows: Vec<(String, Option<String>)>,
    /// The writes the tenant received.
    writes: Vec<Received>,
    /// Every request the tenant received (a Carbon Black report goes out
    /// after reads it makes).
    requests: Vec<Received>,
}

/// Deploys the `deploy-tenants` fixture's `platform` against `scenario`, its
/// setup line `from` rewritten as `to` (when given), with the sign-in
/// variable and `variables` set.
fn deployed_tenants(
    platform: &str,
    scenario: &str,
    sign_in: &str,
    rewrite: Option<(&str, &str)>,
    variables: &[(&str, &str)],
) -> Outcome {
    let ws = fixture("deploy-tenants");
    if let Some((from, to)) = rewrite {
        let file = ws.path().join(format!(
            ".opentide/configurations/platforms/{platform}.toml"
        ));
        let text = std::fs::read_to_string(&file).unwrap();
        assert!(text.contains(from), "{from} is not in {text}");
        std::fs::write(&file, text.replace(from, to)).unwrap();
    }
    let text =
        std::fs::read_to_string(repo().join(format!("tests/cassettes/{scenario}.json"))).unwrap();
    let all: Vec<usize> = (0..Cassette::parse(&text).unwrap().interactions.len()).collect();
    let mut names = vec![(sign_in, SECRET)];
    names.extend_from_slice(variables);
    let (proxy, env, _ca) = replay_with(scenario, &all, &names);
    let (sent, _) = deploy(
        ws.path(),
        platform,
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    Outcome {
        mismatches: proxy.verify().iter().map(|m| format!("{m:?}")).collect(),
        rows: rows(&sent),
        writes: received_writes(replayed(&proxy)),
        requests: replayed(&proxy),
    }
}

/// A setup variable that is set gives the deploy the value written out: the
/// same requests, so the same rows and writes, and none holds the variable.
fn assert_variable_is_sent_as_its_value(
    platform: &str,
    scenario: &str,
    sign_in: &str,
    (from, to): (&str, &str),
    (variable, value): (&str, &str),
) {
    let written = deployed_tenants(platform, scenario, sign_in, None, &[]);
    let named = deployed_tenants(
        platform,
        scenario,
        sign_in,
        Some((from, to)),
        &[(variable, value)],
    );
    assert_eq!(named.mismatches, Vec::<String>::new(), "{named:?}");
    assert!(!named.requests.is_empty(), "{named:?}");
    assert_eq!(named, written);
    for (_, url, body) in &named.requests {
        let text = format!("{url} {}", String::from_utf8_lossy(body)).to_lowercase();
        assert!(!text.contains(&variable.to_lowercase()), "{text}");
    }
}

/// A setup variable that is unset fails the rules that read it, naming the
/// variable and never a value, and writes nothing to the tenant.
fn assert_unset_variable_fails_each_rule(
    rows: &[(String, Option<String>)],
    writes: &[Received],
    variable: &str,
) {
    let failed: Vec<&Option<String>> = rows
        .iter()
        .filter(|(status, _)| status == "failed")
        .map(|(_, error)| error)
        .collect();
    assert!(!failed.is_empty(), "{rows:?}");
    for error in failed {
        let error = error.as_deref().unwrap_or_default();
        assert!(
            error.contains(&format!(
                "names the environment variable {variable}, which is unset"
            )),
            "{error}"
        );
        assert!(!error.contains(SECRET), "{error}");
    }
    assert!(
        rows.iter().all(|(status, _)| status != "deployed"),
        "{rows:?}"
    );
    assert_eq!(writes, Vec::<Received>::new());
}

#[test]
fn crowdstrike_sends_a_customer_id_variable_as_its_value() {
    assert_variable_is_sent_as_its_value(
        "crowdstrike",
        "golden/deploy-crowdstrike",
        "CROWDSTRIKE_CLIENT_SECRET",
        (
            "customer_id = \"00000000000000000000000000000c1d\"",
            "customer_id = \"$CS_CUSTOMER_ID\"",
        ),
        ("CS_CUSTOMER_ID", "00000000000000000000000000000c1d"),
    );
}

#[test]
fn crowdstrike_fails_each_rule_whose_customer_id_variable_is_unset() {
    let unset = deployed_tenants(
        "crowdstrike",
        "golden/deploy-crowdstrike",
        "CROWDSTRIKE_CLIENT_SECRET",
        Some((
            "customer_id = \"00000000000000000000000000000c1d\"",
            "customer_id = \"$CS_CUSTOMER_ID\"",
        )),
        &[],
    );
    assert_unset_variable_fails_each_rule(&unset.rows, &unset.writes, "CS_CUSTOMER_ID");
}

#[test]
fn sentinel_one_sends_an_account_id_variable_as_its_value() {
    assert_variable_is_sent_as_its_value(
        "sentinel_one",
        "golden/deploy-sentinel-one",
        "S1_API_TOKEN",
        ("account_id = 1001", "account_id = \"$S1_ACCOUNT\""),
        ("S1_ACCOUNT", "1001"),
    );
}

// The connector resolves `account_id` for its own calls and fails the tenant
// when it is unset; `site_id`, which the body reads and no call does, is the
// setting a rule fails on.
#[test]
fn sentinel_one_fails_each_rule_whose_site_id_variable_is_unset() {
    let unset = deployed_tenants(
        "sentinel_one",
        "golden/deploy-sentinel-one",
        "S1_API_TOKEN",
        Some((
            "account_id = 1001",
            "account_id = 1001\nsite_id = \"$S1_SITE\"",
        )),
        &[],
    );
    assert_unset_variable_fails_each_rule(&unset.rows, &unset.writes, "S1_SITE");
}

#[test]
fn carbon_black_sends_a_watchlist_variable_as_its_value() {
    assert_variable_is_sent_as_its_value(
        "carbon_black_cloud",
        "golden/deploy-carbon-black",
        "CBC_TOKEN",
        ("watchlist = \"opentide\"", "watchlist = \"$CBC_WATCHLIST\""),
        ("CBC_WATCHLIST", "opentide"),
    );
}

#[test]
fn carbon_black_fails_each_rule_whose_watchlist_variable_is_unset() {
    let unset = deployed_tenants(
        "carbon_black_cloud",
        "golden/deploy-carbon-black",
        "CBC_TOKEN",
        Some(("watchlist = \"opentide\"", "watchlist = \"$CBC_WATCHLIST\"")),
        &[],
    );
    assert_unset_variable_fails_each_rule(&unset.rows, &unset.writes, "CBC_WATCHLIST");
}

/// A HarfangLab tenant on a wiremock server, its `source_id` the line
/// `source`, with a sigma rule: the deploy's rows, and the bodies the server
/// received.
fn harfanglab_source(
    source: &str,
    variables: &[(&str, &str)],
) -> (Vec<(String, Option<String>)>, Vec<String>) {
    use wiremock::matchers::any;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(any())
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(HARFANGLAB_STORED))
            .mount(&server),
    );
    let block = "  harfanglab:\n    status: STAGING\n    sigma:\n      logsource:\n        \
                 category: process_creation\n        product: windows\n      selections:\n        \
                 - name: selection\n          field: Image\n          value: cmd.exe\n      \
                 condition: selection\n";
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HL_TOKEN\"\n{source}\n",
            server.uri()
        ),
        &[(
            "a.yaml",
            rule(
                "HarfangLab sigma",
                "00000000-0000-4000-8099-000000000721",
                "A.",
                block,
            ),
        )],
    );
    let env =
        Env::from_pairs(std::iter::once(("HL_TOKEN", SECRET)).chain(variables.iter().copied()));
    let (sent, _) = deploy(
        ws.path(),
        "harfanglab",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let bodies = rt
        .block_on(server.received_requests())
        .unwrap()
        .into_iter()
        .filter(|request| request.method.as_str() != "GET")
        .map(|request| String::from_utf8_lossy(&request.body).into_owned())
        .collect();
    (rows(&sent), bodies)
}

#[test]
fn harfanglab_sends_a_source_id_variable_as_its_value() {
    let (rows, bodies) = harfanglab_source(
        "source_id = \"$HL_SOURCE\"",
        &[("HL_SOURCE", "src-from-the-environment")],
    );
    assert!(
        rows.iter().all(|(status, _)| status != "failed"),
        "{rows:?}"
    );
    assert!(!bodies.is_empty());
    for body in &bodies {
        assert!(body.contains("src-from-the-environment"), "{body}");
        assert!(!body.contains("HL_SOURCE"), "{body}");
    }
}

#[test]
fn harfanglab_fails_each_rule_whose_source_id_variable_is_unset() {
    let (rows, bodies) = harfanglab_source("source_id = \"$HL_SOURCE\"", &[]);
    assert_unset_variable_fails_each_rule(&rows, &[], "HL_SOURCE");
    assert_eq!(bodies, Vec::<String>::new());
}

/// A deployer that holds each rule until a second rule is in flight at the
/// same time (or five seconds pass), and keeps the most it saw at once.
struct Meeting {
    in_flight: std::sync::atomic::AtomicUsize,
    most: std::sync::atomic::AtomicUsize,
}

impl Deployer for Meeting {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        use std::sync::atomic::Ordering;
        deploying(async move {
            let now = self.in_flight.fetch_add(1, Ordering::SeqCst) + 1;
            self.most.fetch_max(now, Ordering::SeqCst);
            let until = std::time::Instant::now() + std::time::Duration::from_secs(5);
            while self.most.load(Ordering::SeqCst) < 2 && std::time::Instant::now() < until {
                tokio::time::sleep(std::time::Duration::from_millis(10)).await;
            }
            self.in_flight.fetch_sub(1, Ordering::SeqCst);
            Ok(DeployOutcome::new(None, request.operation))
        })
    }
}

/// [`Meeting`] as the Sentinel platform.
struct Meets(&'static Meeting);

impl Platform for Meets {
    fn id(&self) -> &'static str {
        "sentinel"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// The tenants of a platform deploy at once (#1940): two Sentinel tenants
/// each have a rule in flight at the same time. One tenant after another,
/// the first rule would wait alone.
#[test]
fn the_tenants_of_a_platform_deploy_at_once() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING)[..1],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let second = text.replacen(
        "[[tenants]]\nname = \"soc\"",
        "[[tenants]]\nname = \"lab\"",
        1,
    );
    let tenants = &second[second.find("[[tenants]]").unwrap()..];
    std::fs::write(&config, format!("{text}\n{tenants}")).unwrap();
    let meeting: &'static Meeting = Box::leak(Box::new(Meeting {
        in_flight: std::sync::atomic::AtomicUsize::new(0),
        most: std::sync::atomic::AtomicUsize::new(0),
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Meets(meeting))).unwrap();
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let (sent, stderr) = deploy(ws.path(), "sentinel", &env, &registry, 0);
    assert_eq!(
        meeting.most.load(std::sync::atomic::Ordering::SeqCst),
        2,
        "{stderr}"
    );
    assert_eq!(
        rows(&sent),
        [("deployed".to_owned(), None), ("deployed".to_owned(), None)]
    );
}

/// Tenants deploying at once end in any order, and the run is still the
/// one a run sending to one tenant after another makes (#1940): four Sysdig
/// tenants, the first the slowest to answer, two of them refusing every
/// create. The rows are in the plan's order (tenant by tenant, as
/// configured), the failures and the run's error name the first tenant's
/// first, and each rule's deployment state shard holds the ids of the
/// tenants that created it, the same bytes whichever wrote first.
#[test]
fn tenants_deploying_at_once_report_and_record_in_the_plans_order() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    // Each tenant's stand-in: (name, delay in ms, the status a create gets).
    let stands = [
        ("t1", 400, 500),
        ("t2", 300, 201),
        ("t3", 200, 500),
        ("t4", 100, 201),
    ];
    let uuids = [
        "00000000-0000-4000-8099-000000000191",
        "00000000-0000-4000-8099-000000000192",
    ];
    let (ws, _servers) = sysdig_stands(&rt, &stands, &uuids);
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, stderr) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let placed: Vec<(String, String, String)> = results
        .iter()
        .map(|row| {
            let text = |key| row.get(key).and_then(Json::as_str).unwrap().to_owned();
            (text("tenant"), text("id"), text("status"))
        })
        .collect();
    let mut expected = Vec::new();
    for (name, _, status) in stands {
        let outcome = if status == 201 { "deployed" } else { "failed" };
        for uuid in uuids {
            expected.push((name.to_owned(), uuid.to_owned(), outcome.to_owned()));
        }
    }
    assert_eq!(placed, expected, "{stderr}");
    let Json::Array(failures) = value(&sent, "failures") else {
        panic!("no failures")
    };
    let failed_on: Vec<&str> = failures
        .iter()
        .map(|failure| failure.get("tenant").and_then(Json::as_str).unwrap())
        .collect();
    assert_eq!(failed_on, ["t1", "t1", "t3", "t3"], "{failures:?}");
    // t1's answer (its id 10), though t3 refused first.
    assert_eq!(
        value(&sent, "error"),
        &Json::str(
            "Deployment to sysdig failed on First: sysdig_create_unconfirmed: create rule: HTTP \
             500: {\"id\": 10}; Sysdig may have created the rule, so it is not sent again (the \
             lookup before the create cannot see it). If it did, the next deploy finds it by its \
             opentide marker tag and adopts it: there is nothing to delete or record by hand \
             (and 3 more failures)"
        )
    );
    for (uuid, name) in uuids.iter().zip(["First", "Second"]) {
        let shard = std::fs::read_to_string(
            ws.path()
                .join(format!(".opentide/states/deployment/{uuid}.json")),
        )
        .unwrap();
        let bound = |id: &str| {
            format!(
                "{{\n        \"id\": \"{id}\",\n        \"name\": \"{name}\",\n        \
                 \"policies\": [\n          7\n        ]\n      }}"
            )
        };
        assert_eq!(
            shard,
            format!(
                "{{\n  \"object_uuid\": \"{uuid}\",\n  \"platforms\": {{\n    \"sysdig\": {{\n      \
                 \"t2\": {},\n      \"t4\": {}\n    }}\n  }},\n  \"schema\": \
                 \"deployment.state::1.0\"\n}}\n",
                bound("20"),
                bound("40")
            )
        );
    }
}

/// A Sysdig workspace with a tenant for each of `stands` (name, delay in
/// ms, the status a create gets), each on a stand-in of its own that
/// answers every create after the delay, with an id of its own (10, 20,
/// …), and a rule for each of `uuids`.
fn sysdig_stands(
    rt: &tokio::runtime::Runtime,
    stands: &[(&str, u64, u16)],
    uuids: &[&str; 2],
) -> (tempfile::TempDir, Vec<wiremock::MockServer>) {
    use wiremock::matchers::{method, path};
    let mut servers = Vec::new();
    for (index, (_, delay, status)) in stands.iter().enumerate() {
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(mount_name_free(&server));
        rt.block_on(
            wiremock::Mock::given(method("POST"))
                .and(path("/api/secure/rules"))
                .respond_with(
                    wiremock::ResponseTemplate::new(*status)
                        .set_body_string(format!(r#"{{"id": {}}}"#, (index + 1) * 10))
                        .set_delay(std::time::Duration::from_millis(*delay)),
                )
                .mount(&server),
        );
        sysdig_policy_holding(rt, &server, &["First", "Second"]);
        servers.push(server);
    }
    let block = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                 spawned_process and container\n    tags: [container]\n";
    let ws = workspace(
        "sysdig",
        "t1",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7 }}]\n",
            servers[0].uri()
        ),
        &[
            ("a.yaml", rule("First", uuids[0], "First.", block)),
            ("b.yaml", rule("Second", uuids[1], "Second.", block)),
        ],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    for ((name, ..), server) in stands.iter().zip(&servers).skip(1) {
        text.push_str(&format!(
            "\n[[tenants]]\nname = \"{name}\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
             [tenants.setup]\nurl = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7 }}]\n",
            server.uri()
        ));
    }
    std::fs::write(&config, text).unwrap();
    (ws, servers)
}

/// A Sentinel workspace with a tenant for each of `names`, each taking
/// `rules`.
fn sentinel_tenants(names: &[&str], rules: &[(&'static str, String)]) -> tempfile::TempDir {
    let ws = workspace("sentinel", names[0], SENTINEL_SETUP, rules);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let first = &text[text.find("[[tenants]]").unwrap()..];
    let mut all = text.clone();
    for name in &names[1..] {
        let tenant = first.replacen(
            &format!("[[tenants]]\nname = \"{}\"", names[0]),
            &format!("[[tenants]]\nname = \"{name}\""),
            1,
        );
        all.push('\n');
        all.push_str(&tenant);
    }
    std::fs::write(&config, all).unwrap();
    ws
}

/// A deployer that panics on the tenant `t1` once the four tenants deploying
/// at once have all started, and holds every other tenant's rule until the
/// worker thread that ran `t1` has ended (a minute at most), keeping the
/// tenants it was asked to deploy to.
struct Panicking {
    opened: Mutex<Vec<String>>,
}

/// Set when the worker thread that panicked on `t1` has ended: [`Exited`].
static T1_WORKER_EXITED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Sets [`T1_WORKER_EXITED`] when dropped.
struct Exited;

impl Drop for Exited {
    fn drop(&mut self) {
        T1_WORKER_EXITED.store(true, std::sync::atomic::Ordering::SeqCst);
    }
}

thread_local! {
    /// `t1`'s [`Exited`], kept by the worker thread that polls `t1`'s deploy
    /// (`runtime::block_on` polls it on the calling thread). A thread-local's
    /// destructor runs when its thread exits: by then the worker caught the
    /// panic, stopped the run and returned, so what waits for it needs no
    /// margin.
    static T1_WORKER: std::cell::RefCell<Option<Exited>> = const { std::cell::RefCell::new(None) };
}

/// Waits until `ready` says so. The minute only keeps a broken run from
/// hanging the test; a passing one ends on the event.
async fn wait_until(ready: impl Fn() -> bool) {
    let until = std::time::Instant::now() + std::time::Duration::from_secs(60);
    while !ready() && std::time::Instant::now() < until {
        tokio::time::sleep(std::time::Duration::from_millis(5)).await;
    }
}

impl Deployer for Panicking {
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        let tenant = cx.tenant.label.tenant.clone();
        self.opened.lock().unwrap().push(tenant.clone());
        deploying(async move {
            use std::sync::atomic::Ordering;
            if tenant == "t1" {
                // A barrier: every worker has taken its tenant, so none
                // finds the run stopped before it took one.
                wait_until(|| self.opened.lock().unwrap().len() >= 4).await;
                T1_WORKER.with(|worker| *worker.borrow_mut() = Some(Exited));
                panic!("the stand-in's crash");
            }
            // Once `t1`'s worker has exited, it had stopped the run: the
            // worker that finishes this tenant finds it stopped. No margin.
            wait_until(|| T1_WORKER_EXITED.load(Ordering::SeqCst)).await;
            Ok(DeployOutcome::new(None, request.operation))
        })
    }
}

/// [`Panicking`] as the Sentinel platform.
struct Panics(&'static Panicking);

impl Platform for Panics {
    fn id(&self) -> &'static str {
        "sentinel"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// A panic on one of the tenants deploying at once stops the run as it
/// did one tenant after another (#1998): of five Sentinel tenants, the
/// four first start, `t1` panics, and no tenant starts after it while the
/// three others finish.
#[test]
fn a_panic_on_a_tenant_deploying_at_once_starts_no_other_tenant() {
    let ws = sentinel_tenants(
        &["t0", "t1", "t2", "t3", "t4"],
        &three_rules(SENTINEL_STAGING)[..1],
    );
    let panicking: &'static Panicking = Box::leak(Box::new(Panicking {
        opened: Mutex::new(Vec::new()),
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Panics(panicking))).unwrap();
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let (sent, stderr) = deploy(ws.path(), "sentinel", &env, &registry, 0);
    assert_eq!(
        sent.result.message.as_deref(),
        Some("the deploy stopped unexpectedly"),
        "{stderr}"
    );
    let mut opened = panicking.opened.lock().unwrap().clone();
    opened.sort();
    assert_eq!(opened, ["t0", "t1", "t2", "t3"], "{stderr}");
}

/// A deployer that answers the rules of the tenants in `order`, one after
/// another: the n-th answer waits until n rules' lines are printed in
/// `buffer`.
struct Turns {
    order: &'static [&'static str],
    asked: Mutex<std::collections::HashMap<String, usize>>,
    buffer: Buffer,
}

impl Deployer for Turns {
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        let tenant = cx.tenant.label.tenant.clone();
        let nth = {
            let mut asked = self.asked.lock().unwrap();
            let count = asked.entry(tenant.clone()).or_default();
            *count += 1;
            *count
        };
        let turn = self
            .order
            .iter()
            .enumerate()
            .filter(|(_, name)| **name == tenant)
            .nth(nth - 1)
            .map(|(turn, _)| turn)
            .unwrap();
        deploying(async move {
            let until = std::time::Instant::now() + std::time::Duration::from_secs(10);
            while self.buffer.text().matches(" ✓ ").count() < turn
                && std::time::Instant::now() < until
            {
                tokio::time::sleep(std::time::Duration::from_millis(10)).await;
            }
            Ok(DeployOutcome::new(None, request.operation))
        })
    }
}

/// [`Turns`] as the Sentinel platform.
struct Takes(&'static Turns);

impl Platform for Takes {
    fn id(&self) -> &'static str {
        "sentinel"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// The lines of tenants deploying at once interleave, and each rule's line
/// stays under its own tenant's header (#1998): a line that follows
/// another tenant's prints its `Deploying to` header again first.
#[test]
fn interleaved_rule_lines_each_come_under_their_tenants_header() {
    let ws = sentinel_tenants(&["soc", "lab"], &three_rules(SENTINEL_STAGING)[..2]);
    let buffer = Buffer::default();
    let turns: &'static Turns = Box::leak(Box::new(Turns {
        order: &["soc", "lab", "lab", "soc"],
        asked: Mutex::new(std::collections::HashMap::new()),
        buffer: buffer.clone(),
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Takes(turns))).unwrap();
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("sentinel".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let (sent, stderr) = deploy_into(ws.path(), &args, &env, &registry, 0, &buffer);
    // Each header, and each rule's line up to its mark.
    let lines: Vec<&str> = stderr
        .lines()
        .skip_while(|line| !line.starts_with("Deploying to"))
        .filter(|line| !line.is_empty())
        .map(|line| &line[..line.find(" ✓ ").unwrap_or(line.len())])
        .collect();
    assert_eq!(
        lines[..7],
        [
            "Deploying to sentinel / soc · 2 rules",
            "  [1/2]",
            "Deploying to sentinel / lab · 2 rules",
            "  [1/2]",
            "  [2/2]",
            "Deploying to sentinel / soc · 2 rules",
            "  [2/2]",
        ],
        "{stderr}"
    );
    assert_eq!(rows(&sent).len(), 4, "{stderr}");
}

/// A deployer that opens and deploys every request, answering the id
/// `remote`, and keeps what it was asked.
struct StandIn {
    id: &'static str,
    remote: &'static str,
    opened: std::sync::atomic::AtomicUsize,
    seen: Mutex<Vec<(String, Operation)>>,
}

impl Deployer for StandIn {
    fn open<'a>(&'a self, _: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        self.opened
            .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Box::pin(async { Ok(()) })
    }

    fn deploy<'a>(
        &'a self,
        _: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.seen
            .lock()
            .unwrap()
            .push((request.rule_id.clone(), request.operation));
        let id = (request.operation != Operation::Delete).then(|| self.remote.to_owned());
        let mut outcome = DeployOutcome::new(id.clone(), request.operation);
        // Deployment state records a Sysdig rule's name and policies beside
        // its id, and refuses the id alone.
        if let (true, Some(id)) = (self.id == "sysdig", id) {
            outcome = outcome.with_sysdig(opentide_workspace::state::sysdig::SysdigBinding::new(
                id,
                opentide_workspace::state::sysdig::Recorded::new("Stand-in rule", Vec::new()),
            ));
        }
        deploying(async move { Ok(outcome) })
    }
}

/// [`StandIn`], as a registered platform.
struct StandInPlatform(&'static StandIn);

impl Platform for StandInPlatform {
    fn id(&self) -> &'static str {
        self.0.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// Sysdig, SentinelOne, Bitdefender, Datadog and Exabeam send through the deployer their
/// platform has in the run's registry (#1954): the run opens the tenant with
/// it once and sends each rule on it, where each platform's sender used to
/// make its connector itself. The registry here holds a stand-in, so a send
/// that still reached the real connector would meet its unreachable host.
#[test]
fn the_registrys_deployer_sends_the_rules_of_the_platforms_that_made_their_own() {
    let uuid = "00000000-0000-4000-8099-0000000000a1";
    let sysdig = "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: \
                  spawned_process and container\n    tags: [container]\n";
    for (platform, setup, block, remote) in [
        (
            "sysdig",
            "ssl = true\nurl = \"https://sysdig-tenant.invalid/\"\napi_token = \
             \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{ id = 7 }]\n",
            sysdig.to_owned(),
            "17",
        ),
        (
            "sentinel_one",
            S1_SETUP,
            s1_block("STAGING"),
            "1900000000000000001",
        ),
        (
            "bitdefender",
            BITDEFENDER_SETUP,
            bitdefender_block(false),
            "aaaaaaaaaaaaaaaaaaaaaaaa",
        ),
        (
            "datadog",
            "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n\
             api_url = \"https://datadog.invalid/\"\n[tenants.setup.notifications]\nsoc = \
             \"@slack-soc\"\n",
            DATADOG_BLOCK.to_owned(),
            "abc-def-ghi",
        ),
        (
            "exabeam",
            "region = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\nclient_secret = \
             \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"https://exabeam.invalid/\"\n",
            EXABEAM_BLOCK.to_owned(),
            "0f8fad5b-d9cb-469f-a165-70867728950e",
        ),
    ] {
        let ws = workspace(
            platform,
            "lab",
            setup,
            &[("a.yaml", rule("Recorded rule", uuid, "Recorded.", &block))],
        );
        let recording: &'static StandIn = Box::leak(Box::new(StandIn {
            id: platform,
            remote,
            opened: std::sync::atomic::AtomicUsize::new(0),
            seen: Mutex::new(Vec::new()),
        }));
        let mut registry = Registry::new();
        registry
            .register(Box::new(StandInPlatform(recording)))
            .unwrap();
        let env = Env::from_pairs([
            ("SYSDIG_SECURE_API_TOKEN", "token"),
            ("S1_API_TOKEN", "token"),
            ("DD_API_KEY", "api"),
            ("DD_APP_KEY", "app"),
            ("EXABEAM_CLIENT_ID", "id"),
            ("EXABEAM_CLIENT_SECRET", "secret"),
        ]);
        let (sent, stderr) = deploy(ws.path(), platform, &env, &registry, 0);
        assert_eq!(
            rows(&sent),
            vec![("deployed".to_owned(), None)],
            "{platform}: {stderr}"
        );
        assert_eq!(
            recording.opened.load(std::sync::atomic::Ordering::SeqCst),
            1,
            "{platform}"
        );
        let operations: Vec<Operation> = recording
            .seen
            .lock()
            .unwrap()
            .iter()
            .map(|(_, operation)| *operation)
            .collect();
        assert_eq!(operations, [Operation::Create], "{platform}");
        // The id the stand-in gave is the one deployment state keeps.
        let shard = std::fs::read_to_string(
            ws.path()
                .join(format!(".opentide/states/deployment/{uuid}.json")),
        )
        .unwrap();
        let bound = if platform == "sysdig" {
            format!("\"lab\": {{\n        \"id\": \"{remote}\",")
        } else {
            format!("\"lab\": \"{remote}\"")
        };
        assert!(shard.contains(&bound), "{shard}");
    }
}

/// A Sysdig stand-in that keeps its rules and policies (#3448): a rule
/// whose name a policy holds is refused its delete (`400`, `still being used
/// by policies`), as Sysdig refuses it.
#[derive(Clone)]
struct SysdigPolicies(Arc<Mutex<(Json, Json)>>, Arc<Mutex<u32>>);

impl SysdigPolicies {
    /// Rule 42, named *name*, and *policies* (`(id, rule names)`).
    fn new(name: &str, policies: &[(i64, &[&str])]) -> Self {
        let rules = Json::parse(&format!(
            r#"{{"42": {{"id": 42, "version": 1, "name": "{name}", "tags": []}}}}"#
        ))
        .unwrap();
        let listed: Vec<String> = policies
            .iter()
            .map(|(id, names)| {
                let names: Vec<String> = names.iter().map(|name| format!("\"{name}\"")).collect();
                format!(
                    r#""{id}": {{"id": {id}, "name": "policy {id}", "type": "falco", "version": 1, "ruleNames": [{}]}}"#,
                    names.join(", ")
                )
            })
            .collect();
        let policies = Json::parse(&format!("{{{}}}", listed.join(", "))).unwrap();
        Self(Arc::new(Mutex::new((rules, policies))), Arc::default())
    }

    /// Renames policy *id*, as a person does in the console.
    fn rename_policy(&self, id: &str, name: &str) {
        let mut held = self.0.lock().unwrap();
        let Json::Object(policies) = &mut held.1 else {
            return;
        };
        if let Some(Json::Object(policy)) = policies.get_mut(id) {
            policy.insert("name".into(), Json::str(name));
        }
    }

    /// Adds tuning *id* of the rule named *name*, as another create left it.
    fn add_tuning(&self, id: &str, name: &str) {
        let tuning = Json::parse(&format!(
            r#"{{"id": {id}, "version": 1, "name": "{name}", "tags": [], "details": {{"append": true}}}}"#
        ))
        .unwrap();
        let mut held = self.0.lock().unwrap();
        if let Json::Object(rules) = &mut held.0 {
            rules.insert(id.to_owned(), tuning);
        }
    }

    /// Adds custom rule *id* named *name*, as an earlier run left it.
    fn add_rule(&self, id: &str, name: &str) {
        let rule = Json::parse(&format!(
            r#"{{"id": {id}, "version": 1, "name": "{name}", "tags": []}}"#
        ))
        .unwrap();
        let mut held = self.0.lock().unwrap();
        if let Json::Object(rules) = &mut held.0 {
            rules.insert(id.to_owned(), rule);
        }
    }

    /// Takes the rule *name* off the tenant and out of its policies.
    fn forget(&self, name: &str) {
        let mut held = self.0.lock().unwrap();
        let mut rules: serde_json::Value = serde_json::from_str(&held.0.to_compact()).unwrap();
        rules
            .as_object_mut()
            .unwrap()
            .retain(|_, rule| rule["name"] != name);
        let mut policies: serde_json::Value = serde_json::from_str(&held.1.to_compact()).unwrap();
        for policy in policies.as_object_mut().unwrap().values_mut() {
            let members = policy["ruleNames"].as_array_mut().unwrap();
            members.retain(|member| member != name);
        }
        held.0 = Json::parse(&rules.to_string()).unwrap();
        held.1 = Json::parse(&policies.to_string()).unwrap();
    }

    /// Answers the next *times* rule deletes `500`.
    fn fail_deletes(&self, times: u32) {
        *self.1.lock().unwrap() = times;
    }

    /// The ids of the rules held.
    fn rules(&self) -> Vec<String> {
        let held = self.0.lock().unwrap();
        let Json::Object(rules) = &held.0 else {
            return Vec::new();
        };
        rules.keys().cloned().collect()
    }

    /// The names of the rules held, by id.
    fn names(&self) -> Vec<(String, String)> {
        let held = self.0.lock().unwrap();
        let Json::Object(rules) = &held.0 else {
            return Vec::new();
        };
        rules
            .iter()
            .filter_map(|(id, rule)| {
                let name = rule.get("name").and_then(Json::as_str)?;
                Some((id.clone(), name.to_owned()))
            })
            .collect()
    }

    /// The ids of the policies holding *name*.
    fn holding(&self, name: &str) -> Vec<String> {
        let held = self.0.lock().unwrap();
        let Json::Object(policies) = &held.1 else {
            return Vec::new();
        };
        policies
            .iter()
            .filter(|(_, policy)| {
                policy
                    .get("ruleNames")
                    .and_then(Json::as_array)
                    .is_some_and(|names| names.iter().any(|held| held.as_str() == Some(name)))
            })
            .map(|(id, _)| id.clone())
            .collect()
    }

    fn mount(&self, rt: &tokio::runtime::Runtime) -> wiremock::MockServer {
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(
            wiremock::Mock::given(wiremock::matchers::any())
                .respond_with(self.clone())
                .mount(&server),
        );
        server
    }
}

impl wiremock::Respond for SysdigPolicies {
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        use wiremock::ResponseTemplate;
        let mut held = self.0.lock().unwrap();
        let (rules, policies) = &mut *held;
        let path = request.url.path().to_owned();
        let body = || Json::parse(std::str::from_utf8(&request.body).unwrap()).unwrap();
        let answer = |json: &Json| ResponseTemplate::new(200).set_body_string(json.to_compact());
        let (Json::Object(rules), Json::Object(policies)) = (rules, policies) else {
            unreachable!()
        };
        if let Some(id) = path.strip_prefix("/api/v2/policies/") {
            let Some(policy) = policies.get(id).cloned() else {
                return ResponseTemplate::new(404);
            };
            if request.method.as_str() == "GET" {
                return answer(&policy);
            }
            let mut taken = body();
            if let Json::Object(taken) = &mut taken {
                let version = policy.get("version").and_then(Json::as_i64).unwrap() + 1;
                taken.insert("version".into(), Json::Int(version));
            }
            policies.insert(id.to_owned(), taken.clone());
            return answer(&taken);
        }
        if path == "/api/secure/rules" && request.method.as_str() == "POST" {
            // A create (#3449): the next id, the body as sent.
            let id = rules
                .keys()
                .filter_map(|id| id.parse::<i64>().ok())
                .max()
                .unwrap_or(41)
                + 1;
            let mut created = body();
            if let Json::Object(created) = &mut created {
                created.insert("id".into(), Json::Int(id));
                created.insert("version".into(), Json::Int(1));
            }
            rules.insert(id.to_string(), created.clone());
            return answer(&created);
        }
        if path == "/api/secure/rules/groups" {
            // The rule-name lookup (#3451): the rules with exactly that name.
            let name = request
                .url
                .query_pairs()
                .find(|(key, _)| key == "name")
                .map(|(_, value)| value.into_owned())
                .unwrap_or_default();
            let named: Vec<Json> = rules
                .values()
                .filter(|rule| rule.get("name").and_then(Json::as_str) == Some(name.as_str()))
                .cloned()
                .collect();
            return answer(&Json::Array(named));
        }
        if let Some(id) = path.strip_prefix("/api/secure/rules/") {
            let Some(rule) = rules.get(id).cloned() else {
                return ResponseTemplate::new(404);
            };
            return match request.method.as_str() {
                "GET" => answer(&rule),
                "DELETE" if *self.1.lock().unwrap() > 0 => {
                    *self.1.lock().unwrap() -= 1;
                    ResponseTemplate::new(500).set_body_string(r#"{"message": "boom"}"#)
                }
                "DELETE" => {
                    let name = rule.get("name").cloned();
                    let holds = policies.values().any(|policy| {
                        policy
                            .get("ruleNames")
                            .and_then(Json::as_array)
                            .is_some_and(|names| {
                                names.iter().any(|held| Some(held) == name.as_ref())
                            })
                    });
                    if holds {
                        return ResponseTemplate::new(400).set_body_string(
                            r#"{"message": "Rule is still being used by policies"}"#,
                        );
                    }
                    rules.shift_remove(id);
                    ResponseTemplate::new(204)
                }
                _ => {
                    let mut taken = body();
                    if let Json::Object(taken) = &mut taken {
                        let version = rule.get("version").and_then(Json::as_i64).unwrap() + 1;
                        taken.insert("version".into(), Json::Int(version));
                        if let Some(name) = rule.get("name") {
                            taken.insert("name".into(), name.clone());
                        }
                    }
                    rules.insert(id.to_owned(), taken.clone());
                    answer(&taken)
                }
            };
        }
        if path == "/api/v2/policies" {
            return answer(&Json::Array(policies.values().cloned().collect()));
        }
        ResponseTemplate::new(404)
    }
}

/// A Sysdig rule workspace on *server*: rule `uuid` with a block of
/// *status* naming *policies*, deployed before as rule 42 on tenant `lab`
/// with the binding *binding* (JSON).
fn sysdig_bound(
    server: &wiremock::MockServer,
    uuid: &str,
    status: Option<&str>,
    binding: &str,
) -> tempfile::TempDir {
    let block = |status: &str| {
        format!(
            "  sysdig:\n    schema: platform::sysdig::1.0\n    status: {status}\n    condition: \
             spawned_process and container\n    tags: [container]\n    policies: [102]\n"
        )
    };
    // Without the rule, another the run leaves alone (`INERT`): a workspace
    // with no rule retires nothing.
    let files: Vec<(&str, String)> = vec![status.map_or_else(
        || {
            (
                "b.yaml",
                rule(
                    "Draft rule",
                    "00000000-0000-4000-8099-000000000399",
                    "Draft.",
                    &block("DESIGN"),
                ),
            )
        },
        |status| {
            (
                "a.yaml",
                rule("Recorded rule", uuid, "Recorded.", &block(status)),
            )
        },
    )];
    let ws = workspace(
        "sysdig",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            server.uri()
        ),
        &files,
    );
    let shards = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(
        shards.join(format!("{uuid}.json")),
        format!(
            "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"sysdig\": {{\"lab\": {binding}}}}}, \
             \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    ws
}

/// T5 through `opentide deploy`: the block's policies moved from 101 to
/// 102; the rule leaves 101, which state records, joins 102, and the shard
/// records 102.
#[test]
fn sysdig_a_rule_moved_to_another_policy_leaves_the_one_state_records() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Recorded rule", &[(101, &["Recorded rule"]), (102, &[])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000301";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Recorded rule", "policies": [101]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(stand.holding("Recorded rule"), ["102"]);
    let shard = shard_of(ws.path(), uuid);
    assert!(
        shard.contains(
            "\"lab\": {\n        \"id\": \"42\",\n        \"name\": \"Recorded rule\",\n        \
             \"policies\": [\n          102\n        ]\n      }"
        ),
        "{shard}"
    );
}

/// Each result row's `action`.
fn actions(sent: &Sent) -> Vec<String> {
    let Json::Array(results) = value(sent, "results") else {
        panic!("no results")
    };
    results
        .iter()
        .map(|row| row.get("action").and_then(Json::as_str).unwrap().to_owned())
        .collect()
}

/// #3548 through `opentide deploy`: a rule whose text the tenant already
/// holds and whose policies need no change reports `unchanged` (nothing is
/// written), also after a console rename of its policy; moving it to another
/// policy is still an `update`.
#[test]
fn sysdig_a_rule_that_needs_no_write_is_unchanged_and_a_policy_move_is_an_update() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Recorded rule", &[(102, &["Recorded rule"]), (103, &[])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000306";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Recorded rule", "policies": [102]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let run = || {
        deploy(
            ws.path(),
            "sysdig",
            &env,
            &opentide_connectors::builtin(),
            0,
        )
    };
    // The stand-in's rule 42 holds no text yet: the first run writes it.
    let (first, err) = run();
    assert_eq!(rows(&first), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(actions(&first), ["update"]);
    // Nothing changed: nothing is written, and the row says so.
    let (second, err) = run();
    assert_eq!(rows(&second), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(actions(&second), ["unchanged"]);
    assert_eq!(summary(&second, "unchanged"), Some(&Json::Int(1)));
    assert_eq!(summary(&second, "update"), Some(&Json::Int(0)));
    // The policy renamed in the console, then a re-sync: still nothing to write.
    stand.rename_policy("102", "Renamed in the console");
    let (third, err) = run();
    assert_eq!(rows(&third), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(actions(&third), ["unchanged"]);
    // A real binding change is an update.
    let file = ws.path().join("objects/rules/a.yaml");
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, text.replace("policies: [102]", "policies: [103]")).unwrap();
    let (moved, err) = run();
    assert_eq!(rows(&moved), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(actions(&moved), ["update"]);
    assert_eq!(stand.holding("Recorded rule"), ["103"]);
}

/// #3449 through `opentide deploy`: the block renamed its rule, so rule 42
/// (`Old rule`) is replaced. The old rule's delete fails: the rule is a
/// partial deploy, and the shard holds the new rule 43 with rule 42 pending
/// (`replaces`, `replaces_name`). The next deploy finishes it: rule 42 is
/// deleted and the shard drops `replaces`.
#[test]
fn sysdig_a_renamed_rule_is_replaced_and_a_partial_replacement_finished() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
    stand.fail_deletes(1);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000305";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, _) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    // #3509: the plan's row names the rule the run replaces.
    let Json::Array(changes) = value(&sent, "changes") else {
        panic!("no changes")
    };
    assert_eq!(changes[0].get("action"), Some(&Json::str("update")));
    assert_eq!(changes[0].get("replaces"), Some(&Json::str("42")));
    assert_eq!(
        changes[0].get("replaces_name"),
        Some(&Json::str("Old rule"))
    );
    let first = rows(&sent);
    assert_eq!(first[0].0, "failed");
    let error = first[0].1.as_deref().unwrap_or_default();
    assert!(
        error.starts_with(
            "sysdig_deploy_partial: applied: rule 43 created, joined policy 102 ('policy 102'), \
             left policy 102 ('policy 102'); not applied (sysdig_request_failed): delete rule \
             42: HTTP 500: boom; the replacement still has to delete rule 42"
        ),
        "{error}"
    );
    assert_ne!(sent.result.exit, ExitCode::Success);
    // The new rule runs; the old one runs nowhere, and is still pending.
    assert_eq!(stand.holding("Recorded rule"), ["102"]);
    assert_eq!(stand.holding("Old rule"), Vec::<String>::new());
    assert_eq!(stand.rules(), ["42", "43"]);
    let shard = shard_of(ws.path(), uuid);
    assert!(
        shard.contains(
            "\"lab\": {\n        \"id\": \"43\",\n        \"name\": \"Recorded rule\",\n        \
             \"policies\": [\n          102\n        ],\n        \"replaces\": \"42\",\n        \
             \"replaces_name\": \"Old rule\"\n      }"
        ),
        "{shard}"
    );

    // The next deploy finishes the replacement.
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    // Bound under its own name, the rule is replaced no more.
    let Json::Array(changes) = value(&sent, "changes") else {
        panic!("no changes")
    };
    assert_eq!(changes[0].get("replaces"), None);
    assert_eq!(stand.rules(), ["43"]);
    assert_eq!(stand.holding("Recorded rule"), ["102"]);
    let shard = shard_of(ws.path(), uuid);
    assert!(
        shard.contains(
            "\"lab\": {\n        \"id\": \"43\",\n        \"name\": \"Recorded rule\",\n        \
             \"policies\": [\n          102\n        ]\n      }"
        ),
        "{shard}"
    );
}

/// Row 3c through `opentide deploy` (#4232): a pull request's run cannot
/// persist state, and `lab` names no strategies, so it accepts `RELEASE`. The
/// block renamed its rule, so the run creates the new rule 43 and adds it to
/// the rule's policy, as any replacement does. It does not retire rule 42,
/// which the shard binds: 42 stays in its policy, is not deleted, and the
/// binding of 43 records that it replaces 42 (this CI names no pull request,
/// so the run writes it in the shard). The row warns
/// `deployment_state_shard_kept`; the production run finishes the rename.
#[test]
fn sysdig_a_pull_request_rename_keeps_the_rule_the_shard_binds() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;

    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000307";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let env = Env::from_pairs([
        ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let captured = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let (sent, err) = tracing::subscriber::with_default(subscriber(layer), || {
        deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0)
    });
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    let kept: Vec<&str> = log
        .lines()
        .filter(|line| line.contains("deployment_state_shard_kept"))
        .collect();
    assert_eq!(kept.len(), 1, "{log}");
    assert!(kept[0].contains("keeps rule 42"), "{log}");
    assert_eq!(
        sent.result.warnings,
        ["Some rules reported deployment warnings"]
    );
    // Both rules run: the new one joined policy 102, the old one is still in
    // it, and nothing was deleted.
    assert_eq!(stand.rules(), ["42", "43"]);
    assert_eq!(stand.holding("Recorded rule"), ["102"]);
    assert_eq!(stand.holding("Old rule"), ["102"]);
    let shard = shard_of(ws.path(), uuid);
    for bound in [
        r#""id": "43""#,
        r#""replaces": "42""#,
        r#""replaces_name": "Old rule""#,
    ] {
        assert!(shard.contains(bound), "{bound}: {shard}");
    }
}

/// A disable row 3c kept (#4549): the row is `skipped` with why, nothing is
/// counted as disabled, and `changes` names no replacement.
fn assert_kept_disable(sent: &Sent, err: &str) {
    assert_eq!(rows(sent), vec![("skipped".to_owned(), None)], "{err}");
    let Json::Array(results) = value(sent, "results") else {
        panic!("no results")
    };
    let reason = results[0].get("reason").and_then(Json::as_str).unwrap();
    assert!(
        reason.contains("keeps rule 42") && reason.contains("nothing was written"),
        "{reason}"
    );
    assert_eq!(summary(sent, "disable"), Some(&Json::Int(0)));
    assert_eq!(summary(sent, "skipped"), Some(&Json::Int(1)));
    let Json::Array(changes) = value(sent, "changes") else {
        panic!("no changes")
    };
    for key in ["replaces", "replaces_name"] {
        assert_eq!(changes[0].get(key), None, "{changes:?}");
    }
}

/// Row 3c, a rule renamed and disabled at once (#4341, sysdig-1.1 1.26,
/// deployment-state 1.35): the pull request's run, repeated, creates no rule
/// and writes nothing, to the tenant or to state. The production run creates
/// the rule under its new name, in no policy, and retires 42.
#[test]
fn sysdig_a_pull_request_disable_of_a_renamed_rule_creates_nothing() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;

    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000343";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("DISABLED"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let committed = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    for _ in 0..2 {
        let captured = Buffer::default();
        let sink: Sink = Arc::new(Mutex::new(captured.clone()));
        let layer = LogLayer::new(
            Config {
                debug: false,
                quiet: false,
                json_lines: true,
                colour: opentide_cli::render::text::Colour::None,
            },
            sink,
            Redactor::new(Vec::new(), Vec::new()),
            || "12:00:00".to_owned(),
        );
        let (sent, err) = tracing::subscriber::with_default(subscriber(layer), || {
            deploy(
                ws.path(),
                "sysdig",
                &env,
                &opentide_connectors::builtin(),
                0,
            )
        });
        assert_kept_disable(&sent, &err);
        let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
        assert!(!log.contains("sysdig_rule_kept"), "{log}");
        assert!(log.contains("deployment_state_shard_kept"), "{log}");
        assert_eq!(stand.rules(), ["42"]);
        assert_eq!(stand.holding("Old rule"), ["102"]);
        assert_eq!(shard_of(ws.path(), uuid), committed);
        assert_eq!(record_of(ws.path(), uuid), "");
    }
    let writes: Vec<String> = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.method.as_str() != "GET")
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect();
    assert!(writes.is_empty(), "{writes:?}");

    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(stand.rules(), ["43"]);
    assert!(stand.holding("Old rule").is_empty());
    assert!(stand.holding("Recorded rule").is_empty());
    let shard = shard_of(ws.path(), uuid);
    for bound in [r#""id": "43""#, r#""policies": []"#] {
        assert!(shard.contains(bound), "{bound}: {shard}");
    }
    assert!(!shard.contains("replaces"), "{shard}");
}

/// #4341 review: the shard's own binding can carry a replacement (a production
/// replacement not yet finished, here of 41). A pull request's run that renames
/// and disables the rule still writes nothing: rule 42, which the shard binds,
/// stays in policy 102.
#[test]
fn sysdig_a_pull_request_disable_of_a_shard_rule_replacing_another_writes_nothing() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000344";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("DISABLED"),
        r#"{"id": "42", "name": "Old rule", "policies": [102], "replaces": "41", "replaces_name": "Older rule"}"#,
    );
    let committed = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_kept_disable(&sent, &err);
    assert_eq!(stand.rules(), ["42"]);
    assert_eq!(stand.holding("Old rule"), ["102"]);
    assert_eq!(shard_of(ws.path(), uuid), committed);
    assert_eq!(record_of(ws.path(), uuid), "");
    let writes: Vec<String> = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.method.as_str() != "GET")
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect();
    assert!(writes.is_empty(), "{writes:?}");
}

/// #4534: a pull request run retires only a rule of its own change. A shard
/// binding with a replacement of its own pending (42 replacing 41, a
/// production run's not finished) keeps both rules in a pull request run,
/// enabled or disabled: neither is deleted.
#[test]
fn sysdig_a_pull_request_run_keeps_the_rule_the_shards_binding_replaces() {
    for status in ["STAGING", "DISABLED"] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule", "Older rule"])]);
        stand.add_rule("41", "Older rule");
        let server = stand.mount(&rt);
        let uuid = "00000000-0000-4000-8099-000000000346";
        let ws = sysdig_bound(
            &server,
            uuid,
            Some(status),
            r#"{"id": "42", "name": "Old rule", "policies": [102], "replaces": "41", "replaces_name": "Older rule"}"#,
        );
        sysdig_rule_named(ws.path(), uuid, "Old rule", status);
        let committed = shard_of(ws.path(), uuid);
        let events = tempfile::tempdir().unwrap();
        let env = pull_request_env(events.path(), SYSDIG_TOKEN);
        let (sent, err) = deploy(
            ws.path(),
            "sysdig",
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(
            rows(&sent),
            vec![("deployed".to_owned(), None)],
            "{status}: {err}"
        );
        let mut rules = stand.rules();
        rules.sort();
        assert_eq!(rules, ["41", "42"], "{status}: {err}");
        assert_eq!(shard_of(ws.path(), uuid), committed, "{status}");
        let deletes: Vec<String> = rt
            .block_on(server.received_requests())
            .unwrap()
            .iter()
            .filter(|request| request.method.as_str() == "DELETE")
            .map(|request| request.url.path().to_owned())
            .collect();
        assert!(deletes.is_empty(), "{status}: {deletes:?}");
    }
}

/// #4534 (sysdig-1.1 1.28): rule 43, which pull request 41 created renaming
/// the shard's rule 42, is listed by pull request 52 too. Pull request 41's
/// run with the name taken back takes 42 again but leaves 43 to 52: nothing
/// is deleted, `sysdig_rule_shared` names 52, and the record keeps the
/// binding, `replaces` and all, for 52 alone.
#[test]
fn sysdig_a_pull_request_rename_taken_back_leaves_a_rule_another_change_holds() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule", "Recorded rule"])]);
    stand.add_rule("43", "Recorded rule");
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000347";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let change = |number: u64| {
        format!(
            "{{\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \
             \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/{number}\", \
             \"version\": 1}}"
        )
    };
    let records = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&records).unwrap();
    std::fs::write(
        records.join(format!("{uuid}.json")),
        format!(
            "{{\"changes\": {{\"sysdig\": {{\"lab\": [{}, {}]}}}}, \"object_uuid\": \"{uuid}\", \
             \"platforms\": {{\"sysdig\": {{\"lab\": {{\"id\": \"43\", \"name\": \"Recorded rule\", \
             \"policies\": [102], \"replaces\": \"42\", \"replaces_name\": \"Old rule\"}}}}}}, \
             \"schema\": \"inflight.deployment::1.0\"}}\n",
            change(41),
            change(52)
        ),
    )
    .unwrap();
    sysdig_rule_named(ws.path(), uuid, "Old rule", "STAGING");
    let committed = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let captured = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let (sent, err) = tracing::subscriber::with_default(subscriber(layer), || {
        deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0)
    });
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    let shared: Vec<&str> = log
        .lines()
        .filter(|line| line.contains("sysdig_rule_shared"))
        .collect();
    assert_eq!(shared.len(), 1, "{log}");
    assert!(
        shared[0].contains("https://github.com/o/r/pull/52"),
        "{log}"
    );
    let mut rules = stand.rules();
    rules.sort();
    assert_eq!(rules, ["42", "43"]);
    assert_eq!(shard_of(ws.path(), uuid), committed);
    let record = record_of(ws.path(), uuid);
    assert!(record.contains(r#""id": "43""#), "{record}");
    assert!(record.contains(r#""replaces": "42""#), "{record}");
    assert!(record.contains("pull/52"), "{record}");
    assert!(!record.contains("pull/41"), "{record}");
}

/// Row 3c, rerun (#4232): the pull request's run is repeated from the shard as
/// committed, which still binds rule 42. It finds rule 43, which the first run
/// created, by its marker: no second `POST`, no `sysdig_rule_name_taken`. The
/// production run after the merge then takes 43 the same way and retires 42.
#[test]
fn sysdig_a_kept_rename_is_rerun_and_then_finished_by_production() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000308";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let shard = ws
        .path()
        .join(".opentide/states/deployment")
        .join(format!("{uuid}.json"));
    let committed = std::fs::read_to_string(&shard).unwrap();
    let env = Env::from_pairs([
        ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let posts = || {
        rt.block_on(server.received_requests())
            .unwrap()
            .iter()
            .filter(|request| request.method.as_str() == "POST")
            .count()
    };
    for _ in 0..2 {
        std::fs::write(&shard, &committed).unwrap();
        let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(stand.rules(), ["42", "43"]);
    }
    assert_eq!(posts(), 1);

    std::fs::write(&shard, &committed).unwrap();
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        ..args
    };
    let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(posts(), 1);
    assert_eq!(stand.rules(), ["43"]);
    assert_eq!(stand.holding("Recorded rule"), ["102"]);
    let shard = shard_of(ws.path(), uuid);
    assert!(shard.contains("\"id\": \"43\""), "{shard}");
    assert!(!shard.contains("replaces"), "{shard}");
}

/// The Sysdig block of [`sysdig_bound`]'s rule, its status *status*, under
/// the rule name *name*.
fn sysdig_rule_named(ws: &Path, uuid: &str, name: &str, status: &str) {
    std::fs::write(
        ws.join("objects/rules/a.yaml"),
        rule(
            name,
            uuid,
            "Recorded.",
            &format!(
                "  sysdig:\n    schema: platform::sysdig::1.0\n    status: {status}\n    \
                 condition: spawned_process and container\n    tags: [container]\n    \
                 policies: [102]\n"
            ),
        ),
    )
    .unwrap();
}

/// #4534 (sysdig-1.1 1.28): a pull request renames rule 42, which the shard
/// binds, so its run creates rule 43 and records it with `replaces` 42; the
/// next run takes the name back. It takes 42 again, enabled or disabled, and
/// retires 43, this change's own rule, which no binding would name any more:
/// out of policy 102, then deleted. The record keeps no binding for the
/// change (it is deleted, holding nothing else); the shard is never written.
#[test]
fn sysdig_a_pull_request_rename_taken_back_retires_the_changes_rule() {
    for status in ["STAGING", "DISABLED"] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
        let server = stand.mount(&rt);
        let uuid = "00000000-0000-4000-8099-000000000345";
        let ws = sysdig_bound(
            &server,
            uuid,
            Some("STAGING"),
            r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
        );
        let committed = shard_of(ws.path(), uuid);
        let events = tempfile::tempdir().unwrap();
        let env = pull_request_env(events.path(), SYSDIG_TOKEN);
        let args = Args {
            strategies: vec!["PREVIEW".into(), "RELEASE".into()],
            all: true,
            platform: Some("sysdig".to_owned()),
            keep_deprecated: Some(true),
            ..Args::default()
        };
        let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(stand.rules(), ["42", "43"], "{status}");
        assert!(
            record_of(ws.path(), uuid).contains("\"replaces\": \"42\""),
            "{status}"
        );

        sysdig_rule_named(ws.path(), uuid, "Old rule", status);
        let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
        assert_eq!(
            rows(&sent),
            vec![("deployed".to_owned(), None)],
            "{status}: {err}"
        );
        assert_eq!(stand.rules(), ["42"], "{status}: {err}");
        assert!(stand.holding("Recorded rule").is_empty(), "{status}");
        if status == "STAGING" {
            assert_eq!(stand.holding("Old rule"), ["102"]);
        }
        assert_eq!(shard_of(ws.path(), uuid), committed, "{status}");
        assert_eq!(record_of(ws.path(), uuid), "", "{status}");
    }
}

/// A rename the tenant takes is an update: rule 42 is there, so no row says
/// it was `recreated: missing on tenant`, although the replacement creates
/// rule 43. Custom rule and tuning, a production run and a pull request's.
#[test]
fn sysdig_a_renamed_rule_or_tuning_reads_update_not_recreated() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let uuid = "00000000-0000-4000-8099-000000000313";
    let mut read = Vec::new();
    for (tuning, pull_request) in [(false, false), (false, true), (true, false), (true, true)] {
        let stand = SysdigPolicies::new("Old name", &[(102, &[])]);
        let server = stand.mount(&rt);
        let flag = if tuning { r#", "tuning": true"# } else { "" };
        let binding = format!(r#"{{"id": "42", "name": "Old name", "policies": []{flag}}}"#);
        let ws = sysdig_bound(&server, uuid, Some("STAGING"), &binding);
        if tuning {
            // The block tunes another rule than the one 42 was deployed under.
            std::fs::write(
                ws.path().join("objects/rules/a.yaml"),
                rule(
                    "Recorded rule",
                    uuid,
                    "Recorded.",
                    "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    \
                     append_to_rule: New base\n    condition: and not proc.name in (sh)\n",
                ),
            )
            .unwrap();
        }
        let events = tempfile::tempdir().unwrap();
        let env = if pull_request {
            pull_request_env(events.path(), SYSDIG_TOKEN)
        } else {
            Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())])
        };
        let args = Args {
            strategies: if pull_request {
                vec!["PREVIEW".into()]
            } else {
                vec!["PREVIEW".into(), "RELEASE".into()]
            },
            all: true,
            platform: Some("sysdig".to_owned()),
            keep_deprecated: Some(true),
            ..Args::default()
        };
        let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert!(stand.rules().contains(&"43".to_owned()), "replaced: {err}");
        let Json::Array(results) = value(&sent, "results") else {
            panic!("no results")
        };
        let reason = results[0].get("reason").and_then(Json::as_str);
        read.push((
            tuning,
            pull_request,
            actions(&sent).remove(0),
            reason.map(str::to_owned),
        ));
    }
    let update = |tuning, pull_request| (tuning, pull_request, "update".to_owned(), None);
    assert_eq!(
        read,
        [
            update(false, false),
            update(false, true),
            update(true, false),
            update(true, true)
        ]
    );
}

/// Row 3c, a renamed tuning: a tuning carries no marker, so only a recorded
/// id finds the one a pull request's run created. The first run creates the
/// tuning of the new base rule and records it in the inflight id record with
/// the rule it replaces, the shard as committed; a rerun updates that one by
/// the record's binding and keeps the old one; the production run after the
/// merge leaves it alone bound, in the shard.
#[test]
fn sysdig_a_renamed_tuning_is_created_once_across_pull_request_reruns() {
    renamed_tuning_reruns(None);
}

/// The same, then the push that merges pull request 41: the forge says it
/// merged, so the run folds the record into the shard, rule 42 not
/// `displaced`, and finishes the replacement, retiring 42 once. No second
/// `POST`.
#[test]
fn sysdig_a_renamed_tuning_is_created_once_across_pull_request_reruns_and_production() {
    renamed_tuning_reruns(Some(finish_the_merged_rename));
}

/// The same, but the push cannot confirm that pull request 41 merged (no
/// `--change-states`): the fold keeps rule 42 in the shard and lists 43
/// under the record's `duplicates`. No binding names 43, so production's
/// replacement of 42 fails `sysdig_rule_name_taken` (deployment-state, line
/// 386): no third tuning, and both stay until cleanup deletes 43.
#[test]
fn sysdig_a_renamed_tuning_is_taken_back_on_an_unconfirmed_merge() {
    renamed_tuning_reruns(Some(take_the_unconfirmed_rename_back));
}

/// The production run after [`renamed_tuning_reruns`]' pull request.
type AfterMerge =
    fn(&tokio::runtime::Runtime, &wiremock::MockServer, &SysdigPolicies, &Path, &str, Args);

/// A pull request's run of a renamed tuning and its rerun, then the
/// *production* run of the merge, if any.
fn renamed_tuning_reruns(production: Option<AfterMerge>) {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old base", &[]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000314";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old base", "policies": [], "tuning": true}"#,
    );
    // The block tunes another rule than the one rule 42 was deployed under.
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        rule(
            "Recorded rule",
            uuid,
            "Recorded.",
            "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    \
             append_to_rule: New base\n    condition: and not proc.name in (sh)\n",
        ),
    )
    .unwrap();
    let committed = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let held = [
        ("42".to_owned(), "Old base".to_owned()),
        ("43".to_owned(), "New base".to_owned()),
    ];
    let posts = || {
        rt.block_on(server.received_requests())
            .unwrap()
            .iter()
            .filter(|request| request.method.as_str() == "POST")
            .count()
    };
    // The pull request's run, then its rerun.
    // The rerun finds rule 43 as compiled, so it writes nothing.
    for action in ["update", "unchanged"] {
        let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(actions(&sent), [action]);
        let Json::Array(results) = value(&sent, "results") else {
            panic!("no results")
        };
        assert_eq!(
            results[0].get("reason").and_then(Json::as_str),
            None,
            "{err}"
        );
        assert_eq!(stand.names(), held);
        assert_eq!(posts(), 1);
        let record = record_of(ws.path(), uuid);
        for bound in [
            r#""id": "43""#,
            r#""replaces": "42""#,
            r#""replaces_name": "Old base""#,
            r#""replaces_tuning": true"#,
        ] {
            assert!(record.contains(bound), "{bound}: {record}");
        }
        assert_eq!(shard_of(ws.path(), uuid), committed);
    }
    if let Some(production) = production {
        production(&rt, &server, &stand, ws.path(), uuid, args);
    }
}

/// The push of the merge of [`renamed_tuning_reruns`]' pull request, with no
/// change states: the fold goes by version only, displaces nothing and lists
/// 43, which production, deploying its name, then takes back.
fn take_the_unconfirmed_rename_back(
    rt: &tokio::runtime::Runtime,
    server: &wiremock::MockServer,
    stand: &SysdigPolicies,
    ws: &Path,
    uuid: &str,
    args: Args,
) {
    let env = Env::from_pairs([
        ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        ..args
    };
    let (sent, err) = deploy_with(ws, &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    // No tuning was created beside the pull request's, and 42 is retired.
    let writes: Vec<String> = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|request| request.method.as_str() != "GET")
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect();
    assert_eq!(
        writes,
        ["POST /api/secure/rules", "DELETE /api/secure/rules/42"]
    );
    assert_eq!(stand.names(), [("43".to_owned(), "New base".to_owned())]);
    let shard = Json::parse(&shard_of(ws, uuid)).unwrap();
    assert_eq!(
        shard
            .get("platforms")
            .and_then(|platforms| platforms.get("sysdig"))
            .map(Json::to_compact)
            .as_deref(),
        Some(r#"{"lab":{"id":"43","name":"New base","policies":[],"tuning":true}}"#)
    );
    assert_eq!(record_of(ws, uuid), "");
}

/// Where tuning 43 of the new base rule is held, in [`sysdig_a_renamed_tuning_coexists_with_a_bound_tuning_only`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Held {
    /// Another rule's shard binds it as a tuning.
    OtherShard,
    /// Another rule's record lists it under `duplicates`.
    OtherDuplicates,
    /// This rule's own record binds it as a tuning (a pull request's copy).
    OwnRecord,
    /// Another rule's record binds it as a tuning.
    OtherRecord,
    /// Another rule's shard binds it, but not as a tuning.
    OtherShardNotTuning,
}

/// A renamed tuning beside a tuning of the new base rule, 43: a shard's
/// tuning binding names it in any run, as does another rule's record's, and
/// this rule's own record's in the pull-request run that writes the record,
/// so the two coexist. A run that persists state takes the one its own record
/// binds, a copy an open change made of this very rename (#4630). One listed
/// under another rule's `duplicates`, which is no binding, and one bound by a
/// binding that is not a tuning's hold the name (sysdig-1.1, line 591).
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "five placements of one tuning, in two runs"
)]
fn sysdig_a_renamed_tuning_coexists_with_a_bound_tuning_only() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let uuid = "00000000-0000-4000-8099-000000000315";
    let other = "00000000-0000-4000-8099-000000000316";
    let tuning = r#"{"id": "43", "name": "New base", "policies": [], "tuning": true}"#;
    let mut read = Vec::new();
    for (held, pull_request) in [
        (Held::OtherShard, false),
        (Held::OtherDuplicates, false),
        (Held::OwnRecord, true),
        (Held::OwnRecord, false),
        (Held::OtherRecord, true),
        (Held::OtherRecord, false),
        (Held::OtherShardNotTuning, false),
    ] {
        let stand = SysdigPolicies::new("Old base", &[]);
        stand.add_tuning("43", "New base");
        let server = stand.mount(&rt);
        let ws = sysdig_bound(
            &server,
            uuid,
            Some("STAGING"),
            r#"{"id": "42", "name": "Old base", "policies": [], "tuning": true}"#,
        );
        std::fs::write(
            ws.path().join("objects/rules/a.yaml"),
            rule(
                "Recorded rule",
                uuid,
                "Recorded.",
                "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    \
                 append_to_rule: New base\n    condition: and not proc.name in (sh)\n",
            ),
        )
        .unwrap();
        let (folder, owner, text) = match held {
            Held::OtherShard => (
                ".opentide/states/deployment",
                other,
                format!(
                    r#"{{"object_uuid": "{other}", "platforms": {{"sysdig": {{"lab": {tuning}}}}}, "schema": "deployment.state::1.0"}}"#
                ),
            ),
            Held::OtherDuplicates => (
                ".opentide/inflight/deployment",
                other,
                format!(
                    r#"{{"object_uuid": "{other}", "platforms": {{}}, "changes": {{}}, "duplicates": {{"sysdig": {{"lab": [{tuning}]}}}}, "schema": "inflight.deployment::1.0"}}"#
                ),
            ),
            Held::OwnRecord | Held::OtherRecord => {
                let owner = if held == Held::OwnRecord { uuid } else { other };
                (
                    ".opentide/inflight/deployment",
                    owner,
                    format!(
                        r#"{{"object_uuid": "{owner}", "platforms": {{"sysdig": {{"lab": {tuning}}}}}, "changes": {{"sysdig": {{"lab": [{{"platform": "github", "number": 41, "url": "https://github.com/acme/rules/pull/41", "version": 1, "recorded_at": "2026-12-21T10:00:00+00:00"}}]}}}}, "schema": "inflight.deployment::1.0"}}"#
                    ),
                )
            }
            Held::OtherShardNotTuning => (
                ".opentide/states/deployment",
                other,
                format!(
                    r#"{{"object_uuid": "{other}", "platforms": {{"sysdig": {{"lab": {{"id": "43", "name": "New base", "policies": []}}}}}}, "schema": "deployment.state::1.0"}}"#
                ),
            ),
        };
        std::fs::create_dir_all(ws.path().join(folder)).unwrap();
        std::fs::write(ws.path().join(folder).join(format!("{owner}.json")), text).unwrap();
        let (bound, unusable) = opentide_workspace::state::inflight::record_bindings(
            &opentide_workspace::OsFs,
            ws.path(),
        );
        assert_eq!(unusable, Vec::<String>::new());
        assert_eq!(
            bound.iter().any(|binding| binding.tuning),
            matches!(held, Held::OwnRecord | Held::OtherRecord),
            "{held:?}"
        );
        let events = tempfile::tempdir().unwrap();
        let env = if pull_request {
            pull_request_env(events.path(), SYSDIG_TOKEN)
        } else {
            Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())])
        };
        let args = Args {
            strategies: if pull_request {
                vec!["PREVIEW".into()]
            } else {
                vec!["PREVIEW".into(), "RELEASE".into()]
            },
            uuids: vec![uuid.to_owned()],
            platform: Some("sysdig".to_owned()),
            keep_deprecated: Some(true),
            ..Args::default()
        };
        let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
        read.push((
            held,
            pull_request,
            rows(&sent).remove(0).0,
            stand.rules(),
            err,
        ));
    }
    let read: Vec<(Held, bool, &str, Vec<&str>)> = read
        .iter()
        .map(|(held, pull_request, status, rules, _)| {
            (
                *held,
                *pull_request,
                status.as_str(),
                rules.iter().map(String::as_str).collect(),
            )
        })
        .collect();
    assert_eq!(
        read,
        [
            (Held::OtherShard, false, "deployed", vec!["43", "44"]),
            (Held::OtherDuplicates, false, "failed", vec!["42", "43"]),
            (Held::OwnRecord, true, "deployed", vec!["42", "43", "44"]),
            (Held::OwnRecord, false, "deployed", vec!["43"]),
            (Held::OtherRecord, true, "deployed", vec!["42", "43", "44"]),
            (Held::OtherRecord, false, "deployed", vec!["43", "44"]),
            (Held::OtherShardNotTuning, false, "failed", vec!["42", "43"]),
        ]
    );
}

/// The push that merges [`renamed_tuning_reruns`]' pull request, which folds
/// the record and finishes the replacement of rule 42 by rule 43.
fn finish_the_merged_rename(
    rt: &tokio::runtime::Runtime,
    server: &wiremock::MockServer,
    stand: &SysdigPolicies,
    ws: &Path,
    uuid: &str,
    args: Args,
) {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;

    // The push of the merge: it folds, then deploys.
    let forge = tempfile::tempdir().unwrap();
    let states = forge.path().join("states.json");
    std::fs::write(&states, r#"{"github": {"41": "merged"}}"#).unwrap();
    let env = Env::from_pairs([
        ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        change_states: Some(states.to_str().unwrap().to_owned()),
        ..args
    };
    let captured = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            // `inflight_folded` is an info line.
            debug: true,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let (sent, err) = tracing::subscriber::with_default(subscriber(layer), || {
        // Under `cargo test`, another test's thread may have registered the
        // `inflight_folded` callsite while no subscriber wanted it, and
        // cached that: rebuilt now, the interest includes this scope's
        // subscriber, so the line is captured whatever runs beside it.
        tracing::callsite::rebuild_interest_cache();
        deploy_with(ws, &args, &env, &opentide_connectors::builtin(), 0)
    });
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    // The fold moved the record's binding into the shard, displacing nothing.
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    let folded: Vec<&str> = log
        .lines()
        .filter(|line| line.contains("inflight_folded"))
        .collect();
    assert_eq!(folded.len(), 1, "{log}");
    assert!(folded[0].contains("moved"), "{log}");
    assert!(!log.contains("inflight_displaced"), "{log}");
    assert!(!log.contains("inflight_duplicate"), "{log}");
    // The replacement is finished: the row reads `update`, not `recreated`,
    // and rule 42 is retired.
    assert_eq!(actions(&sent), ["update"], "{err}");
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(
        results[0].get("reason").and_then(Json::as_str),
        None,
        "{err}"
    );
    assert_eq!(stand.names(), [("43".to_owned(), "New base".to_owned())]);
    let requests = rt.block_on(server.received_requests()).unwrap();
    let sent_as = |method: &str| -> Vec<String> {
        requests
            .iter()
            .filter(|request| request.method.as_str() == method)
            .map(|request| request.url.path().to_owned())
            .collect()
    };
    // Over all three runs: one `POST`, and one `DELETE`, rule 42's.
    assert_eq!(sent_as("POST").len(), 1);
    let deletes = sent_as("DELETE");
    assert_eq!(deletes.len(), 1, "{deletes:?}");
    assert!(deletes[0].ends_with("/42"), "{deletes:?}");
    let shard = shard_of(ws, uuid);
    assert!(shard.contains("\"id\": \"43\""), "{shard}");
    assert!(!shard.contains("replaces"), "{shard}");
    assert!(!shard.contains("displaced"), "{shard}");
    // The record held only the binding: it is gone, with no `displaced`.
    assert_eq!(record_of(ws, uuid), "");
}

/// #3509: a real run reads the rule as the tenant is sent it, its
/// `[[modifiers]]` applied, as the dry run does: `lab`'s modifier renames the
/// rule bound under its file's name, so the run replaces it.
#[test]
fn sysdig_a_rule_a_tenants_modifier_renames_is_replaced() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Recorded rule", &[(102, &["Recorded rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000306";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Recorded rule", "policies": [102]}"#,
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let mut toml = std::fs::read_to_string(&config).unwrap();
    toml.push_str(
        "\n[[modifiers]]\nname = \"lab\"\n[modifiers.conditions]\ntenants = [\"lab\"]\n\
         [modifiers.set]\nname = \"Lab rule\"\n",
    );
    std::fs::write(&config, toml).unwrap();
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let Json::Array(changes) = value(&sent, "changes") else {
        panic!("no changes: {err}")
    };
    assert_eq!(changes[0].get("replaces"), Some(&Json::str("42")), "{err}");
    assert_eq!(
        changes[0].get("replaces_name"),
        Some(&Json::str("Recorded rule"))
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(stand.holding("Lab rule"), ["102"]);
}

/// T6 through `opentide deploy`: a disable leaves the recorded policy and
/// the desired one, and the shard records none.
#[test]
fn sysdig_a_disable_leaves_the_recorded_and_desired_policies() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new(
        "Recorded rule",
        &[(101, &["Recorded rule"]), (102, &["Recorded rule"])],
    );
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000303";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("DISABLED"),
        r#"{"id": "42", "name": "Recorded rule", "policies": [101]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent)[0].0, "deployed", "{err}");
    assert_eq!(stand.holding("Recorded rule"), Vec::<String>::new());
    assert!(shard_of(ws.path(), uuid).contains("\"policies\": []"));
}

/// T7 through `opentide deploy`: `REMOVED` while a policy holds the rule
/// leaves it first, then deletes; the binding goes.
#[test]
fn sysdig_a_removed_rule_leaves_its_policies_then_is_deleted() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new(
        "Recorded rule",
        &[(101, &["Recorded rule"]), (103, &["Recorded rule"])],
    );
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000304";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("REMOVED"),
        r#"{"id": "42", "name": "Recorded rule", "policies": [101]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent)[0].0, "deployed", "{err}");
    assert_eq!(stand.holding("Recorded rule"), Vec::<String>::new());
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json"))
            .exists()
    );
}

/// T17 through `opentide deploy --prune`: a rule whose file is gone has no
/// block, yet leaves every policy holding it, the one its block named
/// included, and is deleted; its shard goes.
#[test]
fn sysdig_a_pruned_rule_leaves_every_policy_holding_it() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new(
        "Recorded rule",
        &[
            (101, &["Recorded rule"]),
            (102, &["Recorded rule", "Other"]),
        ],
    );
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000305";
    let ws = sysdig_bound(
        &server,
        uuid,
        None,
        r#"{"id": "42", "name": "Recorded rule", "policies": [101]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let args = Args {
        strategies: vec!["RELEASE".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        prune: true,
        ..Args::default()
    };
    let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(stand.holding("Recorded rule"), Vec::<String>::new());
    assert_eq!(stand.holding("Other"), ["102"]);
    assert!(
        !ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json"))
            .exists()
    );
}

/// A prune leaves the policies holding the name the binding records, which
/// comes first: the tenant's rule answers another name here, which no policy
/// holds, while the lookup of the recorded name lists it.
#[test]
fn sysdig_a_pruned_rule_leaves_the_policies_holding_its_recorded_name() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Renamed on the tenant", &[(101, &["Recorded rule"])]);
    let server = stand.mount(&rt);
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::path("/api/secure/rules/groups"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"[{"id": 42, "name": "Recorded rule"}]"#),
            )
            .with_priority(1)
            .mount(&server),
    );
    let uuid = "00000000-0000-4000-8099-000000000306";
    let ws = sysdig_bound(
        &server,
        uuid,
        None,
        r#"{"id": "42", "name": "Recorded rule", "policies": [101]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let args = Args {
        strategies: vec!["RELEASE".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        prune: true,
        ..Args::default()
    };
    let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(stand.holding("Recorded rule"), Vec::<String>::new());
}

/// A prune whose rule its read found, but which the lookup of the recorded
/// name does not list, fails with nothing written (sysdig-1.25, Retire one
/// rule step 1): the read and the lookup disagree, so neither proves the
/// rule gone, and the policies keep the name.
#[test]
fn sysdig_a_pruned_rule_its_lookup_does_not_list_fails_with_nothing_written() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Renamed on the tenant", &[(101, &["Recorded rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000307";
    let ws = sysdig_bound(
        &server,
        uuid,
        None,
        r#"{"id": "42", "name": "Recorded rule", "policies": [101]}"#,
    );
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned())]);
    let args = Args {
        strategies: vec!["RELEASE".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        prune: true,
        ..Args::default()
    };
    let (sent, err) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 1);
    let rows = rows(&sent);
    assert_eq!(rows.len(), 1, "{err}");
    assert_eq!(rows[0].0, "failed", "{err}");
    assert!(
        rows[0].1.as_deref().is_some_and(|error| error.contains(
            "its read found rule 42, but the lookup does not list it; rule 42 was not taken out \
             of its policies or deleted"
        )),
        "{rows:?}"
    );
    assert!(err.contains("sysdig_rule_lookup_failed"), "{err}");
    assert_eq!(stand.holding("Recorded rule"), ["101".to_owned()]);
}

/// Mounts the runtime policy `p7` (id 7) on *server*, listed and read by id,
/// already holding *names*: a Sysdig rule names a policy to run in (#3448),
/// and one these stand-ins create joins it with no write.
fn sysdig_policy_holding(
    rt: &tokio::runtime::Runtime,
    server: &wiremock::MockServer,
    names: &[&str],
) {
    use wiremock::matchers::{method, path};
    let rules: Vec<String> = names
        .iter()
        .map(|name| format!(r#"{{"ruleName": "{name}", "enabled": true}}"#))
        .collect();
    let quoted: Vec<String> = names.iter().map(|name| format!("\"{name}\"")).collect();
    let policy = format!(
        r#"{{"id": 7, "name": "p7", "type": "falco", "version": 1, "enabled": true, "isDefault": false, "templateId": 0, "ruleNames": [{}], "rules": [{}]}}"#,
        quoted.join(", "),
        rules.join(", ")
    );
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_body_string(format!("[{policy}]")),
            )
            .mount(server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/7"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(policy))
            .mount(server)
            .await;
        // The preflight's name check (#3451): no rule holds the name.
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .mount(server)
            .await;
    });
}

/// A pull request run's CI: GitHub Actions on pull request 41, its event
/// file in *dir*, and *secrets*.
fn pull_request_env(dir: &Path, secrets: &[(&str, &str)]) -> Env {
    let event = dir.join("event.json");
    std::fs::write(
        &event,
        "{\"pull_request\": {\"number\": 41, \"html_url\": \"https://github.com/o/r/pull/41\"}}",
    )
    .unwrap();
    Env::from_pairs(
        secrets
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
            .chain([
                ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
                ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
                (
                    "GITHUB_EVENT_PATH".to_owned(),
                    event.to_str().unwrap().to_owned(),
                ),
            ]),
    )
}

/// [`sysdig_bound`], but the binding is in the rule's inflight id record, as
/// an earlier run of pull request 41 wrote it, and the shard holds none.
fn sysdig_record_bound(
    server: &wiremock::MockServer,
    uuid: &str,
    binding: &str,
) -> tempfile::TempDir {
    let ws = sysdig_bound(server, uuid, Some("STAGING"), binding);
    std::fs::remove_file(
        ws.path()
            .join(format!(".opentide/states/deployment/{uuid}.json")),
    )
    .unwrap();
    write_record(ws.path(), uuid, "sysdig", "lab", binding);
    ws
}

/// The Sysdig token of a stand-in tenant.
const SYSDIG_TOKEN: &[(&str, &str)] = &[("SYSDIG_SECURE_API_TOKEN", "token")];

/// Writes *uuid*'s inflight id record: *binding* (JSON) on *tenant* of
/// *platform*, as pull request 41 recorded it.
fn write_record(ws: &Path, uuid: &str, platform: &str, tenant: &str, binding: &str) {
    let records = ws.join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&records).unwrap();
    std::fs::write(
        records.join(format!("{uuid}.json")),
        format!(
            "{{\"changes\": {{\"{platform}\": {{\"{tenant}\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{uuid}\", \"platforms\": {{\"{platform}\": {{\"{tenant}\": {binding}}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
}

/// The rule's inflight id record, as written.
fn record_of(ws: &Path, uuid: &str) -> String {
    std::fs::read_to_string(ws.join(format!(".opentide/inflight/deployment/{uuid}.json")))
        .unwrap_or_default()
}

/// A pull request rerun goes by the binding its record holds, whole: the
/// policies it recorded, so a rule moved from 101 to 102 leaves 101, and the
/// record, not the shard, records 102.
#[test]
fn sysdig_a_pull_request_rerun_leaves_the_policy_its_record_records() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Recorded rule", &[(101, &["Recorded rule"]), (102, &[])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000311";
    let ws = sysdig_record_bound(
        &server,
        uuid,
        r#"{"id": "42", "name": "Recorded rule", "policies": [101]}"#,
    );
    let events = tempfile::tempdir().unwrap();
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &pull_request_env(events.path(), SYSDIG_TOKEN),
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(stand.holding("Recorded rule"), ["102"]);
    assert_eq!(stand.rules(), ["42"]);
    let record = record_of(ws.path(), uuid);
    assert!(record.contains("\"id\": \"42\""), "{record}");
    assert!(!record.contains("101"), "{record}");
    assert_eq!(shard_of(ws.path(), uuid), "");
}

/// A pull request rerun finishes the replacement its record holds pending:
/// rule 42, which the earlier run's rename could not delete, goes. The tenant
/// takes `PREVIEW` alone: on production's, `deploy_unwritten_shard.rs` holds
/// when a rule no shard binds goes.
#[test]
fn sysdig_a_pull_request_rerun_finishes_the_replacement_its_record_holds() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &[])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000312";
    let ws = sysdig_record_bound(
        &server,
        uuid,
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let config = (ws.path()).join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let preview = text.replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]");
    assert_ne!(preview, text);
    std::fs::write(&config, preview).unwrap();
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    // The first run renames: rule 43 replaces 42, whose delete fails.
    stand.fail_deletes(1);
    deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(stand.rules(), ["42", "43"]);
    let record = record_of(ws.path(), uuid);
    assert!(record.contains("\"replaces\": \"42\""), "{record}");
    // The rerun reads the pending replacement from the record and ends it.
    let (sent, err) = deploy(
        ws.path(),
        "sysdig",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
    assert_eq!(stand.rules(), ["43"]);
    let record = record_of(ws.path(), uuid);
    assert!(!record.contains("replaces"), "{record}");
    assert_eq!(shard_of(ws.path(), uuid), "");
}

/// Row 3c, a second pull request: 7 renamed the rule the shard binds (43
/// replaces 42), and 41's run uses 43, in policy 102 where the record still
/// says 101. The record then lists both changes, policy 102, and still the
/// rule 43 replaces.
#[test]
fn sysdig_a_second_pull_request_is_listed_on_a_rename_of_the_shards_rule() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(101, &["Old rule"]), (102, &["Old rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000317";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let shard = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    let run = || {
        let (sent, err) = deploy(
            ws.path(),
            "sysdig",
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(stand.rules(), ["42", "43"], "{err}");
    };
    run();
    // The record as pull request 7's run would have left it, with the rule in
    // policy 101 then.
    write_record(
        ws.path(),
        uuid,
        "sysdig",
        "lab",
        r#"{"id": "43", "name": "Recorded rule", "policies": [101], "replaces": "42", "replaces_name": "Old rule"}"#,
    );
    let path = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{uuid}.json"));
    let first = record_of(ws.path(), uuid)
        .replace("\"number\": 41", "\"number\": 7")
        .replace("/pull/41", "/pull/7");
    std::fs::write(&path, first).unwrap();
    run();
    let record: serde_json::Value = serde_json::from_str(&record_of(ws.path(), uuid)).unwrap();
    let binding = &record["platforms"]["sysdig"]["lab"];
    assert_eq!(binding["id"], "43", "{record}");
    assert_eq!(binding["replaces"], "42", "{record}");
    assert_eq!(binding["policies"], serde_json::json!([102]), "{record}");
    let changes = record["changes"]["sysdig"]["lab"].as_array().unwrap();
    let numbers: Vec<_> = changes.iter().map(|change| &change["number"]).collect();
    assert_eq!(numbers, [7, 41], "{record}");
    assert_eq!(shard_of(ws.path(), uuid), shard);
}

/// The binding of `lab` in *uuid*'s inflight id record: its id, the id it
/// replaces, and the ids under `duplicates`.
fn recorded_ids(ws: &Path, uuid: &str) -> (String, Option<String>, Vec<String>) {
    let record: serde_json::Value = serde_json::from_str(&record_of(ws, uuid)).unwrap();
    let text = |value: &serde_json::Value| value.as_str().map(str::to_owned);
    let binding = &record["platforms"]["sysdig"]["lab"];
    let duplicates = record["duplicates"]["sysdig"]["lab"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|listed| text(&listed["id"]))
        .collect();
    (
        text(&binding["id"]).unwrap_or_default(),
        text(&binding["replaces"]),
        duplicates,
    )
}

/// Row 3c, a rule renamed again in its pull request (#4575): the shard binds
/// 42, the first rename made 43, and the second makes 44. The run leaves 43
/// on the tenant, so the record lists it under `duplicates`, whole but for
/// what it replaced: a cleanup deletes it. Renamed back to the first new
/// name, the run takes 43 again rather than fail on its name, and lists 44.
#[test]
fn sysdig_a_pull_request_that_renames_a_rule_again_lists_the_one_it_leaves() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000318";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let shard = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    let run = |name: &str| {
        let rule_file = ws.path().join("objects/rules/a.yaml");
        let text = std::fs::read_to_string(&rule_file).unwrap();
        let held = text.lines().find(|line| line.starts_with("name: "));
        let text = text.replace(held.unwrap(), &format!("name: {name}"));
        std::fs::write(&rule_file, text).unwrap();
        let (sent, err) = deploy(
            ws.path(),
            "sysdig",
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(shard_of(ws.path(), uuid), shard);
        recorded_ids(ws.path(), uuid)
    };
    let replaced = || Some("42".to_owned());
    assert_eq!(run("Recorded rule"), ("43".into(), replaced(), vec![]));
    let again = ("44".to_owned(), replaced(), vec!["43".to_owned()]);
    assert_eq!(run("Third rule"), again);
    assert_eq!(stand.rules(), ["42", "43", "44"]);
    let record: serde_json::Value = serde_json::from_str(&record_of(ws.path(), uuid)).unwrap();
    assert_eq!(
        record["duplicates"]["sysdig"]["lab"],
        serde_json::json!([{"id": "43", "name": "Recorded rule", "policies": [102]}])
    );
    // A rerun changes neither.
    assert_eq!(run("Third rule"), again);
    let back = ("43".to_owned(), replaced(), vec!["44".to_owned()]);
    assert_eq!(run("Recorded rule"), back);
    assert_eq!(stand.rules(), ["42", "43", "44"]);
}

/// Table 1 of #4575: a rename, taken back, then another. The rename back
/// retires the rule the first rename made (sysdig-1.1 1.28), so the record,
/// which is gone with its last binding, has nothing to list, then or later.
#[test]
fn sysdig_a_pull_request_that_takes_a_rename_back_leaves_no_rule_unnamed() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old rule", &[(102, &["Old rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000319";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old rule", "policies": [102]}"#,
    );
    let shard = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    let rule_file = ws.path().join("objects/rules/a.yaml");
    let mut held = "Recorded rule";
    for (name, rules, recorded) in [
        ("Recorded rule", &["42", "43"][..], Some(("43", Some("42")))),
        ("Old rule", &["42"], None),
        // The stand-in gives the deleted rule's id again.
        ("Third rule", &["42", "43"], Some(("43", Some("42")))),
    ] {
        let text = std::fs::read_to_string(&rule_file).unwrap();
        let text = text.replace(&format!("name: {held}\n"), &format!("name: {name}\n"));
        std::fs::write(&rule_file, text).unwrap();
        held = name;
        let (sent, err) = deploy(
            ws.path(),
            "sysdig",
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(stand.rules(), rules, "{name}");
        match recorded {
            Some((id, replaces)) => {
                let held = (id.to_owned(), replaces.map(str::to_owned), Vec::new());
                assert_eq!(recorded_ids(ws.path(), uuid), held, "{name}");
            }
            None => assert_eq!(record_of(ws.path(), uuid), "", "{name}"),
        }
        assert_eq!(shard_of(ws.path(), uuid), shard);
    }
}

/// Table 2 of #4575: a renamed tuning on a tenant that takes only `PREVIEW`,
/// whose shard binds the old one. The run that creates 43 deletes 42, which
/// the shard, that it cannot write, still binds: the record says 43 replaces
/// it, so a rerun goes by 43. A second rename then ends 43 and says the same
/// of 44; neither is listed, since the run deleted 43.
#[test]
fn sysdig_a_renamed_tuning_on_a_preview_only_tenant_is_created_once() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Old base", &[]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000320";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Old base", "policies": [], "tuning": true}"#,
    );
    let platform = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&platform).unwrap();
    let text = text.replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]");
    std::fs::write(&platform, text).unwrap();
    let shard = shard_of(ws.path(), uuid);
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    for (base, held) in [
        ("New base", "43"),
        ("New base", "43"),
        ("New base", "43"),
        ("Third base", "44"),
        ("Third base", "44"),
    ] {
        std::fs::write(
            ws.path().join("objects/rules/a.yaml"),
            rule(
                "Recorded rule",
                uuid,
                "Recorded.",
                &format!(
                    "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    \
                     append_to_rule: {base}\n    condition: and not proc.name in (sh)\n"
                ),
            ),
        )
        .unwrap();
        let (sent, err) = deploy(
            ws.path(),
            "sysdig",
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(stand.names(), [(held.to_owned(), base.to_owned())], "{err}");
        assert_eq!(
            recorded_ids(ws.path(), uuid),
            (held.to_owned(), Some("42".to_owned()), vec![])
        );
        let record = record_of(ws.path(), uuid);
        assert!(
            record.contains("\"replaces_name\": \"Old base\""),
            "{record}"
        );
        assert!(record.contains("\"replaces_tuning\": true"), "{record}");
        assert_eq!(shard_of(ws.path(), uuid), shard);
    }
}

/// Runs git in *dir*, as a person with no configuration of their own.
fn git(dir: &Path, args: &[&str]) {
    let status = std::process::Command::new("git")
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

/// `opentide deploy retire-staging --closed-unmerged` *closed* over *ws*,
/// whose objects and shards are the default branch's tip.
fn retire_staging(ws: &Path, closed: Vec<u64>) {
    let (exit, report) = retired_staging(ws, closed);
    assert_eq!(exit, ExitCode::Success, "{report}");
}

/// The same, whatever came of it: its exit code and its report.
fn retired_staging(ws: &Path, closed: Vec<u64>) -> (ExitCode, String) {
    use opentide_cli::commands::deploy_retire_staging as retire;
    git(ws, &["init", "-q", "-b", "main"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "--allow-empty", "-m", "tip"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    let env = Env::from_pairs([
        ("OPENTIDE_DEFAULT_BRANCH".to_owned(), "main".to_owned()),
        ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
    ]);
    let registry = opentide_connectors::builtin_with(
        &opentide_connectors::Environment::from_pairs(env.iter()),
    );
    let report = retire::report(
        &retire::Args {
            closed_unmerged: closed,
            forge: Some("github".to_owned()),
            change_states: None,
        },
        &retire::Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted: &|| false,
            registry: &registry,
            now: jiff::Timestamp::now(),
        },
    );
    (report.outcome.exit_code, format!("{report:?}"))
}

/// A rule or a tuning on a Sysdig tenant that accepts both strategies, bound
/// as 42, and the runs of its pull requests and of production.
struct SysdigRename {
    stand: SysdigPolicies,
    _server: wiremock::MockServer,
    _rt: tokio::runtime::Runtime,
    ws: tempfile::TempDir,
    events: tempfile::TempDir,
    uuid: &'static str,
    tuning: bool,
}

impl SysdigRename {
    /// The shard binds 42, "Old name".
    fn new(uuid: &'static str, tuning: bool) -> Self {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let held: &[&str] = if tuning { &[] } else { &["Old name"] };
        let stand = SysdigPolicies::new("Old name", &[(102, held)]);
        if tuning {
            stand.add_tuning("42", "Old name");
        }
        let server = stand.mount(&rt);
        let binding = if tuning {
            r#"{"id": "42", "name": "Old name", "policies": [], "tuning": true}"#
        } else {
            r#"{"id": "42", "name": "Old name", "policies": [102]}"#
        };
        let ws = sysdig_bound(&server, uuid, Some("STAGING"), binding);
        Self {
            stand,
            _server: server,
            _rt: rt,
            ws,
            events: tempfile::tempdir().unwrap(),
            uuid,
            tuning,
        }
    }

    /// The block of *status* under *name*: its own, or the rule's it tunes.
    fn named(&self, name: &str, status: &str) {
        let block = if self.tuning {
            format!("    append_to_rule: {name}\n    condition: and not proc.name in (sh)\n")
        } else {
            format!("    name: {name}\n    condition: spawned_process\n    policies: [102]\n")
        };
        std::fs::write(
            self.ws.path().join("objects/rules/a.yaml"),
            rule(
                "Recorded rule",
                self.uuid,
                "Recorded.",
                &format!(
                    "  sysdig:\n    schema: platform::sysdig::1.0\n    status: {status}\n{block}"
                ),
            ),
        )
        .unwrap();
    }

    /// The run of pull request *number*, its block under *name*: what the
    /// record then holds.
    fn pull_request(&self, number: u64, name: &str) -> (String, Option<String>, Vec<String>) {
        self.pull_request_logged(number, name);
        recorded_ids(self.ws.path(), self.uuid)
    }

    /// The same run, what it printed and logged.
    fn pull_request_logged(&self, number: u64, name: &str) -> String {
        self.named(name, "STAGING");
        let env = pull_request_env(self.events.path(), SYSDIG_TOKEN);
        let event = self.events.path().join("event.json");
        let text = std::fs::read_to_string(&event).unwrap();
        std::fs::write(&event, text.replace("41", &number.to_string())).unwrap();
        let args = Args {
            strategies: vec!["PREVIEW".into(), "RELEASE".into()],
            all: true,
            platform: Some("sysdig".to_owned()),
            keep_deprecated: Some(true),
            ..Args::default()
        };
        let (sent, err) =
            deploy_logged(self.ws.path(), &args, &env, &opentide_connectors::builtin());
        let waits = err.contains("so nothing was written");
        let done = if waits { "skipped" } else { "deployed" };
        let done = vec![(done.to_owned(), None)];
        assert_eq!(rows(&sent), done, "{number} {name}: {err}");
        self.nothing_is_forgotten();
        err
    }

    /// The production run of the default branch, its block under *name*,
    /// with the forge's answer *states*, if it was asked.
    fn production(&self, name: &str, states: Option<&str>) {
        self.named(name, "PRODUCTION");
        let file = self.events.path().join("states.json");
        if let Some(states) = states {
            std::fs::write(&file, states).unwrap();
        }
        let env = Env::from_pairs([
            ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ]);
        let args = Args {
            strategies: vec!["PREVIEW".into(), "RELEASE".into()],
            all: true,
            platform: Some("sysdig".to_owned()),
            keep_deprecated: Some(true),
            change_states: states.map(|_| file.to_str().unwrap().to_owned()),
            ..Args::default()
        };
        let (sent, err) = deploy_with(
            self.ws.path(),
            &args,
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        let done = vec![("deployed".to_owned(), None)];
        assert_eq!(rows(&sent), done, "{name} {states:?}: {err}");
        self.nothing_is_forgotten();
    }

    /// Every rule on the tenant is named by the shard or the record, and the
    /// one the shard binds is there and not listed for a cleanup, but beside
    /// an older binding of the record, which the fold tells by it.
    fn nothing_is_forgotten(&self) {
        let shard: serde_json::Value =
            serde_json::from_str(&shard_of(self.ws.path(), self.uuid)).unwrap();
        let bound = shard["platforms"]["sysdig"]["lab"]["id"].as_str().unwrap();
        let record = record_of(self.ws.path(), self.uuid);
        let rules = self.stand.rules();
        assert!(rules.iter().any(|id| id == bound), "{rules:?} {shard}");
        for id in &rules {
            let held = format!("\"{id}\"");
            assert!(
                record.contains(&held) || shard.to_string().contains(&held),
                "{id}: {shard} {record}"
            );
        }
        let record: serde_json::Value = serde_json::from_str(&record).unwrap_or_default();
        let older = &record["platforms"]["sysdig"]["lab"]["id"];
        let lists: &[&str] = if older.is_string() && older != bound {
            &["displaced"]
        } else {
            &["duplicates", "displaced"]
        };
        for list in lists {
            let entries = record[list]["sysdig"]["lab"].as_array();
            assert!(
                !entries
                    .into_iter()
                    .flatten()
                    .any(|entry| entry["id"] == bound),
                "{list}: {shard} {record}"
            );
        }
    }

    /// The id the shard binds, and the names of the rules on the tenant.
    fn left(&self) -> (String, Vec<(String, String)>) {
        let shard: serde_json::Value =
            serde_json::from_str(&shard_of(self.ws.path(), self.uuid)).unwrap();
        let bound = shard["platforms"]["sysdig"]["lab"]["id"].as_str().unwrap();
        (bound.to_owned(), self.stand.names())
    }
}

/// The arguments of a run of every rule on Sysdig.
fn sysdig_all() -> Args {
    Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("sysdig".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    }
}

impl SysdigRename {
    /// Production renamed the rule and could not finish: its `DELETE` of 42
    /// failed, so the shard binds 43, "New name", with `replaces` 42, both on
    /// the tenant. *in_policy*: 42 is in its policy still, and 43 in none, as
    /// when a join failed.
    fn half_finished(uuid: &'static str, tuning: bool, in_policy: bool) -> Self {
        let run = Self::new(uuid, tuning);
        if !tuning {
            // 42 as a deploy leaves it: with the rule's marker.
            let rule = format!(
                r#"{{"id": 42, "version": 1, "name": "Old name", "tags": ["opentide_uuid:{uuid}"], "details": {{"append": false}}}}"#
            );
            let mut held = run.stand.0.lock().unwrap();
            if let Json::Object(rules) = &mut held.0 {
                rules.insert("42".to_owned(), Json::parse(&rule).unwrap());
            }
        }
        let err = run.production_failing("New name", None);
        let shard: serde_json::Value =
            serde_json::from_str(&shard_of(run.ws.path(), run.uuid)).unwrap();
        let bound = &shard["platforms"]["sysdig"]["lab"];
        assert_eq!(bound["id"], "43", "{shard} {err}");
        assert_eq!(bound["replaces"], "42", "{shard} {err}");
        assert_eq!(run.stand.rules(), ["42", "43"], "{err}");
        if in_policy {
            let mut held = run.stand.0.lock().unwrap();
            let old = held.1.to_compact().replace("New name", "Old name");
            held.1 = Json::parse(&old).unwrap();
        }
        run
    }

    /// A production run whose every `DELETE` fails, with the forge's answer
    /// *states*: what it logged.
    fn production_failing(&self, name: &str, states: Option<&str>) -> String {
        self.named(name, "PRODUCTION");
        let file = self.events.path().join("states.json");
        if let Some(states) = states {
            std::fs::write(&file, states).unwrap();
        }
        let args = Args {
            change_states: states.map(|_| file.to_str().unwrap().to_owned()),
            ..sysdig_all()
        };
        let env = Env::from_pairs([
            ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ]);
        self.stand.fail_deletes(100);
        let registry = opentide_connectors::builtin();
        let (_, err) = deploy_with(self.ws.path(), &args, &env, &registry, 1);
        self.stand.fail_deletes(0);
        err
    }

    /// Pull request *number* deploys the rule under *name* with *status*:
    /// the codes of what failed.
    fn staged(&self, number: u64, name: &str, status: &str) -> Vec<String> {
        self.named(name, status);
        let env = pull_request_env(self.events.path(), SYSDIG_TOKEN);
        let event = self.events.path().join("event.json");
        let text = std::fs::read_to_string(&event).unwrap();
        std::fs::write(&event, text.replace("41", &number.to_string())).unwrap();
        let registry = opentide_connectors::builtin();
        let (sent, _) = deploy_logged(self.ws.path(), &sysdig_all(), &env, &registry);
        self.nothing_is_forgotten();
        rows(&sent)
            .into_iter()
            .filter_map(|(_, code)| code)
            .collect()
    }
}

/// One step of a history: a pull request, the rule's name and its status.
type Step = (u64, &'static str, &'static str);

/// Every history of *steps* steps by *numbers*, under each name and status.
fn histories(numbers: &[u64], statuses: &[&'static str], steps: usize) -> Vec<Vec<Step>> {
    let mut all = vec![Vec::new()];
    for _ in 0..steps {
        let mut longer = Vec::new();
        for history in all {
            for &number in numbers {
                for name in ["Old name", "New name", "Third name"] {
                    for &status in statuses {
                        let mut next: Vec<Step> = history.clone();
                        next.push((number, name, status));
                        longer.push(next);
                    }
                }
            }
        }
        all = longer;
    }
    all
}

/// Runs *history* from a production rename not finished; what it broke. No
/// step may fail, delete 42 or 43, which the shard names, or take 42 out of its
/// policy but by disabling it under its own name. The cleanup, once the pull
/// requests closed, deletes neither, and production's next run retires 42.
fn unfinished_rename_broken_by(tuning: bool, in_policy: bool, history: &[Step]) -> Vec<String> {
    let run =
        SysdigRename::half_finished("00000000-0000-4000-8099-000000000337", tuning, in_policy);
    let mut broken = Vec::new();
    let mut refused = Vec::new();
    let mut disabled = false;
    let mut check = |at: String, disabled: bool| {
        let rules = run.stand.rules();
        for id in ["42", "43"] {
            if !rules.iter().any(|held| held == id) {
                broken.push(format!("{at}: {id} is gone"));
            }
        }
        if in_policy && !disabled && run.stand.holding("Old name").is_empty() {
            broken.push(format!("{at}: 42 left its policy"));
        }
    };
    for step @ (number, name, status) in history {
        disabled |= *name == "Old name" && *status == "DISABLED";
        let failed = run.staged(*number, name, status);
        check(format!("{step:?} {failed:?}"), disabled);
        // A tuning carries no marker: after a third name, the block cannot be
        // told to be the one the shard still replaces, and nothing is written.
        refused.extend(
            failed
                .iter()
                .filter(|why| !(tuning && *name == "Old name" && why.contains("cannot be told")))
                .map(|why| format!("{step:?}: {why}")),
        );
    }
    run.named("New name", "PRODUCTION");
    retire_staging(run.ws.path(), vec![41, 52]);
    check("cleanup".to_owned(), disabled);
    run.production("New name", None);
    let (bound, left) = run.left();
    if bound != "43" || left.iter().any(|(id, _)| id == "42") {
        broken.push(format!("production: {bound} {left:?}"));
    }
    broken.extend(refused);
    broken
}

/// #4603: production's rename is not finished, and one pull request, or two,
/// deploy the rule under each name, enabled or disabled, in every order: the
/// rules the shard names are production's to retire.
fn no_history_breaks_an_unfinished_rename(tuning: bool, in_policy: bool) {
    let steps = std::env::var("SYSDIG_HISTORY_STEPS").map_or(2, |steps| steps.parse().unwrap());
    let mut all = histories(&[41, 52], &["STAGING", "DISABLED"], steps);
    // Which of the two pull requests runs first makes no difference.
    all.retain(|history| history[0].0 == 41);
    // The third name's rule, made and listed, is taken back disabled.
    all.push(vec![
        (41, "Third name", "STAGING"),
        (41, "Old name", "STAGING"),
        (41, "Third name", "DISABLED"),
    ]);
    let mut broken = Vec::new();
    for history in all {
        for problem in unfinished_rename_broken_by(tuning, in_policy, &history) {
            broken.push(format!("{history:?}: {problem}"));
        }
    }
    assert!(
        broken.is_empty(),
        "{}:\n{}",
        broken.len(),
        broken.join("\n")
    );
}

#[test]
fn sysdig_no_pull_request_retires_the_rule_production_is_still_replacing() {
    no_history_breaks_an_unfinished_rename(false, false);
}

#[test]
fn sysdig_no_pull_request_takes_the_rule_production_is_still_replacing_out_of_its_policy() {
    no_history_breaks_an_unfinished_rename(false, true);
}

#[test]
fn sysdig_no_pull_request_retires_the_tuning_production_is_still_replacing() {
    no_history_breaks_an_unfinished_rename(true, false);
}

/// #4603: production's rename is not finished, and a pull request that names
/// the rule again merges. Production ends with the merged rule alone, and none
/// is forgotten. When it cannot finish that one either, the cleanup deletes
/// no rule: 42 may be the one that runs.
#[test]
fn sysdig_a_merge_over_an_unfinished_rename_forgets_no_rule() {
    let merged = Some(r#"{"github": {"41": "merged"}}"#);
    for (tuning, in_policy) in [(false, false), (false, true), (true, false)] {
        for (names, last) in [
            (&["Third name"][..], "Third name"),
            (&["Old name", "Third name"], "Third name"),
            (&["Old name"], "Old name"),
            // Merged for its other changes: the rename back was dropped.
            (&["Old name"], "New name"),
        ] {
            for stuck in [false, true] {
                let case = format!("{tuning} {in_policy} {names:?} {last} {stuck}");
                let run = SysdigRename::half_finished(
                    "00000000-0000-4000-8099-000000000338",
                    tuning,
                    in_policy,
                );
                for name in names {
                    assert!(run.staged(41, name, "STAGING").is_empty(), "{case}");
                }
                if stuck {
                    let held = run.stand.rules();
                    run.production_failing(last, merged);
                    let (exit, report) = retired_staging(run.ws.path(), Vec::new());
                    assert_eq!(exit, ExitCode::Success, "{case}: {report}");
                    let kept = report.contains("production has not finished");
                    assert_eq!(kept, last == "Third name", "{case}: {report}");
                    assert_eq!(run.stand.rules(), held, "{case}");
                    run.nothing_is_forgotten();
                }
                run.production(last, merged);
                retire_staging(run.ws.path(), Vec::new());
                run.nothing_is_forgotten();
                let record = format!(".opentide/inflight/deployment/{}.json", run.uuid);
                assert!(!run.ws.path().join(record).exists(), "{case}");
                let (bound, left) = run.left();
                assert_eq!(left, [(bound, last.to_owned())], "{case}");
            }
        }
    }
}

/// #4603: a pull request that deletes the rule's file, with `--prune`, while
/// production's rename is not finished and the record binds the rule it still
/// replaces: nothing is deleted. The dry run says so too.
#[test]
fn sysdig_a_pull_requests_prune_leaves_the_rule_production_is_still_replacing() {
    for tuning in [false, true] {
        let run =
            SysdigRename::half_finished("00000000-0000-4000-8099-000000000339", tuning, !tuning);
        assert!(run.staged(41, "Old name", "STAGING").is_empty(), "{tuning}");
        // Another rule keeps the workspace whole.
        let rules = run.ws.path().join("objects/rules");
        std::fs::remove_file(rules.join("a.yaml")).unwrap();
        let draft = rule(
            "Draft rule",
            "00000000-0000-4000-8099-000000000399",
            "Draft.",
            "  sysdig:\n    schema: platform::sysdig::1.0\n    status: DESIGN\n    condition: spawned_process\n    policies: [102]\n",
        );
        std::fs::write(rules.join("b.yaml"), draft).unwrap();
        let env = pull_request_env(run.events.path(), SYSDIG_TOKEN);
        let args = Args {
            strategies: vec!["RELEASE".into()],
            prune: true,
            ..sysdig_all()
        };
        let registry = opentide_connectors::builtin();
        let (sent, err) = deploy_logged(run.ws.path(), &args, &env, &registry);
        assert_eq!(run.stand.rules(), ["42", "43"], "{tuning}: {err}");
        assert!(
            err.contains("still replaces id 42") && err.contains("deployment_state_shard_kept"),
            "{err} {:?}",
            rows(&sent)
        );
        if !tuning {
            assert!(!run.stand.holding("Old name").is_empty(), "{err}");
        }
        run.nothing_is_forgotten();
    }
}

/// #4603: the rule a merge listed (42) is taken by another pull request while
/// production still cannot finish. Closing that one, or renaming on, leaves
/// 42 on the tenant and in state: it may be the rule that runs.
#[test]
fn sysdig_a_listed_rule_a_pull_request_takes_outlives_an_unfinished_merge() {
    let merged = Some(r#"{"github": {"41": "merged"}}"#);
    for next in [None, Some("STAGING"), Some("DISABLED")] {
        let run = SysdigRename::half_finished("00000000-0000-4000-8099-000000000340", false, true);
        assert!(run.staged(41, "Third name", "STAGING").is_empty());
        run.production_failing("Third name", merged);
        assert!(run.staged(52, "Old name", "STAGING").is_empty());
        let held = run.stand.holding("Old name");
        assert!(!held.is_empty(), "{next:?}");
        if let Some(status) = next {
            assert!(run.staged(52, "Third name", status).is_empty(), "{next:?}");
        }
        run.named("Third name", "PRODUCTION");
        retire_staging(run.ws.path(), vec![52]);
        assert!(run.stand.rules().contains(&"42".to_owned()), "{next:?}");
        assert_eq!(run.stand.holding("Old name"), held, "{next:?}");
        run.nothing_is_forgotten();
        // Production finishes, and nothing keeps the older rules any more.
        run.production("Third name", merged);
        retire_staging(run.ws.path(), vec![52]);
        let (bound, left) = run.left();
        assert_eq!(left, [(bound, "Third name".to_owned())], "{next:?}");
    }
}

/// Pull request 41 renamed the rule (43), then 52 ran, which names it as the
/// shard does (42) or by a third name: 43 is 41's, so the record keeps it as
/// it is (sysdig-1.1 1.28 and 1.29). 41 merges, whether the forge was asked
/// or not, and a cleanup may run before production does: production has 43,
/// and 52, closed unmerged, takes nothing of it. A tuning, which carries no
/// marker, the same.
#[test]
fn sysdig_production_takes_a_merged_rename_back_beside_another_open_change() {
    let merged = r#"{"github": {"41": "merged", "52": "open"}}"#;
    for tuning in [false, true] {
        for theirs in ["Old name", "Third name"] {
            for states in [Some(merged), None] {
                for cleaned_first in [false, true] {
                    let case = format!("{tuning} {theirs} {states:?} {cleaned_first}");
                    let run = SysdigRename::new("00000000-0000-4000-8099-000000000323", tuning);
                    assert_eq!(run.pull_request(41, "New name").0, "43", "{case}");
                    let record = record_of(run.ws.path(), run.uuid);
                    run.pull_request(52, theirs);
                    assert_eq!(record_of(run.ws.path(), run.uuid), record, "{case}");
                    assert_eq!(run.stand.rules(), ["42", "43"], "{case}");
                    run.named("New name", "PRODUCTION");
                    if cleaned_first {
                        let held = run.stand.rules();
                        retire_staging(run.ws.path(), Vec::new());
                        run.nothing_is_forgotten();
                        assert_eq!(run.stand.rules(), held, "{case}");
                    }
                    run.production("New name", states);
                    assert_eq!(run.left().0, "43", "{case}");
                    // Another deploy changes nothing.
                    run.production("New name", states);
                    retire_staging(run.ws.path(), vec![52]);
                    run.nothing_is_forgotten();
                    let only = vec![("43".to_owned(), "New name".to_owned())];
                    assert_eq!(run.left(), ("43".to_owned(), only), "{case}");
                    assert_eq!(record_of(run.ws.path(), run.uuid), "", "{case}");
                }
            }
        }
    }
}

/// Pull requests 41 and 52 share rule 43, and 41 renames it again: 43 is 52's
/// staging copy too, so nothing is created, written or listed, a tuning or
/// not (sysdig-1.1 1.29), and a cleanup leaves it. Once 52 closes, 41's rerun
/// makes the rename; merged instead, 41's name is production's to make.
#[test]
fn sysdig_a_rename_again_leaves_a_rule_another_open_change_holds() {
    for tuning in [false, true] {
        for merges in [false, true] {
            let case = format!("{tuning} {merges}");
            let run = SysdigRename::new("00000000-0000-4000-8099-000000000327", tuning);
            run.pull_request(41, "New name");
            run.pull_request(52, "New name");
            let record = record_of(run.ws.path(), run.uuid);
            for number in [41, 52] {
                assert!(
                    record.contains(&format!("pull/{number}")),
                    "{case}: {record}"
                );
            }
            let held = (vec!["42", "43"], run.stand.names());
            let log = run.pull_request_logged(41, "Third name");
            assert_eq!(record_of(run.ws.path(), run.uuid), record, "{case}");
            // The author is told which rule was not renamed, and what to do.
            let warned: Vec<&str> = log
                .lines()
                .filter(|line| line.contains("sysdig_rule_shared"))
                .collect();
            assert_eq!(warned.len(), 1, "{case}: {log}");
            for told in [
                "the name 'Third name' was not deployed",
                "rule 43 ('New name')",
                "wait until https://github.com/o/r/pull/52 is merged or closed, or close it",
            ] {
                assert!(warned[0].contains(told), "{case}: {told}: {}", warned[0]);
            }
            run.named("Old name", "PRODUCTION");
            retire_staging(run.ws.path(), Vec::new());
            assert_eq!(
                (run.stand.rules(), run.stand.names()),
                (held.0.iter().map(|id| (*id).to_owned()).collect(), held.1),
                "{case}"
            );
            if merges {
                run.production(
                    "Third name",
                    Some(r#"{"github": {"41": "merged", "52": "open"}}"#),
                );
                retire_staging(run.ws.path(), vec![52]);
                let (_, names) = run.left();
                let names: Vec<&str> = names.iter().map(|(_, name)| name.as_str()).collect();
                assert_eq!(names, ["Third name"], "{case}");
                assert_eq!(record_of(run.ws.path(), run.uuid), "", "{case}");
            } else {
                retire_staging(run.ws.path(), vec![52]);
                let again = run.pull_request(41, "Third name");
                let expected = (
                    "44".to_owned(),
                    Some("42".to_owned()),
                    vec!["43".to_owned()],
                );
                assert_eq!(again, expected, "{case}");
            }
            run.nothing_is_forgotten();
        }
    }
}

/// Pull request 41 renamed the rule (43), then again (44), which lists 43; 52
/// merges with the name 43 has, whether the forge was asked or not. Production
/// takes 43 back rather than fail on its name, retires 42, and 44 goes when
/// 41 closes. A cleanup that runs first leaves 43 to production.
#[test]
fn sysdig_production_takes_a_listed_rule_back_for_another_merged_change() {
    for tuning in [false, true] {
        for states in [Some(r#"{"github": {"41": "open", "52": "merged"}}"#), None] {
            for cleaned_first in [false, true] {
                let case = format!("{tuning} {states:?} {cleaned_first}");
                let run = SysdigRename::new("00000000-0000-4000-8099-000000000328", tuning);
                run.pull_request(41, "New name");
                assert_eq!(run.pull_request(41, "Third name").2, ["43"], "{case}");
                run.named("New name", "PRODUCTION");
                if cleaned_first {
                    retire_staging(run.ws.path(), Vec::new());
                    assert_eq!(run.stand.rules(), ["42", "43", "44"], "{case}");
                }
                run.production("New name", states);
                assert_eq!(run.left().0, "43", "{case}");
                retire_staging(run.ws.path(), vec![41]);
                run.nothing_is_forgotten();
                let only = vec![("43".to_owned(), "New name".to_owned())];
                assert_eq!(run.left(), ("43".to_owned(), only), "{case}");
                assert_eq!(record_of(run.ws.path(), run.uuid), "", "{case}");
            }
        }
    }
}

/// Pull request 41 made 43, then 44, and production took 43 back (or made a
/// rule of its own) for another change. 41 then takes production's name, and
/// merges, whether it ran again or not: 44 is older than production's rule
/// and never displaces it.
#[test]
fn sysdig_an_older_record_binding_never_displaces_productions_rule() {
    for tuning in [false, true] {
        for name in ["New name", "Fourth name"] {
            for rerun in [false, true] {
                let case = format!("{tuning} {name} {rerun}");
                let run = SysdigRename::new("00000000-0000-4000-8099-000000000329", tuning);
                run.pull_request(41, "New name");
                run.pull_request(41, "Third name");
                run.production(name, Some(r#"{"github": {"41": "open"}}"#));
                let bound = run.left().0;
                if rerun {
                    run.pull_request(41, name);
                    assert!(
                        !record_of(run.ws.path(), run.uuid).contains("pull/41"),
                        "{case}"
                    );
                } else if name != "New name" {
                    // Nothing says which is older: the forge says 41 merged,
                    // and its last run made 44 (deployment-state, row merged).
                    continue;
                }
                run.production(name, Some(r#"{"github": {"41": "merged"}}"#));
                retire_staging(run.ws.path(), Vec::new());
                run.nothing_is_forgotten();
                let only = vec![(bound.clone(), name.to_owned())];
                assert_eq!(run.left(), (bound, only), "{case}");
                assert_eq!(record_of(run.ws.path(), run.uuid), "", "{case}");
            }
        }
    }
}

/// 52 made 42's rule, which landed by another route: the shard and the record
/// both bind it, and the record lists 52. 41 renames it: the new rule, 43, is
/// 41's alone (deployment-state 1.39). 52 merges, as the forge says or by its
/// version alone, and the shard keeps 42 and the record 43; 41 closes unmerged,
/// and 43 goes at once.
#[test]
fn sysdig_a_rename_of_a_rule_the_record_binds_too_is_its_own_changes_alone() {
    let merged = r#"{"github": {"41": "open", "52": "merged"}}"#;
    for (tuning, states) in [
        (false, Some(merged)),
        (true, Some(merged)),
        (false, None),
        (true, None),
    ] {
        let case = format!("{tuning} {states:?}");
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000332", tuning);
        let shard = shard_of(run.ws.path(), run.uuid);
        let shard_path = run
            .ws
            .path()
            .join(format!(".opentide/states/deployment/{}.json", run.uuid));
        std::fs::remove_file(&shard_path).unwrap();
        let mut held: serde_json::Value = serde_json::from_str(&shard).unwrap();
        let platforms = held["platforms"].take();
        let change = serde_json::json!({
            "number": 52, "platform": "github", "recorded_at": "2026-12-21T10:15:00+00:00",
            "url": "https://github.com/o/r/pull/52", "version": 1,
        });
        let record = serde_json::json!({
            "changes": {"sysdig": {"lab": [change]}},
            "object_uuid": run.uuid,
            "platforms": platforms,
            "schema": "inflight.deployment::1.0",
        });
        let records = run.ws.path().join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&records).unwrap();
        std::fs::write(
            records.join(format!("{}.json", run.uuid)),
            serde_json::to_string_pretty(&record).unwrap(),
        )
        .unwrap();
        std::fs::write(&shard_path, &shard).unwrap();
        let (id, replaces, listed) = run.pull_request(41, "New name");
        assert_eq!(
            (id.as_str(), replaces.as_deref()),
            ("43", Some("42")),
            "{case}"
        );
        assert_eq!(listed, Vec::<String>::new(), "{case}");
        let record = record_of(run.ws.path(), run.uuid);
        assert!(record.contains("pull/41"), "{record}");
        assert!(!record.contains("pull/52"), "{record}");
        // 41 raised the rule's version, which the default branch does not have yet.
        assert_eq!(record.matches(r#""version": 1"#).count(), 1, "{record}");
        std::fs::write(
            records.join(format!("{}.json", run.uuid)),
            record.replace(r#""version": 1"#, r#""version": 2"#),
        )
        .unwrap();
        run.production("Old name", states);
        assert_eq!(run.left().0, "42", "{case}");
        assert_eq!(run.stand.rules(), ["42", "43"], "{case}");
        let left = recorded_ids(run.ws.path(), run.uuid);
        assert_eq!(
            left,
            ("43".to_owned(), Some("42".to_owned()), vec![]),
            "{case}"
        );
        retire_staging(run.ws.path(), vec![41]);
        assert_eq!(run.stand.rules(), ["42"], "{case}");
        assert_eq!(record_of(run.ws.path(), run.uuid), "", "{case}");
    }
}

/// Pull request 41 made 43, production moved on to a rule of its own, and 41
/// closed. A cleanup whose tip does not say what it deploys deletes nothing
/// and keeps the record; the next one, which reads it, deletes 43 alone.
#[test]
fn sysdig_a_cleanup_that_cannot_read_the_tip_deletes_no_rule() {
    for tuning in [false, true] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000331", tuning);
        run.pull_request(41, "New name");
        run.production("Fourth name", Some(r#"{"github": {"41": "open"}}"#));
        let (record, rules) = (record_of(run.ws.path(), run.uuid), run.stand.rules());
        let path = run.ws.path().join("objects/rules/a.yaml");
        let tip = std::fs::read_to_string(&path).unwrap();
        for unread in [
            tip.replace("PRODUCTION", "NO_SUCH_STATUS"),
            "a: [".to_owned(),
        ] {
            assert_ne!(unread, tip);
            std::fs::write(&path, unread).unwrap();
            let (exit, report) = retired_staging(run.ws.path(), vec![41]);
            assert_eq!(exit, ExitCode::Failure, "{tuning}: {report}");
            assert_eq!(run.stand.rules(), rules, "{tuning}: {report}");
            assert_eq!(record_of(run.ws.path(), run.uuid), record, "{tuning}");
        }
        std::fs::write(&path, tip).unwrap();
        retire_staging(run.ws.path(), vec![41]);
        let bound = run.left().0;
        assert_eq!(run.stand.rules(), [bound], "{tuning}");
        assert_eq!(record_of(run.ws.path(), run.uuid), "", "{tuning}");
    }
}

/// Pull request 52 made 43, which 41 may share, then production moved on to a
/// rule of its own: 41's rename to a third name would list 43, 52's staging
/// copy, for the cleanup. It waits: nothing is written, and the row is
/// skipped. 41 leaves 43 to 52 all the same: merged, it would else put 43 in
/// the place of production's rule.
#[test]
fn sysdig_a_rename_of_productions_rule_leaves_another_changes_older_copy() {
    for (tuning, shared) in [(false, false), (true, false), (false, true), (true, true)] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000330", tuning);
        run.pull_request(52, "New name");
        let record = record_of(run.ws.path(), run.uuid);
        if shared {
            run.pull_request(41, "New name");
        }
        run.production(
            "Fourth name",
            Some(r#"{"github": {"41": "open", "52": "open"}}"#),
        );
        let rules = run.stand.rules();
        let log = run.pull_request_logged(41, "Third name");
        assert!(log.contains("sysdig_rule_shared"), "{tuning}: {log}");
        assert_eq!(record_of(run.ws.path(), run.uuid), record, "{tuning}");
        run.named("Fourth name", "PRODUCTION");
        retire_staging(run.ws.path(), Vec::new());
        assert_eq!(run.stand.rules(), rules, "{tuning}");
        // Once 52 closes, the rename is made.
        retire_staging(run.ws.path(), vec![52]);
        let (_, replaces, listed) = run.pull_request(41, "Third name");
        assert_eq!((replaces, listed), (Some(run.left().0), vec![]), "{tuning}");
    }
}

/// The same, but 52 merges after 41, its block still under its own name:
/// its rule replaces 43, which goes, and the tenant is left with one.
#[test]
fn sysdig_a_merge_after_production_took_a_rename_back_replaces_it_once() {
    for tuning in [false, true] {
        for theirs in ["Old name", "New name", "Third name"] {
            let run = SysdigRename::new("00000000-0000-4000-8099-000000000324", tuning);
            run.pull_request(41, "New name");
            run.pull_request(
                52,
                if theirs == "New name" {
                    "Old name"
                } else {
                    theirs
                },
            );
            run.production(
                "New name",
                Some(r#"{"github": {"41": "merged", "52": "open"}}"#),
            );
            assert_eq!(run.left().0, "43", "{tuning} {theirs}");
            run.production(
                theirs,
                Some(r#"{"github": {"41": "merged", "52": "merged"}}"#),
            );
            retire_staging(run.ws.path(), Vec::new());
            run.nothing_is_forgotten();
            let (_, names) = run.left();
            let names: Vec<&str> = names.iter().map(|(_, name)| name.as_str()).collect();
            assert_eq!(names, [theirs], "{tuning}");
            assert_eq!(record_of(run.ws.path(), run.uuid), "", "{tuning} {theirs}");
        }
    }
}

/// #4702: a merged rename displaced production's rule, 44, and the next push
/// takes the rename back, before or after a staging cleanup: production takes
/// 44 back rather than fail on its name, a tuning by the record's list, a rule
/// also when it carries no marker. The merge's rule goes, and nothing stays
/// for a cleanup.
#[test]
fn sysdig_production_takes_a_displaced_rule_back() {
    for (tuning, marked) in [(false, true), (false, false), (true, false)] {
        for cleanup in [false, true] {
            let case = format!("{tuning} {marked} {cleanup}");
            let run = SysdigRename::new("00000000-0000-4000-8099-000000000327", tuning);
            run.pull_request(41, "New name");
            run.production("Third name", Some(r#"{"github": {"41": "open"}}"#));
            assert_eq!(run.left().0, "44", "{case}");
            let merged = Some(r#"{"github": {"41": "merged"}}"#);
            run.production("New name", merged);
            assert_eq!(run.left().0, "43", "{case}");
            let record: serde_json::Value =
                serde_json::from_str(&record_of(run.ws.path(), run.uuid)).unwrap();
            assert_eq!(record["displaced"]["sysdig"]["lab"][0]["id"], "44");
            if !marked && !tuning {
                let mut held = run.stand.0.lock().unwrap();
                if let Json::Object(rules) = &mut held.0 {
                    let rule = r#"{"id": 44, "version": 1, "name": "Third name", "tags": []}"#;
                    rules.insert("44".to_owned(), Json::parse(rule).unwrap());
                }
            }
            if cleanup {
                // It reads the tip that deploys the name again, and leaves 44.
                run.named("Third name", "PRODUCTION");
                retire_staging(run.ws.path(), Vec::new());
                assert!(run.stand.rules().contains(&"44".to_owned()), "{case}");
            }
            run.production("Third name", None);
            let only = vec![("44".to_owned(), "Third name".to_owned())];
            assert_eq!(run.left(), ("44".to_owned(), only), "{case}");
            assert_eq!(record_of(run.ws.path(), run.uuid), "", "{case}");
        }
    }
}

/// #4702: while the default branch deploys a displaced rule's name disabled,
/// the cleanup keeps a rule, which production disables, and deletes a tuning,
/// which production only removes: kept, it would run on for good.
#[test]
fn sysdig_a_cleanup_deletes_the_displaced_tuning_a_disabled_block_names() {
    for tuning in [false, true] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000328", tuning);
        run.pull_request(41, "New name");
        run.production("Third name", Some(r#"{"github": {"41": "open"}}"#));
        run.production("New name", Some(r#"{"github": {"41": "merged"}}"#));
        run.named("Third name", "DISABLED");
        retire_staging(run.ws.path(), Vec::new());
        let left = run.stand.rules();
        assert!(left.contains(&"43".to_owned()), "{left:?}");
        assert_eq!(left.contains(&"44".to_owned()), !tuning, "{left:?}");
    }
}

/// A rename to a second name, a third and back to the second in one pull
/// request: the last run takes 43 back, a tuning too, which it finds by the
/// record's list and the name the tenant holds it under. Closed, the pull
/// request leaves only 42.
#[test]
fn sysdig_a_rename_taken_again_in_its_pull_request_is_the_same_rule() {
    for tuning in [false, true] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000325", tuning);
        for (name, id, listed) in [
            ("New name", "43", None),
            ("Third name", "44", Some("43")),
            ("New name", "43", Some("44")),
            ("New name", "43", Some("44")),
        ] {
            let (bound, replaces, duplicates) = run.pull_request(41, name);
            assert_eq!(bound, id, "{tuning} {name}");
            assert_eq!(replaces.as_deref(), Some("42"), "{tuning} {name}");
            assert_eq!(duplicates, Vec::from_iter(listed), "{tuning} {name}");
        }
        assert_eq!(run.stand.rules().len(), 3, "{tuning}");
        run.named("Old name", "PRODUCTION");
        retire_staging(run.ws.path(), vec![41]);
        let only = vec![("42".to_owned(), "Old name".to_owned())];
        assert_eq!(run.left(), ("42".to_owned(), only), "{tuning}");
        assert_eq!(record_of(run.ws.path(), run.uuid), "", "{tuning}");
    }
}

/// A tuning the record lists is not taken back when the tenant holds its id
/// as something else: not a tuning any more, or under another name. A tuning
/// is created, and the listed one stays for the cleanup.
#[test]
fn sysdig_a_listed_tuning_the_tenant_holds_as_another_rule_is_not_taken() {
    for renamed in [false, true] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000326", true);
        run.pull_request(41, "New name");
        run.pull_request(41, "Third name");
        if renamed {
            run.stand.add_tuning("43", "By hand");
        } else {
            let mut held = run.stand.0.lock().unwrap();
            if let Json::Object(rules) = &mut held.0 {
                let rule = r#"{"id": 43, "version": 1, "name": "New name", "tags": []}"#;
                rules.insert("43".to_owned(), Json::parse(rule).unwrap());
            }
        }
        let (bound, _, listed) = run.pull_request(41, "New name");
        assert_eq!(bound, "45", "{renamed}");
        assert_eq!(listed, ["43", "44"], "{renamed}");
    }
}

/// A tuning the shard binds, deleted by hand: the pull request's run creates
/// it again, and reruns go by the new one rather than create another.
#[test]
fn sysdig_a_tuning_deleted_by_hand_is_created_again_once() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    // The tenant's one rule, 42, is not the tuning the shard binds, 40.
    let stand = SysdigPolicies::new("Unrelated", &[]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000322";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "40", "name": "New base", "policies": [], "tuning": true}"#,
    );
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        rule(
            "Recorded rule",
            uuid,
            "Recorded.",
            "  sysdig:\n    schema: platform::sysdig::1.0\n    status: STAGING\n    \
             append_to_rule: New base\n    condition: and not proc.name in (sh)\n",
        ),
    )
    .unwrap();
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(events.path(), SYSDIG_TOKEN);
    for _ in 0..3 {
        let (sent, err) = deploy(
            ws.path(),
            "sysdig",
            &env,
            &opentide_connectors::builtin(),
            0,
        );
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        assert_eq!(stand.rules(), ["42", "43"], "{err}");
        assert_eq!(
            recorded_ids(ws.path(), uuid),
            ("43".to_owned(), Some("40".to_owned()), vec![])
        );
    }
}

/// A pull request rerun of a rule whose `from: signals` query names another
/// rule: both bound in their inflight id records by an earlier run of the
/// pull request, not the shard. The rule naming the other filters on the id
/// the named rule's record binds.
#[test]
fn datadog_a_pull_request_rerun_filters_on_the_id_a_record_binds() {
    use wiremock::matchers::{body_partial_json, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, _) = datadog_stand(&server);
    let named = "00000000-0000-4000-8099-0000000000e3";
    let naming = "00000000-0000-4000-8099-0000000000e4";
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "Correlated",
                    naming,
                    "Correlated.",
                    &datadog_signals_block(named),
                ),
            ),
            (
                "b.yaml",
                rule("Failed logins", named, "Failed logins.", DATADOG_BLOCK),
            ),
        ],
    );
    write_record(ws.path(), named, "datadog", "eu", "\"id-named\"");
    write_record(ws.path(), naming, "datadog", "eu", "\"id-naming\"");
    rt.block_on(async {
        for id in ["id-named", "id-naming"] {
            wiremock::Mock::given(method("GET"))
                .and(path(format!("/api/v2/security_monitoring/rules/{id}")))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
                    serde_json::json!({"id": id, "version": 1, "name": "Before", "isDefault": false}),
                ))
                .mount(&server)
                .await;
        }
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v2/security_monitoring/rules/validation"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path("/api/v2/security_monitoring/rules/id-naming"))
            .and(body_partial_json(serde_json::json!({
                "queries": [{"query": "@workflow.rule.id:(id-named)", "dataSource": "security_signals"}],
            })))
            .respond_with(|request: &wiremock::Request| {
                let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                stored["id"] = "id-naming".into();
                stored["version"] = 2.into();
                wiremock::ResponseTemplate::new(200).set_body_json(stored)
            })
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path("/api/v2/security_monitoring/rules/id-named"))
            .respond_with(|request: &wiremock::Request| {
                let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
                stored["id"] = "id-named".into();
                stored["version"] = 2.into();
                wiremock::ResponseTemplate::new(200).set_body_json(stored)
            })
            .expect(1)
            .mount(&server)
            .await;
    });
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(
        events.path(),
        &[("DD_API_KEY", "api"), ("DD_APP_KEY", "app")],
    );
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert!(
        rows(&sent).iter().all(|(status, _)| status == "deployed"),
        "{:?}",
        rows(&sent)
    );
    assert_eq!(shard_of(ws.path(), named), "");
}

/// A pull request run creates a rule (its id goes to its inflight id
/// record, not the shard) and, in the same run, the rule whose `from:
/// signals` query names it: that query filters on the id the run just
/// recorded. The rerun updates both by their records, the naming rule still
/// filtering on that id.
#[test]
fn datadog_a_pull_request_run_creates_a_named_rule_and_filters_on_its_recorded_id() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, _) = datadog_stand(&server);
    let named = "00000000-0000-4000-8099-0000000000e7";
    let naming = "00000000-0000-4000-8099-0000000000e8";
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[
            (
                "a.yaml",
                rule(
                    "Correlated",
                    naming,
                    "Correlated.",
                    &datadog_signals_block(named),
                ),
            ),
            (
                "b.yaml",
                rule("Failed logins", named, "Failed logins.", DATADOG_BLOCK),
            ),
        ],
    );
    let filter = serde_json::json!({
        "queries": [{"query": "@workflow.rule.id:(id-named)", "dataSource": "security_signals"}],
    });
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(
        events.path(),
        &[("DD_API_KEY", "api"), ("DD_APP_KEY", "app")],
    );

    // The first run: neither rule has an id; one listing finds no copy, and
    // both are created, the named one first.
    rt.block_on(datadog_first_pull_request_run(&server, &filter));
    let (sent, err) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert!(
        rows(&sent).iter().all(|(status, _)| status == "deployed"),
        "{:?} {err}",
        rows(&sent)
    );
    assert!(record_of(ws.path(), named).contains("\"id-named\""));
    assert!(record_of(ws.path(), naming).contains("\"id-naming\""));
    assert_eq!(shard_of(ws.path(), named), "");
    assert_eq!(shard_of(ws.path(), naming), "");

    // The rerun: both are bound by their records, read and updated; no
    // listing and no create.
    rt.block_on(datadog_pull_request_rerun(&server, &filter));
    let (sent, err) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    rt.block_on(server.verify());
    assert!(
        rows(&sent).iter().all(|(status, _)| status == "deployed"),
        "{:?} {err}",
        rows(&sent)
    );
    let requests = rt.block_on(server.received_requests()).unwrap_or_default();
    assert!(
        requests
            .iter()
            .all(|request| request.method.as_str() != "POST"
                || request.url.path().ends_with("/validation")),
        "the rerun creates nothing"
    );
}

/// The stand's answer to a create or an update: the body sent, as rule *id*
/// at *version*.
fn datadog_stored_as(
    id: &'static str,
    version: i64,
) -> impl Fn(&wiremock::Request) -> wiremock::ResponseTemplate {
    move |request: &wiremock::Request| {
        let mut stored: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
        stored["id"] = id.into();
        stored["version"] = version.into();
        wiremock::ResponseTemplate::new(200).set_body_json(stored)
    }
}

/// The first pull request run of [`datadog_a_pull_request_run_creates_a_named_rule_and_filters_on_its_recorded_id`]:
/// one listing, and a create of each rule, the naming one filtering on
/// `filter`.
async fn datadog_first_pull_request_run(server: &wiremock::MockServer, filter: &serde_json::Value) {
    use wiremock::matchers::{body_partial_json, method, path};
    let answer = datadog_stored_as;
    datadog_listing(server, serde_json::json!([]), 1).await;
    wiremock::Mock::given(method("POST"))
        .and(path("/api/v2/security_monitoring/rules/validation"))
        .respond_with(wiremock::ResponseTemplate::new(204))
        .mount(server)
        .await;
    wiremock::Mock::given(method("POST"))
        .and(path("/api/v2/security_monitoring/rules"))
        .and(body_partial_json(serde_json::json!({"name": "Correlated"})))
        .and(body_partial_json(filter.clone()))
        .respond_with(answer("id-naming", 1))
        .expect(1)
        .mount(server)
        .await;
    wiremock::Mock::given(method("POST"))
        .and(path("/api/v2/security_monitoring/rules"))
        .and(body_partial_json(
            serde_json::json!({"name": "Failed logins"}),
        ))
        .respond_with(answer("id-named", 1))
        .expect(1)
        .mount(server)
        .await;
}

/// The rerun of [`datadog_a_pull_request_run_creates_a_named_rule_and_filters_on_its_recorded_id`]:
/// both rules read and updated by their records' ids, the naming one
/// filtering on `filter`.
async fn datadog_pull_request_rerun(server: &wiremock::MockServer, filter: &serde_json::Value) {
    use wiremock::matchers::{body_partial_json, method, path};
    let answer = datadog_stored_as;
    server.reset().await;
    for id in ["id-named", "id-naming"] {
        wiremock::Mock::given(method("GET"))
            .and(path(format!("/api/v2/security_monitoring/rules/{id}")))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"id": id, "version": 1, "name": "Before", "isDefault": false}),
            ))
            .mount(server)
            .await;
    }
    wiremock::Mock::given(method("POST"))
        .and(path("/api/v2/security_monitoring/rules/validation"))
        .respond_with(wiremock::ResponseTemplate::new(204))
        .mount(server)
        .await;
    wiremock::Mock::given(method("PUT"))
        .and(path("/api/v2/security_monitoring/rules/id-naming"))
        .and(body_partial_json(filter.clone()))
        .respond_with(answer("id-naming", 2))
        .expect(1)
        .mount(server)
        .await;
    wiremock::Mock::given(method("PUT"))
        .and(path("/api/v2/security_monitoring/rules/id-named"))
        .respond_with(answer("id-named", 2))
        .expect(1)
        .mount(server)
        .await;
}

/// A pull request run whose rule's `from: signals` query names a rule whose
/// inflight id record does not read: the rule fails with the state's code,
/// not as a named rule with no id, and nothing is sent for it. A push run,
/// which does not read the record, says the named rule has no id.
#[test]
fn datadog_a_named_rules_unreadable_record_fails_with_the_states_code() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, _) = datadog_stand(&server);
    let named = "00000000-0000-4000-8099-0000000000e5";
    let naming = "00000000-0000-4000-8099-0000000000e6";
    let ws = workspace(
        "datadog",
        "eu",
        &setup,
        &[(
            "a.yaml",
            rule(
                "Correlated",
                naming,
                "Correlated.",
                &datadog_signals_block(named),
            ),
        )],
    );
    // The naming rule is bound (a rerun); the named rule's record is torn.
    write_record(ws.path(), naming, "datadog", "eu", "\"id-naming\"");
    let folder = ws.path().join(".opentide/inflight/deployment");
    std::fs::write(folder.join(format!("{named}.json")), "{").unwrap();
    let events = tempfile::tempdir().unwrap();
    let env = pull_request_env(
        events.path(),
        &[("DD_API_KEY", "api"), ("DD_APP_KEY", "app")],
    );
    let (sent, _) = deploy(
        ws.path(),
        "datadog",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let rows = rows(&sent);
    assert_eq!(rows.len(), 1, "{rows:?}");
    let (status, error) = &rows[0];
    let error = error.as_deref().unwrap_or_default();
    assert_eq!(status, "failed", "{rows:?}");
    assert!(error.starts_with("deployment_state_"), "{error}");
    assert!(error.contains(named), "{error}");
    // Nothing was sent for the rule: the stand saw no write.
    let written = rt
        .block_on(server.received_requests())
        .unwrap_or_default()
        .into_iter()
        .filter(|request| request.method.as_str() != "GET")
        .count();
    assert_eq!(written, 0);
}

/// A merge request run whose CI metadata does not name the change (GitLab
/// gave no `CI_PROJECT_URL`) says which value is missing, once, rather than
/// fall back in silence.
#[test]
fn a_merge_request_run_that_cannot_name_its_change_says_what_is_missing() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Recorded rule", &[(102, &["Recorded rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000313";
    let ws = sysdig_bound(
        &server,
        uuid,
        Some("STAGING"),
        r#"{"id": "42", "name": "Recorded rule", "policies": [102]}"#,
    );
    let env = [
        ("SYSDIG_SECURE_API_TOKEN", "token".to_owned()),
        ("CI", "true".to_owned()),
        ("CI_PIPELINE_SOURCE", "merge_request_event".to_owned()),
        ("CI_MERGE_REQUEST_IID", "4".to_owned()),
    ];
    let argv = [
        "deploy",
        "--platform",
        "sysdig",
        "--strategy",
        "PREVIEW",
        "--all",
    ];
    let (_, _, err) = cli(ws.path(), &argv, &env);
    assert_eq!(err.matches("missing CI_PROJECT_URL").count(), 1, "{err}");
    assert!(!err.contains("missing CI_MERGE_REQUEST_IID"), "{err}");
    // A run that names its change says nothing of it.
    let mut named = env.to_vec();
    named.push(("CI_PROJECT_URL", "https://gitlab.test/g/p".to_owned()));
    let (_, _, err) = cli(ws.path(), &argv, &named);
    assert!(!err.contains("names no change"), "{err}");
}

/// A pull request run's `deploy --dry-run --json` plans a rule its inflight
/// id record binds as an `update` of that id, as its deploy sends it; a push
/// run, which does not read the record, does not.
#[test]
fn a_pull_requests_dry_run_plans_a_record_bound_rule_as_an_update() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let stand = SysdigPolicies::new("Recorded rule", &[(102, &["Recorded rule"])]);
    let server = stand.mount(&rt);
    let uuid = "00000000-0000-4000-8099-000000000314";
    let ws = sysdig_record_bound(
        &server,
        uuid,
        r#"{"id": "42", "name": "Recorded rule", "policies": [102]}"#,
    );
    let events = tempfile::tempdir().unwrap();
    let event = events.path().join("event.json");
    std::fs::write(
        &event,
        "{\"pull_request\": {\"number\": 41, \"html_url\": \"https://github.com/o/r/pull/41\"}}",
    )
    .unwrap();
    let run = |event_name: &str, persist: bool| {
        let env = [
            ("SYSDIG_SECURE_API_TOKEN", "token".to_owned()),
            ("GITHUB_ACTIONS", "true".to_owned()),
            ("GITHUB_EVENT_NAME", event_name.to_owned()),
            ("GITHUB_EVENT_PATH", event.to_str().unwrap().to_owned()),
        ];
        let mut argv = vec![
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--all",
        ];
        if persist {
            argv.push("--persist-state-externally");
        }
        let (code, out, err) = cli(ws.path(), &argv, &env);
        assert_eq!(code, 0, "{err}{out}");
        let payload = Json::parse(&out).unwrap();
        let Some(Json::Array(changes)) = payload.get("changes").cloned() else {
            panic!("no changes in {out}")
        };
        changes[0]
            .get("action")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned()
    };
    assert_eq!(run("pull_request", false), "update");
    assert_ne!(run("push", false), "update");
    // A run that persists state writes the shard: it reads no record.
    assert_ne!(run("pull_request", true), "update");
}

/// Graylog's stand for the adoption scenario: the version, a definitions
/// listing holding `listed` (one page), and the query check.
async fn graylog_adopt_mounts(server: &wiremock::MockServer, listed: serde_json::Value) {
    use wiremock::matchers::{method, path, query_param};
    graylog_reads_all(server).await;
    wiremock::Mock::given(method("GET"))
        .and(path("/api/"))
        .respond_with(
            wiremock::ResponseTemplate::new(200)
                .set_body_json(serde_json::json!({"version": "7.2.2"})),
        )
        .expect(1)
        .mount(server)
        .await;
    wiremock::Mock::given(method("GET"))
        .and(path("/api/events/definitions/paginated"))
        .and(query_param("page", "1"))
        .and(query_param("per_page", "100"))
        .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(graylog_page(&listed)))
        .expect(1)
        .mount(server)
        .await;
    wiremock::Mock::given(method("POST"))
        .and(path("/api/search/validate"))
        .respond_with(
            wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({"status": "OK"})),
        )
        .mount(server)
        .await;
}

/// A pull request's staging run creates a rule with no recorded id (it used
/// to refuse, `deployment_state_unpersisted`), the marker on the definition
/// it sends: the tag `opentide.<uuid>`, first. A rerun that lost the id
/// finds the definition by that marker in the tenant's listing, adopts it
/// (`adopted: true`) and sends the update to it, with no second create.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "two runs of one scenario, mounts included"
)]
fn graylog_a_pull_request_run_creates_a_new_rule_and_a_rerun_adopts_it() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let setup = format!("url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\n", server.uri());
    let env = Env::from_pairs([
        ("GRAYLOG_TOKEN".to_owned(), "token".to_owned()),
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
    ]);
    let uuid = "00000000-0000-4000-8099-0000000000f7";
    let tag = format!("opentide.{uuid}");
    let ws = workspace(
        "graylog",
        "lab",
        &setup,
        &[(
            "a.yaml",
            rule(
                "Failed logins",
                uuid,
                "Failed logins.",
                &graylog_block("STAGING", "EventID:1"),
            ),
        )],
    );
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("graylog".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let created: std::sync::Arc<std::sync::Mutex<Option<serde_json::Value>>> =
        std::sync::Arc::default();
    let kept = std::sync::Arc::clone(&created);
    rt.block_on(async {
        graylog_adopt_mounts(&server, serde_json::json!([])).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/events/definitions"))
            .respond_with(move |request: &wiremock::Request| {
                *kept.lock().unwrap() = serde_json::from_slice(&request.body).ok();
                wiremock::ResponseTemplate::new(201)
                    .set_body_json(serde_json::json!({"id": GRAYLOG_CREATED}))
            })
            .expect(1)
            .mount(&server)
            .await;
    });
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    assert!(!stderr.contains("deployment_state_unpersisted"), "{stderr}");
    assert_eq!(rows(&sent), [("deployed".to_owned(), None)], "{stderr}");
    assert_eq!(sent.result.exit, ExitCode::Success);
    let sent_body = created.lock().unwrap().clone().unwrap();
    // 7.2 sends the definition wrapped in `entity`; the marker is its first tag.
    assert_eq!(sent_body["entity"]["tags"][0], tag, "{sent_body}");

    // The rerun: no id recorded anywhere, and the tenant holds the
    // definition the first run made, marked.
    let shard = ws
        .path()
        .join(format!(".opentide/states/deployment/{uuid}.json"));
    let _ = std::fs::remove_file(&shard);
    let stored = serde_json::json!({
        "id": GRAYLOG_CREATED,
        "_scope": "DEFAULT",
        "title": "Failed logins",
        "tags": sent_body["entity"]["tags"],
        "description": sent_body["entity"]["description"],
    });
    rt.block_on(async {
        server.reset().await;
        graylog_adopt_mounts(
            &server,
            serde_json::json!([
                {"id": GRAYLOG_KEPT, "tags": ["opentide.00000000-0000-4000-8099-0000000000f8"],
                 "description": "Another rule's."},
                stored.clone(),
            ]),
        )
        .await;
        wiremock::Mock::given(method("GET"))
            .and(path(format!("/api/events/definitions/{GRAYLOG_CREATED}")))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(stored))
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path(format!("/api/events/definitions/{GRAYLOG_CREATED}")))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({})))
            .expect(1)
            .mount(&server)
            .await;
        for verb in ["POST", "DELETE"] {
            wiremock::Mock::given(method(verb))
                .and(path("/api/events/definitions"))
                .respond_with(wiremock::ResponseTemplate::new(500))
                .expect(0)
                .mount(&server)
                .await;
        }
    });
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    assert_eq!(results.len(), 1, "{results:?}{stderr}");
    assert_eq!(
        results[0].get("adopted").and_then(Json::as_bool),
        Some(true),
        "{results:?}"
    );
    assert_eq!(
        results[0].get("external_id").and_then(Json::as_str),
        Some(GRAYLOG_CREATED),
        "{results:?}"
    );
    assert_eq!(sent.result.exit, ExitCode::Success, "{stderr}");
}

/// Graylog lists only the definitions a token may read, 200 and an empty page
/// to one that may read none (#4472). A rule with no recorded id then fails
/// (`graylog_rule_lookup_failed`), naming the permission, and nothing is
/// created: the tenant may hold a copy the token does not see.
#[test]
fn a_graylog_token_that_may_not_read_definitions_creates_no_rule() {
    use wiremock::matchers::{method, path};
    const UNKNOWN: &str = "000000000000000000000000";
    let uuid = "00000000-0000-4000-8099-000000000472";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path(format!("/api/events/definitions/{UNKNOWN}")))
            .respond_with(
                wiremock::ResponseTemplate::new(403).set_body_json(serde_json::json!({
                    "type": "ApiError",
                    "message": format!("Not authorized to access resource id <{UNKNOWN}>"),
                })),
            )
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"version": "7.2.2"})),
            )
            .mount(&server)
            .await;
        graylog_empty_listing(&server).await;
        wiremock::Mock::given(method("POST"))
            .respond_with(
                wiremock::ResponseTemplate::new(201)
                    .set_body_json(serde_json::json!({"id": GRAYLOG_CREATED})),
            )
            .expect(0)
            .mount(&server)
            .await;
    });
    let ws = workspace(
        "graylog",
        "lab",
        &format!("url = \"{}\"\ntoken = \"token\"\n", server.uri()),
        &[(
            "a.yaml",
            rule(
                "Failed logins",
                uuid,
                "Failed logins.",
                &graylog_block("STAGING", "EventID:1"),
            ),
        )],
    );
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("graylog".to_owned()),
        keep_deprecated: Some(true),
        ..Args::default()
    };
    let env = Env::from_pairs(std::iter::empty::<(String, String)>());
    let (sent, stderr) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    rt.block_on(server.verify());
    assert_eq!(sent.result.exit, ExitCode::Failure, "{stderr}");
    let failed = rows(&sent);
    assert_eq!(failed.len(), 1, "{failed:?}");
    assert_eq!(failed[0].0, "failed", "{failed:?}");
    assert!(stderr.contains("graylog_rule_lookup_failed"), "{stderr}");
    assert!(stderr.contains("eventdefinitions:read"), "{stderr}");
}

/// A pull request run's GitHub Actions metadata (pull request 41), its event
/// file in *dir*.
fn pull_request_41(dir: &Path) -> Env {
    let event = dir.join("event.json");
    std::fs::write(
        &event,
        "{\"pull_request\": {\"number\": 41, \"html_url\": \"https://github.com/o/r/pull/41\"}}",
    )
    .unwrap();
    Env::from_pairs([
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
        (
            "GITHUB_EVENT_PATH".to_owned(),
            event.to_str().unwrap().to_owned(),
        ),
    ])
}

/// deployment-state 1.23: a pull request run records the address a deploy
/// derives for a rule on a platform that keeps no id (Splunk's saved-search
/// name) on a `PREVIEW`-only tenant, and lists the change once on a rerun. A
/// run that does not record (a push) writes nothing.
#[test]
fn a_pull_request_records_a_derived_address_on_a_preview_tenant_only() {
    let uuid = "00000000-0000-4000-8099-000000000401";
    let file = |status: &str| {
        rule(
            "Staged search",
            uuid,
            "A rule.",
            &format!("  splunk:\n    status: {status}\n    query: index=main\n"),
        )
    };
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[("a.yaml", file("STAGING"))],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        text.replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]"),
    )
    .unwrap();
    let record = || {
        std::fs::read_to_string(
            ws.path()
                .join(format!(".opentide/inflight/deployment/{uuid}.json")),
        )
        .unwrap_or_default()
    };
    let events = tempfile::tempdir().unwrap();
    let pull = pull_request_41(events.path());
    let run = |env: &Env| {
        let (registry, _) = scripted("splunk", Vec::new());
        let args = Args {
            strategies: vec!["PREVIEW".into()],
            all: true,
            platform: Some("splunk".into()),
            ..Args::default()
        };
        let (sent, text) = deploy_with(ws.path(), &args, env, &registry, 0);
        assert!(
            rows(&sent).iter().all(|(status, _)| status == "deployed"),
            "{text}"
        );
    };
    // A push run does not record.
    run(&Env::from_pairs([
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
    ]));
    assert_eq!(record(), "");
    run(&pull);
    let first = record();
    assert!(
        first.contains("\"splunk\": {\n      \"lab\": \"Staged search\"\n    }"),
        "{first}"
    );
    assert!(first.contains("\"number\": 41"), "{first}");
    // A rerun lists the same change once.
    run(&pull);
    assert_eq!(
        record().matches("\"number\": 41").count(),
        1,
        "{}",
        record()
    );
    assert!(record().contains("\"lab\": \"Staged search\""));
    // A rename changes the address: the new one is bound, and the old copy
    // is kept under `duplicates` for the staging cleanup, never dropped.
    std::fs::write(
        ws.path().join("objects/rules/a.yaml"),
        rule(
            "Renamed search",
            uuid,
            "A rule.",
            "  splunk:\n    status: STAGING\n    query: index=main\n",
        ),
    )
    .unwrap();
    run(&pull);
    let renamed: serde_json::Value = serde_json::from_str(&record()).unwrap();
    assert_eq!(renamed["platforms"]["splunk"]["lab"], "Renamed search");
    assert_eq!(
        renamed["duplicates"]["splunk"]["lab"],
        serde_json::json!(["Staged search"])
    );
}

/// A pull request's run that deletes a Carbon Black Cloud rule (its status
/// maps to `DELETION`, so its report leaves deployment off) on a
/// `PREVIEW`-only tenant removes the address the record bound: the copy is
/// gone, so the cleanup has nothing to delete. A binding of another address
/// is left alone. On a tenant that accepts `RELEASE` the address may be the
/// default branch's (deployment 1.20): nothing is sent, the rule is skipped
/// with `deployment_state_shard_kept`, and the record keeps the binding for
/// the staging cleanup.
#[test]
fn a_pull_request_s_delete_removes_the_derived_address_it_bound() {
    let uuid = "00000000-0000-4000-8003-000000000005";
    for (held, preview_only, deleted, kept) in [
        (format!("\"{uuid}\""), true, true, false),
        ("\"other\"".to_owned(), true, true, true),
        (format!("\"{uuid}\""), false, false, true),
    ] {
        let ws = workspace(
            "carbon_black_cloud",
            "lab",
            CBC_SETUP,
            &[(
                "lucene.yaml",
                rule(
                    "Carbon Black Lucene Rule",
                    uuid,
                    "A rule.",
                    "  carbon_black_cloud:\n    status: REMOVED\n    query: process_name:cmd.exe\n",
                ),
            )],
        );
        if preview_only {
            let config = ws
                .path()
                .join(".opentide/configurations/platforms/carbon_black_cloud.toml");
            let text = std::fs::read_to_string(&config).unwrap().replace(
                "strategies = [\"PREVIEW\", \"RELEASE\"]",
                "strategies = [\"PREVIEW\"]",
            );
            std::fs::write(&config, text).unwrap();
        }
        write_record(ws.path(), uuid, "carbon_black_cloud", "lab", &held);
        let events = tempfile::tempdir().unwrap();
        let mut pairs: Vec<(String, String)> = pull_request_41(events.path())
            .iter()
            .map(|(name, value)| (name.to_owned(), value.to_owned()))
            .collect();
        pairs.push(("CBC_TOKEN".to_owned(), "token".to_owned()));
        let (registry, seen) = scripted("carbon_black_cloud", Vec::new());
        // A PREVIEW run routes a DELETION status with --wide.
        let args = Args {
            strategies: vec![if preview_only { "PREVIEW" } else { "RELEASE" }.into()],
            wide: preview_only,
            all: true,
            platform: Some("carbon_black_cloud".into()),
            keep_deprecated: Some(true),
            ..Args::default()
        };
        let (sent, text) = deploy_logged(ws.path(), &args, &Env::from_pairs(pairs), &registry);
        let case = format!("{held} preview_only={preview_only}");
        assert_eq!(
            seen.seen
                .lock()
                .unwrap()
                .iter()
                .map(|(_, op)| *op)
                .collect::<Vec<_>>(),
            if deleted {
                vec![Operation::Delete]
            } else {
                vec![]
            },
            "{case}: {text}"
        );
        let status = if deleted { "deployed" } else { "skipped" };
        assert!(
            rows(&sent).iter().all(|(row, _)| row == status),
            "{case}: {text}"
        );
        assert_eq!(
            text.contains("deployment_state_shard_kept"),
            !deleted,
            "{case}: {text}"
        );
        assert_eq!(
            !record_of(ws.path(), uuid).is_empty(),
            kept,
            "{case}: {text}"
        );
    }
}

/// How the target branch reaches the checkout in [`derived_on_a_release_tenant`].
#[derive(Clone, Copy)]
enum Fetched {
    /// `refs/remotes/origin/main`, as a fetch leaves it.
    Remote,
    /// Not at all.
    Not,
    /// Only a tag named `origin/main`: no remote branch.
    TagOnly,
}

/// A Splunk workspace in a git repository (at its root, or in its
/// `detections/` folder when *subdir*) whose target branch holds the files
/// *tip* (each relative to the workspace), reached as *fetched*; then the
/// rule `Staged search` (uuid ...0402) at `STAGING` in the work tree, at
/// `objects/rules/a.yaml`, deployed by a pull request run (PREVIEW) to the
/// tenant `lab`, which accepts `PREVIEW` and `RELEASE`. The rule's inflight
/// id record after the run, and the run's log.
fn derived_on_a_release_tenant(
    tip: &[(&str, String)],
    fetched: Fetched,
    subdir: bool,
) -> (String, String) {
    derived_run(&DerivedRun {
        tip,
        fetched,
        subdir,
        ..DerivedRun::default()
    })
}

/// What [`derived_run`] varies.
struct DerivedRun<'a> {
    /// The files at the target branch's tip, relative to the workspace.
    tip: &'a [(&'a str, String)],
    /// How the target branch reaches the checkout.
    fetched: Fetched,
    /// The workspace in `detections/` rather than at the repository's root.
    subdir: bool,
    /// The pull request's `splunk.toml`, instead of the tenant `lab` taking
    /// both strategies.
    config: Option<String>,
    /// The work tree's rules (file name under `objects/rules`, text);
    /// `Staged search` at `STAGING` in `a.yaml` when empty.
    rules: Vec<(&'a str, String)>,
    /// The binding the rule's record holds on `lab` before the run.
    held: Option<&'a str>,
    /// Whether `[promotion]` is on, at the tip and in the work tree; the
    /// default when `None`.
    promotes: Option<bool>,
}

impl Default for DerivedRun<'_> {
    fn default() -> Self {
        Self {
            tip: &[],
            fetched: Fetched::Remote,
            subdir: false,
            config: None,
            rules: Vec::new(),
            held: None,
            promotes: None,
        }
    }
}

/// A rule every tip holds: one with no rules folder tells nothing.
fn bystander() -> (&'static str, String) {
    (
        "objects/rules/bystander.yaml",
        rule(
            "Bystander",
            "00000000-0000-4000-8099-0000000004fe",
            "Another rule.",
            "  splunk: null\n",
        ),
    )
}

/// [`derived_on_a_release_tenant`], as *run* varies it. A tip file the
/// pull request's work tree also has (its configuration) is committed at
/// the tip's text and put back after.
fn derived_run(run: &DerivedRun<'_>) -> (String, String) {
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[],
    );
    let repo = ws.path();
    let root = if run.subdir {
        let inner = repo.join("detections");
        std::fs::create_dir_all(&inner).unwrap();
        for name in [".opentide", "objects"] {
            std::fs::rename(repo.join(name), inner.join(name)).unwrap();
        }
        inner
    } else {
        repo.to_path_buf()
    };
    let config = root.join(".opentide/configurations/platforms/splunk.toml");
    if let Some(text) = &run.config {
        std::fs::write(&config, text).unwrap();
    }
    if let Some(enabled) = run.promotes {
        promotion(&root, enabled);
    }
    let git = |args: &[&str]| {
        let output = isolate::command(&mut std::process::Command::new("git"))
            .args([
                "-c",
                "init.defaultBranch=main",
                "-c",
                "commit.gpgsign=false",
            ])
            .args(args)
            .current_dir(repo)
            .envs([
                ("GIT_AUTHOR_NAME", "t"),
                ("GIT_AUTHOR_EMAIL", "t@opentide.invalid"),
                ("GIT_COMMITTER_NAME", "t"),
                ("GIT_COMMITTER_EMAIL", "t@opentide.invalid"),
            ])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    };
    git(&["init", "-q"]);
    let mut kept = Vec::new();
    let bystander = bystander();
    for (file, text) in std::iter::once(&bystander).chain(run.tip) {
        let path = root.join(file);
        kept.push((path.clone(), std::fs::read(&path).ok()));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    git(&["add", "-A"]);
    git(&["commit", "-q", "-m", "tip"]);
    match run.fetched {
        Fetched::Remote => git(&["update-ref", "refs/remotes/origin/main", "HEAD"]),
        Fetched::Not => {}
        Fetched::TagOnly => git(&["tag", "origin/main"]),
    }
    // The pull request's work tree: only its own rules and configuration.
    for (path, before) in kept {
        match before {
            Some(bytes) => std::fs::write(path, bytes).unwrap(),
            None => std::fs::remove_file(path).unwrap(),
        }
    }
    let rules = if run.rules.is_empty() {
        vec![("a.yaml", staged(DERIVED_UUID, "Staged search", "STAGING"))]
    } else {
        run.rules.clone()
    };
    for (file, text) in rules {
        std::fs::write(root.join("objects/rules").join(file), text).unwrap();
    }
    if let Some(held) = run.held {
        write_record(&root, DERIVED_UUID, "splunk", "lab", &format!("{held:?}"));
    }
    let events = tempfile::tempdir().unwrap();
    let mut pairs: Vec<(String, String)> = pull_request_41(events.path())
        .iter()
        .map(|(name, value)| (name.to_owned(), value.to_owned()))
        .collect();
    pairs.push(("GITHUB_BASE_REF".to_owned(), "main".to_owned()));
    let env = Env::from_pairs(pairs);
    let (registry, _) = scripted("splunk", Vec::new());
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("splunk".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_logged(&root, &args, &env, &registry);
    assert!(
        rows(&sent).iter().all(|(status, _)| status == "deployed"),
        "{text}"
    );
    (record_of(&root, DERIVED_UUID), text)
}

/// [`deploy_with`], its JSON log lines after its lines.
fn deploy_logged(ws: &Path, args: &Args, env: &Env, registry: &Registry) -> (Sent, String) {
    let captured = Buffer::default();
    let layer = opentide_cli::logging::LogLayer::new(
        opentide_cli::logging::Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        Arc::new(Mutex::new(captured.clone())),
        opentide_cli::redact::Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let (sent, text) =
        tracing::subscriber::with_default(opentide_cli::logging::subscriber(layer), || {
            deploy_with(ws, args, env, registry, 0)
        });
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    (sent, format!("{text}\n{log}"))
}

/// The tenant `lab` of a Splunk workspace taking *strategies*, with
/// *extra* after its setup (an `enterprise_security` switch, a
/// `[[modifiers]]` table).
fn splunk_config(strategies: &str, extra: &str) -> String {
    format!(
        "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \
         \"lab\"\nstrategies = [{strategies}]\n[tenants.setup]\nurl = \
         \"splunk.invalid\"\ntoken = \"token\"\n{extra}"
    )
}

/// The rule of [`derived_on_a_release_tenant`]'s work tree.
const DERIVED_UUID: &str = "00000000-0000-4000-8099-000000000402";

/// A Splunk rule *name* with *uuid* at *status*.
fn staged(uuid: &str, name: &str, status: &str) -> String {
    rule(
        name,
        uuid,
        "A rule.",
        &format!("  splunk:\n    status: {status}\n    query: index=main\n"),
    )
}

/// deployment-state 1.23 on a tenant that accepts RELEASE: a pull request
/// that edits a rule production deploys there records nothing, since the
/// address is production's; a rule the target branch does not hold, or
/// holds at a status production does not deploy, is the pull request's own
/// and is recorded.
#[test]
fn a_pull_request_records_a_derived_address_on_a_release_tenant_only_when_production_does_not_deploy_it()
 {
    let bound = "\"splunk\": {\n      \"lab\": \"Staged search\"\n    }";
    let at = |status: &str| {
        vec![(
            "objects/rules/a.yaml",
            staged(DERIVED_UUID, "Staged search", status),
        )]
    };
    let (record, text) = derived_on_a_release_tenant(&at("PRODUCTION"), Fetched::Remote, false);
    assert_eq!(record, "", "{text}");
    let (record, text) = derived_on_a_release_tenant(&[], Fetched::Remote, false);
    assert!(record.contains(bound), "{record}{text}");
    let (record, text) = derived_on_a_release_tenant(&at("REMOVED"), Fetched::Remote, false);
    assert!(record.contains(bound), "{record}{text}");
}

/// deployment-state 1.26: a tip that cannot be read records no derived
/// address on a tenant that accepts RELEASE (production may own it), warns
/// `derived_address_tip_unread` once for the run, however many rules ask,
/// and is never a refusal; a PREVIEW-only tenant is its own and still
/// records. A tip configuration that does not resolve is a tip unread.
#[test]
fn an_unread_tip_records_no_derived_address_on_a_release_tenant() {
    let two = vec![
        ("a.yaml", staged(DERIVED_UUID, "Staged search", "STAGING")),
        (
            "b.yaml",
            staged(
                "00000000-0000-4000-8099-0000000004fe",
                "Other search",
                "STAGING",
            ),
        ),
    ];
    let unread = |run: &DerivedRun<'_>| {
        let (record, text) = derived_run(run);
        let warned: Vec<&str> = text
            .lines()
            .filter(|line| line.contains("derived_address_tip_unread"))
            .collect();
        assert_eq!(warned.len(), 1, "{text}");
        assert!(warned[0].contains(r#""level":"warning""#), "{text}");
        (record, text)
    };
    let (record, text) = unread(&DerivedRun {
        fetched: Fetched::Not,
        rules: two.clone(),
        ..DerivedRun::default()
    });
    assert_eq!(record, "", "{text}");
    // A tip rule that cannot be routed: its status maps to no strategy.
    let unrouted = vec![(
        "objects/rules/other.yaml",
        staged(
            "00000000-0000-4000-8099-0000000004ff",
            "Another search",
            "NOT_A_STATUS",
        ),
    )];
    let (record, text) = unread(&DerivedRun {
        tip: &unrouted,
        ..DerivedRun::default()
    });
    assert_eq!(record, "", "{text}");
    let broken = vec![(
        ".opentide/configurations/platforms/splunk.toml",
        "[platform\n".to_owned(),
    )];
    let (record, text) = unread(&DerivedRun {
        tip: &broken,
        rules: two.clone(),
        ..DerivedRun::default()
    });
    assert_eq!(record, "", "{text}");
    let (record, text) = derived_run(&DerivedRun {
        fetched: Fetched::Not,
        config: Some(splunk_config("\"PREVIEW\"", "")),
        ..DerivedRun::default()
    });
    assert!(!text.contains("derived_address_tip_unread"), "{text}");
    assert!(
        record.contains("\"lab\": \"Staged search\""),
        "a PREVIEW-only tenant: {record}{text}"
    );
}

/// deployment-state 1.26: production's addresses are those of the tip's
/// rules under the pull request's configuration and under the tip's. A rule
/// named `Staged search - Rule` here is production's when the tip's own
/// configuration turns `enterprise_security` on for its `Staged search`,
/// though the pull request's leaves it off.
#[test]
fn production_s_addresses_are_taken_under_the_tip_s_configuration_too() {
    let tip = vec![
        (
            "objects/rules/other.yaml",
            staged(
                "00000000-0000-4000-8099-0000000004ff",
                "Staged search",
                "PRODUCTION",
            ),
        ),
        (
            ".opentide/configurations/platforms/splunk.toml",
            splunk_config("\"PREVIEW\", \"RELEASE\"", "enterprise_security = true\n"),
        ),
    ];
    let ours = vec![(
        "a.yaml",
        staged(DERIVED_UUID, "Staged search - Rule", "STAGING"),
    )];
    let (record, text) = derived_run(&DerivedRun {
        tip: &tip,
        rules: ours.clone(),
        ..DerivedRun::default()
    });
    assert_eq!(record, "", "{text}");
    // Without the tip's configuration, the address is the pull request's.
    let (record, text) = derived_run(&DerivedRun {
        tip: &tip[..1],
        rules: ours,
        ..DerivedRun::default()
    });
    assert!(
        record.contains("\"lab\": \"Staged search - Rule\""),
        "{record}{text}"
    );
}

/// The address is the one the deploy sends, the tenant's `[[modifiers]]`
/// and its `enterprise_security` applied: Splunk names a correlation search
/// `<name> - Rule`. The record binds that name, and production's copy under
/// it is found at the tip.
#[test]
fn modifiers_and_enterprise_security_shape_the_derived_address() {
    let both = "\"PREVIEW\", \"RELEASE\"";
    let modifier = "[[modifiers]]\nname = \"ES\"\n[modifiers.conditions]\ndefault = true\n\
         [modifiers.set]\ncorrelation_search = true\n";
    for extra in [modifier, "enterprise_security = true\n"] {
        let (record, text) = derived_run(&DerivedRun {
            config: Some(splunk_config(both, extra)),
            ..DerivedRun::default()
        });
        assert!(
            record.contains("\"lab\": \"Staged search - Rule\""),
            "{extra}: {record}{text}"
        );
        let tip = vec![(
            "objects/rules/other.yaml",
            staged(
                "00000000-0000-4000-8099-0000000004ff",
                "Staged search",
                "PRODUCTION",
            ),
        )];
        let (record, text) = derived_run(&DerivedRun {
            tip: &tip,
            config: Some(splunk_config(both, extra)),
            ..DerivedRun::default()
        });
        assert_eq!(record, "", "{extra}: {text}");
    }
}

/// deployment-state 1.26: when a namesake merges between two runs of a pull
/// request, the address its record holds is production's now, so the next
/// run lets go of it (with its changes) instead of keeping it for the
/// cleanup; renamed since, the pull request's new name is recorded and the
/// old one is not handed to `duplicates`.
#[test]
fn a_held_address_production_now_deploys_is_let_go() {
    let tip = vec![(
        "objects/rules/other.yaml",
        staged(
            "00000000-0000-4000-8099-0000000004ff",
            "Staged search",
            "PRODUCTION",
        ),
    )];
    let (record, text) = derived_run(&DerivedRun {
        tip: &tip,
        held: Some("Staged search"),
        ..DerivedRun::default()
    });
    assert_eq!(record, "", "{text}");
    let (record, text) = derived_run(&DerivedRun {
        tip: &tip,
        held: Some("Staged search"),
        rules: vec![("a.yaml", staged(DERIVED_UUID, "New search", "STAGING"))],
        ..DerivedRun::default()
    });
    let record: serde_json::Value = serde_json::from_str(&record).expect(&text);
    assert_eq!(record["platforms"]["splunk"]["lab"], "New search", "{text}");
    assert!(record.get("duplicates").is_none(), "{record}");
    // A held address production does not deploy stays the record's.
    let (record, text) = derived_run(&DerivedRun {
        held: Some("Staged search"),
        ..DerivedRun::default()
    });
    assert!(
        record.contains("\"lab\": \"Staged search\""),
        "{record}{text}"
    );
}

/// What production deploys is read from every rule at the tip, not from
/// the file of the same path: a rule moved to another file, and another
/// rule whose Splunk name is the same, are both production's address, so
/// nothing is recorded. A workspace in a folder of its repository reads its
/// own files there. Only the remote branch is the tip: a tag named
/// `origin/main` is not.
#[test]
fn production_s_address_is_found_whatever_file_holds_it() {
    let moved = vec![(
        "objects/rules/edr/old-name.yaml",
        staged(DERIVED_UUID, "Staged search", "PRODUCTION"),
    )];
    let (record, text) = derived_on_a_release_tenant(&moved, Fetched::Remote, false);
    assert_eq!(record, "", "a moved rule: {text}");
    let namesake = vec![(
        "objects/rules/other.yaml",
        staged(
            "00000000-0000-4000-8099-0000000004ff",
            "Staged search",
            "PRODUCTION",
        ),
    )];
    let (record, text) = derived_on_a_release_tenant(&namesake, Fetched::Remote, false);
    assert_eq!(record, "", "a Splunk namesake: {text}");
    // Another name at the tip is not this one's address.
    let other = vec![(
        "objects/rules/other.yaml",
        staged(
            "00000000-0000-4000-8099-0000000004ff",
            "Another search",
            "PRODUCTION",
        ),
    )];
    let (record, _) = derived_on_a_release_tenant(&other, Fetched::Remote, false);
    assert!(record.contains("\"lab\": \"Staged search\""), "{record}");
    let (record, text) = derived_on_a_release_tenant(&moved, Fetched::Remote, true);
    assert_eq!(record, "", "a workspace in a folder: {text}");
    // A tag is no tip: unread, so nothing is recorded (deployment-state
    // 1.26).
    let (record, text) = derived_on_a_release_tenant(&moved, Fetched::TagOnly, false);
    assert_eq!(record, "", "{text}");
    assert!(text.contains("derived_address_tip_unread"), "{text}");
}

/// deployment-state 1.25, the fold of a derived address: a RELEASE push
/// folds a merged pull request's Splunk binding by dropping it only when the
/// workspace it deploys derives the same saved-search name on the tenant
/// (production owns the copy); a rule renamed since moves the old name to
/// `duplicates`, for the staging cleanup.
#[test]
fn a_push_drops_a_derived_address_only_when_production_derives_it() {
    let uuid = "00000000-0000-4000-8099-000000000403";
    for (name, left) in [
        ("Staged search", None),
        ("Renamed search", Some("Staged search")),
    ] {
        let ws = workspace(
            "splunk",
            "lab",
            "url = \"splunk.invalid\"\ntoken = \"token\"\n",
            &[("a.yaml", staged(uuid, name, "PRODUCTION"))],
        );
        write_record(ws.path(), uuid, "splunk", "lab", "\"Staged search\"");
        let (registry, _) = scripted("splunk", Vec::new());
        let args = Args {
            strategies: vec!["RELEASE".into()],
            all: true,
            platform: Some("splunk".into()),
            ..Args::default()
        };
        let push = Env::from_pairs([
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ]);
        let (sent, text) = deploy_with(ws.path(), &args, &push, &registry, 0);
        assert_eq!(sent.result.exit, ExitCode::Success, "{name}: {text}");
        let record = record_of(ws.path(), uuid);
        match left {
            None => assert_eq!(record, "", "{name}: {text}"),
            Some(old) => {
                let record: serde_json::Value = serde_json::from_str(&record).unwrap();
                assert_eq!(
                    record["duplicates"]["splunk"]["lab"],
                    serde_json::json!([old])
                );
                assert_eq!(record["platforms"], serde_json::json!({}), "{name}");
            }
        }
    }
}

/// Turns `[promotion]` on or off in *ws*.
fn promotion(ws: &Path, enabled: bool) {
    std::fs::write(
        ws.join(".opentide/configurations/deployment.toml"),
        format!("[promotion]\nenabled = {enabled}\npromotion_target = \"PRODUCTION\"\n"),
    )
    .unwrap();
}

/// deployment-state 1.26: the fold asks what the push deploys under the
/// strategies it runs, not RELEASE alone. A rule at STAGING (PREVIEW) that
/// a `--strategy PREVIEW --strategy RELEASE` push deploys to a tenant taking
/// both is production's there: its merged binding is dropped. A RELEASE-only
/// push does not deploy it, so the address goes to `duplicates`, unless
/// `[promotion]` moves the rule to a status it does deploy (#4643): the push
/// that merged it may have failed.
#[test]
fn the_fold_asks_what_the_push_deploys_under_its_own_strategies() {
    let uuid = "00000000-0000-4000-8099-000000000404";
    for (strategies, promotes, dropped) in [
        (vec!["RELEASE"], false, false),
        (vec!["RELEASE"], true, true),
        (vec!["PREVIEW", "RELEASE"], false, true),
    ] {
        let ws = workspace(
            "splunk",
            "lab",
            "url = \"splunk.invalid\"\ntoken = \"token\"\n",
            &[("a.yaml", staged(uuid, "Staged search", "STAGING"))],
        );
        promotion(ws.path(), promotes);
        write_record(ws.path(), uuid, "splunk", "lab", "\"Staged search\"");
        let (registry, _) = scripted("splunk", Vec::new());
        let args = Args {
            strategies: strategies.iter().map(|name| (*name).to_owned()).collect(),
            all: true,
            platform: Some("splunk".into()),
            ..Args::default()
        };
        let push = Env::from_pairs([
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ]);
        let (sent, text) = deploy_with(ws.path(), &args, &push, &registry, 0);
        assert_eq!(
            sent.result.exit,
            ExitCode::Success,
            "{strategies:?}: {text}"
        );
        let record = record_of(ws.path(), uuid);
        if dropped {
            assert_eq!(record, "", "{strategies:?}: {text}");
        } else {
            let record: serde_json::Value = serde_json::from_str(&record).expect(&text);
            assert_eq!(
                record["duplicates"]["splunk"]["lab"],
                serde_json::json!(["Staged search"]),
                "{text}"
            );
        }
    }
}

/// `deploy --verify` of one HarfangLab rule to remove (`block` its `yara` or `sigma` body), on a
/// tenant listing `files` where nothing is at any id once deleted; `bound` is the id state
/// records. What the tenant received.
fn harfanglab_verified_delete(
    block: &str,
    files: &[serde_json::Value],
    bound: Option<&str>,
) -> Vec<String> {
    use wiremock::matchers::method;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        // A deleted file leaves the listing too.
        let deleted = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let (listed, gone) = (files.to_vec(), Arc::clone(&deleted));
        wiremock::Mock::given(method("GET"))
            .and(wiremock::matchers::path(YARA_FILES))
            .respond_with(move |_: &wiremock::Request| {
                let files = if gone.load(std::sync::atomic::Ordering::SeqCst) {
                    &[][..]
                } else {
                    &listed[..]
                };
                wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
                    "count": files.len(), "next": null, "results": files,
                }))
            })
            .with_priority(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("DELETE"))
            .respond_with(move |_: &wiremock::Request| {
                deleted.store(true, std::sync::atomic::Ordering::SeqCst);
                wiremock::ResponseTemplate::new(204)
            })
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(wiremock::matchers::path_regex(
                "/(SigmaRule|YaraFile)/[^/]+/$",
            ))
            .respond_with(
                wiremock::ResponseTemplate::new(404)
                    .set_body_json(serde_json::json!({"detail": "Not found."})),
            )
            .mount(&server)
            .await;
    });
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nsource_id = \"src-0001\"\n",
            server.uri()
        ),
        &[("a.yaml", rule("Loader", VERIFIED, "Retired.", block))],
    );
    if let Some(id) = bound {
        let states = ws.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&states).unwrap();
        std::fs::write(
            states.join(format!("{VERIFIED}.json")),
            format!(
                "{{\"object_uuid\": \"{VERIFIED}\", \"platforms\": {{\"harfanglab\": \
                 {{\"lab\": \"{id}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
            ),
        )
        .unwrap();
    }
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN".to_owned(), "token".to_owned())]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("harfanglab".to_owned()),
        keep_deprecated: Some(true),
        verify: true,
        ..Args::default()
    };
    let (sent, text) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    rt.block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .filter(|line| *line != format!("GET {YARA_FILES}"))
        .collect()
}

const VERIFIED: &str = "00000000-0000-4000-8003-0000000000d1";

#[test]
fn a_yara_file_deleted_by_its_marker_is_verified_at_its_id() {
    let marked = serde_json::json!({
        "id": "42",
        "source_id": "src-0001",
        "content": format!("rule r {{ meta: id = \"{VERIFIED}\" condition: true }}"),
    });
    let received = harfanglab_verified_delete(
        "  harfanglab:\n    status: REMOVED\n    yara:\n      meta:\n        os: Windows\n      \
         strings: '$a = \"loader\"'\n      condition: $a\n",
        &[marked],
        None,
    );
    assert_eq!(
        received,
        [
            format!("DELETE {YARA_FILES}42/"),
            // Whether a Sigma rule of the same UUID runs on (#4894).
            format!("GET /api/data/threat_intelligence/SigmaRule/{VERIFIED}/"),
            format!("GET {YARA_FILES}42/")
        ]
    );
}

#[test]
fn a_sigma_delete_beside_a_yara_binding_is_verified_at_the_uuid() {
    let received = harfanglab_verified_delete(
        "  harfanglab:\n    status: REMOVED\n    sigma:\n      logsource:\n        category: \
         process_creation\n        product: windows\n      selections:\n        - name: \
         selection\n          field: Image\n          value: cmd.exe\n      condition: \
         selection\n",
        &[],
        Some("41"),
    );
    let at = format!("/api/data/threat_intelligence/SigmaRule/{VERIFIED}/");
    assert_eq!(received, [format!("DELETE {at}"), format!("GET {at}")]);
}

/// deployment-state 1.23 and 1.24: HarfangLab keeps an id for a YARA file alone, so a pull
/// request run records a HarfangLab **Sigma** rule's derived address (its uuid) in the rule's
/// inflight id record, as for the platforms that keep no id (#4362), and never records a YARA
/// file's uuid as one: the id its create answers is the tenant's.
#[test]
fn a_pull_request_records_a_harfanglab_sigma_rule_s_uuid_as_derived_and_not_a_yara_file_s() {
    use wiremock::matchers::any;
    const SIGMA: &str = "00000000-0000-4000-8099-000000000731";
    const YARA: &str = "00000000-0000-4000-8099-000000000732";
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(harfanglab_yara(&server, &[], "yara-9"));
    rt.block_on(
        wiremock::Mock::given(any())
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(HARFANGLAB_STORED))
            .with_priority(5)
            .mount(&server),
    );
    let sigma = "  harfanglab:\n    status: STAGING\n    sigma:\n      logsource:\n        \
                 category: process_creation\n        product: windows\n      selections:\n        \
                 - name: selection\n          field: Image\n          value: cmd.exe\n      \
                 condition: selection\n";
    let yara = "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        context: [file]\n        \
                os: Windows\n      strings: '$a = \"loader\"'\n      condition: $a\n";
    let ws = workspace(
        "harfanglab",
        "lab",
        &format!(
            "url = \"{}\"\napi_token = \"$HL_TOKEN\"\nsigma_source_id = \"sig-1\"\n\
             yara_source_id = \"yar-1\"\n",
            server.uri()
        ),
        &[
            ("a.yaml", rule("HarfangLab sigma", SIGMA, "A.", sigma)),
            ("b.yaml", rule("HarfangLab YARA", YARA, "B.", yara)),
        ],
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/harfanglab.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    std::fs::write(
        &config,
        text.replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]"),
    )
    .unwrap();
    let events = tempfile::tempdir().unwrap();
    let event = events.path().join("event.json");
    std::fs::write(
        &event,
        "{\"pull_request\": {\"number\": 41, \"html_url\": \"https://github.com/o/r/pull/41\"}}",
    )
    .unwrap();
    let env = Env::from_pairs([
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
        (
            "GITHUB_EVENT_PATH".to_owned(),
            event.to_str().unwrap().to_owned(),
        ),
        ("HL_TOKEN".to_owned(), SECRET.to_owned()),
    ]);
    let args = Args {
        strategies: vec!["PREVIEW".into()],
        all: true,
        platform: Some("harfanglab".into()),
        ..Args::default()
    };
    let (sent, text) = deploy_with(ws.path(), &args, &env, &opentide_connectors::builtin(), 0);
    assert!(
        rows(&sent).iter().all(|(status, _)| status == "deployed"),
        "{text}"
    );
    let record = |uuid: &str| {
        std::fs::read_to_string(
            ws.path()
                .join(format!(".opentide/inflight/deployment/{uuid}.json")),
        )
        .unwrap_or_default()
    };
    let sigma_record = record(SIGMA);
    assert!(
        sigma_record.contains(&format!("\"lab\": \"{SIGMA}\"")),
        "{sigma_record}"
    );
    assert!(sigma_record.contains("\"number\": 41"), "{sigma_record}");
    let yara_record = record(YARA);
    assert!(
        !yara_record.contains(&format!("\"lab\": \"{YARA}\"")),
        "{yara_record}"
    );
}

/// A push whose own rules cannot all be routed cannot tell which derived
/// addresses production deploys: the fold fails closed and drops the held
/// address (never hands it to the staging cleanup as a duplicate), and says
/// why once.
#[test]
fn a_push_that_cannot_route_its_rules_drops_the_derived_address_and_says_why() {
    let uuid = "00000000-0000-4000-8099-000000000405";
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[
            ("a.yaml", staged(uuid, "Staged search", "STAGING")),
            (
                "b.yaml",
                staged(
                    "00000000-0000-4000-8099-000000000406",
                    "Unroutable search",
                    "NOT_A_STATUS",
                ),
            ),
        ],
    );
    write_record(ws.path(), uuid, "splunk", "lab", "\"Staged search\"");
    let (registry, _) = scripted("splunk", Vec::new());
    let args = Args {
        strategies: vec!["RELEASE".to_owned()],
        all: true,
        platform: Some("splunk".into()),
        ..Args::default()
    };
    let push = Env::from_pairs([
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
    ]);
    let (_, text) = deploy_logged(ws.path(), &args, &push, &registry);
    assert_eq!(record_of(ws.path(), uuid), "", "{text}");
    let warned: Vec<&str> = text
        .lines()
        .filter(|line| line.contains("derived_address_production_unread"))
        .collect();
    assert_eq!(warned.len(), 1, "{text}");
    assert!(
        warned[0].contains("\"level\":\"warning\"") && warned[0].contains("NOT_A_STATUS"),
        "{text}"
    );
}

/// A Defender DELETION answered a `404` that does not name the rule (a route
/// Graph does not know, an empty body) is not "already gone": the row fails
/// with `microsoft_defender_route_not_found` (microsoft-defender 1.10, #4435).
#[test]
fn a_defender_deletion_a_route_answers_404_fails() {
    let scenario = "golden/deploy-defender-continues";
    let ws = fixture("deploy-tenants");
    let path = repo().join(format!("tests/cassettes/{scenario}.json"));
    let mut cassette = Cassette::parse(&std::fs::read_to_string(path).unwrap()).unwrap();
    let gone = "00000000-0000-4000-8047-0000000000d5";
    let mut edited = 0;
    for interaction in &mut cassette.interactions {
        if interaction.request.method == "DELETE" && interaction.request.url.ends_with(gone) {
            interaction.response.body = opentide_cassette::cassette::Body::Text(String::new());
            edited += 1;
        }
    }
    assert_eq!(edited, 1);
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
            .chain([("DEFENDER_CLIENT_SECRET".to_owned(), SECRET.to_owned())]),
    );
    let (sent, _) = deploy(
        ws.path(),
        "microsoft_defender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let row = results
        .iter()
        .find(|row| row.get("id").and_then(Json::as_str) == Some(gone))
        .unwrap_or_else(|| panic!("no row {gone}"));
    assert_eq!(
        row.get("status").and_then(Json::as_str),
        Some("failed"),
        "{row:?}"
    );
    let error = row.get("error").and_then(Json::as_str).unwrap_or_default();
    assert!(
        error.starts_with("microsoft_defender_route_not_found: "),
        "{error}"
    );
}

/// A Defender DISABLEMENT whose read a route answers `404` (here an HTML
/// page that echoes the path) is not skipped as absent: the rule may still
/// run, so it fails with `microsoft_defender_route_not_found`
/// (microsoft-defender 1.11).
#[test]
fn a_defender_disablement_a_route_answers_404_fails() {
    let scenario = "golden/deploy-defender-continues";
    let ws = fixture("deploy-tenants");
    let path = repo().join(format!("tests/cassettes/{scenario}.json"));
    let mut cassette = Cassette::parse(&std::fs::read_to_string(path).unwrap()).unwrap();
    let gone = "00000000-0000-4000-8047-0000000000d4";
    let mut edited = 0;
    for interaction in &mut cassette.interactions {
        if interaction.request.method == "GET" && interaction.request.url.ends_with(gone) {
            interaction.response.body = opentide_cassette::cassette::Body::Text(format!(
                "<html><body>The requested URL /beta/security/rules/detectionRules/opentide-{gone} \
                 was not found on this server.</body></html>"
            ));
            edited += 1;
        }
    }
    assert_eq!(edited, 1);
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
            .chain([("DEFENDER_CLIENT_SECRET".to_owned(), SECRET.to_owned())]),
    );
    let (sent, _) = deploy(
        ws.path(),
        "microsoft_defender",
        &env,
        &opentide_connectors::builtin(),
        0,
    );
    let Json::Array(results) = value(&sent, "results") else {
        panic!("no results")
    };
    let row = results
        .iter()
        .find(|row| row.get("id").and_then(Json::as_str) == Some(gone))
        .unwrap_or_else(|| panic!("no row {gone}"));
    assert_eq!(
        row.get("status").and_then(Json::as_str),
        Some("failed"),
        "{row:?}"
    );
    let error = row.get("error").and_then(Json::as_str).unwrap_or_default();
    assert!(
        error.starts_with("microsoft_defender_route_not_found: "),
        "{error}"
    );
}

/// A Splunk macros record of `lab` holding `corp` (no arguments, in
/// `search`) for pull request 41.
fn macros_record(ws: &Path) -> std::path::PathBuf {
    use opentide_workspace::OsFs;
    use opentide_workspace::state::inflight::{Change, Forge, MacroKey, MacrosRecord};
    let mut record = MacrosRecord::load(&OsFs, ws, "lab").unwrap();
    let key = MacroKey {
        app: "search".to_owned(),
        name: "corp".to_owned(),
        arity: 0,
    };
    let change = Change {
        forge: Forge::GitHub,
        number: 41,
        url: "https://github.com/o/r/pull/41".to_owned(),
        version: None,
        recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
        merged: false,
    };
    record
        .bind(
            &key,
            opentide_core::splunk_macros::Sharing::Global,
            None,
            change,
        )
        .unwrap();
    std::fs::create_dir_all(record.path.parent().unwrap()).unwrap();
    record.save(&OsFs).unwrap();
    record.path
}

/// The `RELEASE` push that merged pull request 41, by `--change-states`.
fn merged_push(ws: &Path, forge: &Path) -> (Args, Env) {
    let states = forge.join("states.json");
    std::fs::write(&states, r#"{"github": {"41": "merged"}}"#).unwrap();
    let _ = ws;
    (
        Args {
            strategies: vec!["RELEASE".into()],
            all: true,
            platform: Some("splunk".into()),
            change_states: Some(states.to_str().unwrap().to_owned()),
            ..Args::default()
        },
        Env::from_pairs([
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ]),
    )
}

/// A `RELEASE` push folds the name-keyed records too: the macro a merged
/// pull request recorded moves into the state file, and the record, left
/// holding nothing, is deleted.
#[test]
fn a_release_push_folds_a_merged_macro_into_its_state_file() {
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[],
    );
    let record = macros_record(ws.path());
    let forge = tempfile::tempdir().unwrap();
    let (args, push) = merged_push(ws.path(), forge.path());
    let (registry, _) = scripted("splunk", Vec::new());
    let (sent, text) = deploy_with(ws.path(), &args, &push, &registry, 0);
    assert_eq!(sent.result.exit, ExitCode::Success, "{text}");
    assert!(!record.exists(), "{text}");
    let state: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(ws.path().join(".opentide/states/splunk-macros/lab.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(state["entries"][0]["name"], "corp", "{state}");
    assert_eq!(state["entries"][0]["sharing"], "global", "{state}");
}

/// A name-keyed record the fold cannot read fails the run, even one that
/// deploys nothing, and is listed by its path under
/// `inflight_fold_failed`; the other records fold.
#[test]
fn a_name_keyed_record_that_cannot_be_folded_fails_the_run() {
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &[],
    );
    let record = macros_record(ws.path());
    let broken = ws.path().join(".opentide/inflight/sysdig-falco/eu3.json");
    std::fs::create_dir_all(broken.parent().unwrap()).unwrap();
    std::fs::write(&broken, "{}").unwrap();
    let forge = tempfile::tempdir().unwrap();
    let (args, push) = merged_push(ws.path(), forge.path());
    let (registry, _) = scripted("splunk", Vec::new());
    let (sent, text) = deploy_with(ws.path(), &args, &push, &registry, 0);
    assert_eq!(sent.result.exit, ExitCode::Failure, "{text}");
    assert_eq!(
        sent.result.failure.code.as_deref(),
        Some("inflight_fold_failed"),
        "{text}"
    );
    let failed = value(&sent, "inflight_fold_failed");
    let Json::Array(failed) = failed else {
        panic!("{failed:?}")
    };
    assert_eq!(failed.len(), 1, "{text}");
    let Json::Object(entry) = &failed[0] else {
        panic!("{failed:?}")
    };
    assert_eq!(
        entry.get("record"),
        Some(&Json::from(".opentide/inflight/sysdig-falco/eu3.json"))
    );
    assert_eq!(
        entry.get("code"),
        Some(&Json::from("deployment_state_shape"))
    );
    assert_eq!(std::fs::read_to_string(&broken).unwrap(), "{}");
    assert!(!record.exists(), "{text}");
}

/// The record of applied exclusions (exclusions 1.0, "The record"): a
/// Sentinel rule with entries on a tenant `fabrikam`, sent through a scripted
/// deployer on 2027-06-30.
mod applied_exclusions {
    use super::*;

    const UUID: &str = "00000000-0000-4000-8003-000000000010";
    /// 2027-06-30T23:59:59Z, the last day of `build-agents`.
    const LAST_DAY: i64 = 1_814_399_999;

    /// The specification's `build-agents`, an entry that expired the day
    /// before [`LAST_DAY`] and one that is off.
    const ENTRIES: &str = "    exclusions:\n      - name: build-agents\n        reason: r\n        \
         owner: o\n        expires: 2027-06-30\n        tenants: [fabrikam]\n        match:\n          \
         - field: DeviceName\n            is: [build-agent-01, build-agent-02]\n      - name: gone\n        \
         reason: r\n        owner: o\n        expires: 2027-06-29\n        match: [{field: DeviceName, \
         is: a}]\n      - name: off\n        reason: r\n        owner: o\n        enabled: false\n        \
         match: [{field: DeviceName, is: b}]\n";

    /// The record of `build-agents`, as the specification's valid fixture
    /// writes it: the digest is its.
    fn record() -> String {
        format!(
            "{{\n  \"object_uuid\": \"{UUID}\",\n  \"platforms\": {{\n    \"sentinel\": {{\n      \
             \"fabrikam\": [\n        {{\n          \"digest\": \
             \"sha256:55866cf58c783bcf9d802ff86137e9d6a626491bd51ffd6360f26a4600140533\",\n          \
             \"expires\": \"2027-06-30\",\n          \"name\": \"build-agents\",\n          \
             \"source\": \"rule\"\n        }}\n      ]\n    }}\n  }},\n  \"schema\": \
             \"exclusions.state::1.0\"\n}}\n"
        )
    }

    fn ws(status: &str) -> tempfile::TempDir {
        let block = SENTINEL_STAGING.replacen("STAGING", status, 1).replacen(
            "SecurityEvent",
            "DeviceProcessEvents",
            1,
        ) + ENTRIES;
        workspace(
            "sentinel",
            "fabrikam",
            SENTINEL_SETUP,
            &[("a.yaml", rule("Encoded", UUID, "d.", &block))],
        )
    }

    fn path(ws: &Path) -> std::path::PathBuf {
        ws.join(format!(".opentide/states/exclusions/{UUID}.json"))
    }

    fn send(
        ws: &Path,
        variables: &[(&str, &str)],
        answer: Result<(), ConnectorError>,
        now: i64,
    ) -> Sent {
        let (registry, deployer) = scripted("sentinel", vec![answer]);
        let env = Env::from_pairs(
            std::iter::once(("AZURE_CLIENT_SECRET", SECRET)).chain(variables.iter().copied()),
        );
        let (sent, _) = deploy(ws, "sentinel", &env, &registry, now);
        assert_eq!(deployer.seen.lock().unwrap().len(), 1);
        sent
    }

    #[test]
    fn a_sent_rule_records_what_applied_and_the_next_day_removes_it() {
        let ws = ws("STAGING");
        let sent = send(ws.path(), &[], Ok(()), LAST_DAY);
        assert_eq!(sent.result.status, Status::Completed);
        assert_eq!(std::fs::read_to_string(path(ws.path())).unwrap(), record());
        let Some(Json::Array(changes)) = sent.result.data.get("changes") else {
            panic!("no changes")
        };
        let Some(Json::Array(rows)) = changes[0].get("exclusions") else {
            panic!("no exclusions on the row")
        };
        let said: Vec<String> = rows
            .iter()
            .map(|row| {
                format!(
                    "{} {}",
                    row.get("name").and_then(Json::as_str).unwrap(),
                    row.get("status").and_then(Json::as_str).unwrap()
                )
            })
            .collect();
        assert_eq!(
            said,
            ["build-agents applied", "gone expired", "off disabled"]
        );
        send(ws.path(), &[], Ok(()), LAST_DAY + 1);
        assert!(!path(ws.path()).exists());
    }

    /// A refused write leaves the record as it was.
    #[test]
    fn a_refused_write_keeps_the_record() {
        let ws = ws("STAGING");
        send(ws.path(), &[], Ok(()), LAST_DAY);
        let refused = Err(ConnectorError::Answer {
            platform: "sentinel".into(),
            tenant: "fabrikam".into(),
            address: "https://stand-in.invalid".into(),
            reason: "no".into(),
            status: Some(400),
        });
        send(ws.path(), &[], refused, LAST_DAY + 1);
        assert_eq!(std::fs::read_to_string(path(ws.path())).unwrap(), record());
    }

    /// A pull request run cannot persist state: it records nothing.
    #[test]
    fn a_pull_request_run_records_nothing() {
        let ws = ws("STAGING");
        let pull = [
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ];
        send(ws.path(), &pull, Ok(()), LAST_DAY);
        assert!(!path(ws.path()).exists());
    }

    /// A DELETION removes the tenant's list.
    #[test]
    fn a_deletion_removes_the_list() {
        let ws = ws("STAGING");
        send(ws.path(), &[], Ok(()), LAST_DAY);
        let rule_file = ws.path().join("objects/rules/a.yaml");
        let text = std::fs::read_to_string(&rule_file).unwrap();
        std::fs::write(&rule_file, text.replacen("STAGING", "REMOVED", 1)).unwrap();
        send(ws.path(), &[], Ok(()), LAST_DAY);
        assert!(!path(ws.path()).exists());
    }
}

impl SysdigRename {
    /// Pull request 41 merged: a push whose workspace has the rule with
    /// *block* deploys another rule alone, so that only the fold acts on this
    /// one. It deploys `RELEASE` alone, as a generated production job does.
    /// What it logged.
    fn merged_41_beside(&self, block: &str) -> String {
        let other = "00000000-0000-4000-8099-000000000336";
        let sysdig = |block: &str| format!("  sysdig:\n    schema: platform::sysdig::1.0\n{block}");
        let rules = self.ws.path().join("objects/rules");
        let ours = rule("Recorded rule", self.uuid, "Recorded.", &sysdig(block));
        std::fs::write(rules.join("a.yaml"), ours).unwrap();
        let theirs = "    status: PRODUCTION\n    name: Other name\n    condition: \
                      spawned_process\n    policies: [102]\n";
        let theirs = rule("Other rule", other, "Other.", &sysdig(theirs));
        std::fs::write(rules.join("b.yaml"), theirs).unwrap();
        let states = self.events.path().join("states.json");
        std::fs::write(&states, r#"{"github": {"41": "merged", "52": "open"}}"#).unwrap();
        let env = Env::from_pairs([
            ("SYSDIG_SECURE_API_TOKEN".to_owned(), "token".to_owned()),
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ]);
        let args = Args {
            strategies: vec!["RELEASE".into()],
            uuids: vec![other.to_owned()],
            platform: Some("sysdig".to_owned()),
            keep_deprecated: Some(true),
            change_states: Some(states.to_str().unwrap().to_owned()),
            ..Args::default()
        };
        let (sent, err) =
            deploy_logged(self.ws.path(), &args, &env, &opentide_connectors::builtin());
        assert_eq!(rows(&sent), vec![("deployed".to_owned(), None)], "{err}");
        // The other rule is not this harness's to count.
        std::fs::remove_file(rules.join("b.yaml")).unwrap();
        self.stand.forget("Other name");
        self.nothing_is_forgotten();
        err
    }
}

/// #4590 (deployment-state 1.42): pull request 41 renames the rule (43 beside
/// production's 42), takes the file back and merges for its other changes.
/// Production keeps 42: pull request 52, which deploys the rule under the
/// default branch's name and then under a new one, deletes nothing of
/// production's, and once it closes the cleanup leaves 42 alone.
#[test]
fn sysdig_a_merged_change_that_took_its_rename_back_leaves_productions_rule() {
    let run = SysdigRename::new("00000000-0000-4000-8099-000000000335", false);
    run.pull_request(41, "New name");
    let committed = shard_of(run.ws.path(), run.uuid);
    run.merged_41_beside(
        "    status: PRODUCTION\n    name: Old name\n    condition: spawned_process\n    \
         policies: [102]\n",
    );
    assert_eq!(shard_of(run.ws.path(), run.uuid), committed);
    let (bound, _, listed) = recorded_ids(run.ws.path(), run.uuid);
    assert_eq!((bound.as_str(), listed), ("", vec!["43".to_owned()]));

    for name in ["Old name", "New name"] {
        run.pull_request(52, name);
        assert!(run.stand.rules().contains(&"42".to_owned()), "{name}");
        assert_eq!(run.stand.holding("Old name"), ["102"], "{name}");
    }
    run.named("Old name", "PRODUCTION");
    retire_staging(run.ws.path(), vec![52]);
    let only = vec![("42".to_owned(), "Old name".to_owned())];
    assert_eq!(run.left(), ("42".to_owned(), only));
    assert_eq!(record_of(run.ws.path(), run.uuid), "");
}

/// What the default branch says of the rule once 41, which renamed it, has
/// merged, and whether 41's rule is production's then (deployment-state
/// 1.42): under its name, disabled too, and merged at the staging status,
/// which the push promotes only after the fold; not as a tuning of that name,
/// not to delete, not with the tenant left out, and not when the block cannot
/// be read, which is said.
#[test]
fn sysdig_a_merged_rename_is_productions_only_as_the_default_branch_deploys_it() {
    let block = |status: &str, name: &str| {
        format!(
            "    status: {status}\n    {name}: New name\n    condition: spawned_process\n{}",
            if name == "name" {
                "    policies: [102]\n"
            } else {
                ""
            }
        )
    };
    for (block, moves, unread) in [
        (block("PRODUCTION", "name"), true, false),
        (block("DISABLED", "name"), true, false),
        (block("STAGING", "name"), true, false),
        (
            block("STAGING", "name") + "    tenants: [other]\n",
            false,
            false,
        ),
        (block("PRODUCTION", "append_to_rule"), false, false),
        (block("REMOVED", "name"), false, false),
        (block("NO_SUCH_STATUS", "name"), false, true),
    ] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000337", false);
        run.pull_request(41, "New name");
        let log = run.merged_41_beside(&block);
        let bound = run.left().0;
        assert_eq!(bound, if moves { "43" } else { "42" }, "{block}: {log}");
        let said = log.contains("sysdig_production_name_unread");
        assert_eq!(said, unread, "{block}: {log}");
        assert_eq!(run.stand.names().len(), 2, "{block}");
    }
}

/// #4590: a name only the staging status gives the rule, by a modifier, is
/// not the one production deploys once the push promoted it, and the name the
/// promoted status gives it is.
#[test]
fn sysdig_a_merged_rename_is_judged_under_the_status_the_push_promotes_to() {
    let block = "    status: STAGING\n    flags: [named]\n    name: Plain name\n    condition: spawned_process\n    \
                 policies: [102]\n";
    for (status, moves) in [("STAGING", false), ("PRODUCTION", true)] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000338", false);
        run.pull_request(41, "New name");
        let config = run
            .ws
            .path()
            .join(".opentide/configurations/platforms/sysdig.toml");
        let text = std::fs::read_to_string(&config).unwrap();
        let modifier = format!(
            "{text}\n[[modifiers]]\nname = \"named\"\n[modifiers.conditions]\nflags = \
             [\"named\"]\nstatus = [\"{status}\"]\n[modifiers.set]\nname = \"New name\"\n"
        );
        std::fs::write(&config, modifier).unwrap();
        let log = run.merged_41_beside(block);
        let bound = run.left().0;
        assert_eq!(bound, if moves { "43" } else { "42" }, "{status}: {log}");
    }
}

/// #4590: pull requests 41 and 52 both deployed the rename, 43. 41 took its
/// file back and merged while 52 is open: production keeps 42, and 43 stays
/// 52's, which no cleanup deletes until 52 closes.
#[test]
fn sysdig_a_dropped_rename_another_open_change_holds_stays_that_changes() {
    let run = SysdigRename::new("00000000-0000-4000-8099-000000000339", false);
    run.pull_request(41, "New name");
    run.pull_request(52, "New name");
    let log = run.merged_41_beside(
        "    status: PRODUCTION\n    name: Old name\n    condition: spawned_process\n    \
         policies: [102]\n",
    );
    assert!(!log.contains("inflight_duplicate"), "{log}");
    let kept = ("43".to_owned(), Some("42".to_owned()), Vec::new());
    assert_eq!(recorded_ids(run.ws.path(), run.uuid), kept);
    let record = record_of(run.ws.path(), run.uuid);
    let record: serde_json::Value = serde_json::from_str(&record).unwrap();
    let holds = record["changes"]["sysdig"]["lab"].as_array().unwrap();
    assert_eq!(holds.len(), 1, "{record}");
    assert_eq!(holds[0]["number"], 52, "{record}");

    // The cleanup of another change leaves 43 to 52.
    retire_staging(run.ws.path(), vec![60]);
    assert_eq!(run.stand.rules(), ["42", "43"]);
    retire_staging(run.ws.path(), vec![52]);
    let only = vec![("42".to_owned(), "Old name".to_owned())];
    assert_eq!(run.left(), ("42".to_owned(), only));
    assert_eq!(record_of(run.ws.path(), run.uuid), "");
}

/// #4590: with `[promotion]` off, a rename merged at the staging status is
/// not one a `RELEASE` push deploys: production keeps its rule.
#[test]
fn sysdig_a_merged_staging_rename_is_not_productions_without_the_promotion() {
    let run = SysdigRename::new("00000000-0000-4000-8099-000000000340", false);
    run.pull_request(41, "New name");
    let config = run
        .ws
        .path()
        .join(".opentide/configurations/deployment.toml");
    let text = std::fs::read_to_string(&config).unwrap_or_default();
    assert!(!text.contains("[promotion]"), "{text}");
    std::fs::write(&config, text + "\n[promotion]\nenabled = false\n").unwrap();
    let log = run.merged_41_beside(
        "    status: STAGING\n    name: New name\n    condition: spawned_process\n    \
         policies: [102]\n",
    );
    assert_eq!(run.left().0, "42", "{log}");
}

/// #4614 (deployment-state 1.44): pull requests 41 and 52 both rename the
/// tuning, and 41 merges in a push that cannot read the rule: its status is
/// unknown, or its file does not parse. The push says so and leaves the
/// binding to both. The next one, with the file fixed, finishes the rename
/// while 52 is still open.
#[test]
fn sysdig_a_tuning_rename_merged_with_an_unreadable_rule_finishes_once_it_reads() {
    for (block, says) in [
        (
            "    status: NO_SUCH_STATUS\n    append_to_rule: New name\n    condition: and not \
             proc.name in (sh)\n",
            "maps to no strategy",
        ),
        ("    status: [\n", "the rule file a.yaml does not read"),
    ] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000341", true);
        run.pull_request(41, "New name");
        run.pull_request(52, "New name");
        let record = |run: &SysdigRename| -> serde_json::Value {
            serde_json::from_str(&record_of(run.ws.path(), run.uuid)).unwrap()
        };
        let before = record(&run);
        let log = run.merged_41_beside(block);
        assert!(log.contains("sysdig_production_name_unread"), "{log}");
        assert!(log.contains(says), "{log}");
        let after = record(&run);
        assert_eq!(after["platforms"], before["platforms"], "{block}");
        let holds = after["changes"]["sysdig"]["lab"].as_array().unwrap();
        let holds: Vec<_> = holds.iter().map(|change| &change["number"]).collect();
        assert_eq!(holds, [41, 52], "{block}");
        // The next push's `change-states` asks for both again.
        let forge = opentide_workspace::state::inflight::Forge::GitHub;
        let asked =
            opentide_cli::commands::deploy_change_states::recorded_changes(run.ws.path(), forge)
                .unwrap();
        assert_eq!(asked.into_keys().collect::<Vec<_>>(), [41, 52], "{block}");

        run.production(
            "New name",
            Some(r#"{"github": {"41": "merged", "52": "open"}}"#),
        );
        let (bound, rules) = run.left();
        let only = vec![("43".to_owned(), "New name".to_owned())];
        assert_eq!((bound.as_str(), rules), ("43", only), "{block}");
    }
}

/// #4630 (deployment-state 1.49): production renames a rule to the name an open
/// pull request's copy holds. It takes that copy, a tuning as well as a rule,
/// instead of failing `sysdig_rule_name_taken` until the pull request closes.
/// However that ends, production's rule stays and nothing else is left.
#[test]
fn sysdig_production_takes_the_copy_an_open_change_made_of_its_rename() {
    const OPEN: Option<&str> = Some(r#"{"github": {"41": "open"}}"#);
    const MERGED: Option<&str> = Some(r#"{"github": {"41": "merged"}}"#);
    let taken = || vec![("43".to_owned(), "New name".to_owned())];
    for tuning in [false, true] {
        for end in ["closed", "merged", "renamed", "cleanup"] {
            let run = SysdigRename::new("00000000-0000-4000-8099-000000000351", tuning);
            run.pull_request(41, "New name");
            assert_eq!(run.stand.rules(), ["42", "43"]);
            run.production("New name", OPEN);
            assert_eq!(run.left(), ("43".to_owned(), taken()), "{tuning}");
            // The pull request goes by production's rule from then on.
            if end != "cleanup" {
                run.pull_request(41, "New name");
                assert_eq!(run.left(), ("43".to_owned(), taken()), "{tuning}");
            }
            if end == "renamed" {
                run.pull_request(41, "Third name");
                assert_eq!(run.stand.rules(), ["43", "44"], "{tuning}");
            }
            if end == "merged" {
                run.production("New name", MERGED);
            }
            run.named("New name", "PRODUCTION");
            let closed = if end == "merged" { vec![] } else { vec![41] };
            retire_staging(run.ws.path(), closed);
            assert_eq!(run.left(), ("43".to_owned(), taken()), "{tuning} {end}");
            assert_eq!(record_of(run.ws.path(), run.uuid), "", "{tuning} {end}");
        }
    }
}

/// Production takes an open pull request's copy, and the pull request closes
/// before the shard that binds it is on the default branch (its write-back is
/// late, or failed). The cleanup reads the shard that still binds 42, which is
/// gone, and leaves the copy: it is the one that runs (deployment-state 1.49).
#[test]
fn sysdig_the_cleanup_leaves_a_copy_production_took_before_the_shard_says_so() {
    for tuning in [false, true] {
        let run = SysdigRename::new("00000000-0000-4000-8099-000000000352", tuning);
        let files = ["states", "inflight"]
            .map(|kind| format!(".opentide/{kind}/deployment/{}.json", run.uuid))
            .map(|file| run.ws.path().join(file));
        run.pull_request(41, "New name");
        let before = files.clone().map(|file| std::fs::read(file).unwrap());
        run.production("New name", Some(r#"{"github": {"41": "open"}}"#));
        assert_eq!(run.stand.rules(), ["43"], "{tuning}");
        for (file, text) in files.iter().zip(before) {
            std::fs::write(file, text).unwrap();
        }
        retire_staging(run.ws.path(), vec![41]);
        assert_eq!(run.stand.rules(), ["43"], "{tuning}");
        // The next push takes it again, and the cleanup after it has nothing
        // left to delete.
        run.production("New name", None);
        retire_staging(run.ws.path(), vec![]);
        let only = vec![("43".to_owned(), "New name".to_owned())];
        assert_eq!(run.left(), ("43".to_owned(), only), "{tuning}");
        assert_eq!(record_of(run.ws.path(), run.uuid), "", "{tuning}");
    }
}

/// #4643 (deployment-state 1.47): a merged rule whose production job failed is
/// at the tip under its staging status still. Its address is production's
/// all the same, so another pull request on the rule does not record it as a
/// staging copy its cleanup would delete. With promotion off, or a status
/// that deletes the rule (#4645), the copy is the pull request's.
#[test]
fn a_rule_the_tip_has_still_to_promote_is_production_s() {
    for (status, promotes, recorded) in [
        ("STAGING", true, false),
        ("STAGING", false, true),
        ("REMOVED", true, true),
    ] {
        let tip = [(
            "objects/rules/a.yaml",
            staged(DERIVED_UUID, "Staged search", status),
        )];
        let (record, text) = derived_run(&DerivedRun {
            tip: &tip,
            promotes: Some(promotes),
            ..DerivedRun::default()
        });
        assert_eq!(
            record.contains("\"lab\": \"Staged search\""),
            recorded,
            "{status} {promotes}: {record}{text}"
        );
    }
}

/// #4644 (deployment-state 1.47): the pull request that deployed a rule took
/// its file back, or left the tenant out, and merged for its other changes.
/// The push writes no shard for its copy, which the record keeps for the
/// staging cleanup, as it does that of a rule that may be in a file that does
/// not read.
#[test]
fn a_push_leaves_a_rule_the_default_branch_does_not_have_to_the_cleanup() {
    let uuid = "00000000-0000-4000-8099-000000004644";
    let other = "00000000-0000-4000-8099-000000004645";
    let bound = "65f1c0de0000000000004644";
    let block = |tenants: &str| {
        format!(
            "  graylog:\n    schema: platform::graylog::1.0\n    status: STAGING\n{tenants}    \
             query: source:a\n"
        )
    };
    let has = rule("Kept", uuid, "Kept.", &block(""));
    let elsewhere = rule("Kept", uuid, "Kept.", &block("    tenants: [west]\n"));
    for (case, text, to_shard) in [
        ("the rule", has.clone(), true),
        ("no rule", rule("Other", other, "Other.", &block("")), false),
        ("another tenant", elsewhere, false),
        ("an unread file", "name: [\n".to_owned(), false),
    ] {
        let ws = workspace(
            "graylog",
            "lab",
            "url = \"https://graylog.invalid\"\ntoken = \"token\"\n",
            &[("a.yaml", text)],
        );
        promotion(ws.path(), false);
        write_record(ws.path(), uuid, "graylog", "lab", &format!("{bound:?}"));
        let states = ws.path().join("states.json");
        std::fs::write(&states, "{\"github\": {\"41\": \"merged\"}}").unwrap();
        let (registry, _) = scripted("graylog", Vec::new());
        let args = Args {
            strategies: vec!["RELEASE".into()],
            all: true,
            platform: Some("graylog".into()),
            change_states: Some(states.to_str().unwrap().to_owned()),
            ..Args::default()
        };
        let push = Env::from_pairs([
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
        ]);
        let (_, text) = deploy_with(ws.path(), &args, &push, &registry, 0);
        let (shard, record) = (shard_of(ws.path(), uuid), record_of(ws.path(), uuid));
        assert_eq!(
            shard.contains(bound),
            to_shard,
            "{case}: {shard}{record}{text}"
        );
        if to_shard {
            assert_eq!(record, "", "{case}: {text}");
        } else {
            let record: serde_json::Value = serde_json::from_str(&record).expect(&text);
            assert_eq!(
                record["platforms"]["graylog"]["lab"], bound,
                "{case}: {text}"
            );
            assert_eq!(
                record["changes"]["graylog"]["lab"][0]["merged"], true,
                "{case}: {text}"
            );
            // The next push has the rule: its change merged after the commit
            // the first one deployed.
            std::fs::write(ws.path().join("objects/rules/a.yaml"), &has).unwrap();
            let (_, text) = deploy_with(ws.path(), &args, &push, &registry, 0);
            assert!(shard_of(ws.path(), uuid).contains(bound), "{case}: {text}");
            assert_eq!(record_of(ws.path(), uuid), "", "{case}: {text}");
        }
    }
}

/// A refused update names the rule on its log line: Exabeam's answer to an
/// update carries no name.
#[test]
fn exabeam_names_the_rule_whose_update_is_refused() {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (setup, env) = exabeam_stand(&server, &rt);
    let stored = "016dbc1d-a727-43df-a143-9546dcc81a5a";
    rt.block_on(
        wiremock::Mock::given(method("PUT"))
            .and(path(format!("/correlation-rules/v2/rules/{stored}")))
            .respond_with(wiremock::ResponseTemplate::new(400))
            .expect(1)
            .mount(&server),
    );
    let uuid = "00000000-0000-4000-8099-000000000094";
    let ws = stated(
        "exabeam",
        &setup,
        &[("a.yaml", uuid, EXABEAM_BLOCK.to_owned(), stored)],
    );
    let captured = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: opentide_cli::render::text::Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let (sent, _) = tracing::subscriber::with_default(subscriber(layer), || {
        deploy(
            ws.path(),
            "exabeam",
            &env,
            &opentide_connectors::builtin(),
            0,
        )
    });
    rt.block_on(server.verify());
    assert_eq!(rows(&sent)[0].0, "failed");
    let log = captured.text();
    let line = log
        .lines()
        .find(|line| line.contains("exabeam_request_rejected"))
        .unwrap_or_else(|| panic!("{log}"));
    assert!(line.contains("Recorded rule"), "{line}");
}

/// A change of `exclusions.toml` reads the file of the change's base: a link
/// there is a usage error, not a failed run.
#[test]
fn a_link_in_the_bases_configuration_is_a_usage_error() {
    let ws = workspace("exabeam", "lab", "region = \"eu\"\n", &[]);
    let configurations = ws.path().join(".opentide/configurations");
    std::os::unix::fs::symlink("platforms/exabeam.toml", configurations.join("linked")).unwrap();
    git(ws.path(), &["init", "-q", "-b", "main"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "base"]);
    std::fs::write(
        configurations.join("exclusions.toml"),
        "schema = \"exclusions.policy::1.0\"\n",
    )
    .unwrap();
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "change"]);
    let args = Args {
        strategies: vec!["RELEASE".into()],
        ..Args::default()
    };
    let (sent, err) = deploy_with(
        ws.path(),
        &args,
        &Env::from_pairs::<String, String>([]),
        &opentide_connectors::builtin(),
        0,
    );
    assert_eq!(sent.result.exit, ExitCode::Usage, "{err}");
    let message = sent.result.message.as_deref().unwrap_or_default();
    assert!(message.contains("is a link or a submodule"), "{message}");
}

/// What [`Acting`] answers one request with, the tenant's name first.
type Answer = dyn Fn(&str, &DeployRequest) -> Result<DeployOutcome, DeployError> + Send + Sync;

/// A deployer that answers each request as `answer` says, and keeps the
/// requests and the tenants it opened.
struct Acting {
    id: &'static str,
    answer: Box<Answer>,
    seen: Mutex<Vec<(String, DeployRequest)>>,
    opened: Mutex<Vec<String>>,
}

impl Deployer for Acting {
    fn open<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        self.opened
            .lock()
            .unwrap()
            .push(cx.tenant.label.tenant.clone());
        Box::pin(async { Ok(()) })
    }

    /// A Graylog tenant's deploy goes by the version read before its rules.
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<TenantState, DeployError>> {
        let version = opentide_compile::graylog::Version(6, 1, 4);
        Box::pin(async move { self.open(cx).await.map(|()| TenantState::of(version)) })
    }

    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        let tenant = cx.tenant.label.tenant.clone();
        self.seen
            .lock()
            .unwrap()
            .push((tenant.clone(), request.clone()));
        let answer = (self.answer)(&tenant, request);
        Box::pin(async move { answer })
    }
}

struct ForwardActing(&'static Acting);

impl Platform for ForwardActing {
    fn id(&self) -> &'static str {
        self.0.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }

    /// As Sysdig's connector says: its requests carry what deployment state
    /// knows of the rule.
    fn adopts_by_marker(&self) -> bool {
        self.0.id == "sysdig"
    }
}

/// An [`Acting`] deployer of `platform` in a registry of its own.
fn acting(
    platform: &'static str,
    answer: impl Fn(&str, &DeployRequest) -> Result<DeployOutcome, DeployError> + Send + Sync + 'static,
) -> (Registry, &'static Acting) {
    let acting: &'static Acting = Box::leak(Box::new(Acting {
        id: platform,
        answer: Box::new(answer),
        seen: Mutex::default(),
        opened: Mutex::default(),
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(ForwardActing(acting))).unwrap();
    (registry, acting)
}

/// The tenant took the request: the rule has the id `id`.
fn took(id: Option<&str>, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
    Ok(DeployOutcome::new(id.map(str::to_owned), request.operation))
}

/// What `run` returns, and the JSON lines it logs.
fn logged<T>(run: impl FnOnce() -> T) -> (T, String) {
    use opentide_cli::logging::{Config, LogLayer, Sink, subscriber};
    use opentide_cli::redact::Redactor;

    let captured = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(captured.clone()));
    let layer = LogLayer::new(
        Config {
            debug: true,
            quiet: false,
            json_lines: true,
            colour: Colour::None,
        },
        sink,
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let ran = tracing::subscriber::with_default(subscriber(layer), run);
    (ran, captured.text())
}

/// Each result row as (tenant, rule name, status, its error or reason).
fn placed(sent: &Sent) -> Vec<(String, String, String, String)> {
    let Json::Array(rows) = value(sent, "results") else {
        panic!("no results")
    };
    rows.iter()
        .map(|row| {
            let text = |key| {
                row.get(key)
                    .and_then(Json::as_str)
                    .unwrap_or_default()
                    .to_owned()
            };
            let mut why = text("error");
            if why.is_empty() {
                why = text("reason");
            }
            (text("tenant"), text("name"), text("status"), why)
        })
        .collect()
}

/// The status and error or reason of each row, in order.
fn outcomes(sent: &Sent) -> Vec<(String, String)> {
    placed(sent)
        .into_iter()
        .map(|(_, _, status, why)| (status, why))
        .collect()
}

fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
    expected
        .iter()
        .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
        .collect()
}

/// Ctrl-C while several tenants of a platform are sent at once: the tenants
/// in flight end, and no tenant after them is started, so a rule its plan
/// would have refused there is not reported as refused.
#[test]
fn an_interrupt_among_parallel_tenants_starts_no_later_tenant() {
    use std::sync::atomic::{AtomicBool, Ordering};

    const BROKEN: &str = "00000000-0000-4000-8099-000000000052";
    let ws = s1_workspace(&[
        ("a.yaml", "00000000-0000-4000-8099-000000000051", "STAGING"),
        ("b.yaml", BROKEN, "STAGING"),
    ]);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sentinel_one.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    let tenant = text[text.find("[[tenants]]").unwrap()..].to_owned();
    for name in ["t2", "t3", "t4", "t5", "t6"] {
        text.push('\n');
        text.push_str(&tenant.replace("name = \"lab\"", &format!("name = \"{name}\"")));
    }
    std::fs::write(&config, text).unwrap();
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    // A shard that names another rule: screening refuses its rule.
    std::fs::write(
        states.join(format!("{BROKEN}.json")),
        "{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"x\", \"platforms\": {}}",
    )
    .unwrap();

    let pressed: &'static AtomicBool = Box::leak(Box::new(AtomicBool::new(false)));
    let (registry, deployer) = acting("sentinel_one", |_, _| {
        pressed.store(true, Ordering::SeqCst);
        Err(DeployError::from(ConnectorError::Cancelled))
    });
    let env = Env::from_pairs([("S1_API_TOKEN", SECRET)]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("sentinel_one".into()),
        ..Args::default()
    };
    let (sent, stderr) = deploy_watched(
        ws.path(),
        &args,
        &env,
        (&registry, 0),
        &Buffer::default(),
        &|| pressed.load(Ordering::SeqCst),
    );

    let later: Vec<(String, String)> = placed(&sent)
        .into_iter()
        .filter(|(tenant, ..)| tenant == "t5" || tenant == "t6")
        .map(|(tenant, _, status, _)| (tenant, status))
        .collect();
    assert_eq!(
        later,
        pairs(&[
            ("t5", "not_attempted"),
            ("t5", "not_attempted"),
            ("t6", "not_attempted"),
            ("t6", "not_attempted"),
        ]),
        "{stderr}"
    );
    assert!(
        deployer
            .seen
            .lock()
            .unwrap()
            .iter()
            .all(|(tenant, _)| tenant != "t5" && tenant != "t6")
    );
    assert_eq!(sent.result.exit, ExitCode::Failure, "{stderr}");
}

/// Ctrl-C before a tenant is opened: the run stops there, without signing
/// in to it or sending it anything.
#[test]
fn an_interrupt_before_a_tenant_opens_signs_in_to_none() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let (registry, deployer) = acting("sentinel", |_, request| took(None, request));
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        platform: Some("sentinel".into()),
        ..Args::default()
    };
    let buffer = Buffer::default();
    // Pressed once the plan is printed, before the first tenant.
    let (sent, stderr) = deploy_watched(ws.path(), &args, &env, (&registry, 0), &buffer, &|| {
        buffer.text().contains("Deploy plan")
    });
    assert_eq!(*deployer.opened.lock().unwrap(), Vec::<String>::new());
    assert!(deployer.seen.lock().unwrap().is_empty());
    let statuses: Vec<String> = rows(&sent).into_iter().map(|(status, _)| status).collect();
    assert_eq!(statuses, ["not_attempted"; 3], "{stderr}");
    assert_eq!(
        sent.result.message.as_deref(),
        Some("Deployment to sentinel failed: interrupted"),
        "{stderr}"
    );
    assert_eq!(sent.result.exit, ExitCode::Failure, "{stderr}");
}

const PRUNED: [&str; 3] = [
    "00000000-0000-4000-8099-000000000071",
    "00000000-0000-4000-8099-000000000072",
    "00000000-0000-4000-8099-000000000073",
];

/// A SentinelOne tenant holding three rules whose files are gone, a fourth
/// left alone, and a `--prune` run whose deletes `answer` answers in turn.
fn pruned_three(
    answer: impl Fn(usize) -> Option<ConnectorError> + Send + Sync + 'static,
) -> (tempfile::TempDir, Sent, String, &'static Acting) {
    let kept = s1_block("DESIGN");
    let block = s1_block("STAGING");
    let ws = stated(
        "sentinel_one",
        S1_SETUP,
        &[
            (
                "kept.yaml",
                "00000000-0000-4000-8099-000000000074",
                kept,
                "74",
            ),
            ("a.yaml", PRUNED[0], block.clone(), "71"),
            ("b.yaml", PRUNED[1], block.clone(), "72"),
            ("c.yaml", PRUNED[2], block, "73"),
        ],
    );
    for file in ["a.yaml", "b.yaml", "c.yaml"] {
        std::fs::remove_file(ws.path().join("objects/rules").join(file)).unwrap();
    }
    let sent_so_far = std::sync::atomic::AtomicUsize::new(0);
    let (registry, deployer) = acting("sentinel_one", move |_, request| {
        let at = sent_so_far.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        match answer(at) {
            Some(error) => Err(DeployError::from(error)),
            None => took(None, request),
        }
    });
    let env = Env::from_pairs([("S1_API_TOKEN", SECRET)]);
    let args = Args {
        strategies: vec!["RELEASE".into()],
        all: true,
        platform: Some("sentinel_one".into()),
        prune: true,
        ..Args::default()
    };
    let (sent, log) = logged(|| deploy_with(ws.path(), &args, &env, &registry, 0).0);
    (ws, sent, log, deployer)
}

fn shard_is_there(ws: &Path, uuid: &str) -> bool {
    ws.join(format!(".opentide/states/deployment/{uuid}.json"))
        .exists()
}

/// A tenant lost after it took a retirement: the delete it failed on is
/// `failed`, the retirements after it are not sent, and their state stays.
#[test]
fn a_tenant_lost_during_retirements_takes_no_later_delete() {
    let (ws, sent, log, deployer) = pruned_three(|at| (at == 1).then(|| unreachable_at("lab")));
    assert_eq!(deployer.seen.lock().unwrap().len(), 2, "{log}");
    let statuses: Vec<String> = outcomes(&sent).into_iter().map(|(s, _)| s).collect();
    assert_eq!(statuses, ["deployed", "failed", "not_attempted"], "{log}");
    assert_eq!(
        outcomes(&sent)[2].1,
        "not attempted: tenant lab failed",
        "{log}"
    );
    assert!(!shard_is_there(ws.path(), PRUNED[0]));
    assert!(shard_is_there(ws.path(), PRUNED[1]));
    assert!(shard_is_there(ws.path(), PRUNED[2]));
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// A tenant that cannot be reached at its first retirement failed before
/// any rule: every retirement is `not attempted`, and the log says why.
#[test]
fn a_tenant_unreachable_at_its_first_retirement_is_logged_with_why() {
    let (ws, sent, log, deployer) = pruned_three(|_| Some(unreachable_at("lab")));
    assert_eq!(deployer.seen.lock().unwrap().len(), 1, "{log}");
    let statuses: Vec<String> = outcomes(&sent).into_iter().map(|(s, _)| s).collect();
    assert_eq!(statuses, ["not_attempted"; 3], "{log}");
    assert!(PRUNED.iter().all(|uuid| shard_is_there(ws.path(), uuid)));
    let failed: Vec<&str> = log
        .lines()
        .filter(|line| line.contains("\"tenant_deployment_failed\""))
        .collect();
    assert_eq!(failed.len(), 1, "{log}");
    assert!(failed[0].contains("connection refused"), "{log}");
}

/// What the tenant answers as a created rule's id is what deployment state
/// records; a rule whose id cannot be recorded is `failed`, saying why.
#[test]
fn a_create_whose_id_cannot_be_recorded_fails_the_rule() {
    let cs_setup = "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\nclient_secret = \
                    \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n";
    let cs_block = "  crowdstrike:\n    schema: platform::crowdstrike::1.0\n    status: STAGING\n    \
                    schedule:\n      frequency: 1h\n      lookback: 2h\n    query: 'aid=*'\n    \
                    details:\n      trigger: verbose\n      outcome: detection\n";
    let exabeam_setup = "region = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\nclient_secret = \
                         \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"https://exabeam.invalid/\"\n";
    let s1 = s1_block("STAGING");
    for (platform, setup, block, id, expected) in [
        (
            "sentinel_one",
            S1_SETUP,
            s1.as_str(),
            None,
            "SentinelOne created the rule without an id to record",
        ),
        (
            "sentinel_one",
            S1_SETUP,
            s1.as_str(),
            Some("abc"),
            "SentinelOne created the rule with an id that is not a number: abc",
        ),
        (
            "crowdstrike",
            cs_setup,
            cs_block,
            None,
            "CrowdStrike created the rule without an id to record",
        ),
        (
            "exabeam",
            exabeam_setup,
            EXABEAM_BLOCK,
            None,
            "exabeam created the rule without an id to record",
        ),
    ] {
        let uuid = "00000000-0000-4000-8099-000000000081";
        let ws = workspace(
            platform,
            "lab",
            setup,
            &[("a.yaml", rule("One", uuid, "One.", block))],
        );
        let (registry, _) = acting(platform, move |_, request| took(id, request));
        let env = Env::from_pairs([
            ("S1_API_TOKEN", SECRET),
            ("CROWDSTRIKE_CLIENT_SECRET", SECRET),
            ("EXABEAM_CLIENT_ID", SECRET),
            ("EXABEAM_CLIENT_SECRET", SECRET),
        ]);
        let (sent, stderr) = deploy(ws.path(), platform, &env, &registry, 0);
        assert_eq!(
            outcomes(&sent),
            pairs(&[("failed", expected)]),
            "{platform} {id:?}: {stderr}"
        );
        assert_eq!(sent.result.exit, ExitCode::Failure);
        assert!(!shard_is_there(ws.path(), uuid));
    }
}

/// The tenant took the request but the state folder refuses the write: a
/// create's id, or a delete's binding to drop. The rule is `failed` with the
/// state's error, never `deployed`.
#[test]
fn a_state_write_refused_after_the_request_fails_the_rule() {
    let uuid = "00000000-0000-4000-8099-000000000082";
    for status in ["STAGING", "REMOVED"] {
        let ws = if status == "REMOVED" {
            stated(
                "sentinel_one",
                S1_SETUP,
                &[("a.yaml", uuid, s1_block(status), "82")],
            )
        } else {
            s1_workspace(&[("a.yaml", uuid, status)])
        };
        let states = ws.path().join(".opentide/states");
        let (registry, deployer) = acting("sentinel_one", move |_, request| {
            // A file where the folder of the shards goes.
            let _ = std::fs::remove_dir_all(&states);
            std::fs::write(&states, "taken").unwrap();
            took(Some("82"), request)
        });
        let env = Env::from_pairs([("S1_API_TOKEN", SECRET)]);
        let ((sent, stderr), log) =
            logged(|| deploy(ws.path(), "sentinel_one", &env, &registry, 0));
        assert_eq!(deployer.seen.lock().unwrap().len(), 1, "{status}: {stderr}");
        let rows = outcomes(&sent);
        assert_eq!(rows.len(), 1, "{:?}", sent.result);
        assert_eq!(rows[0].0, "failed", "{status}: {stderr}");
        assert!(rows[0].1.contains(&format!("{uuid}.json")), "{stderr}");
        // The refusal is logged under its code, naming the rule.
        assert!(
            log.lines().any(
                |line| line.contains("\"event\":\"deployment_state_write_failed\"")
                    && line.contains(uuid)
                    && line.contains("but the deployment state could not be")
            ),
            "{log}"
        );
        assert_eq!(sent.result.exit, ExitCode::Failure);
    }
}

/// An Elastic failure with a code of `FAILURE_EVENTS` is logged under that
/// code and leads the row's error with it; any other reads as its message.
#[test]
fn elastic_rule_failures_are_logged_and_shown_by_their_codes() {
    let uuid = |n: u32| format!("00000000-0000-4000-8099-00000000009{n}");
    let block = elastic_block("STAGING", "");
    let files: Vec<(&str, String)> = ["a.yaml", "b.yaml", "c.yaml", "d.yaml"]
        .into_iter()
        .zip(1..)
        .map(|(file, n)| (file, rule(&format!("R{n}"), &uuid(n), "R.", &block)))
        .collect();
    let ws = workspace(
        "elastic",
        "lab",
        "url = \"https://kibana.invalid\"\nelasticsearch_url = \"https://es.invalid\"\n\
         api_key = \"$ELASTIC_API_KEY\"\n",
        &files,
    );
    let (registry, _) = acting("elastic", |_, request| {
        let code = match request.rule_id.chars().last() {
            Some('1') => "acme_refused",
            Some('2') => "elasticsearch_checks_failed",
            Some('3') => "create_elastic_rule_failed",
            _ => "recreate_elastic_rule_failed",
        };
        Err(DeployError::rule(
            opentide_connectors::connector::DeployFailure::new(code, "the tenant said no"),
        ))
    });
    let env = Env::from_pairs([("ELASTIC_API_KEY", SECRET)]);
    let (sent, log) = logged(|| deploy(ws.path(), "elastic", &env, &registry, 0).0);
    let mut shown: Vec<(String, String)> = placed(&sent)
        .into_iter()
        .map(|(_, name, _, why)| (name, why))
        .collect();
    shown.sort();
    assert_eq!(
        shown,
        pairs(&[
            ("R1", "the tenant said no"),
            ("R2", "elasticsearch_checks_failed: the tenant said no"),
            ("R3", "create_elastic_rule_failed: the tenant said no"),
            ("R4", "recreate_elastic_rule_failed: the tenant said no"),
        ]),
        "{log}"
    );
    // Each event, the rule it names and what it carries.
    let of = |event: &str| -> Vec<&str> {
        log.lines()
            .filter(|line| line.contains(&format!("\"{event}\"")))
            .collect()
    };
    let checks = of("elasticsearch_checks_failed");
    assert_eq!(checks.len(), 1, "{log}");
    assert!(
        checks[0].contains(&uuid(2)) && checks[0].contains("\"R2\""),
        "{log}"
    );
    for (event, n) in [
        ("create_elastic_rule_failed", 3),
        ("recreate_elastic_rule_failed", 4),
    ] {
        let lines = of(event);
        assert_eq!(lines.len(), 1, "{event}: {log}");
        assert!(
            lines[0].contains(&uuid(n)) && lines[0].contains("the tenant said no"),
            "{log}"
        );
    }
    let lost = of("elastic_rule_deleted_not_recreated");
    assert_eq!(lost.len(), 1, "{log}");
    assert!(lost[0].contains(&uuid(4)), "{log}");
}

/// A platform the registry has no deployer for fails as a platform: its
/// rules are not attempted, the failure is logged, and the next platform is
/// still deployed.
#[test]
fn a_platform_with_no_deployment_engine_fails_and_the_next_one_deploys() {
    let both = format!("{}{}", elastic_block("STAGING", ""), SENTINEL_STAGING);
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &[(
            "a.yaml",
            rule("Both", "00000000-0000-4000-8099-000000000095", "B.", &both),
        )],
    );
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/elastic.toml"),
        "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"lab\"\n\
         strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n\
         url = \"https://kibana.invalid\"\nelasticsearch_url = \"https://es.invalid\"\n\
         api_key = \"$ELASTIC_API_KEY\"\n",
    )
    .unwrap();
    let (registry, deployer) = acting("sentinel", |_, request| took(None, request));
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET), ("ELASTIC_API_KEY", SECRET)]);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        all: true,
        ..Args::default()
    };
    let ((sent, shown_live), log) = logged(|| deploy_live(ws.path(), &args, &env, &registry));
    assert_eq!(deployer.seen.lock().unwrap().len(), 1, "{log}");
    // The platform's checklist row says it failed, and what it left.
    assert!(
        shown_live.lines().any(|line| line.contains("✗  elastic")
            && line.contains("0 deployed, 0 failed, 1 not attempted")),
        "{shown_live}"
    );
    let mut shown: Vec<(String, String, String)> = placed(&sent)
        .into_iter()
        .map(|(tenant, _, status, why)| (tenant, status, why))
        .collect();
    shown.sort();
    assert_eq!(
        shown,
        [
            ("lab", "not_attempted", "not attempted: elastic failed"),
            ("soc", "deployed", ""),
        ]
        .map(|(a, b, c)| (a.to_owned(), b.to_owned(), c.to_owned())),
        "{log}"
    );
    assert_eq!(
        sent.result.message.as_deref(),
        Some("Deployment to elastic failed: Cannot find a deployment engine for elastic"),
        "{log}"
    );
    assert_eq!(
        value(&sent, "deployed"),
        &Json::Array(vec![Json::str("sentinel")])
    );
    let failed: Vec<&str> = log
        .lines()
        .filter(|line| line.contains("\"platform_deployment_failed\""))
        .collect();
    assert_eq!(failed.len(), 1, "{log}");
    assert!(
        failed[0].contains("Cannot find a deployment engine for elastic"),
        "{log}"
    );
}

/// An interrupt that lands on a rule in flight: the rule carries the stop,
/// so the platform's line is a debug line and not a second error.
#[test]
fn a_stop_a_rule_already_reports_is_logged_at_debug() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    let (registry, _) = acting("sentinel", |_, _| {
        Err(DeployError::from(ConnectorError::Cancelled))
    });
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let (sent, log) = logged(|| deploy(ws.path(), "sentinel", &env, &registry, 0).0);
    assert_eq!(outcomes(&sent)[0].0, "failed", "{log}");
    let stopped: Vec<&str> = log
        .lines()
        .filter(|line| line.contains("\"platform_deployment_failed\""))
        .collect();
    assert_eq!(stopped.len(), 1, "{log}");
    assert!(stopped[0].contains("\"debug\""), "{log}");
    assert!(stopped[0].contains("interrupted"), "{log}");
}

/// A deploy that cannot lock the workspace's deployment state says so and
/// goes on.
#[test]
fn a_deploy_that_cannot_lock_the_state_warns_and_goes_on() {
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &three_rules(SENTINEL_STAGING),
    );
    // A folder where the lock file goes.
    std::fs::create_dir_all(ws.path().join(".opentide/cache/deploy.lock")).unwrap();
    let (registry, deployer) = acting("sentinel", |_, request| took(None, request));
    let env = Env::from_pairs([("AZURE_CLIENT_SECRET", SECRET)]);
    let (sent, log) = logged(|| deploy(ws.path(), "sentinel", &env, &registry, 0).0);
    assert_eq!(deployer.seen.lock().unwrap().len(), 3, "{log}");
    assert_eq!(sent.result.exit, ExitCode::Success, "{log}");
    let unlocked: Vec<&str> = log
        .lines()
        .filter(|line| line.contains("\"deployment_state_unlocked\""))
        .collect();
    assert_eq!(unlocked.len(), 1, "{log}");
    assert!(
        unlocked[0].contains("deploy.lock")
            && unlocked[0].contains("two deploys at once would not wait for each other"),
        "{log}"
    );
}

/// A dry deployment of Sentinel rules of `statuses` by a run of `strategy`,
/// none of which it deploys.
fn left_out_by(strategy: &str, statuses: &[&str], deployment: Option<&str>) -> Sent {
    let files: Vec<(String, String)> = statuses
        .iter()
        .zip(1..)
        .map(|(status, n)| {
            let block = SENTINEL_STAGING.replace("STAGING", status);
            let uuid = format!("00000000-0000-4000-8099-0000000000a{n}");
            (
                format!("{n}.yaml"),
                rule(&format!("R{n}"), &uuid, "R.", &block),
            )
        })
        .collect();
    let files: Vec<(&str, String)> = files
        .iter()
        .map(|(file, text)| (file.as_str(), text.clone()))
        .collect();
    let ws = workspace("sentinel", "soc", SENTINEL_SETUP, &files);
    if let Some(text) = deployment {
        std::fs::write(
            ws.path().join(".opentide/configurations/deployment.toml"),
            text,
        )
        .unwrap();
    }
    let args = Args {
        strategies: vec![strategy.into()],
        all: true,
        platform: Some("sentinel".into()),
        ..Args::default()
    };
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    deploy_with(ws.path(), &args, &env, &Registry::new(), 0).0
}

/// What the run left out, by status, the largest count first, and the
/// statuses the run would have taken.
#[test]
fn rules_left_out_are_counted_by_status_with_the_statuses_that_deploy() {
    let sent = left_out_by("PREVIEW", &["PRODUCTION", "DESIGN", "DESIGN"], None);
    assert_eq!(
        sent.report().outcome_line.as_deref(),
        Some(
            "No rule has a status PREVIEW deploys · 3 rules left out: 2 in DESIGN, 1 in \
             PRODUCTION"
        )
    );
    assert_eq!(
        value(&sent, "advice"),
        &Json::str(
            "set a platform block's status to DEVELOPMENT, IMPROVING, STAGING or ACCEPTANCE for \
             PREVIEW to deploy it"
        )
    );
}

/// One status deploys with the run: the advice names it alone. No status
/// does: the advice says so.
#[test]
fn the_advice_for_rules_left_out_follows_the_configured_statuses() {
    let one_release = "[[statuses]]\nname = \"DESIGN\"\ndescription = \"d\"\nstrategy = \
                       \"INERT\"\n\n[[statuses]]\nname = \"PRODUCTION\"\ndescription = \
                       \"p\"\nstrategy = \"RELEASE\"\n";
    let sent = left_out_by("RELEASE", &["DESIGN"], Some(one_release));
    assert_eq!(
        value(&sent, "advice"),
        &Json::str("set a platform block's status to PRODUCTION for RELEASE to deploy it")
    );
    let only_preview = "[[statuses]]\nname = \"DESIGN\"\ndescription = \"d\"\nstrategy = \
                        \"INERT\"\n\n[[statuses]]\nname = \"STAGING\"\ndescription = \"s\"\n\
                        strategy = \"PREVIEW\"\n";
    let sent = left_out_by("RELEASE", &["DESIGN"], Some(only_preview));
    assert_eq!(
        value(&sent, "advice"),
        &Json::str("no configured status deploys with RELEASE"),
        "{:?}",
        sent.result
    );
}

/// A promotion no tenant received is undone, and the log says which file.
/// One that cannot be undone is logged as an error, with why.
#[test]
fn an_undone_promotion_and_one_that_cannot_be_undone_are_logged() {
    for blocked in [false, true] {
        let ws = sent_and_unsent();
        let unsent = ws.path().join("objects/rules/b.yaml");
        let touched = unsent.clone();
        let (_, log) = logged(|| {
            hooked_push(
                ws.path(),
                Box::new(move || {
                    if blocked {
                        // A folder where the file was: it cannot be read back.
                        std::fs::remove_file(&touched).unwrap();
                        std::fs::create_dir(&touched).unwrap();
                    }
                }),
                Vec::new(),
            )
        });
        let (event, detail) = if blocked {
            ("rule_promotion_undo_failed", "Is a directory")
        } else {
            (
                "rule_promotion_undone",
                "no tenant received the rule, so its status stays as it was",
            )
        };
        let lines: Vec<&str> = log
            .lines()
            .filter(|line| line.contains(&format!("\"{event}\"")))
            .collect();
        assert_eq!(lines.len(), 1, "{log}");
        assert!(
            lines[0].contains("b.yaml") && lines[0].contains(detail),
            "{log}"
        );
    }
}

/// A platform with no tenants and a rule planning refused: the run fails as
/// a refusal, not as a missing configuration.
#[test]
fn a_platform_without_tenants_beside_a_refused_rule_fails_as_a_refusal() {
    let block = SENTINEL_STAGING;
    let mut refused = rule(
        "Refused",
        "00000000-0000-4000-8099-0000000000b2",
        "R.",
        block,
    );
    refused.push_str("    rule_id: legacy-1\n");
    let ws = workspace(
        "sentinel",
        "soc",
        SENTINEL_SETUP,
        &[
            (
                "a.yaml",
                rule("Sent", "00000000-0000-4000-8099-0000000000b1", "S.", block),
            ),
            ("b.yaml", refused),
        ],
    );
    std::fs::write(
        ws.path()
            .join(".opentide/configurations/platforms/sentinel.toml"),
        "[platform]\nenabled = true\nname = \"Stand-in\"\n",
    )
    .unwrap();
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &Registry::new(), 0);
    assert_eq!(
        sent.result.message.as_deref(),
        Some(
            "Planning refused rules; sentinel has no tenants configured in \
             .opentide/configurations/platforms/sentinel.toml"
        )
    );
    assert_eq!(sent.result.exit, ExitCode::Failure);
}

/// A rule file that is not a map stops planning: the error names the file.
/// A rule with no name does too, and the warning about rule files in
/// subfolders, which are not read, is still given.
#[test]
fn a_rule_file_planning_cannot_read_stops_the_run_naming_it() {
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let ws = workspace("sentinel", "soc", SENTINEL_SETUP, &[]);
    // A rule file that points nowhere: it cannot be read, so there is no
    // place in it to show.
    std::os::unix::fs::symlink("nowhere", ws.path().join("objects/rules/gone.yaml")).unwrap();
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &Registry::new(), 0);
    let message = sent.result.message.clone().unwrap_or_default();
    assert!(message.contains("gone.yaml: "), "{message}");
    assert!(
        sent.result.get("diagnostics").is_none(),
        "{:?}",
        sent.result
    );
    assert_eq!(sent.result.exit, ExitCode::Failure);

    let nameless = rule(
        "N",
        "00000000-0000-4000-8099-0000000000c1",
        "N.",
        SENTINEL_STAGING,
    )
    .replacen("name: N\n", "", 1);
    let ws = workspace("sentinel", "soc", SENTINEL_SETUP, &[("n.yaml", nameless)]);
    let below = ws.path().join("objects/rules/below");
    std::fs::create_dir_all(&below).unwrap();
    std::fs::write(below.join("deep.yaml"), "name: Deep\n").unwrap();
    let (sent, _) = deploy(ws.path(), "sentinel", &env, &Registry::new(), 0);
    let message = sent.result.message.clone().unwrap_or_default();
    assert!(message.ends_with("n.yaml: rule has no name"), "{message}");
    assert!(
        sent.result
            .warnings
            .iter()
            .any(|warning| warning.contains("below/deep.yaml")),
        "{:?}",
        sent.result.warnings
    );
}

/// Rules sent at once, the first of which loses the tenant: one the tenant
/// answered for, whose id the state cannot keep, is `failed` saying so, not
/// merely `not attempted`.
#[test]
fn datadog_a_rule_sent_beside_a_lost_tenant_still_reports_an_unwritten_id() {
    let second = "00000000-0000-4000-8099-0000000000e2";
    let files = [
        ("a.yaml", "First", "00000000-0000-4000-8099-0000000000e1"),
        ("b.yaml", "Second", second),
    ]
    .map(|(file, name, uuid)| (file, rule(name, uuid, "D.", DATADOG_BLOCK)));
    let ws = workspace(
        "datadog",
        "lab",
        "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n\
         api_url = \"https://datadog.invalid/\"\n[tenants.setup.notifications]\n\
         soc = \"@slack-soc\"\n",
        &files,
    );
    let states = ws.path().join(".opentide/states");
    let (registry, deployer) = acting("datadog", move |_, request| {
        let lost = ConnectorError::Unreachable {
            platform: "datadog".into(),
            tenant: "lab".into(),
            address: "https://datadog.invalid".into(),
            reason: "connection refused".into(),
        };
        let body = String::from_utf8_lossy(&request.body);
        if body.contains("First") {
            return Err(DeployError::from(lost));
        }
        // A file where the folder of the shards goes.
        std::fs::write(&states, "taken").unwrap();
        Err(
            DeployError::rule(opentide_connectors::connector::DeployFailure::new(
                "acme_partial",
                "half done",
            ))
            .with_partial(DeployOutcome::new(
                Some("abc-def-ghi".into()),
                request.operation,
            )),
        )
    });
    let env = Env::from_pairs([("DD_API_KEY", SECRET), ("DD_APP_KEY", SECRET)]);
    let (sent, stderr) = deploy(ws.path(), "datadog", &env, &registry, 0);
    assert_eq!(deployer.seen.lock().unwrap().len(), 2, "{stderr}");
    let row = placed(&sent)
        .into_iter()
        .find(|(_, name, ..)| name == "Second")
        .unwrap();
    assert_eq!(row.2, "failed", "{stderr}");
    assert!(row.3.contains(&format!("{second}.json")), "{stderr}");
}

/// The block of a Sysdig rule at `status`.
fn sysdig_block_at(status: &str) -> String {
    format!(
        "  sysdig:\n    schema: platform::sysdig::1.0\n    status: {status}\n    condition: \
         spawned_process and container\n    tags: [container]\n    policies: [102]\n"
    )
}

/// The policies deployment state knows a rule is in count as recorded even
/// when its inflight record stops reading during the run: the shard's still
/// do.
#[test]
fn sysdig_a_record_that_stops_reading_leaves_the_shards_policies_known() {
    const ONE: &str = "00000000-0000-4000-8099-000000000561";
    const TWO: &str = "00000000-0000-4000-8099-000000000562";
    let block = sysdig_block_at("PRODUCTION");
    let ws = workspace(
        "sysdig",
        "lab",
        "url = \"https://sysdig.invalid\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
        &[
            ("a.yaml", rule("First", ONE, "F.", &block)),
            ("b.yaml", rule("Second", TWO, "S.", &block)),
        ],
    );
    let shards = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&shards).unwrap();
    std::fs::write(
        shards.join(format!("{TWO}.json")),
        format!(
            "{{\"object_uuid\": \"{TWO}\", \"platforms\": {{\"sysdig\": {{\"lab\": {{\"id\": \
             \"42\", \"name\": \"Second\", \"policies\": [102]}}}}}}, \"schema\": \
             \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    let records = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&records).unwrap();
    let record = records.join(format!("{TWO}.json"));
    let (registry, deployer) = acting("sysdig", move |_, request| {
        std::fs::write(&record, "not json").unwrap();
        took(Some("41"), request)
    });
    let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN", SECRET)]);
    let (sent, stderr) = deploy(ws.path(), "sysdig", &env, &registry, 0);
    let seen = deployer.seen.lock().unwrap();
    assert_eq!(seen.len(), 2, "{stderr} {:?}", sent.result);
    let known: Vec<&str> = seen[1]
        .1
        .policies_known
        .iter()
        .map(|(id, _)| id.as_str())
        .collect();
    assert_eq!(known, ["42"], "{stderr}");
}

/// A production run takes a tuning an open change's record holds on a
/// `PREVIEW` tenant of the same backend, and none of a tenant of another.
#[test]
fn sysdig_a_production_run_takes_tunings_of_its_own_backend_alone() {
    const UUID: &str = "00000000-0000-4000-8099-000000000563";
    for (holder, taken) in [("stage", vec![("44", "New")]), ("elsewhere", Vec::new())] {
        let tenant = |name: &str, strategies: &str, url: &str| {
            format!(
                "\n[[tenants]]\nname = \"{name}\"\nstrategies = [{strategies}]\n[tenants.setup]\n\
                 url = \"https://{url}.invalid\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
            )
        };
        let ws = workspace(
            "sysdig",
            "lab",
            "url = \"https://sysdig.invalid\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            &[(
                "a.yaml",
                rule("Tuned", UUID, "T.", &sysdig_block_at("PRODUCTION")),
            )],
        );
        std::fs::write(
            ws.path()
                .join(".opentide/configurations/platforms/sysdig.toml"),
            format!(
                "[platform]\nenabled = true\nname = \"Stand-in\"\n{}{}{}",
                tenant("lab", "\"RELEASE\"", "sysdig"),
                tenant("stage", "\"PREVIEW\"", "sysdig"),
                tenant("elsewhere", "\"PREVIEW\"", "other")
            ),
        )
        .unwrap();
        write_record(
            ws.path(),
            UUID,
            "sysdig",
            holder,
            r#"{"id": "44", "name": "New", "policies": [], "tuning": true}"#,
        );
        let (registry, deployer) = acting("sysdig", |_, request| took(Some("41"), request));
        let env = Env::from_pairs([("SYSDIG_SECURE_API_TOKEN", SECRET)]);
        let (sent, stderr) = deploy(ws.path(), "sysdig", &env, &registry, 0);
        let seen = deployer.seen.lock().unwrap();
        assert_eq!(seen.len(), 1, "{holder}: {stderr} {:?}", sent.result);
        let tunings: Vec<(&str, &str)> = seen[0]
            .1
            .tunings_listed
            .iter()
            .map(|(id, name)| (id.as_str(), name.as_str()))
            .collect();
        assert_eq!(tunings, taken, "{holder}: {stderr}");
    }
}

/// A push that changes `exclusions.toml` reads the file as it was before:
/// when git cannot give it, the run fails saying so and sends nothing.
#[test]
fn a_push_whose_exclusions_base_cannot_be_read_fails_before_sending() {
    let ws = workspace(
        "splunk",
        "lab",
        "url = \"splunk.invalid\"\ntoken = \"token\"\n",
        &three_rules(SPLUNK_BLOCK),
    );
    let exclusions = ws.path().join(".opentide/configurations/exclusions.toml");
    std::fs::write(&exclusions, "# before\n").unwrap();
    pushed(ws.path(), "objects/rules/a.yaml");
    std::fs::write(&exclusions, "# after\n").unwrap();
    let git = |args: &[&str]| {
        let output = isolate::command(&mut std::process::Command::new("git"))
            .args(args)
            .current_dir(ws.path())
            .envs([
                ("GIT_AUTHOR_NAME", "t"),
                ("GIT_AUTHOR_EMAIL", "t@opentide.invalid"),
                ("GIT_COMMITTER_NAME", "t"),
                ("GIT_COMMITTER_EMAIL", "t@opentide.invalid"),
            ])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap().trim().to_owned()
    };
    git(&[
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-q",
        "-a",
        "-m",
        "change",
    ]);
    // The base's copy of the file is lost from the checkout.
    let blob = git(&[
        "rev-parse",
        "HEAD~1:.opentide/configurations/exclusions.toml",
    ]);
    std::fs::remove_file(
        ws.path()
            .join(".git/objects")
            .join(&blob[..2])
            .join(&blob[2..]),
    )
    .unwrap();
    let (registry, deployer) = acting("splunk", |_, request| took(None, request));
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        platform: Some("splunk".into()),
        ..Args::default()
    };
    let env = Env::from_pairs(
        github_push(ws.path())
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value)),
    );
    let (sent, _) = deploy_with(ws.path(), &args, &env, &registry, 0);
    assert!(deployer.seen.lock().unwrap().is_empty());
    assert_eq!(sent.result.status, Status::Failed, "{:?}", sent.result);
    assert_eq!(sent.result.exit, ExitCode::Failure);
    let message = sent.result.message.clone().unwrap_or_default();
    assert!(
        message.contains("exclusions.toml") || message.contains(&blob),
        "{message}"
    );
}

/// Graylog's row leads with a failure's code only when the failure has one
/// of its own: a refusal the connector made reads as its message.
#[test]
fn graylog_shows_a_refusal_without_a_code_of_its_own_as_its_message() {
    let uuid = "00000000-0000-4000-8099-000000000098";
    let ws = workspace(
        "graylog",
        "lab",
        "url = \"https://graylog.invalid\"\ntoken = \"$GRAYLOG_TOKEN\"\n",
        &[(
            "a.yaml",
            rule("One", uuid, "One.", &graylog_block("STAGING", "source:a")),
        )],
    );
    let (registry, _) = acting("graylog", |_, _| {
        Err(DeployError::from(ConnectorError::Refused {
            platform: "graylog".into(),
            tenant: "lab".into(),
            message: "the query names no field".into(),
            detail: None,
            status: Some(400),
        }))
    });
    let env = Env::from_pairs([("GRAYLOG_TOKEN", SECRET)]);
    let (sent, stderr) = deploy(ws.path(), "graylog", &env, &registry, 0);
    let rows = outcomes(&sent);
    assert_eq!(rows.len(), 1, "{stderr} {:?}", sent.result);
    assert_eq!(rows[0].0, "failed", "{stderr}");
    assert_eq!(rows[0].1, "the query names no field", "{stderr}");
}

/// [`deploy_with`], its checklist printed as a live display leaves it.
fn deploy_live(ws: &Path, args: &Args, env: &Env, registry: &Registry) -> (Sent, String) {
    let buffer = Buffer::default();
    let lines = Lines {
        sink: Arc::new(Mutex::new(buffer.clone())),
        console: Console {
            colour: Colour::None,
            width: Some(100),
        },
        silent: false,
        quiet: false,
        progress: false,
        terminal: true,
        live: Some(100),
    };
    let sent = run(
        args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env,
            cwd: ws,
            proxy: None,
            interrupted: &|| false,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry,
            lines,
            debug: false,
        },
    );
    (sent, buffer.text())
}
