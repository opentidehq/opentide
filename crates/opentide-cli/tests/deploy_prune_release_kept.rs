//! deployment 1.20, "In a run that cannot persist state" (#4582): a pull or
//! merge request run never deletes, on a tenant that accepts `RELEASE`, an
//! address the default branch may deploy there. A `--prune` retirement of a
//! deleted rule file sends no delete whatever the address: one derived from
//! the rule (Microsoft Sentinel, Microsoft Defender, Splunk, Elastic,
//! HarfangLab Sigma) or a HarfangLab YARA file found by its marker. A
//! `DELETION` status deletes no derived address either. Each is skipped with
//! `deployment_state_shard_kept`, the exit code is unchanged, and the
//! production run deletes it after merge. A run that persists state (here a
//! local run) still deletes, so each test also shows the delete it stops.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::{Buffer, Cli};
use isolate::git;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::{Args, Context, Lines, Sent, run};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployOutcome, DeployRequest, Deployer, Operation, Platform,
    TenantContext,
};

const GONE: &str = "00000000-0000-4000-8113-000000000101";
const KEPT_CODE: &str = "deployment_state_shard_kept";

/// A rule file of one platform block.
fn rule(name: &str, uuid: &str, block: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  created: \
         2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: {name} detects it.\n\
         response:\n  alert_severity: High\nconfigurations:\n{block}"
    )
}

const SENTINEL_SETUP: &str = "ssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \
     \"soc\"\nworkspace_id = \"11111111-2222-4333-8444-555555555555\"\nazure_tenant_id = \
     \"contoso-tenant-id\"\nazure_subscription_id = \"sub-0001\"\nazure_client_id = \
     \"opentide-app-id\"\nazure_client_secret = \"$AZURE_CLIENT_SECRET\"\n";
const SPLUNK_SETUP: &str = "url = \"splunk.invalid\"\ntoken = \"$SPLUNK_TOKEN\"\n";
const ELASTIC_SETUP: &str = "url = \"https://elastic.invalid\"\napi_key = \"$ELASTIC_API_KEY\"\n";
const DEFENDER_SETUP: &str = "tenant_id = \"contoso-tenant-id\"\nclient_id = \
     \"opentide-app-id\"\nclient_secret = \"$DEFENDER_CLIENT_SECRET\"\n";

fn sentinel_block(status: &str) -> String {
    format!(
        "  sentinel:\n    status: {status}\n    query: SecurityEvent\n    scheduling:\n      \
         frequency: PT1H\n      lookback: PT1H\n    alert:\n      create_incident: true\n    \
         grouping:\n      event: SingleAlert\n      \
         alert:\n        enabled: false\n"
    )
}

/// The derived-address platforms: id, setup, the deleted rule's block, and
/// the address a delete names.
fn derived() -> [(&'static str, &'static str, String, String); 4] {
    [
        (
            "sentinel",
            SENTINEL_SETUP,
            sentinel_block("PRODUCTION"),
            GONE.to_owned(),
        ),
        (
            "microsoft_defender",
            DEFENDER_SETUP,
            "  microsoft_defender:\n    status: PRODUCTION\n    query: DeviceEvents\n    \
             schedule:\n      frequency: 1H\n"
                .to_owned(),
            format!("opentide-{GONE}"),
        ),
        (
            "splunk",
            SPLUNK_SETUP,
            "  splunk:\n    status: PRODUCTION\n    query: index=main\n".to_owned(),
            "Gone rule".to_owned(),
        ),
        (
            "elastic",
            ELASTIC_SETUP,
            "  elastic:\n    status: PRODUCTION\n    query: process.name:cmd.exe\n".to_owned(),
            GONE.to_owned(),
        ),
    ]
}

/// A workspace whose `platform` has the tenant `lab`, taking PREVIEW and
/// RELEASE runs, and the rules `rules` (file name, text).
fn workspace(platform: &str, setup: &str, rules: &[(&str, String)]) -> tempfile::TempDir {
    workspace_taking(BOTH, platform, setup, rules)
}

const BOTH: &str = "\"PREVIEW\", \"RELEASE\"";

/// [`workspace`], its tenant taking *strategies* (a TOML array's items).
fn workspace_taking(
    strategies: &str,
    platform: &str,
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
             \"lab\"\nstrategies = [{strategies}]\n[tenants.setup]\n{setup}"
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

/// `ws` as GitHub checks out a pull request that deleted `file` (under the
/// rules folder): `main` holds it, the branch `delete` removes it, and
/// `HEAD` is the merge of `delete` into `main`, whose first parent is the
/// base. A local run reads the same deletion from the last commit.
fn deleted_by_the_change(ws: &Path, file: &str) {
    changed_by_the_change(ws, file, None);
}

/// [`deleted_by_the_change`], the change writing *text* to `file` instead
/// when it is given.
fn changed_by_the_change(ws: &Path, file: &str, text: Option<&str>) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "base"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    git(ws, &["checkout", "-q", "-b", "delete"]);
    let path = format!("objects/rules/{file}");
    match text {
        Some(text) => std::fs::write(ws.join(&path), text).unwrap(),
        None => {
            git(ws, &["rm", "-q", &path]);
        }
    }
    git(ws, &["commit", "-q", "-am", "change"]);
    git(ws, &["update-ref", "refs/remotes/origin/delete", "HEAD"]);
    git(ws, &["checkout", "-q", "main"]);
    git(ws, &["merge", "-q", "--no-ff", "-m", "merge", "delete"]);
}

/// Where the run happens: pull request 41's GitHub Actions run (which
/// cannot persist state), or a local run (which can).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    PullRequest,
    Local,
}

/// The variables every tenant above reads, and *place*'s CI.
fn env(place: Place, events: &Path) -> Env {
    let mut pairs: Vec<(String, String)> = [
        "AZURE_CLIENT_SECRET",
        "SPLUNK_TOKEN",
        "ELASTIC_API_KEY",
        "DEFENDER_CLIENT_SECRET",
        "HARFANGLAB_API_TOKEN",
    ]
    .iter()
    .map(|name| ((*name).to_owned(), "secret".to_owned()))
    .collect();
    if place == Place::PullRequest {
        let event = events.join("event.json");
        std::fs::write(
            &event,
            "{\"pull_request\": {\"number\": 41, \"html_url\": \
             \"https://github.com/o/r/pull/41\"}}",
        )
        .unwrap();
        pairs.extend(
            [
                ("GITHUB_ACTIONS", "true"),
                ("GITHUB_EVENT_NAME", "pull_request"),
                ("GITHUB_EVENT_PATH", event.to_str().unwrap()),
                ("GITHUB_HEAD_REF", "delete"),
                ("GITHUB_BASE_REF", "main"),
            ]
            .map(|(name, value)| (name.to_owned(), value.to_owned())),
        );
    }
    Env::from_pairs(pairs)
}

/// A `RELEASE` run's arguments on `platform`: the changed rules, with
/// `--prune`.
fn pruning(platform: &str) -> Args {
    Args {
        prune: true,
        ..release(platform)
    }
}

/// Runs `deploy` with `args` in `ws` at *place*, its JSON log lines after
/// its lines.
fn deploy(ws: &Path, args: &Args, place: Place, registry: &Registry) -> (Sent, String) {
    let events = tempfile::tempdir().unwrap();
    let env = env(place, events.path());
    let buffer = Buffer::default();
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
    let sent = tracing::subscriber::with_default(opentide_cli::logging::subscriber(layer), || {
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
        run(
            args,
            &Context {
                repo: Some(ws.to_str().unwrap()),
                env: &env,
                cwd: ws,
                proxy: None,
                interrupted: &|| false,
                now: jiff::Timestamp::from_second(0).unwrap(),
                registry,
                lines,
                debug: false,
            },
        )
    });
    (sent, format!("{}\n{}", buffer.text(), captured.text()))
}

/// The row of the rule `GONE`.
fn row(sent: &Sent) -> Json {
    let Some(Json::Array(results)) = sent.result.get("results") else {
        panic!("no results in {:?}", sent.result)
    };
    results
        .iter()
        .find(|row| row.get("id").and_then(Json::as_str) == Some(GONE))
        .cloned()
        .unwrap_or_else(|| panic!("no row of {GONE}: {results:?}"))
}

fn text<'a>(row: &'a Json, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

/// The retirement of `GONE` was left for the production run: a skipped
/// `delete` row naming *address*, the warning, and a run that succeeds.
fn assert_kept(sent: &Sent, log: &str, address: &str) {
    let row = row(sent);
    assert_eq!(text(&row, "status"), Some("skipped"), "{row:?}\n{log}");
    assert_eq!(text(&row, "action"), Some("delete"), "{row:?}");
    let reason = text(&row, "reason").unwrap_or_default();
    assert!(
        reason.contains(address) && reason.contains("nothing was sent"),
        "{reason}"
    );
    assert!(log.contains(KEPT_CODE), "{log}");
    assert_eq!(sent.result.status, Status::Completed, "{log}");
    assert_eq!(sent.result.exit, ExitCode::Success, "{log}");
}

/// One request a deployer saw.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Seen {
    rule_id: String,
    operation: Operation,
}

/// A deployer that records each request and answers it done.
struct Recorder {
    id: &'static str,
    seen: Mutex<Vec<Seen>>,
}

impl Deployer for Recorder {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.seen.lock().unwrap().push(Seen {
            rule_id: request.rule_id.clone(),
            operation: request.operation,
        });
        let operation = request.operation;
        Box::pin(async move { Ok(DeployOutcome::new(None, operation)) })
    }
}

struct Forward(&'static Recorder);

impl Platform for Forward {
    fn id(&self) -> &'static str {
        self.0.id
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }
}

/// A recording `platform` deployer, registered.
fn recorder(platform: &'static str) -> (Registry, &'static Recorder) {
    let recorder: &'static Recorder = Box::leak(Box::new(Recorder {
        id: platform,
        seen: Mutex::new(Vec::new()),
    }));
    let mut registry = Registry::new();
    registry.register(Box::new(Forward(recorder))).unwrap();
    (registry, recorder)
}

/// A pull request's `--prune` of a deleted rule file on Sentinel,
/// Microsoft Defender, Splunk and Elastic sends no delete on a tenant that
/// accepts `RELEASE`: the rule's address is derived, so it is the default
/// branch's too, and the row says the production run deletes it. A local
/// run of the same deletion sends the delete.
#[test]
fn a_pull_request_prune_sends_no_delete_to_a_derived_address() {
    for (platform, setup, block, address) in derived() {
        for place in [Place::PullRequest, Place::Local] {
            let ws = workspace(
                platform,
                setup,
                &[("gone.yaml", rule("Gone rule", GONE, &block))],
            );
            deleted_by_the_change(ws.path(), "gone.yaml");
            let id: &'static str = Box::leak(platform.to_owned().into_boxed_str());
            let (registry, recorder) = recorder(id);

            let (sent, log) = deploy(ws.path(), &pruning(platform), place, &registry);

            let seen = recorder.seen.lock().unwrap().clone();
            match place {
                Place::PullRequest => {
                    assert_eq!(seen, [], "{platform}: {log}");
                    assert_kept(&sent, &log, &address);
                }
                Place::Local => {
                    assert_eq!(
                        seen,
                        [Seen {
                            rule_id: address.clone(),
                            operation: Operation::Delete,
                        }],
                        "{platform}: {log}"
                    );
                    assert_eq!(text(&row(&sent), "status"), Some("deployed"), "{log}");
                }
            }
        }
    }
}

/// The `RELEASE` run's arguments on `platform`: the changed rules.
fn release(platform: &str) -> Args {
    Args {
        strategies: vec!["RELEASE".into()],
        platform: Some(platform.to_owned()),
        ..Args::default()
    }
}

/// A pull request's `DELETION` status (here `REMOVED`) on Sentinel,
/// Microsoft Defender, Splunk and Elastic, on a tenant that accepts
/// `RELEASE`, sends no delete to the rule's derived address. A local run
/// sends it; so does a pull request's run on a `PREVIEW`-only tenant, which
/// production never deploys (here a `PREVIEW --wide` run, which routes
/// `DELETION` there).
#[test]
fn a_pull_request_deletion_status_sends_no_delete_to_a_derived_address() {
    for (platform, setup, block, address) in derived() {
        let removed = block.replacen("PRODUCTION", "REMOVED", 1);
        for (strategies, place, strategy) in [
            (BOTH, Place::PullRequest, "RELEASE"),
            (BOTH, Place::Local, "RELEASE"),
            ("\"PREVIEW\"", Place::PullRequest, "PREVIEW"),
        ] {
            let ws = workspace_taking(
                strategies,
                platform,
                setup,
                &[("gone.yaml", rule("Gone rule", GONE, &block))],
            );
            changed_by_the_change(
                ws.path(),
                "gone.yaml",
                Some(&rule("Gone rule", GONE, &removed)),
            );
            let id: &'static str = Box::leak(platform.to_owned().into_boxed_str());
            let (registry, recorder) = recorder(id);
            let mut args = release(platform);
            args.strategies = vec![strategy.into()];
            // A PREVIEW run routes a DELETION status with --wide.
            args.wide = strategy == "PREVIEW";

            let (sent, log) = deploy(ws.path(), &args, place, &registry);

            let seen = recorder.seen.lock().unwrap().clone();
            let case = format!("{platform} {strategies} {place:?}");
            if strategies == BOTH && place == Place::PullRequest {
                assert_eq!(seen, [], "{case}: {log}");
                assert_kept(&sent, &log, &address);
            } else {
                assert_eq!(
                    seen,
                    [Seen {
                        rule_id: address.clone(),
                        operation: Operation::Delete,
                    }],
                    "{case}: {log}"
                );
                assert!(!log.contains(KEPT_CODE), "{case}: {log}");
            }
        }
    }
}

/// A HarfangLab tenant listing `files`, that deletes anything asked for.
fn harfanglab_tenant(
    rt: &tokio::runtime::Runtime,
    files: &[serde_json::Value],
) -> wiremock::MockServer {
    use wiremock::matchers::method;
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"count": files.len(), "next": null, "results": files}),
            ))
            .mount(&server),
    );
    rt.block_on(
        wiremock::Mock::given(method("DELETE"))
            .respond_with(wiremock::ResponseTemplate::new(204))
            .mount(&server),
    );
    server
}

/// What the stand-in received, as `METHOD path`.
fn received(rt: &tokio::runtime::Runtime, server: &wiremock::MockServer) -> Vec<String> {
    rt.block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

/// A HarfangLab workspace on *server* whose change deleted a rule of
/// *block*.
fn harfanglab(server: &wiremock::MockServer, block: &str) -> tempfile::TempDir {
    harfanglab_changed(server, block, None)
}

/// [`harfanglab`], the change writing the rule with *changed* as its block
/// instead of deleting it, when it is given.
fn harfanglab_changed(
    server: &wiremock::MockServer,
    block: &str,
    changed: Option<&str>,
) -> tempfile::TempDir {
    let ws = workspace(
        "harfanglab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nyara_source_id = \
             \"yara-src\"\nsigma_source_id = \"sigma-src\"\n",
            server.uri()
        ),
        &[("gone.yaml", rule("Gone rule", GONE, block))],
    );
    // No promotion moves the rule's staging status, so production does not
    // deploy it: a YARA file the record binds is the change's own.
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[promotion]\nenabled = false\n",
    )
    .unwrap();
    let changed = changed.map(|changed| rule("Gone rule", GONE, changed));
    changed_by_the_change(ws.path(), "gone.yaml", changed.as_deref());
    ws
}

const SIGMA_BLOCK: &str = "  harfanglab:\n    status: STAGING\n    sigma:\n      logsource:\n        \
     category: process_creation\n        product: windows\n      selections:\n        \
     - name: selection\n          field: Image\n          value: cmd.exe\n      \
     condition: selection\n";

const YARA_BLOCK: &str = "  harfanglab:\n    status: STAGING\n    yara:\n      meta:\n        \
     context: [file]\n        os: Windows\n      strings: '$a = \"loader\"'\n      \
     condition: $a\n";

/// A pull request's `--prune` of a deleted HarfangLab Sigma rule sends no
/// delete to the Sigma rule its UUID addresses; a local run deletes it.
#[test]
fn a_pull_request_prune_sends_no_delete_to_a_harfanglab_sigma_rule() {
    for place in [Place::PullRequest, Place::Local] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = harfanglab_tenant(&rt, &[]);
        let ws = harfanglab(&server, SIGMA_BLOCK);

        let (sent, log) = deploy(
            ws.path(),
            &pruning("harfanglab"),
            place,
            &opentide_connectors::builtin(),
        );

        let got = received(&rt, &server);
        match place {
            Place::PullRequest => {
                assert!(
                    got.iter().all(|line| !line.starts_with("DELETE")),
                    "{got:?}"
                );
                assert_kept(&sent, &log, GONE);
            }
            Place::Local => assert_eq!(
                got,
                [format!(
                    "DELETE /api/data/threat_intelligence/SigmaRule/{GONE}/"
                )],
                "{log}"
            ),
        }
    }
}

const YARA_FILES: &str = "/api/data/threat_intelligence/YaraFile/";

/// A pull request's `--prune` of a deleted HarfangLab YARA rule no shard
/// binds sends no delete to the file its marker would find (and does not
/// look for it); a local run finds it and deletes it.
#[test]
fn a_pull_request_prune_sends_no_delete_to_a_yara_file_found_by_marker() {
    for place in [Place::PullRequest, Place::Local] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = harfanglab_tenant(&rt, &[marked_file()]);
        let ws = harfanglab(&server, YARA_BLOCK);

        let (sent, log) = deploy(
            ws.path(),
            &pruning("harfanglab"),
            place,
            &opentide_connectors::builtin(),
        );

        let got = received(&rt, &server);
        match place {
            Place::PullRequest => {
                assert_eq!(got, Vec::<String>::new(), "{log}");
                assert_kept(&sent, &log, "marker");
            }
            Place::Local => assert_eq!(
                got,
                [
                    format!("GET {YARA_FILES}"),
                    format!("DELETE {YARA_FILES}42/"),
                    format!("GET /api/data/threat_intelligence/SigmaRule/{GONE}/"),
                ],
                "{log}"
            ),
        }
    }
}

fn marked_file() -> serde_json::Value {
    serde_json::json!({
        "id": "42",
        "source_id": "yara-src",
        "content": format!("rule r {{ meta: id = \"{GONE}\" condition: true }}"),
    })
}

/// #4894: one merge turned a Sigma rule to YARA and another deleted it before
/// a file was sent, or after. The Sigma rule still runs, and the retirement says
/// so whether it found a file to delete or none: `--prune` of a deleted rule,
/// and a `DELETION` status.
#[test]
fn a_retired_yara_rule_warns_of_the_sigma_rule_still_running() {
    use wiremock::matchers::{method, path};
    let removed = YARA_BLOCK.replacen("STAGING", "REMOVED", 1);
    let cases = [None, Some(removed.as_str())]
        .into_iter()
        .flat_map(|changed| [(changed, vec![]), (changed, vec![marked_file()])]);
    for (changed, files) in cases {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = harfanglab_tenant(&rt, &files);
        rt.block_on(
            wiremock::Mock::given(method("GET"))
                .and(path(format!(
                    "/api/data/threat_intelligence/SigmaRule/{GONE}/"
                )))
                .respond_with(
                    wiremock::ResponseTemplate::new(200)
                        .set_body_json(serde_json::json!({"id": GONE, "source_id": "sigma-src"})),
                )
                .with_priority(1)
                .mount(&server),
        );
        let ws = harfanglab_changed(&server, YARA_BLOCK, changed);
        let (sent, text) = deploy(
            ws.path(),
            &pruning("harfanglab"),
            Place::Local,
            &opentide_connectors::builtin(),
        );
        assert_eq!(sent.result.status, Status::Completed, "{text}");
        assert!(text.contains("harfanglab_rule_leftover"), "{text}");
        assert!(text.contains("the rule is retired"), "{text}");
        assert!(
            received(&rt, &server)
                .iter()
                .all(|line| !line.starts_with("DELETE") || line.contains("YaraFile")),
            "never deleted"
        );
    }
}

/// #5506: one merge turned a Sigma rule to YARA and disabled it. No file was ever sent, so
/// there is none to disable, and the Sigma rule still runs: the run says both, and
/// changes nothing on the tenant.
#[test]
fn a_disabled_yara_rule_warns_of_the_sigma_rule_still_running() {
    use wiremock::matchers::{method, path};
    let sigma_rule = format!("/api/data/threat_intelligence/SigmaRule/{GONE}/");
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[]);
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .and(path(sigma_rule.as_str()))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"id": GONE, "source_id": "sigma-src"})),
            )
            .with_priority(1)
            .mount(&server),
    );
    let disabled = YARA_BLOCK.replacen("STAGING", "DISABLED", 1);
    let ws = harfanglab_changed(&server, SIGMA_BLOCK, Some(&disabled));
    let (sent, text) = deploy(
        ws.path(),
        &release("harfanglab"),
        Place::Local,
        &opentide_connectors::builtin(),
    );
    assert_eq!(sent.result.status, Status::Completed, "{text}");
    assert!(text.contains("there is nothing to disable"), "{text}");
    assert!(text.contains("harfanglab_rule_leftover"), "{text}");
    assert!(text.contains("the rule is disabled"), "{text}");
    assert_eq!(
        received(&rt, &server),
        [format!("GET {YARA_FILES}"), format!("GET {sigma_rule}")]
    );
}

/// A pull request's `DELETION` status of a HarfangLab rule, on a tenant
/// that accepts `RELEASE`, sends no delete: not to the Sigma rule its UUID
/// addresses, and not to a YARA file no shard binds, which it does not look
/// for by marker. A local run deletes both.
#[test]
fn a_pull_request_deletion_status_sends_no_harfanglab_delete() {
    let sigma_delete = format!("DELETE /api/data/threat_intelligence/SigmaRule/{GONE}/");
    for (block, local, address) in [
        (SIGMA_BLOCK, vec![sigma_delete], GONE),
        (
            YARA_BLOCK,
            vec![
                format!("GET {YARA_FILES}"),
                format!("DELETE {YARA_FILES}42/"),
                format!("GET /api/data/threat_intelligence/SigmaRule/{GONE}/"),
            ],
            "marker",
        ),
    ] {
        let removed = block.replacen("STAGING", "REMOVED", 1);
        for place in [Place::PullRequest, Place::Local] {
            let rt = tokio::runtime::Runtime::new().unwrap();
            let server = harfanglab_tenant(&rt, &[marked_file()]);
            let ws = harfanglab_changed(&server, block, Some(&removed));

            let (sent, log) = deploy(
                ws.path(),
                &release("harfanglab"),
                place,
                &opentide_connectors::builtin(),
            );

            let got = received(&rt, &server);
            match place {
                Place::PullRequest => {
                    assert_eq!(got, Vec::<String>::new(), "{log}");
                    assert_kept(&sent, &log, address);
                }
                Place::Local => assert_eq!(got, local, "{log}"),
            }
        }
    }
}

/// `deploy --json` and *args* in *ws* through the command line, at
/// *place*: the exit code and the document.
fn dry_run(ws: &Path, args: &[&str], place: Place) -> (i32, Json, String) {
    let events = tempfile::tempdir().unwrap();
    let place = env(place, events.path());
    let vars: Vec<(&str, &str)> = [
        "GITHUB_ACTIONS",
        "GITHUB_EVENT_NAME",
        "GITHUB_EVENT_PATH",
        "GITHUB_HEAD_REF",
        "GITHUB_BASE_REF",
        "AZURE_CLIENT_SECRET",
        "SPLUNK_TOKEN",
        "HARFANGLAB_API_TOKEN",
    ]
    .into_iter()
    .filter_map(|name| place.get(name).map(|value| (name, value)))
    .collect();
    let ran = Cli::at(ws)
        .envs(&vars)
        .run(&[&["--json", "deploy"], args].concat());
    let stdout = ran.stdout;
    let document = Json::parse(&stdout).unwrap_or_else(|error| panic!("{error:?}: {stdout}"));
    (ran.code, document, stdout)
}

/// The dry run's plan row of the rule `GONE`.
fn planned(document: &Json) -> Json {
    let Some(Json::Array(rows)) = document.get("changes") else {
        panic!("no changes: {document:?}")
    };
    rows.iter()
        .find(|row| row.get("uuid").and_then(Json::as_str) == Some(GONE))
        .unwrap_or_else(|| panic!("no row of {GONE}: {rows:?}"))
        .clone()
}

/// What makes a case's workspace.
type Workspaced<'a> = dyn Fn() -> tempfile::TempDir + 'a;

/// The dry run plans what the run sends: a pull request's `--prune` of a
/// derived address or a YARA file found by marker, and its `DELETION` of a
/// derived address, are `delete` rows marked `kept`, whose `reason` names
/// what addresses them. A local dry run marks none.
#[test]
fn a_dry_run_plans_each_delete_a_pull_request_leaves_to_production_kept() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = harfanglab_tenant(&rt, &[]);
    let sentinel = || {
        workspace(
            "sentinel",
            SENTINEL_SETUP,
            &[(
                "gone.yaml",
                rule("Gone rule", GONE, &sentinel_block("PRODUCTION")),
            )],
        )
    };
    let cases: Vec<(&str, Box<Workspaced<'_>>, bool, &str)> = vec![
        (
            "sentinel",
            Box::new(|| {
                let ws = sentinel();
                deleted_by_the_change(ws.path(), "gone.yaml");
                ws
            }),
            true,
            GONE,
        ),
        (
            "harfanglab",
            Box::new(|| harfanglab(&server, YARA_BLOCK)),
            true,
            "its marker",
        ),
        (
            "sentinel",
            Box::new(|| {
                let ws = sentinel();
                changed_by_the_change(
                    ws.path(),
                    "gone.yaml",
                    Some(&rule("Gone rule", GONE, &sentinel_block("REMOVED"))),
                );
                ws
            }),
            false,
            "its derived address",
        ),
    ];
    for (platform, ws, prune, address) in &cases {
        for place in [Place::PullRequest, Place::Local] {
            let ws = ws();
            let mut args = vec!["--strategy", "RELEASE", "--platform", platform, "--dry-run"];
            if *prune {
                args.push("--prune");
            }
            let (exit, document, stdout) = dry_run(ws.path(), &args, place);
            let case = format!("{platform} prune={prune} {place:?}");
            assert_eq!(exit, 0, "{case}: {stdout}");
            let row = planned(&document);
            assert_eq!(
                row.get("action").and_then(Json::as_str),
                Some("delete"),
                "{case}"
            );
            if place == Place::PullRequest {
                assert_eq!(row.get("kept"), Some(&Json::Bool(true)), "{case}: {row:?}");
                let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                assert!(reason.contains(address), "{case}: {reason}");
            } else {
                assert_eq!(row.get("kept"), None, "{case}: {row:?}");
            }
        }
    }
    assert_eq!(received(&rt, &server), Vec::<String>::new());
}

/// Records *binding* (JSON) as pull request 41's inflight id record binding
/// of `GONE` on HarfangLab's tenant `lab`.
fn record_for_41(ws: &Path, binding: &str) {
    let records = ws.join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&records).unwrap();
    std::fs::write(
        records.join(format!("{GONE}.json")),
        format!(
            "{{\"changes\": {{\"harfanglab\": {{\"lab\": [{{\"number\": 41, \"platform\": \
             \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
             \"{GONE}\", \"platforms\": {{\"harfanglab\": {{\"lab\": {binding}}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
}

fn record_of(ws: &Path) -> String {
    std::fs::read_to_string(ws.join(format!(".opentide/inflight/deployment/{GONE}.json")))
        .unwrap_or_default()
}

/// The exception (#4528's own-change retirement): a YARA file only this pull
/// request's record binds, by the id the tenant gave its copy, is no address
/// the default branch deploys, so its `--prune` deletes it on a tenant that
/// accepts `RELEASE`, and the record forgets it. A Sigma rule the record
/// binds at the rule's UUID is a derived address, the default branch's too:
/// nothing is sent, and the record keeps it for the staging cleanup.
#[test]
fn a_pull_request_prune_deletes_its_own_yara_copy_but_keeps_a_sigma_uuid() {
    for (block, binding, sent, kept) in [
        (
            YARA_BLOCK,
            "\"41\"".to_owned(),
            vec![format!("DELETE {YARA_FILES}41/")],
            false,
        ),
        (SIGMA_BLOCK, format!("\"{GONE}\""), Vec::new(), true),
    ] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = harfanglab_tenant(&rt, &[]);
        let ws = harfanglab(&server, block);
        record_for_41(ws.path(), &binding);

        let (sent_result, log) = deploy(
            ws.path(),
            &pruning("harfanglab"),
            Place::PullRequest,
            &opentide_connectors::builtin(),
        );

        let got: Vec<String> = received(&rt, &server)
            .into_iter()
            .filter(|line| line.starts_with("DELETE"))
            .collect();
        assert_eq!(got, sent, "{binding}: {log}");
        if kept {
            assert_kept(&sent_result, &log, GONE);
        } else {
            assert_eq!(
                text(&row(&sent_result), "status"),
                Some("deployed"),
                "{log}"
            );
            assert!(!log.contains(KEPT_CODE), "{log}");
        }
        assert_eq!(
            record_of(ws.path()).contains(binding.trim_matches('"')),
            kept,
            "{binding}: {}",
            record_of(ws.path())
        );
    }
}

/// B1 of #4586's review: the YARA file pull request 41's record binds is gone
/// (the tenant answers its delete 404), and file 42 carries the rule's
/// marker. In the pull request's run, on a tenant that accepts `RELEASE`, a
/// gone binding is no binding and an unbound rule is not looked up to be
/// deleted, whether `--prune` or a `DELETION` status deletes it: only the
/// recorded file is sent a delete (the files are listed only to prove it
/// gone), file 42 stays, and the
/// record forgets the dead id. A local run looks the rule up and deletes 42.
#[test]
fn a_pull_request_delete_of_a_gone_yara_copy_does_not_look_it_up_by_marker() {
    use wiremock::matchers::{method, path};
    let removed = YARA_BLOCK.replacen("STAGING", "REMOVED", 1);
    for (prune, args) in [
        (true, pruning("harfanglab")),
        (false, release("harfanglab")),
    ] {
        for place in [Place::PullRequest, Place::Local] {
            let rt = tokio::runtime::Runtime::new().unwrap();
            let server = harfanglab_tenant(&rt, &[marked_file()]);
            rt.block_on(
                wiremock::Mock::given(method("DELETE"))
                    .and(path(format!("{YARA_FILES}41/")))
                    .respond_with(
                        wiremock::ResponseTemplate::new(404)
                            .set_body_json(serde_json::json!({"detail": "No YaraFile matches."})),
                    )
                    .with_priority(1)
                    .mount(&server),
            );
            let ws = if prune {
                harfanglab(&server, YARA_BLOCK)
            } else {
                harfanglab_changed(&server, YARA_BLOCK, Some(&removed))
            };
            record_for_41(ws.path(), "\"41\"");

            let (sent, log) = deploy(ws.path(), &args, place, &opentide_connectors::builtin());

            let case = format!("prune={prune} {place:?}");
            let got = received(&rt, &server);
            let deletes: Vec<&String> = got
                .iter()
                .filter(|line| line.starts_with("DELETE"))
                .collect();
            match place {
                Place::PullRequest => {
                    // The listing that proves file 41 gone is no lookup by marker.
                    assert_eq!(
                        deletes,
                        [&format!("DELETE {YARA_FILES}41/")],
                        "{case}: {log}"
                    );
                    assert_eq!(sent.result.exit, ExitCode::Success, "{case}: {log}");
                    assert!(!log.contains("harfanglab_rule_adopted"), "{case}: {log}");
                    assert!(!record_of(ws.path()).contains("\"41\""), "{case}");
                }
                Place::Local => assert!(
                    got.contains(&format!("DELETE {YARA_FILES}42/")),
                    "{case}: {got:?} {log}"
                ),
            }
        }
    }
}

/// Writes *binding* (JSON) as the inflight id record binding of `GONE` on
/// HarfangLab's tenant `lab`, for the pull requests *numbers*; with no
/// numbers, a record that cannot be read.
fn record_for(ws: &Path, binding: &str, numbers: &[u64]) {
    record_for_41(ws, binding);
    let path = ws.join(format!(".opentide/inflight/deployment/{GONE}.json"));
    if numbers.is_empty() {
        std::fs::write(&path, "{\"schema\": 7}\n").unwrap();
        return;
    }
    let changes: Vec<String> = numbers
        .iter()
        .map(|number| {
            format!(
                "{{\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \
                 \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/{number}\", \
                 \"version\": 1}}"
            )
        })
        .collect();
    let text = std::fs::read_to_string(&path).unwrap();
    let (head, tail) = text.split_once("\"lab\": [").unwrap();
    let (_, tail) = tail.split_once(']').unwrap();
    std::fs::write(
        &path,
        format!("{head}\"lab\": [{}]{tail}", changes.join(", ")),
    )
    .unwrap();
}

/// The dry run plans a pull request's HarfangLab `DELETION` as its run sends
/// it (S2 and S3 of #4586's review), on a tenant that accepts `RELEASE`,
/// from the rule's block, whatever the record binds: a Sigma rule is kept
/// (its UUID is its address); a YARA file the record binds at the rule's UUID
/// is kept (a Sigma rule's address); one another pull request lists too is
/// kept; only a copy the record binds for this pull request alone is
/// deleted. A record that cannot be read marks no row kept, and the dry run
/// and the run end alike.
#[test]
fn a_harfanglab_dry_run_plans_each_pull_request_deletion_as_the_run_sends_it() {
    let gone = format!("\"{GONE}\"");
    let cases: [(&str, &str, &[u64], Option<&str>); 7] = [
        (YARA_BLOCK, &gone, &[41], Some(GONE)),
        (SIGMA_BLOCK, "\"41\"", &[41], Some(GONE)),
        (SIGMA_BLOCK, &gone, &[41], Some(GONE)),
        (YARA_BLOCK, "\"41\"", &[40, 41], Some("41")),
        (YARA_BLOCK, "\"41\"", &[41], None),
        (YARA_BLOCK, "\"41\"", &[], None),
        (SIGMA_BLOCK, "\"41\"", &[], Some(GONE)),
    ];
    for (block, binding, numbers, kept) in cases {
        let removed = block.replacen("STAGING", "REMOVED", 1);
        let kind = if block == YARA_BLOCK { "yara" } else { "sigma" };
        let case = format!("{kind} {binding} {numbers:?}");
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = harfanglab_tenant(&rt, &[]);
        let ws = harfanglab_changed(&server, block, Some(&removed));
        record_for(ws.path(), binding, numbers);

        let (exit, document, stdout) = dry_run(
            ws.path(),
            &[
                "--strategy",
                "RELEASE",
                "--platform",
                "harfanglab",
                "--dry-run",
            ],
            Place::PullRequest,
        );
        let planned_row = planned(&document);
        assert_eq!(
            planned_row.get("kept") == Some(&Json::Bool(true)),
            kept.is_some(),
            "{case}: {planned_row:?}"
        );
        if planned_row.get("fails") == Some(&Json::Bool(true)) {
            assert_eq!(planned_row.get("kept"), None, "{case}");
        }

        let (sent, log) = deploy(
            ws.path(),
            &release("harfanglab"),
            Place::PullRequest,
            &opentide_connectors::builtin(),
        );
        let deletes: Vec<String> = received(&rt, &server)
            .into_iter()
            .filter(|line| line.starts_with("DELETE"))
            .collect();
        match kept {
            Some(address) => {
                assert_eq!(deletes, Vec::<String>::new(), "{case}: {log}");
                assert_kept(&sent, &log, address);
                let reason = planned_row
                    .get("reason")
                    .and_then(Json::as_str)
                    .unwrap_or_default();
                assert!(reason.contains(address), "{case}: {reason}");
            }
            None if numbers.is_empty() => {
                assert_eq!(deletes, Vec::<String>::new(), "{case}: {log}");
            }
            None => {
                assert_eq!(
                    deletes,
                    [format!("DELETE {YARA_FILES}41/")],
                    "{case}: {log}"
                );
            }
        }
        let real_exit = match sent.result.exit {
            ExitCode::Success => 0,
            _ => 1,
        };
        assert_eq!(exit, real_exit, "{case}: dry {stdout}\nreal {log}");
    }
}

/// S4 of #4586's review: the bulk guard does not count a retirement a pull
/// request leaves to the production run. Two rules the change deleted, on a
/// tenant whose `max_changed_rules` is 1: the pull request's `--prune` keeps
/// both and is not refused; a local run deletes both and is
/// (`deploy_bulk_refused`).
#[test]
fn the_bulk_guard_does_not_count_a_retirement_left_to_production() {
    const OTHER: &str = "00000000-0000-4000-8113-000000000102";
    for place in [Place::PullRequest, Place::Local] {
        let ws = workspace(
            "sentinel",
            SENTINEL_SETUP,
            &[
                (
                    "gone.yaml",
                    rule("Gone rule", GONE, &sentinel_block("PRODUCTION")),
                ),
                (
                    "other.yaml",
                    rule("Other rule", OTHER, &sentinel_block("PRODUCTION")),
                ),
            ],
        );
        std::fs::write(
            ws.path().join(".opentide/configurations/deployment.toml"),
            "[deployment]\nmax_changed_rules = 1\n",
        )
        .unwrap();
        std::fs::remove_file(ws.path().join("objects/rules/other.yaml")).unwrap();
        // The base holds both; the change deletes both.
        git(ws.path(), &["init", "-q"]);
        std::fs::write(
            ws.path().join("objects/rules/other.yaml"),
            rule("Other rule", OTHER, &sentinel_block("PRODUCTION")),
        )
        .unwrap();
        deleted_by_the_change(ws.path(), "gone.yaml");
        git(ws.path(), &["checkout", "-q", "delete"]);
        git(ws.path(), &["rm", "-q", "objects/rules/other.yaml"]);
        git(ws.path(), &["commit", "-q", "-m", "other"]);
        git(
            ws.path(),
            &["update-ref", "refs/remotes/origin/delete", "HEAD"],
        );
        git(ws.path(), &["checkout", "-q", "main"]);
        git(ws.path(), &["reset", "-q", "--hard", "origin/main"]);
        git(
            ws.path(),
            &["merge", "-q", "--no-ff", "-m", "merge", "delete"],
        );
        let (registry, recorder) = recorder("sentinel");

        let (sent, log) = deploy(ws.path(), &pruning("sentinel"), place, &registry);

        let seen = recorder.seen.lock().unwrap().clone();
        match place {
            Place::PullRequest => {
                assert_eq!(seen, [], "{log}");
                assert_eq!(sent.result.failure.code, None, "{log}");
                assert_eq!(sent.result.exit, ExitCode::Success, "{log}");
                assert_kept(&sent, &log, GONE);
            }
            Place::Local => {
                assert_eq!(seen, [], "{log}");
                assert_eq!(
                    sent.result.failure.code.as_deref(),
                    Some("deploy_bulk_refused"),
                    "{log}"
                );
                assert_ne!(sent.result.exit, ExitCode::Success, "{log}");
            }
        }
    }
}

/// S4 of #4586's review: the dry run of a pull request's `DELETION` on a
/// `PREVIEW`-only tenant, which production never deploys, marks nothing kept
/// (its run deletes there); on a tenant that accepts `RELEASE` it is kept.
/// A rule the change only updates is never kept.
#[test]
fn a_dry_run_keeps_a_pull_request_deletion_only_on_a_release_tenant() {
    for (strategies, args, status, kept) in [
        (
            "\"PREVIEW\"",
            &[
                "--strategy",
                "PREVIEW",
                "--wide",
                "--platform",
                "sentinel",
                "--dry-run",
            ][..],
            "REMOVED",
            false,
        ),
        (
            BOTH,
            &[
                "--strategy",
                "RELEASE",
                "--platform",
                "sentinel",
                "--dry-run",
            ][..],
            "REMOVED",
            true,
        ),
        (
            BOTH,
            &[
                "--strategy",
                "PREVIEW",
                "--platform",
                "sentinel",
                "--dry-run",
            ][..],
            "STAGING",
            false,
        ),
    ] {
        let case = format!("{strategies} {status}");
        let ws = workspace_taking(
            strategies,
            "sentinel",
            SENTINEL_SETUP,
            &[(
                "gone.yaml",
                rule("Gone rule", GONE, &sentinel_block("PRODUCTION")),
            )],
        );
        changed_by_the_change(
            ws.path(),
            "gone.yaml",
            Some(&rule("Gone rule", GONE, &sentinel_block(status))),
        );
        let (exit, document, stdout) = dry_run(ws.path(), args, Place::PullRequest);
        assert_eq!(exit, 0, "{case}: {stdout}");
        let row = planned(&document);
        assert_eq!(
            text(&row, "action") == Some("delete"),
            status == "REMOVED",
            "{case}: {row:?}"
        );
        assert_eq!(
            row.get("kept") == Some(&Json::Bool(true)),
            kept,
            "{case}: {row:?}"
        );
    }
}

/// #4606: a derived address is the same on every tenant of one backend, so a
/// `PREVIEW`-only tenant beside a `RELEASE` one of the same setup sends no
/// delete to it from a pull request, for a `DELETION` status.
#[test]
fn a_pull_request_sends_no_delete_to_an_address_production_shares_the_backend_of() {
    for (platform, setup, block, address) in derived() {
        let removed = block.replacen("PRODUCTION", "REMOVED", 1);
        let ws = workspace_taking(
            "\"PREVIEW\"",
            platform,
            setup,
            &[("gone.yaml", rule("Gone rule", GONE, &block))],
        );
        let config = ws.path().join(format!(
            ".opentide/configurations/platforms/{platform}.toml"
        ));
        let text = std::fs::read_to_string(&config).unwrap();
        std::fs::write(
            &config,
            format!(
                "{text}\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n\
                 [tenants.setup]\n{setup}"
            ),
        )
        .unwrap();
        changed_by_the_change(
            ws.path(),
            "gone.yaml",
            Some(&rule("Gone rule", GONE, &removed)),
        );
        let (registry, recorder) = recorder(platform);
        let mut args = release(platform);
        args.strategies = vec!["PREVIEW".into()];
        args.wide = true;
        let (sent, log) = deploy(ws.path(), &args, Place::PullRequest, &registry);
        let seen = recorder.seen.lock().unwrap().clone();
        assert_eq!(seen, [], "{platform}: {log}");
        assert_kept(&sent, &log, &address);
        assert!(
            log.contains("reaches the same backend as tenant"),
            "{platform}: {log}"
        );
    }
}
