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

#[path = "common/isolate.rs"]
mod isolate;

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
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join(format!("{platform}.toml")),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \
             \"lab\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n{setup}"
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

/// Runs git in `ws`, with no user configuration.
fn git(ws: &Path, args: &[&str]) {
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
}

/// `ws` as GitHub checks out a pull request that deleted `file` (under the
/// rules folder): `main` holds it, the branch `delete` removes it, and
/// `HEAD` is the merge of `delete` into `main`, whose first parent is the
/// base. A local run reads the same deletion from the last commit.
fn deleted_by_the_change(ws: &Path, file: &str) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "base"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    git(ws, &["checkout", "-q", "-b", "delete"]);
    git(ws, &["rm", "-q", &format!("objects/rules/{file}")]);
    git(ws, &["commit", "-q", "-m", "delete"]);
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

/// A `RELEASE` run's arguments on `platform`: the changed rules, with
/// `--prune`.
fn pruning(platform: &str) -> Args {
    Args {
        strategies: vec!["RELEASE".into()],
        platform: Some(platform.to_owned()),
        prune: true,
        ..Args::default()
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
    let text = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
    let log = String::from_utf8(captured.0.lock().unwrap().clone()).unwrap();
    (sent, format!("{text}\n{log}"))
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

/// A pull request's `DELETION` status (here `REMOVED`) of a Sentinel rule,
/// on a tenant that accepts `RELEASE`, sends no delete to the rule's derived
/// address. A local run sends it.
#[test]
fn a_pull_request_deletion_status_sends_no_delete_to_a_derived_address() {
    for place in [Place::PullRequest, Place::Local] {
        let ws = workspace(
            "sentinel",
            SENTINEL_SETUP,
            &[(
                "gone.yaml",
                rule("Gone rule", GONE, &sentinel_block("PRODUCTION")),
            )],
        );
        git(ws.path(), &["init", "-q"]);
        git(ws.path(), &["add", "-A"]);
        git(ws.path(), &["commit", "-q", "-m", "base"]);
        git(
            ws.path(),
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        git(ws.path(), &["checkout", "-q", "-b", "delete"]);
        std::fs::write(
            ws.path().join("objects/rules/gone.yaml"),
            rule("Gone rule", GONE, &sentinel_block("REMOVED")),
        )
        .unwrap();
        git(ws.path(), &["commit", "-q", "-am", "remove"]);
        git(
            ws.path(),
            &["update-ref", "refs/remotes/origin/delete", "HEAD"],
        );
        git(ws.path(), &["checkout", "-q", "main"]);
        git(
            ws.path(),
            &["merge", "-q", "--no-ff", "-m", "merge", "delete"],
        );
        let (registry, recorder) = recorder("sentinel");
        let args = Args {
            strategies: vec!["RELEASE".into()],
            platform: Some("sentinel".to_owned()),
            ..Args::default()
        };

        let (sent, log) = deploy(ws.path(), &args, place, &registry);

        let seen = recorder.seen.lock().unwrap().clone();
        match place {
            Place::PullRequest => {
                assert_eq!(seen, [], "{log}");
                assert_kept(&sent, &log, GONE);
            }
            Place::Local => {
                assert_eq!(
                    seen,
                    [Seen {
                        rule_id: GONE.to_owned(),
                        operation: Operation::Delete,
                    }],
                    "{log}"
                );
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
    let ws = workspace(
        "harfanglab",
        &format!(
            "url = \"{}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\nyara_source_id = \
             \"yara-src\"\nsigma_source_id = \"sigma-src\"\n",
            server.uri()
        ),
        &[("gone.yaml", rule("Gone rule", GONE, block))],
    );
    deleted_by_the_change(ws.path(), "gone.yaml");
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
    let marked = serde_json::json!({
        "id": "42",
        "source_id": "yara-src",
        "content": format!("rule r {{ meta: id = \"{GONE}\" condition: true }}"),
    });
    for place in [Place::PullRequest, Place::Local] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = harfanglab_tenant(&rt, std::slice::from_ref(&marked));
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
                    format!("DELETE {YARA_FILES}42/")
                ],
                "{log}"
            ),
        }
    }
}
